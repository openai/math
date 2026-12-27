module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Rings

/-!
# Column transfer interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge Module
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}


namespace Trio
variable {R : Type} [CommRing R] {A B C : Trio R}

/-- Isomorphic cohomology. -/
structure Pass (A B : Trio R) where
  h0 : A.H0 ≃ₗ[R] B.H0
  h1 : A.H1 ≃ₗ[R] B.H1
  h2 : A.H2 ≃ₗ[R] B.H2

def Pass.symm (f : Pass A B) : Pass B A where
  h0 := f.h0.symm
  h1 := f.h1.symm
  h2 := f.h2.symm

def Pass.trans (f : Pass A B) (g : Pass B C) : Pass A C where
  h0 := f.h0.trans g.h0
  h1 := f.h1.trans g.h1
  h2 := f.h2.trans g.h2

lemma Pure.pass (h : A.Pure) (f : Pass A B) : B.Pure :=
  haveI := h.zero
  haveI := h.two
  ⟨f.h0.surjective.subsingleton,f.h2.surjective.subsingleton⟩

def Map.pass (f : Hom A B) (h : f.Quasi) : Pass A B where
  h0 := LinearEquiv.ofBijective _ h.bij0
  h1 := LinearEquiv.ofBijective _ h.bij1
  h2 := LinearEquiv.ofBijective _ h.bij2

end Trio

/-- Column data. -/
structure Tray (D : ColumnDisc K b) where
  disc : Trio D.R
  bot : Trio K
  top : Trio K
  low : Trio.Map D.bot.toRingHom disc bot
  high : Trio.Map D.top.toRingHom disc top

namespace Tray

variable {A B C : Tray D}

/-- Isomorphism at cohomology level: compatibility needed only in degree 1. -/
structure Rewrite (A B : Tray D) where
  disc : A.disc.Pass B.disc
  bot : A.bot.Pass B.bot
  top : A.top.Pass B.top
  low (x) : B.low.h1 (disc.h1 x) = bot.h1 (A.low.h1 x)
  high (x) : B.high.h1 (disc.h1 x) = top.h1 (A.high.h1 x)

namespace Rewrite

def symm (f : A.Rewrite B) : B.Rewrite A where
  disc := f.disc.symm
  bot := f.bot.symm
  top := f.top.symm
  low x := f.bot.h1.injective (show
    f.bot.h1 (A.low.h1 (f.disc.h1.symm x)) = f.bot.h1 (f.bot.h1.symm _) by
      rw [← f.low]; simp)
  high x := f.top.h1.injective (show
    f.top.h1 (A.high.h1 (f.disc.h1.symm x)) = f.top.h1 (f.top.h1.symm _) by
      rw [← f.high]; simp)

def trans (f : A.Rewrite B) (g : B.Rewrite C) : A.Rewrite C where
  disc := f.disc.trans g.disc
  bot := f.bot.trans g.bot
  top := f.top.trans g.top
  low x := (g.low _).trans (congrArg g.bot.h1 (f.low x))
  high x := (g.high _).trans (congrArg g.top.h1 (f.high x))

end Rewrite

def ofQuasi (A B : Tray D)
    (f : Trio.Hom A.disc B.disc)
    (g : Trio.Hom A.bot B.bot)
    (h : Trio.Hom A.top B.top)
    (qf : f.Quasi) (qg : g.Quasi) (qh : h.Quasi)
    (lo : B.low.comp (υ := D.bot.toRingHom) f = g.comp A.low)
    (hi : B.high.comp (υ := D.top.toRingHom) f = h.comp A.high) :
    A.Rewrite B where
  disc := f.pass qf
  bot := g.pass qg
  top := h.pass qh
  low x := by
    simpa only [Trio.Map.comp_h1] using! congrArg (fun u => u.h1 x) lo
  high x := by
    simpa only [Trio.Map.comp_h1] using! congrArg (fun u => u.h1 x) hi

/-- Column model (based complex with its two specializations). -/
structure Model (D : ColumnDisc K b) where
  I : Tracks
  disc : Music D.R I
  bot : Music K I
  top : Music K I
  low : Music.Map D.bot.toRingHom disc bot
  high : Music.Map D.top.toRingHom disc top

abbrev Model.tray (M : Model D) : Tray D where
  disc := M.disc.C
  bot := M.bot.C
  top := M.top.C
  low := M.low.m
  high := M.high.m

/-- A model computing the column cohomology. -/
structure Setup (A : Tray D) where
  m : Model D
  e : m.tray.Rewrite A

structure Ready (A : Tray D) : Prop where
  setup : Nonempty A.Setup
  bp : A.bot.Pure
  tp : A.top.Pure

variable {ι κ : Type}

def Setup.balance (s : A.Setup) (x : Basis ι K A.bot.H1) (y : Basis κ K A.top.H1) : ℝ :=
  s.m.bot.price p (x.map s.e.bot.h1.symm) -
  s.m.top.price p (y.map s.e.top.h1.symm)

/-- Price difference. Use at `Ready`, i.e. modelable and pure at endpoints;
there `gap` is the price difference computed by **any** model. -/
@[no_expose]
def gap (A : Tray D) (x : Basis ι K A.bot.H1) (y : Basis κ K A.top.H1) : ℝ :=
  Classical.epsilon fun r => ∃ s : A.Setup, s.balance x y = r

lemma exists_balance_gap (ha : A.Ready)
    (x : Basis ι K A.bot.H1) (y : Basis κ K A.top.H1) :
    ∃ s : A.Setup, s.balance x y = A.gap x y :=
  Classical.epsilon_spec (p := fun r => ∃ s : A.Setup, s.balance x y = r)
    ⟨_,ha.setup.some,rfl⟩

def Setup.trans (s : A.Setup) (f : A.Rewrite B) : B.Setup where
  m := s.m
  e := s.e.trans f

lemma Ready.rewrite (ha : A.Ready) (f : A.Rewrite B) : B.Ready :=
  ⟨ha.setup.map (·.trans f), ha.bp.pass f.bot, ha.tp.pass f.top⟩

variable {x : Basis ι K A.bot.H1} {y : Basis κ K A.top.H1}
  {x' : Basis ι K B.bot.H1} {y' : Basis κ K B.top.H1}

lemma Setup.balance_trans (s : A.Setup) (f : A.Rewrite B)
    (hx : ∀ i, f.bot.h1 (x i) = x' i) (hy : ∀ i, f.top.h1 (y i) = y' i) :
    (s.trans f).balance x' y' = s.balance x y := by
  have h₁ : x'.map (s.e.bot.h1.trans f.bot.h1).symm = x.map s.e.bot.h1.symm :=
    by ext i; simp [← hx]
  have h₂ : y'.map (s.e.top.h1.trans f.top.h1).symm = y.map s.e.top.h1.symm :=
    by ext i; simp [← hy]
  unfold balance
  rw [← h₁, ← h₂]
  rfl

lemma Rewrite.gap (f : A.Rewrite B)
    (hx : ∀ i, f.bot.h1 (x i) = x' i) (hy : ∀ i, f.top.h1 (y i) = y' i) :
    A.gap x y = B.gap x' y' := by
  unfold Tray.gap
  refine congrArg _ (funext fun r => propext ⟨?_, ?_⟩)
  · rintro ⟨s,rfl⟩
    exact ⟨_,s.balance_trans f hx hy⟩
  · rintro ⟨s,rfl⟩
    exact ⟨_,s.balance_trans f.symm
      (fun i => by rw [← hx]; exact f.bot.h1.symm_apply_apply _)
      (fun i => by rw [← hy]; exact f.top.h1.symm_apply_apply _)⟩

lemma Setup.balance_eq (s : A.Setup)
    (u : Basis ι K s.m.bot.C.H1) (v : Basis κ K s.m.top.C.H1)
    (hx : ∀ i, s.e.bot.h1 (u i) = x i) (hy : ∀ i, s.e.top.h1 (v i) = y i) :
    s.balance x y = s.m.bot.price p u - s.m.top.price p v := by
  unfold balance
  rw [show x.map s.e.bot.h1.symm = u by ext i;  simp [← hx],
      show y.map s.e.top.h1.symm = v by ext i;  simp [← hy]]

lemma Setup.bp (s : A.Setup) (ha : A.Ready) : s.m.bot.C.Pure :=
  ha.bp.pass s.e.bot.symm

lemma Setup.tp (s : A.Setup) (ha : A.Ready) : s.m.top.C.Pure :=
  ha.tp.pass s.e.top.symm

lemma Setup.balance_change {μ ν : Type} [Fintype ι] [Fintype κ]
    (s : A.Setup) (ha : A.Ready)
    (x : Basis ι K A.bot.H1) (y : Basis κ K A.top.H1)
    (x' : Basis μ K A.bot.H1) (y' : Basis ν K A.top.H1) :
    s.balance x y + weigh p x x' - weigh p y y' = s.balance x' y' := by
  unfold balance
  rw [← s.m.bot.price_change p (s.bp ha) (x.map _) (x'.map _),
    ← s.m.top.price_change p (s.tp ha) (y.map _) (y'.map _),
    weigh_map, weigh_map]
  ring

lemma Ready.card_eq [Fintype ι] [Fintype κ] (ha : A.Ready)
    (x : Basis ι K A.bot.H1) (y : Basis κ K A.top.H1) :
    Fintype.card ι = Fintype.card κ := by
  obtain ⟨s⟩ := ha.setup
  rw [← Int.ofNat_inj, s.m.bot.card_eq_charge (s.bp ha) (x.map s.e.bot.h1.symm),
    s.m.top.card_eq_charge (s.tp ha) (y.map s.e.top.h1.symm)]

lemma Ready.bot_finite (ha : A.Ready) : Module.Finite K A.bot.H1 := by
  obtain ⟨s⟩ := ha.setup
  have := s.m.bot.finiteH1
  exact .equiv s.e.bot.h1

lemma Ready.top_finite (ha : A.Ready) : Module.Finite K A.top.H1 := by
  obtain ⟨s⟩ := ha.setup
  have := s.m.top.finiteH1
  exact .equiv s.e.top.h1

end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
