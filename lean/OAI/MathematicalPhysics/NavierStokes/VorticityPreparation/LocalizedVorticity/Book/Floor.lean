module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.Links
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.Probe

/-!
# Positive routing

Using the cable instructions in `Links`, here we set up **positive**
routing in a fixed floor plan (`Floor`, geometry: `Garage`). Use
only positive weights and track the ideal row vectors of coefficients.
The physical programs will come later: a `Travel` here is a geometric
route built from cable builders, already at the correct locations and
with prescribed endpoint index types.

We prove bit-level layout conversions at this layer; `Shelf`
uses them at floor scale. Part of implementing book operations
(Paper I "Applying matrices stored in arrays of packets").
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Book
open Function Set Probe

variable {I ι κ σ : Type}

theorem Edge.unary {B : Base} [Fintype ι] [Fintype κ] {x : ι → R3} {y : κ → R3}
    (hx : Bank B.p B.R x) (hy : Bank B.p B.R y) {par : κ → ι}
    (h : (Links.unary par).Wired B.p B.r B.reg x y)
    {v : ι → Row I} {w : κ → Row I} (he : ∀ b, w b = v (par b)) :
    Edge B x y v w :=
  ⟨_, inferInstance, _, ⟨Links.unary_valid _, hx, hy, h⟩,
    fun _ => zero_lt_one, fun b a => by simp [he, Links.unary]⟩

/-- Routing parameters: enlarged cube width w, fine pitch shift m,
business lanes 0 through n-1. -/
structure Floor extends Param where
  n : ℕ

namespace Floor

abbrev Core (f : Floor) := Fin f.n ⊕ Fin 3

abbrev Count (f : Floor) := ZMod (f.n + 1)

/-- Scratch register factors (for probing and counting) and
core lanes (business plus three trays). -/
abbrev Lane (f : Floor) := WorkReg f.toParam × Core f × Count f

theorem card_lane (f : Floor) :
    Fintype.card f.Lane = f.area * ((f.n + 3) * (f.n + 1)) := by
  rw [Fintype.card_prod, card_workReg]
  simp [Count, Core, ZMod.card]

def key {f : Floor} (i : f.Core) : f.Lane := (0, i, 0)
theorem key_inj {f : Floor} : Injective (@key f) := by intro i j e; simpa [key] using e

end Floor

/-- Local license and plots on the floor. -/
structure Garage (B : Base) (f : Floor) (nums : f.Lane → ℕ) : Prop where
  parts : Gate.Parts B.p B.r B.R B.kit
  large : LargeSlide.Builder B.p B.r B.R
  hall : Hall B.p B.R f.w f.m nums
  limit : (f.limit : ℝ) ≤ B.p.N ^ (0.001 : ℝ)

variable {B : Base} {f : Floor} {nums : f.Lane → ℕ}

namespace Floor

abbrev Pad (f : Floor) := f.Lane × Site

abbrev station (p : Cell) (nums : f.Lane → ℕ) (loc : ι → f.Pad) :=
  home p nums (Prod.snd ∘ loc) (Prod.fst ∘ loc)

abbrev Fitted (s : ι → f.Pad) :=
  Plot f.w (Prod.snd ∘ s) (Prod.fst ∘ s)

abbrev Socket (f : Floor) := f.Core × Site
def pad (i : f.Socket) : f.Pad := (key i.1, i.2)

def Ready (s : ι → f.Socket) : Prop :=
  Injective s ∧ ∀ i, Cube f.w (s i).2

theorem Ready.fitted {s : ι → f.Socket} (h : Ready s) : Fitted (pad ∘ s) :=
  ⟨h.2, fun _ _ e g => h.1 (Prod.ext (key_inj g) e)⟩

/-- Compositional rule: route of length n from layout s to t carrying
rows v to w. Assumes geometry and fit of s. Phrased as ability to
prepend to any positive-length route. -/
structure Move (n : ℕ) [Fintype ι] [Fintype κ] (s : ι → f.Pad) (t : κ → f.Pad)
    (v : ι → Row I) (w : κ → Row I) : Prop where
  run : ∀ {B : Base} {nums} [Gate.Cash B.p],
    Garage B f nums → Fitted s → Fitted t ∧
      ∀ ⦃m⦄ ⦃J : Type⦄ [Fintype J] ⦃z : J → R3⦄ ⦃u⦄,
        Travel B m (station B.p nums t) z w u → Travel B (n + m) (station B.p nums s) z v u

/-- Start and finish on core lanes. -/
abbrev Play (n : ℕ) [Fintype ι] [Fintype κ] (s : ι → f.Socket) (t : κ → f.Socket)
    (v : ι → Row I) (w : κ → Row I) := Move n (pad ∘ s) (pad ∘ t) v w

variable [Fintype ι] [Fintype κ]
variable {m n : ℕ} {v : ι → Row I} {w : κ → Row I}

namespace Move
variable {s : ι → f.Pad} {t : κ → f.Pad}

theorem refl : Move 0 s s v v :=
  ⟨fun _ h => ⟨h, fun _ _ _ _ _ g => by rwa [zero_add]⟩⟩

theorem seq [Fintype σ] {x : σ → f.Pad} {u}
    (h : Move m s t v w) (g : Move n t x w u) : Move (m + n) s x v u where
  run G hs :=
    let ⟨ht, a⟩ := h.run G hs
    let ⟨hx, b⟩ := g.run G ht
    ⟨hx, fun _ _ _ _ _ tail => by rw [add_assoc]; exact a (b tail)⟩

def Once (s : ι → f.Pad) (t : κ → f.Pad) (v : ι → Row I) (w : κ → Row I) : Prop :=
  ∀ {B : Base} {nums} [Gate.Cash B.p],
    Garage B f nums → Fitted s → Fitted t ∧ Edge B (station B.p nums s) (station B.p nums t) v w

theorem one (h : Once s t v w) : Move 1 s t v w where
  run G hs :=
    let ⟨ht, e⟩ := h G hs
    ⟨ht, fun _ _ _ _ _ tail => by rw [add_comm]; exact .cons e tail⟩

/-- Erase any set of lanes (also supports pure reindexing). -/
theorem erase (par : κ → ι) (inj : Injective par) (keep : f.Lane → Prop)
    (live : ∀ i, i ∈ range par ↔ keep (s i).1)
    (eqn : ∀ j, s (par j) = t j ∧ v (par j) = w j) :
    Once s t v w := by
  have : t = s ∘ par := funext fun j => (eqn j).1.symm
  subst t
  intro _ _ _ G hs
  have ht : Fitted (s ∘ par) :=
    ⟨fun _ => hs.cube _, fun _ _ a b => inj (hs.spot a b)⟩
  exact ⟨ht, .unary (G.hall.bank hs) (G.hall.bank ht)
    (G.hall.erase G.parts hs ht (fun _ => rfl) (fun _ => rfl) keep live)
    (fun j => (eqn j).2.symm)⟩

theorem stay : Once s s v v :=
  erase id injective_id (fun _ => True) (by simp) (fun _ => ⟨rfl, rfl⟩)

theorem travel [Gate.Cash B.p]
    (h : Move n s t v w) (G : Garage B f nums) (hs : Fitted s) :
    Travel B (n + 1) (station B.p nums s) (station B.p nums t) v w :=
  let ⟨ht, g⟩ := h.run G hs
  g (.last (stay G ht).2)

theorem le (h : Move m s t v w) (hm : m ≤ n) : Move n s t v w := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.seq (one stay)

private theorem air [Gate.Cash B.p] {x : ι → f.Pad}
    (G : Garage B f nums) (hs : Fitted s) (hx : Fitted x)
    (g : Flight B.p B.R (station B.p nums s) (station B.p nums x)) :
    Edge B (station B.p nums s) (station B.p nums x) v v :=
  .unary (G.hall.bank hs) (G.hall.bank hx)
    (g.wired G.parts G.large (G.hall.bank hx)) (fun _ => rfl)

theorem permutes {g : Site → Equiv.Perm f.Lane} (h : Word f.toParam n g) :
    Move n s (fun i => (g (s i).2 (s i).1, (s i).2)) v v := by
  induction h generalizing s with
  | nil => exact refl
  | seq _ _ a b => exact a.seq b
  | le _ hm ih => exact ih.le hm
  | @one g hg =>
    apply one
    intro _ _ _ G hs
    obtain ⟨_, _, hr, hb, e⟩ := hg
    obtain ⟨ht, hop⟩ := G.hall.perm hs hr ((Nat.cast_le.mpr hb).trans G.limit) e
    exact ⟨ht, air G hs ht hop⟩

theorem perm {g : Site → Equiv.Perm f.Lane} (h : Word f.toParam n g) {t : ι → f.Pad}
    (e : ∀ i, Cube f.w (s i).2 → (g (s i).2 (s i).1, (s i).2) = t i) :
    Move n s t v v where
  run G hs := by
    rw [← funext (fun i => e i (hs.cube i))]
    exact (permutes h).run G hs

end Move

def testCost (f : Floor) := 2 * f.time + 1

namespace Play
variable {s : ι → f.Socket}

/-- Erase any set of lanes and relabel. -/
theorem erase {t : κ → f.Socket} (par : κ → ι) (inj : Injective par) (keep : f.Core → Prop)
    (live : ∀ i, i ∈ range par ↔ keep (s i).1)
    (eqn : ∀ j, s (par j) = t j ∧ v (par j) = w j) :
    Play 1 s t v w :=
  .one (Move.erase par inj (fun l => keep l.2.1) live
    (fun j => ⟨congrArg pad (eqn j).1, (eqn j).2⟩))

theorem relabel {t : κ → f.Socket} (par : κ → ι) (bij : Bijective par)
    (eqn : ∀ j, s (par j) = t j ∧ v (par j) = w j) : Play 1 s t v w :=
  erase par bij.1 (fun _ => True) (fun i => iff_of_true (bij.2 i) trivial) eqn

variable {t : ι → f.Socket}

/-- Apply a permutation at the sites selected by a mask. -/
theorem mask {M : Site → Prop} (h : Mask f.toParam M) (a : Equiv.Perm f.Core)
    (yes : ∀ i, M (s i).2 → (a (s i).1, (s i).2) = t i)
    (no : ∀ i, ¬ M (s i).2 → s i = t i) :
    Play f.testCost s t v v := by
  classical
  obtain ⟨g, w, e⟩ := h.reads.control (fun b => if b then a.prodCongr (Equiv.refl f.Count) else 1)
  apply Move.perm w
  intro i hc
  change (g (s i).2 (0, _, _), _) = pad _
  rw [e (s i).2 hc]
  split
  · exact congrArg pad (yes i (by assumption))
  · exact congrArg pad (no i (by assumption))

/-- Lane-wise translation. -/
theorem shift (ht : Ready t) (d : f.Core → Site)
    (e : ∀ i, t i = ((s i).1, (s i).2 + d (s i).1)) :
    Play 1 s t v v := by
  apply Move.one
  intro _ _ _ G hs
  refine ⟨ht.fitted, Move.air G hs ht.fitted ?_⟩
  rw [funext e] at ht ⊢
  refine G.hall.shift hs ht.2 ?_
  intro i j hij
  have he : (s i).1 = (s j).1 := key_inj hij
  simp [pad, he]

end Play
end Floor

/-! ## Two-lane panels

Use the same pair device for branching, joining by averaging,
and (with signed weights allowed) hosting linear gates: a pair of
lanes over sites, standing beside a parked layout in other lanes.
-/

namespace Floor
open Device

structure Panel (f : Floor) (C : Type) where
  rest : C → f.Socket
  ready : Ready rest
  lane : Fin 2 ↪ f.Core
  spare c i : (rest c).1 ≠ lane i

variable {A C : Type}

def ArrayOK (f : Floor) (s : A → Site) :=
  Injective s ∧ ∀ a, Cube f.w (s a)

namespace Panel
variable (P : Panel f C)

def set (l : A → Fin 2) (s : A → Site) : A ⊕ C → f.Socket :=
  Sum.elim (fun i => (P.lane (l i), s i)) P.rest

abbrev one (s : A → Site) := P.set (fun _ => 0) s

abbrev two (s : A → Site) := P.set Prod.snd (s ∘ Prod.fst)

theorem ready_if (l : A → Fin 2) (s : A → Site) (hc : ∀ i, Cube f.w (s i))
    (h : ∀ a b, l a = l b → s a = s b → a = b) : Ready (P.set l s) := by
  refine ⟨Injective.sumElim ?_ P.ready.1 ?_, ?_⟩
  · exact fun _ _ e => h _ _ (P.lane.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  · exact fun a c e => P.spare c _ (congrArg Prod.fst e.symm)
  · rintro (i|i)
    · exact hc _
    · exact P.ready.2 _

variable {s : A → Site}

theorem ready_set (l) (h : ArrayOK f s) : Ready (P.set l s) :=
  P.ready_if _ _ h.2 (fun _ _ _ e => h.1 e)

theorem ready_one (h : ArrayOK f s) : Ready (P.one s) := P.ready_set _ h

theorem ready_two (h : ArrayOK f s) : Ready (P.two s) :=
  P.ready_if _ _ (fun _ => h.2 _) (fun _ _ he hs => Prod.ext (h.1 hs) he)

abbrev rail i := key (P.lane i)
abbrev parked c := key (P.rest c).1

theorem off (c i) : P.parked c ≠ P.rail i := key_inj.ne (P.spare c i)

theorem sep : P.rail 0 ≠ P.rail 1 := key_inj.ne (P.lane.injective.ne (by decide))

open scoped Classical

def fork (s : A → Site) :
    Gate.Fork (Prod.fst ∘ pad ∘ P.one s) (Prod.fst ∘ pad ∘ P.two s) bus where
  key i := if i = P.rail 1 then P.rail 0 else i
  bit i := decide (i = P.rail 1)
  two i := decide (i = P.rail 0)
  tags i j e h := by
    simp only [decide_eq_decide] at h
    by_cases g : i = P.rail 1
    · rw [g, h.mp g]
    · simpa [g, h.not.mp g] using e
  lane := by
    rintro (⟨i, u⟩|c)
    · fin_cases u
      · exact ite_eq_right P.sep
      · exact ite_eq_left rfl
    · exact ite_eq_right (P.off c 1)
  full := by
    rintro (i|c) b
    · refine iff_of_true ?_ (.inr (decide_eq_true (show P.rail 0 = _ from rfl)))
      cases b
      · exact ⟨.inl (i, 0), rfl, decide_eq_false P.sep⟩
      · exact ⟨.inl (i, 1), rfl, decide_eq_true (show P.rail 1 = _ from rfl)⟩
    · cases b
      · exact iff_of_true ⟨.inr c, rfl, decide_eq_false (P.off c 1)⟩ (.inl rfl)
      simp [bus, one, two, set, pad, off]

theorem same (s : A → Site) (i) : (P.one s (bus i)).2 = (P.two s i).2 := by cases i <;> rfl

variable [Fintype A] [Fintype C]

/-- A mix. -/
theorem load [Gate.Cash B.p]
    (G : Garage B f nums) (h : ArrayOK f s)
    {a b} (ha : Setting a) (hb : Setting b) :
    (wires a b).Loaded B (station B.p nums (pad ∘ P.two s)) (station B.p nums (pad ∘ P.one s)) := by
  let g (i) := if i = P.rail 1 then a else if i = P.rail 0 then b else 1
  have hg i : Setting (g i) := by unfold g; split_ifs <;> first | assumption | norm_num [Setting]
  have eq : handle a b = g ∘ (Prod.fst ∘ pad ∘ P.two s) := by
    funext i
    rcases i with ⟨i, u⟩|c
    · fin_cases u
      · simp [g, two, set, pad, sep, handle, pair, rail]
      · exact (ite_eq_left rfl).symm
    · change 1 = g (P.parked c)
      simp [g, off]
  have left := (P.ready_two h).fitted
  rw [wires, eq]
  have ok : (Links.joining bus (g ∘ (Prod.fst ∘ pad ∘ P.two s))).Valid :=
    Device.valid (fun _ => hg _)
  exact ⟨ok, G.hall.bank left, G.hall.bank (P.ready_one h).fitted,
    G.hall.fuse G.parts (P.fork s) left (P.same s) (fun i => (hg i).2.trans (by norm_num)) ok⟩

theorem copy (h : ArrayOK f s) (u : A → Row I) (r : C → Row I) :
    Play 1 (P.one s) (P.two s) (Sum.elim u r) (Sum.elim (u ∘ Prod.fst) r) := by
  apply Move.one
  intro _ _ _ G hs
  have ht := (P.ready_two h).fitted
  exact ⟨ht, .unary (G.hall.bank hs) (G.hall.bank ht)
    (G.hall.copy G.parts (P.fork s) hs ht (P.same s))
    (by rintro (_|_) <;> rfl)⟩

theorem merge (h : ArrayOK f s) (v : Pair A → Row I) (r : C → Row I)
    (u : A → Row I) (hu : ∀ i j, u i j = (v (i, 0) j + v (i, 1) j) / 2) :
    Play 1 (P.two s) (P.one s) (Sum.elim v r) (Sum.elim u r) := by
  apply Move.one
  intro _ _ _ G _
  have fee : Setting (1 / 2) := by norm_num [Setting]
  refine ⟨(P.ready_one h).fitted, _, inferInstance, _, P.load G h fee fee, ?_, ?_⟩
  · rintro (_|_)
    · simp [wires, Links.joining, handle, pair]
    · exact zero_lt_one
  · rintro (i|i) j
    · simp only [wires, Links.joining, id_eq, fiber_pair, Finset.sum_pair (apart i)]
      change u i j = 1 / 2 * v (i, 0) j + 1 / 2 * v (i, 1) j
      rw [hu]; ring
    · simp [wires, Links.joining, fiber_single, handle]

end Panel
end Floor
end VorticityPreparation.LocalizedVorticity.Book

/-!
## Shuffling dyadic rectangles; projections

Within one lane, we can change where a bit lives. Thus we can
do arbitrary layout conversions, using a spare bit position and
a single scratch lane (apart from the residue-machine lanes used
internally for mask tests).

We grow/shrink a layout along a bit, then many such bits, for
broadcasting and averaging.
-/

namespace VorticityPreparation.LocalizedVorticity.Book

open Function Set

variable {I A : Type} {w : ℕ}

namespace Shape

variable [Addr A]

def slide (s : Shape A w) (i j : Loc w) : Shape A w :=
  s.trans (Equiv.swap i j).toEmbedding

theorem slide_apply (s : Shape A w) (i j k) :
    s.slide i j k = Equiv.swap i j (s k) := rfl

/-- Delta in position when changing where one bit lives. -/
theorem change (s t : Shape A w) (j : D A)
    (h : ∀ i ≠ j, t i = s i) (a : A) :
    t.write a = s.write a +
      if bits a j then weight (t.atBit j) - weight (s.atBit j) else 0 := by
  apply sub_eq_iff_eq_add'.mp
  unfold write digits
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · split
    · rfl
    · exact sub_zero _
  · intro i _ hi
    have : t.atBit i = s.atBit i := congrArg (Loc.widen _) (h i hi)
    rw [this, sub_self]
  · simp

theorem spare (s : Shape A w) (h : width A < 3 * w) :
    ∃ l, l ∉ range s := by
  by_contra! g
  have hc := Fintype.card_le_of_surjective s g
  rw [card_loc] at hc
  exact h.not_ge hc

end Shape

namespace Floor

variable {p : Floor} {C : Type}

/-- Reversible move without relabeling. -/
structure Glide [Fintype A] (n : ℕ) (s t : A → p.Socket) : Prop where
  go {I : Type} (v : A → Row I) : Play n s t v v
  back {I : Type} (v : A → Row I) : Play n t s v v

namespace Glide

variable [Fintype A] {s t u : A → p.Socket} {m n : ℕ}

theorem refl : Glide 0 s s := ⟨fun _ => .refl, fun _ => .refl⟩

theorem le (h : Glide m s t) (hm : m ≤ n) : Glide n s t :=
  ⟨fun _ => (h.go _).le hm, fun _ => (h.back _).le hm⟩

theorem rev (h : Glide m s t) : Glide m t s :=
  ⟨h.back, h.go⟩

theorem seq (h : Glide m s t) (g : Glide n t u) : Glide (m + n) s u :=
  ⟨fun _ => (h.go _).seq (g.go _),
    fun _ => by rw [add_comm]; exact (g.back _).seq (h.back _)⟩

theorem swap {M : Site → Prop} (h : Probe.Mask p.toParam M) (i j : p.Core)
    (e : ∀ a, (M (s a).2 → t a = (Equiv.swap i j (s a).1, (s a).2)) ∧
      (¬ M (s a).2 → t a = s a)) :
    Glide p.testCost s t := by
  refine ⟨fun _ => Play.mask h (Equiv.swap i j) (fun a ha => ((e a).1 ha).symm)
    (fun a ha => ((e a).2 ha).symm), fun _ => ?_⟩
  have same a : (t a).2 = (s a).2 := by
    by_cases ha : M (s a).2
    · rw [(e a).1 ha]
    · rw [(e a).2 ha]
  refine Play.mask h (Equiv.swap i j) (fun a ha => ?_) (fun a ha => (e a).2 ((same a) ▸ ha))
  rw [(e a).1 ((same a) ▸ ha)]
  simp

theorem shift (hs : Ready s) (ht : Ready t) (d : p.Core → Site)
    (h : ∀ a, t a = ((s a).1, (s a).2 + d (s a).1)) : Glide 1 s t :=
  ⟨fun _ => Play.shift ht d h,
    fun _ => Play.shift hs (-d) (fun a => by rw [h]; simp)⟩

end Glide

theorem array_shape [Addr A] (s : Shape A p.w) : ArrayOK p s.write :=
  ⟨s.write_inj, s.cube⟩

def bitCost (p : Floor) := p.testCost + 1 + p.testCost
def changeCost (p : Floor) := (p.bitCost + p.bitCost) * (3 * p.w)

namespace Panel
variable [Fintype C] [Fintype A] (P : Panel p C)

theorem shift {s t : A → Site} {l} (hs : Ready (P.set l s)) (ht : Ready (P.set l t))
    (d : Fin 2 → Site) (h : ∀ a, t a = s a + d (l a)) :
    Glide 1 (P.set l s) (P.set l t) := by
  refine Glide.shift hs ht (Function.extend P.lane d 0) ?_
  rintro (a|c)
  · simp [set, h, P.lane.injective.extend_apply]
  · have g : (P.rest c).1 ∉ range P.lane := fun ⟨_, e⟩ => P.spare c _ e.symm
    simp [set, Function.extend_apply' d (0 : p.Core → Site) _ g]

variable [Addr A]

/-- Switch to a lane recording the bit value. -/
theorem tag (s : Shape A p.w) (j : D A) :
    Glide p.testCost (P.one s.write) (P.set (fun a => if bits a j then 1 else 0) s.write) := by
  have r := Probe.Mask.bit (p := p.toParam) (s j).1 (s j).2.isLt.le
  refine Glide.swap r (P.lane 0) (P.lane 1) ?_
  rintro (a|c)
  · simp [set, one, Shape.read_bit]
  · simp [set, one, Equiv.swap_apply_of_ne_of_ne (P.spare c 0) (P.spare c 1)]

theorem slide (s : Shape A p.w) (i : Loc p.w) {j} (hj : j ∉ range s) :
    Glide p.bitCost (P.one s.write) (P.one (s.slide i j).write) := by
  by_cases hi : i ∈ range s
  · obtain ⟨k, rfl⟩ := hi
    let t := s.slide (s k) j
    refine ((P.tag s k).seq ?_).seq (P.tag t k).rev
    let δ := weight (t.atBit k) - weight (s.atBit k)
    refine P.shift (P.ready_set _ (array_shape _)) (P.ready_set _ (array_shape _))
      (fun u => if u = 1 then δ else 0) ?_
    have h l (hl : l ≠ k) : t l = s l :=
      Equiv.swap_apply_of_ne_of_ne (s.injective.ne hl) (fun e => hj ⟨_, e⟩)
    intro a
    rw [s.change t k h]
    cases bits a k <;> rfl
  · have e : s.slide i j = s := Embedding.ext fun k =>
      Equiv.swap_apply_of_ne_of_ne (fun e => hi ⟨k, e⟩) (fun e => hj ⟨k, e⟩)
    rw [e]
    exact Glide.refl.le (Nat.zero_le _)

theorem change (s t : Shape A p.w) (hw : width A < 3 * p.w) :
    Glide p.changeCost (P.one s.write) (P.one t.write) := by
  classical
  have go (r : Finset (D A)) :
      ∃ u : Shape A p.w, (∀ i ∈ r, u i = t i) ∧
        Glide ((p.bitCost + p.bitCost) * r.card) (P.one s.write) (P.one u.write) := by
    induction r using Finset.induction_on with
    | empty =>
      rw [Finset.card_empty, mul_zero]
      exact ⟨s, by simp, .refl⟩
    | @insert j r hj ih =>
      rw [Finset.card_insert_of_notMem hj, mul_add, mul_one]
      obtain ⟨u, hu, e⟩ := ih
      obtain ⟨l, hl⟩ := u.spare hw
      -- Evict the occupant (if any), then put the j'th bit in its final slot.
      let v := u.slide (t j) l
      have hv : t j ∉ range v := by
        rintro ⟨k, h⟩
        exact hl ⟨k, (Equiv.swap (t j) l).injective (h.trans (Equiv.swap_apply_right ..).symm)⟩
      refine ⟨_, ?_, e.seq ((P.slide u (t j) hl).seq (P.slide v (v j) hv))⟩
      intro i hir
      rw [Shape.slide_apply]
      rcases Finset.mem_insert.mp hir with rfl|hi
      · exact Equiv.swap_apply_left ..
      have ne : i ≠ j := by rintro rfl; exact hj hi
      rw [Equiv.swap_apply_of_ne_of_ne (v.injective.ne ne) (fun e => hv ⟨_, e⟩)]
      have h : u i ≠ t j := (hu i hi).symm ▸ t.injective.ne ne
      exact (Equiv.swap_apply_of_ne_of_ne h (fun e => hl ⟨i, e⟩)).trans (hu i hi)
  obtain ⟨u, hu, e⟩ := go Finset.univ
  have : u = t := Embedding.ext (fun i => hu i (Finset.mem_univ _))
  subst u
  exact e.le (Nat.mul_le_mul_left _ hw.le)

end Panel
end Floor

/-! ## Growing and shrinking along projections -/

local instance : Addr (Fin 2) where
  D := Unit
  finite := inferInstance
  map := finTwoEquiv.trans bits

private theorem width_fin : width (Fin 2) = 1 := rfl

namespace Shape

variable [Addr A]

def last (A : Type) [Addr A] : D (A × Fin 2) := Sum.inr ()

def drop (s : Shape (A × Fin 2) w) : Shape A w :=
  Embedding.inl.trans s

def gap (s : Shape (A × Fin 2) w) : Site :=
  weight (s.atBit (last A))

theorem write_pair (s : Shape (A × Fin 2) w) (a : A) (b : Fin 2) :
    s.write (a, b) = s.drop.write a + if finTwoEquiv b then s.gap else 0 := by
  let f (d : D A ⊕ Unit) := if bits (a, b) d then weight (s.atBit d) else 0
  change ∑ d, f d = _
  rw [Fintype.sum_sum_type, Fintype.sum_unique (fun d => f (.inr d))]
  rfl

end Shape

variable {B : Type}

namespace Proj

variable [Addr A] [Addr B] {f : A → B}

theorem width_le (h : Proj f) : width B ≤ width A :=
  let ⟨e, _⟩ := h
  Fintype.card_le_of_injective _ e.injective

theorem surjective (h : Proj f) : Surjective f := by
  obtain ⟨e, he⟩ := h
  intro b
  refine ⟨bits.symm (Function.extend e (bits b) (fun _ => false)), bits.injective ?_⟩
  funext i
  rw [he, Equiv.apply_symm_apply, e.injective.extend_apply]

/-- If widths agree, pure reindexing in appropriate shapes. -/
theorem same (h : Proj f) (hw : width A = width B)
    (s : Shape A w) : ∃ t : Shape B w, ∀ a, t.write (f a) = s.write a := by
  obtain ⟨e, he⟩ := h
  have sur : Surjective e :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨e.injective, hw.symm⟩).2
  refine ⟨e.trans s, fun a => ?_⟩
  unfold Shape.write digits
  apply Fintype.sum_of_injective e e.injective
  · exact fun i hi => (hi (sur i)).elim
  · intro i; rw [he]; rfl

/-- Peel a bit when width drops. -/
theorem peel (h : Proj f) (hw : width B < width A) :
    ∃ g : A → B × Fin 2, Proj g ∧ f = Prod.fst ∘ g := by
  obtain ⟨e, he⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, j ∉ range e := by
    by_contra! g; exact hw.not_ge (Fintype.card_le_of_surjective _ g)
  let k : D B ⊕ Unit → D A := Sum.elim e (fun _ => j)
  have hk : Injective k := by
    rintro (i|_) (l|_) h
    · exact congrArg Sum.inl (e.injective h)
    · exact (hj ⟨i, h⟩).elim
    · exact (hj ⟨l, h.symm⟩).elim
    · rfl
  refine ⟨fun a => (f a, finTwoEquiv.symm (bits a j)), ⟨⟨k, hk⟩, ?_⟩, rfl⟩
  rintro a (i|_)
  · exact he a i
  · exact finTwoEquiv.apply_symm_apply _

end Proj

namespace Floor

variable [Fintype A]

/-- Fiber-wise mean of ideal rows. -/
def avg (f : A → B) (v : A → Row I) (b : B) : Row I :=
  fun i => (∑ a ∈ fiber f b, v a i) / (fiber f b).card

private theorem combine (g : A → B × Fin 2) (k : ℕ)
    (hc : ∀ c, (fiber g c).card = k) (b : B) :
    (fiber (Prod.fst ∘ g) b).card = k + k ∧
    ∀ (v : A → Row I) i,
      avg (Prod.fst ∘ g) v b i = (avg g v (b, 0) i + avg g v (b, 1) i) / 2 := by
  classical
  have hd : Disjoint (fiber g (b, 0)) (fiber g (b, 1)) := by
    rw [Finset.disjoint_left]
    exact fun _ h₁ h₂ => by
      have := (mem_fiber.mp h₁).symm.trans (mem_fiber.mp h₂)
      simp at this
  have hu : fiber (Prod.fst ∘ g) b = fiber g (b, 0) ∪ fiber g (b, 1) := by
    ext a
    simp only [mem_fiber, Finset.mem_union, comp_apply]
    rcases g a with ⟨l, u⟩
    fin_cases u <;> simp
  have hf : (fiber (Prod.fst ∘ g) b).card = k + k := by
    rw [hu, Finset.card_union_of_disjoint hd, hc, hc]
  refine ⟨hf, fun v => ?_⟩
  intro i
  unfold avg
  rw [hf, hu, Finset.sum_union hd, hc, hc, Nat.cast_add, ← mul_two, ← add_div,
    div_mul_eq_div_div]

variable {p : Floor} {C : Type} [Fintype C] [Addr A] [Addr B]

/-- Cost for matching shapes, m discarded bits. -/
def shrink (p : Floor) (m : ℕ) := 1 + m * ((p.testCost + 1) + 1)

namespace Panel
variable (P : Panel p C)

/-- Split on the last bit, then fly the two halves into alignment. -/
theorem align (s : Shape (A × Fin 2) p.w) :
    Glide (p.testCost + 1) (P.one s.write) (P.two s.drop.write) := by
  have step := P.tag s (Shape.last A)
  have e : (fun a => if bits a (Shape.last A) then 1 else 0) = Prod.snd := by
    funext ⟨a, u⟩
    fin_cases u <;> rfl
  rw [e] at step
  exact step.seq (P.shift (P.ready_two (array_shape s.drop))
    (P.ready_set _ (array_shape s)) (fun b => if finTwoEquiv b then s.gap else 0)
    (fun a => s.write_pair a.1 a.2)).rev

variable [Fintype B] (r : C → Row I)

/-- Broadcast and averaging on matched layouts (without layout changes). -/
theorem matching (s : Shape A p.w) {f : A → B} (hf : Proj f)
    (m : ℕ) (hm : width A = width B + m) :
    ∃ (t : Shape B p.w) (k : ℕ), (∀ b, (fiber f b).card = k) ∧
      (∀ v, Play (p.shrink m) (P.one t.write) (P.one s.write)
        (Sum.elim v r) (Sum.elim (v ∘ f) r)) ∧
      ∀ v, Play (p.shrink m) (P.one s.write) (P.one t.write)
        (Sum.elim v r) (Sum.elim (avg f v) r) := by
  induction m generalizing B with
  | zero =>
    rw [shrink, zero_mul, add_zero]
    obtain ⟨t, ht⟩ := hf.same hm s
    have hi : Injective f := fun a b h => s.write_inj (by rw [← ht, ← ht, h])
    have bij : Bijective f := ⟨hi, hf.surjective⟩
    let e := Equiv.ofBijective f bij
    have hs a : fiber f (f a) = {a} := by ext; simp [hi.eq_iff]
    refine ⟨t, 1, ?_, fun v => ?_, fun v => ?_⟩
    · intro b; obtain ⟨a, rfl⟩ := hf.surjective b; simp [hs]
    · refine Play.relabel _ (bij.sumMap bijective_id) ?_
      rintro (a|c)
      · exact ⟨Prod.ext rfl (ht a), rfl⟩
      · exact ⟨rfl, rfl⟩
    · refine Play.relabel _ (e.symm.bijective.sumMap bijective_id) ?_
      rintro (b|c)
      · obtain ⟨a, rfl⟩ := e.surjective b
        rw [Sum.map_inl, e.symm_apply_apply]
        refine ⟨Prod.ext rfl (ht a).symm, ?_⟩
        change v a = avg f v (f a)
        funext i; simp [avg, hs]
      · exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨g, hg, rfl⟩ := hf.peel (by omega)
    obtain ⟨t, k, hk, hb, ha⟩ := ih hg (by rw [hm, width_prod, width_fin]; omega)
    have hc := combine (I := I) g k hk
    have ok := array_shape (p := p) t.drop
    rw [show p.shrink (m + 1) = p.shrink m + ((p.testCost + 1) + 1) by
      rw [shrink, Nat.succ_mul, ← add_assoc]; rfl]
    refine ⟨t.drop, k + k, fun b => (hc b).1, fun v => ?_, fun v => ?_⟩
    · rw [add_comm, add_comm _ 1]
      exact ((P.copy ok v r).seq ((P.align t).back _)).seq (hb (v ∘ Prod.fst))
    · exact (ha v).seq (((P.align t).go _).seq
        (P.merge ok _ r _ (fun b => (hc b).2 v)))

end Panel
end Floor
end VorticityPreparation.LocalizedVorticity.Book

end

end OAI.MathematicalPhysics.NavierStokes
