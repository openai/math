module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Pulse

/-!
# Candle: based model of a trio, with specialization, price and invoices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Module
variable {R S : Type} [CommRing R] [CommRing S]
  (p : Nat.Primes) {K : Type} [NormedField K]

/-- A finite based model of a complex. If viewed as a perfect model,
beware that naive base change on the trio isn't the point. We separately give
explicit specialization arrows, expressing that models and cohomology of the
complex specialize compatibly. -/
structure Candle (I : Tracks) (A : Trio R) where
  M : Music R I
  f : Trio.Hom M.C A
  qi : f.Quasi

namespace Candle
variable {T : Type} [CommRing T] {σ : R →+* S} {τ : S →+* T} {υ : R →+* T}
  {I : Tracks} {A : Trio R} {B : Trio S} {C : Trio T}
  {ι : Type}

structure Map (X : Candle I A) (Y : Candle I B) (g : Trio.Map σ A B) where
  sp : Music.Map σ X.M Y.M
  comm : (g.comp X.f : Trio.Map σ _ _) = Y.f.comp sp.m

def pass (X : Candle I A) := X.f.pass X.qi

lemma pure (X : Candle I A) (h : A.Pure) : X.M.C.Pure :=
  h.pass X.pass.symm

variable {X : Candle I A} {Y : Candle I B} {Z : Candle I C}
  {g : Trio.Map σ A B} {h : Trio.Map υ A C}

lemma Map.push (i : X.Map Y g) (z) :
    g.h1 (X.pass.h1 z) = Y.pass.h1 (i.sp.m.h1 z) := by
  simpa only [Trio.Map.comp_h1] using! congrArg (fun u => u.h1 z) i.comm

lemma Map.pull (i : X.Map Y g) (z) :
    i.sp.m.h1 (X.pass.h1.symm z) = Y.pass.h1.symm (g.h1 z) := by
  apply Y.pass.h1.injective
  rw [← i.push]; simp

def Map.compare [RingHomCompTriple σ τ υ] (i : X.Map Y g) (j : X.Map Z h)
    (k : Trio.Map τ B C) (hk : k.comp g = h) : Y.Map Z k where
  sp := i.sp.compare τ j.sp (fun _ => RingHomCompTriple.comp_apply)
  comm := by
    let t := i.sp.desc τ j.sp.m (fun _ => RingHomCompTriple.comp_apply)
    change k.comp Y.f = (Z.f.comp t : Trio.Map τ _ _)
    have e :
        ((k.comp Y.f : Trio.Map τ _ _).comp i.sp.m : Trio.Map υ _ _) =
          (Z.f.comp t : Trio.Map τ _ _).comp i.sp.m := by
      calc
        _ = k.comp (Y.f.comp i.sp.m : Trio.Map σ _ _) := rfl
        _ = k.comp (g.comp X.f : Trio.Map σ _ _) := by rw [i.comm]
        _ = (k.comp g : Trio.Map υ _ _).comp X.f := rfl
        _ = Z.f.comp j.sp.m := by rw [hk,j.comm]
        _ = Z.f.comp (t.comp i.sp.m : Trio.Map υ _ _) := by rw [Music.Map.desc_comp]
        _ = _ := rfl
    apply Trio.Map.ext
    · exact i.sp.b0.ext fun x => congrArg (fun u => u.f0 x) e
    · exact i.sp.b1.ext fun x => congrArg (fun u => u.f1 x) e
    · exact i.sp.b2.ext fun x => congrArg (fun u => u.f2 x) e

/-- Specializing when quasi-isomorphism persists under specialization. -/
lemma baseChange (X : Candle I A) (g : Trio.Map σ A B)
    (h : ∀ {N : Music S I} (i : Music.Map σ X.M N) {k : Trio.Hom N.C B},
      (g.comp X.f : Trio.Map σ _ _) = k.comp i.m → k.Quasi) :
    ∃ Y, Nonempty (X.Map Y g) := by
  let i := X.M.pushMap σ
  let k := i.desc (RingHom.id S) (g.comp X.f : Trio.Map σ _ _) (fun _ => rfl)
  have e : (g.comp X.f : Trio.Map σ _ _) = k.comp i.m := (i.desc_comp ..).symm
  exact ⟨⟨_, k, h i e⟩, ⟨⟨i,e⟩⟩⟩

lemma finiteH1 [IsNoetherianRing R] (X : Candle I A) : Module.Finite R A.H1 := by
  have := X.M.finiteH1
  exact Module.Finite.equiv X.pass.h1

lemma finrank_eq_charge {D : Trio K} (Y : Candle I D) (h : D.Pure) :
    (finrank K D.H1 : ℤ) = I.charge := by
  rw [← Y.pass.h1.finrank_eq]
  exact Y.M.finrank_eq_charge (Y.pure h)

def price {D : Trio K} (Y : Candle I D) (x : Basis ι K D.H1) : ℝ :=
  Y.M.price p (x.map Y.pass.h1.symm)

section
variable (X)

/-- Scalar cost with arbitrary fixed orientation across all complexes
and specializations (depends on Tracks and basis index type only). -/
def rawCost (x : Basis ι R A.H1) : R :=
  X.M.rawCost (x.map X.pass.h1.symm)

variable [Fintype ι]

lemma pitch_rawCost {A : Trio K} (X : Candle I A) (h : A.Pure)
    (x : Basis ι K A.H1) :
    pitch p (X.rawCost x) = X.price p x :=
  X.M.pitch_rawCost p (X.pure h) _

variable [Nontrivial R]

lemma rawCost_unit (h : A.Pure) (x : Basis ι R A.H1) :
    IsUnit (X.rawCost x) :=
  X.M.rawCost_unit (X.pure h) _

lemma rawCost_change [DecidableEq ι] (h : A.Pure) (x y : Basis ι R A.H1) :
    X.rawCost x * x.det y = X.rawCost y := by
  unfold rawCost
  rw [← X.M.rawCost_change (X.pure h) (x.map X.pass.h1.symm) (y.map _), Basis.det_map]
  rw [show _ ∘ y.map X.pass.h1.symm = ⇑y from funext fun i => by simp]

lemma Map.rawCost {B : Trio S} {X : Candle I A} {Y : Candle I B}
    {σ : R →+* S} {g : Trio.Map σ A B}
    (f : X.Map Y g) (h : A.Pure) (h' : B.Pure)
    (x : Basis ι R A.H1) (y : Basis ι S B.H1) (hxy : InTune x y g.h1) :
    σ (X.rawCost x) = Y.rawCost y := by
  apply f.sp.rawCost (X.pure h) (Y.pure h')
  intro i
  rw [Basis.map_apply, Basis.map_apply, f.pull, hxy.app]

end

variable [Fintype ι] {z : ι → A.H1}

def Tab (X : Candle I A) (z : ι → A.H1) :=
  X.M.Invoice (fun i => X.pass.h1.symm (z i))

def Tab.num (r : X.Tab z) : R := Music.Invoice.num r
def Tab.den (r : X.Tab z) : R := Music.Invoice.den r

lemma Tab.num_pays (r : X.Tab z) : Pay.Pays r.num (Rest R z) :=
  (Music.Invoice.num_pays r).congr (restEquiv _ _ X.pass.h1 (fun _ => by simp))

lemma Tab.den_pays (r : X.Tab z) : Pay.Pays r.den A.H2 :=
  (Music.Invoice.den_pays r).congr X.pass.h2

section
variable {σ : R →+* K} {D : Trio K} {Y : Candle I D} {g : Trio.Map σ A D}

lemma Tab.ratio [DecidableEq ι] (r : X.Tab z)
    (i : X.Map Y g) (h : D.Pure) (x : Basis ι K D.H1) :
    σ r.den ≠ 0 ∧
    σ r.num = Y.rawCost x * x.det (g.h1 ∘ z) * σ r.den := by
  obtain ⟨hd,hn⟩ := Music.Invoice.ratio r i.sp (Y.pure h) (x.map Y.pass.h1.symm)
  refine ⟨hd, ?_⟩
  unfold Tab.num Tab.den rawCost
  rw [hn, Basis.det_map]
  congr 2
  congr 1
  ext k
  simp [i.pull]

lemma Tab.equal (r : X.Tab z)
    (i : X.Map Y g) (h : D.Pure)
    (x : Basis ι K D.H1) (hx : ∀ k, g.h1 (z k) = x k) :
    σ r.num = Y.rawCost x * σ r.den := by
  classical
  rw [(r.ratio i h x).2,show g.h1 ∘ z = x from funext hx,Basis.det_self,mul_one]

lemma Map.tab [IsDomain R] [IsPrincipalIdealRing R]
    (i : X.Map Y g) (h : D.Pure)
    (x : Basis ι K D.H1) (hx : ∀ k, g.h1 (z k) = x k) :
    Nonempty (X.Tab z) :=
  i.sp.invoice (Y.pure h) _ (x.map Y.pass.h1.symm)
    (fun k => by rw [i.pull,hx,Basis.map_apply])

end

variable [IsDomain R] [IsPrincipalIdealRing R]

lemma Tab.read (r : X.Tab z) {q : R} (hq : Prime q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {S : Type} [CommRing S] {σ : R →+* S}, Cut (q^n) σ →
      ∀ {B : Trio S} {g : Trio.Map σ A B} {Y : Candle I B} (_ : X.Map Y g) (y : ι → B.H1),
      (∀ k, g.h1 (z k) = y k) → Subsingleton B.H0 →
      emultiplicity q r.num = length S (LinearMap.ker (band S y)) ∧
      emultiplicity q r.den = length S B.H2 := by
  filter_upwards [Music.Invoice.read r hq] with n hn
  intro S _ σ hσ B g Y i y hy hb
  let y' := fun k => Y.pass.h1.symm (y k)
  obtain ⟨e,f⟩ := hn hσ i.sp y' (fun k => by rw [i.pull, hy])
    (Y.pass.h0.injective.subsingleton)
  have u : LinearMap.ker (band S y') = LinearMap.ker (band S y) := by
    ext x
    simp only [LinearMap.mem_ker]
    rw [← map_band y Y.pass.h1.symm.toLinearMap y' (fun _ => rfl)]
    exact map_eq_zero_iff _ Y.pass.h1.symm.injective
  rw [u] at e
  exact ⟨e,f.trans Y.pass.h2.length_eq⟩

end Candle

open Common.Hodge
variable {p} {K : Base p} {b : K} {h : ℕ}
  {ι : Type} [Fintype ι]

namespace Tray
variable {D : ColumnDisc K b} {I : Tracks}
  (A : Tray D) {X : Candle I A.disc} {Y : Candle I A.bot} {Z : Candle I A.top}
  (i : X.Map Y A.low) (j : X.Map Z A.high)

def place (i : X.Map Y A.low) (j : X.Map Z A.high) : A.Setup where
  m := {
    I
    disc := X.M
    bot := Y.M
    top := Z.M
    low := i.sp
    high := j.sp
  }
  e := ofQuasi _ _ X.f Y.f Z.f X.qi Y.qi Z.qi i.comm j.comm

omit [Fintype ι] in
lemma balance_place {κ : Type} (x : Basis ι K A.bot.H1) (y : Basis κ K A.top.H1) :
    (A.place i j).balance x y = Y.price p x - Z.price p y :=
  rfl

end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
