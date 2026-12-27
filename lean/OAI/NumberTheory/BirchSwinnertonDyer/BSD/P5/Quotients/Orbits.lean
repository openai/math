module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Extension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Simple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula

/-!
# Simple geometric isogeny factors by Galois orbit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Quotients

open Common CategoryTheory
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

/-! ## Galois orbits of simple geometric isogeny classes -/

open AV

def Conjugate (A B : AV Ω) : Prop :=
  ∃ σ : Ω ≃+* Ω, (A.bc σ.toRingHom).Isogenous B.toGS

namespace Conjugate
variable {A B C : AV Ω}

lemma of_isogenous (h : A.Isogenous B.toGS) : Conjugate A B := ⟨.refl _, h⟩

@[refl] lemma refl (A : AV Ω) : Conjugate A A := of_isogenous (.refl _)

@[symm] lemma symm : Conjugate A B → Conjugate B A := by
  rintro ⟨σ,h⟩
  refine ⟨σ.symm, ?_⟩
  have e : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id _ := by ext; simp
  have g : (B.bc σ.symm.toRingHom).Isogenous
      (A.bc (σ.symm.toRingHom.comp σ.toRingHom)).toGS :=
    h.symm.bc σ.symm.toRingHom
  rw [e] at g
  exact g

lemma trans : Conjugate A B → Conjugate B C → Conjugate A C
  | ⟨σ,h⟩, ⟨τ,g⟩ => ⟨σ.trans τ, (h.bc τ.toRingHom).trans g⟩

end Conjugate

def geometricSetoid : Setoid {A : AV Ω // A.Simple} :=
  ⟨fun A B => Conjugate A.1 B.1, ⟨fun _ => .refl _, fun h => h.symm, fun h g => h.trans g⟩⟩

def Orbit := Quotient geometricSetoid

variable {A X Y : AV Ω}

def orbit (h : A.Simple) : Orbit := Quotient.mk _ ⟨A,h⟩

lemma orbit_eq (x : X.Simple) (y : Y.Simple) :
    orbit x = orbit y ↔ Conjugate X Y :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

def toOrbit (s : Atom Ω) : Orbit := orbit s.simple

lemma toOrbit_eq (h : A.Simple) : toOrbit h.atom = orbit h :=
  (orbit_eq _ _).mpr (.of_isogenous h.isogenous_rep.symm)

def Orbit.rep (o : Orbit) : AV Ω := (Quotient.out o).1

lemma Orbit.simple (o : Orbit) : o.rep.Simple := (Quotient.out o).2

@[simp] lemma Orbit.rep_eq (o : Orbit) : orbit o.simple = o := Quotient.out_eq o

lemma conjugate_rep (h : A.Simple) : Conjugate A (orbit h).rep :=
  (orbit_eq h (orbit h).simple).mp (by simp)

lemma orbit_bc (h : A.Simple) (σ : Ω ≃+* Ω) :
    orbit (h.bc σ) = orbit h :=
  ((orbit_eq _ _).mpr ⟨σ, .refl _⟩).symm

attribute [local instance high] AlgebraicClosure.instAlgebra
private lemma exists_equiv (s : Ω →+* Ω) : ∃ σ : Ω ≃+* Ω, σ.toRingHom = s := by
  let t : Ω →ₐ[ℚ] Ω := ⟨s, DFunLike.congr_fun
    (Subsingleton.elim (s.comp (algebraMap ℚ _)) (algebraMap ℚ _))⟩
  exact ⟨RingEquiv.ofBijective s (Algebra.IsAlgebraic.algHom_bijective t), rfl⟩

/-- Multiplicities grouped by orbit. -/
def counts (A : AV Ω) : Orbit →₀ ℕ :=
  A.factors.mapDomain toOrbit

lemma counts_congr (h : X.Isogenous Y.toGS) : counts X = counts Y := by
  rw [counts, counts, factors_eq h]

lemma counts_simple (h : A.Simple) : counts A = Finsupp.single (orbit h) 1 := by
  rw [counts, h.factors, Finsupp.mapDomain_single, toOrbit_eq]

lemma counts_pi (A : ι → AV Ω) : counts (pi A) = ∑ i, counts (A i) := by
  simp [counts, factors_pi, Finsupp.mapDomain_finsetSum]

lemma counts_bc (A : AV Ω) (σ : Ω →+* Ω) : counts (A.bc σ) = counts A := by
  obtain ⟨σ,rfl⟩ := exists_equiv σ
  obtain ⟨ι, _, S, h, e⟩ := A.exists_pi_simple
  let G (i) := (S i).bc σ.toRingHom
  rw [counts_congr (Y := pi G) (e.bc σ.toRingHom), counts_pi, counts_congr e, counts_pi]
  exact Finset.sum_congr rfl fun i _ => by
    rw [counts_simple ((h i).bc σ), counts_simple (h i), orbit_bc]

lemma counts_conjugate (h : Conjugate X Y) : counts X = counts Y := by
  obtain ⟨σ,h⟩ := h
  rw [← counts_bc X σ.toRingHom, counts_congr h]

section

variable [NumberField K]

/-- Orbit multiplicities over ℚbar. -/
def multiplicities (B : AV K) : Orbit →₀ ℕ :=
  counts (B.bc (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom)

lemma multiplicities_eq (B : AV K) (i : K →+* Ω) :
    multiplicities B = counts (B.bc i) := by
  obtain ⟨σ,e⟩ := GeoWeight.conjugate i (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom
  unfold multiplicities
  rw [← e]
  exact counts_bc (B.bc i) σ

end

/-- Additive valuation of a finite multiset of orbits. -/
def total (W : Orbit → ℝ) : (Orbit →₀ ℕ) →+ ℝ :=
  Finsupp.liftAddHom (fun s => ⟨⟨fun n => n * W s, by simp⟩, by simp [add_mul]⟩)

lemma total_eq (W : Orbit → ℝ) (f : Orbit →₀ ℕ) :
    total W f = f.sum (fun s n => (n : ℝ) * W s) := by
  rw [total, Finsupp.liftAddHom_apply]
  rfl

lemma total_simple (W : Orbit → ℝ) (h : A.Simple) :
    total W (counts A) = W (orbit h) := by
  rw [total_eq, counts_simple h, Finsupp.sum_single_index] <;> simp

section Weight

variable {w : AV ℚ → ℝ} {v : AV Ω → ℝ}

lemma weight_conjugate (h : OverWeight w v) (e : Conjugate X Y) :
    v X = v Y := by
  obtain ⟨σ,e⟩ := e
  rw [← h.gal X σ.toRingHom, h.congr e.geom]

lemma weight_eq (h : OverWeight w v) (A : AV Ω) :
    v A = total (fun o => v o.rep) (counts A) := by
  obtain ⟨ι, _, S, s, e⟩ := A.exists_pi_simple
  rw [h.congr e.geom, h.pi, counts_congr e, counts_pi, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [total_simple _ (s i)]
  exact weight_conjugate h (conjugate_rep (s i))

lemma overWeight_total (W : Orbit → ℝ)
    (e : ∀ A, w A = total W (multiplicities A)) :
    OverWeight w (fun A => total W (counts A)) where
  congr h := congrArg _ (counts_congr (h.isogenous (.id _)))
  pi A := by rw [counts_pi,map_sum]
  gal A σ := by rw [counts_bc]
  extends_rat A i := by rw [e, multiplicities_eq A i]

lemma geoWeight_total (W : Orbit → ℝ) :
    GeoWeight (fun A : AV ℚ => total W (multiplicities A)) where
  congr {A B} h := by
    rw [multiplicities_eq A (algebraMap ℚ Ω), multiplicities_eq B (algebraMap ℚ Ω)]
    exact congrArg _ (counts_congr h)
  pi A := by
    unfold multiplicities
    exact (congrArg (total W) (counts_pi (fun i =>
      (A i).bc (IsAlgClosed.lift : ℚ →ₐ[ℚ] Ω).toRingHom))).trans (map_sum ..)

/-- Precisely one weight per orbit. -/
lemma weights_unique (hw : GeoWeight w) :
    ∃! W, ∀ A, w A = total W (multiplicities A) := by
  obtain ⟨v,h⟩ := hw.extension.exists
  refine ⟨fun o => v o.rep, fun A => ?_, fun W e => ?_⟩
  · rw [← h.extends_rat A (algebraMap ℚ Ω), multiplicities_eq A (algebraMap ℚ Ω)]
    exact weight_eq h _
  · funext o
    simpa [total_simple W o.simple] using congrFun ((overWeight_total W e).unique h) o.rep

end Weight

/-! ## Simple over a number field: just one orbit -/

namespace Projection

open Preadditive

private def Projects (A : AV Ω) (n : ℕ) (o : Orbit) (p : A.Hom A) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → AV Ω) (h : ∀ i, (S i).Simple)
    (a : ∀ i, A.Hom (S i)) (b : ∀ i, (S i).Hom A),
    (∑ i, a i ≫ b i) = n • 𝟙 _ ∧
    p = ∑ i, if orbit (h i) = o then a i ≫ b i else 0

variable {n : ℕ} {o : Orbit} {p q : A.Hom A}

private lemma exists_projects (A : AV Ω) (o : Orbit) :
    ∃ n, 0 < n ∧ ∃ p, Projects A n o p := by
  obtain ⟨I, _, S, s, a, n, hn, b, e, -⟩ := A.exists_pi_simple
  refine ⟨n, hn, _, I, inferInstance, S, s,
    fun i => a ≫ GS.piπ _ i, fun i => GS.piι (fun i => (S i).toGS) i ≫ b, ?_, rfl⟩
  simp only [Category.assoc, ← comp_sum]
  simp_rw [← Category.assoc (GS.piπ ..)]
  rw [← sum_comp, GS.pi_total, Category.id_comp, e]

private lemma Projects.comp (hp : Projects A n o p) (x : X.Simple) (u : X.Hom A) :
    u ≫ p = if orbit x = o then n • u else 0 := by
  obtain ⟨I,_,S,h,a,b,e,rfl⟩ := hp
  have z (i) (hi : orbit x ≠ orbit (h i)) : u ≫ a i ≫ b i = 0 := by
    have h0 : u ≫ a i = 0 :=
      x.hom_zero (h i) (fun g => hi ((orbit_eq _ _).mpr (.of_isogenous g))) _
    rw [← Category.assoc, h0]
    simp
  rw [comp_sum]
  split
  next eq =>
    subst o
    calc
      _ = u ≫ ∑ i, a i ≫ b i := by
        rw [comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split
        · rfl
        · rename_i hi; rw [z i (Ne.symm hi)]; simp
      _ = n • u := by rw [e]; simp
  next ne =>
    refine Finset.sum_eq_zero fun i _ => ?_
    split
    · apply z; grind
    · simp

private lemma Projects.unique (hp : Projects A n o p) (hq : Projects A n o q)
    (hn : 0 < n) : p = q := by
  have t := hp
  obtain ⟨I,_,S,h,a,b,e,-⟩ := hp
  apply (nsmul_right_inj hn.ne').mp
  suffices (n • 𝟙 _) ≫ p = (n • 𝟙 _) ≫ q by simpa
  rw [← e, sum_comp, sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, Category.assoc, t.comp (h i), hq.comp (h i)]

private lemma Projects.bc (hp : Projects A n o p) (σ : Ω ≃+* Ω) :
    Projects (A.bc σ.toRingHom) n o (p.bc σ.toRingHom) := by
  let f : A.Hom A →+ (A.bc σ.toRingHom).Hom (A.bc σ.toRingHom) :=
    ⟨⟨fun u => u.bc σ.toRingHom, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨I,_,S,h,a,b,e,rfl⟩ := hp
  refine ⟨I, inferInstance, fun i => (S i).bc σ.toRingHom, fun i => (h i).bc σ,
    fun i => (a i).bc _, fun i => (b i).bc _, ?_, ?_⟩
  · change ∑ i, f (a i ≫ b i) = _
    rw [← map_sum,e]; rfl
  · change f _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [orbit_bc (h i)]
    split <;> rfl

private lemma Projects.map {B : AV K} {i j : K →+* Ω}
    {p : (B.bc i).Hom (B.bc i)} (hp : Projects (B.bc i) n o p)
    (σ : Ω ≃+* Ω) (h : σ.toRingHom.comp i = j) :
    Projects (B.bc j) n o (GS.NatHom.bcMap p σ.toRingHom h) := by
  subst j
  exact hp.bc σ

private lemma descends (B : AV K) [Algebra K Ω] [IsGalois K Ω] (o : Orbit) :
    ∃ n, 0 < n ∧ ∃ p : B.Hom B,
      Projects (B.bc (algebraMap K Ω)) n o (p.bc (algebraMap K Ω)) := by
  obtain ⟨n,hn,p,hp⟩ := exists_projects (B.bc (algebraMap K Ω)) o
  have inv (σ : Ω ≃ₐ[K] Ω) : GS.NatHom.gal p σ = p :=
    (hp.map σ.toRingEquiv σ.toAlgHom.comp_algebraMap).unique hp hn
  obtain ⟨p,rfl⟩ := GS.hom_descent p inv
  exact ⟨n,hn,p,hp⟩

private lemma no_kill {p : A.Hom A} (hp : p.IsIsogeny)
    {u : X.Hom A} (hu : u ≠ 0) : u ≫ p ≠ 0 := by
  intro z
  apply hu
  obtain ⟨n,hn,q,e,-⟩ := hp
  have t : (u ≫ p) ≫ q = 0 := by rw [z]; simp
  rw [Category.assoc,e,comp_nsmul,Category.comp_id] at t
  exact (nsmul_right_inj hn.ne').mp (by rw [t, smul_zero])

end Projection

open Projection

variable [NumberField K] {B : AV K}

/-- If B is simple over the number field and two simple geometric
isogeny factors map nontrivially into B, they lie in the same orbit. -/
lemma isotypic_orbit (b : B.Simple) (i : K →+* Ω)
    (x : X.Simple) (y : Y.Simple)
    {u : X.Hom (B.bc i)} {v : Y.Hom (B.bc i)} (hu : u ≠ 0) (hv : v ≠ 0) :
    orbit x = orbit y := by
  let := i.toAlgebra
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  have : IsAlgClosure K Ω := by constructor <;> infer_instance
  have := IsAlgClosure.isGalois K Ω
  obtain ⟨n,hn,p,h⟩ := descends B (orbit y)
  change Projects (B.bc i) _ _ (p.bc i) at h
  have t := h.comp y v
  rw [_root_.ite_eq_left rfl] at t
  have hp : p ≠ 0 := by
    intro z
    subst p
    change v ≫ 0 = _ at t
    exact hv ((nsmul_right_inj hn.ne').mp (by rw [← t]; simp))
  by_contra e
  exact no_kill ((b.2 _ hp).bc i) hu ((h.comp x u).trans (_root_.ite_eq_right e))

lemma nonzero_hom (x : X.Simple) (h : A.factors x.atom ≠ 0) :
    ∃ u : X.Hom A, u ≠ 0 := by
  have r : 0 < Module.finrank ℤ (X.Hom A) := by
    rw [finrank_hom_left x.isogenous_rep, finrank_rep]
    exact Nat.mul_pos (Nat.pos_of_ne_zero h) (Atom.weight_pos _)
  have := Module.finrank_pos_iff.mp r
  exact exists_ne _

/-- Single orbit with positive multiplicity. -/
theorem single_orbit (b : B.Simple) (i : K →+* Ω) :
    ∃ (o : Orbit) (k : ℕ), 0 < k ∧
      multiplicities B = Finsupp.single o k ∧
      ∀ X : AV Ω, ∀ x : X.Simple,
        ∀ u : X.Hom (B.bc i), u ≠ 0 → orbit x = o := by
  obtain ⟨ι, _, S, s, e⟩ := (B.bc i).exists_pi_simple
  have : Nonempty ι := by
    by_contra! hn
    have hs : (pi S).dim = 0 := by simp [dim_pi]
    rw [← e.dim_eq] at hs
    exact b.dim_pos.ne' ((B.bc_dim i).symm.trans hs)
  have t (j) : ∃ u : (S j).Hom (B.bc i), u ≠ 0 := by
    apply nonzero_hom (s j)
    rw [factors_eq e, factors_pi_apply s]
    exact (Nat.card_pos_iff.mpr ⟨⟨⟨j,rfl⟩⟩, by infer_instance⟩).ne'
  let j : ι := Classical.ofNonempty
  obtain ⟨v,hv⟩ := t j
  refine ⟨orbit (s j), Fintype.card ι, Fintype.card_pos, ?_,
    fun X x u hu => isotypic_orbit b i x (s j) hu hv⟩
  have z (l) : counts (S l) = Finsupp.single (orbit (s j)) 1 := by
    obtain ⟨u,hu⟩ := t l
    rw [counts_simple (s l), isotypic_orbit b i (s l) (s j) hu hv]
  rw [multiplicities_eq _ i, counts_congr e, counts_pi]
  simp [z]

theorem weight_calibrate {w : AV ℚ → ℝ} {v : AV Ω → ℝ}
    (h : OverWeight w v) (b : B.Simple) (i : K →+* Ω) (hb : v (B.bc i) = 0)
    (x : X.Simple) (hx : multiplicities B (orbit x) ≠ 0) :
    v X = 0 := by
  obtain ⟨o,k,hk,e,_⟩ := single_orbit b i
  rw [e, Finsupp.single_apply] at hx
  have eo : o = orbit x := by_contra fun ne => hx (_root_.ite_eq_right ne)
  subst o
  rw [weight_eq h, ← multiplicities_eq _ i, e, total_eq,
    Finsupp.sum_single_index (by simp)] at hb
  rw [weight_conjugate h (conjugate_rep x)]
  exact (mul_eq_zero.mp hb).resolve_left (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Quotients
