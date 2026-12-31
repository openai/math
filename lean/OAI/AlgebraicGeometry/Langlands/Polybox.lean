module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational

/-!
# Products of closed disks and closed annuli

In each coordinate we impose the interval inequality `‖l‖ ≤ |X| ≤ ‖u‖`.
The interval is nonempty, `l` may be zero but `u` may not. The associated
strict affinoid algebra is defined using a rational domain on a polydisk.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands

structure Polybox (K : Type) [NormedField K] (ι : Type) where
  lower : ι → K
  upper : ι → K
  ne : ∀ i, upper i ≠ 0
  le : ∀ i, ‖lower i‖ ≤ ‖upper i‖

namespace Polybox

open Affinoid

section

variable {K : Type} [NormedField K] {ι : Type} (P : Polybox K ι)

lemma pos (i) : 0 < ‖P.upper i‖ := norm_pos_iff.mpr (P.ne _)

/-- Radii in the given box -/
def Allows (r : ι → ℝ) : Prop :=
  ∀ i, ‖P.lower i‖ ≤ r i ∧ r i ≤ ‖P.upper i‖

/-- Point -/
def Mem (x : ι → K) : Prop := P.Allows (‖x ·‖)

lemma mem_upper : P.Mem P.upper := fun _ => ⟨P.le _, le_rfl⟩

abbrev Ann := {i : ι // P.lower i ≠ 0}

end



variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {ι : Type} [Finite ι] (P : Polybox K ι)


def tX (i : ι) : TateAlg ι K :=
  P.upper i • TateAlg.X i

def domain : Set (Berk (TateAlg ι K)) :=
  rat (fun i : P.Ann => algebraMap K _ (P.lower i)) (fun i => P.tX i)

omit [CompleteSpace K] [Finite ι] in
lemma domain_iff (x : Berk (TateAlg ι K)) :
    x ∈ P.domain ↔ P.Allows (fun i => x (P.tX i)) := by
  simp only [domain, rat, Set.mem_ofPred_eq, Berk.apply_algebraMap]
  constructor
  · intro h i
    constructor
    · by_cases hi : P.lower i = 0
      · simp [hi]
      · exact h ⟨i, hi⟩
    · exact (x.le_norm _).trans (by simp [tX, norm_smul])
  · exact fun h i => (h i).1

omit [CompleteSpace K] [Finite ι] in
lemma domain_ne : ∀ x ∈ P.domain, ∀ i : P.Ann, x (P.tX i) ≠ 0 :=
  fun x hx i => ((norm_pos_iff.mpr i.prop).trans_le ((P.domain_iff x).mp hx i).1).ne'

lemma region : IsRegion K P.domain := isRegion_rat K _ _ P.domain_ne

def alg : AffinoidAlg K := P.region.alg
abbrev A := P.alg.carrier

def incl : TateAlg ι K →ₐ[K] P.A := P.region.res
lemma dom : IsDom P.domain P.incl := P.region.isDom

def X (i : ι) : P.A := P.incl (P.tX i)

lemma allows (x : Berk P.A) : P.Allows (fun i => x (P.X i)) :=
  (P.domain_iff _).mp (P.dom.mem x)

variable {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]

def Fits (x : ι → B) : Prop :=
  ∀ y : Berk B, P.Allows (fun i => y (x i))

lemma exists_hom_test (hb : IsTest B) {x : ι → B} (hx : P.Fits x) :
    ∃ f : P.A →ₐ[K] B, Continuous f ∧ ∀ i, f (P.X i) = x i := by
  let z i := (P.upper i)⁻¹ • x i
  have hz (i) : PowerBounded (z i) := hb.power (fun y => by
    dsimp only [z]
    rw [Algebra.smul_def, map_mul, Berk.apply_algebraMap, norm_inv]
    exact (inv_mul_le_one₀ (P.pos i)).mpr (hx y i).2)
  let g := TateAlg.eval K z hz
  have he (i) : g (P.tX i) = x i := by
    simp [g, z, tX, P.ne]
  have hg : Continuous g := TateAlg.continuous_eval ..
  obtain ⟨f, hf, h⟩ := (P.dom.factor hb g hg (fun y => by
    rw [P.domain_iff]
    simpa only [Berk.mapCont_apply, he] using hx y)).exists
  exact ⟨f,hf,fun _ => (DFunLike.congr_fun h _).trans (he _)⟩

lemma hom_ext_test (hb : IsTest B) {f g : P.A →ₐ[K] B}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i, f (P.X i) = g (P.X i)) : f = g := by
  apply P.dom.ext_test hb hf hg
  refine TateAlg.algHom_ext (hf.comp (continuous _)) (hg.comp (continuous _))
    (fun _ => by simp) (fun i => ?_)
  have eq : TateAlg.X i = (P.upper i)⁻¹ • P.tX i := by simp [tX, P.ne]
  rw [eq, map_smul, map_smul]
  congr 1
  exact h i

variable [Affinoid K B]

lemma hom_ext {f g : P.A →ₐ[K] B}
    (h : ∀ i, f (P.X i) = g (P.X i)) : f = g :=
  P.hom_ext_test (isTest K _) (continuous _) (continuous _) h

lemma exists_hom {x : ι → B} (hx : P.Fits x) :
    ∃ f : P.A →ₐ[K] B, ∀ i, f (P.X i) = x i :=
  (P.exists_hom_test (isTest K _) hx).imp (fun _ h => h.2)

def lift (x : ι → B) (hx : P.Fits x) : P.A →ₐ[K] B :=
  (P.exists_hom hx).choose

@[simp] lemma lift_X (x : ι → B) (hx : P.Fits x) (i) : P.lift x hx (P.X i) = x i :=
  (P.exists_hom hx).choose_spec i

lemma fits_map (f : P.A →ₐ[K] B) : P.Fits (fun i => f (P.X i)) :=
  fun y => P.allows (Berk.map f y)

omit [IsUltrametricDist K] [CompleteSpace K] [Finite ι] in
lemma fits_of_mem {x : ι → K} (hx : P.Mem x) : P.Fits x :=
  fun y => by rw [Subsingleton.elim y (Berk.ofField K)]; exact hx

def eval (x : ι → K) (hx : P.Mem x) : P.A →ₐ[K] K :=
  P.lift x (P.fits_of_mem hx)

@[simp] lemma eval_X (x : ι → K) (hx : P.Mem x) (i) : P.eval x hx (P.X i) = x i :=
  lift_X ..

def coord (f : P.A →ₐ[K] K) (i : ι) : K := f (P.X i)

lemma mem (f : P.A →ₐ[K] K) : P.Mem (P.coord f) := P.allows (Berk.pt f)

@[simp] lemma coord_eval (x : ι → K) (hx : P.Mem x) : P.coord (P.eval x hx) = x :=
  funext (P.eval_X x hx)

@[simp] lemma eval_coord (f : P.A →ₐ[K] K) : P.eval _ (P.mem f) = f :=
  P.hom_ext (fun _ => eval_X ..)

lemma nontrivial : Nontrivial P.A := (P.eval _ P.mem_upper).domain_nontrivial

lemma isUnit (i : ι) (hi : P.lower i ≠ 0) : IsUnit (P.X i) :=
  (isTest K _).unit (fun x => ((norm_pos_iff.mpr hi).trans_le (P.allows x i).1).ne')

variable (Q : Polybox K ι)

/-- A map preserving coordinates exhibits a smaller box as a domain. -/
lemma isDom (f : P.A →ₐ[K] Q.A) (hf : ∀ i, f (P.X i) = Q.X i) :
    IsDom {x | Q.Allows (fun i => x (P.X i))} f := by
  refine ⟨fun y => ?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, Berk.map_apply, hf] using Q.allows y
  intro T _ _ _ _ ht g hg hm
  obtain ⟨l, hl, he⟩ := Q.exists_hom_test ht (x := fun i => g (P.X i)) hm
  refine ⟨l, ⟨hl, P.hom_ext_test ht (hl.comp (continuous _)) hg
    (fun i => by rw [AlgHom.comp_apply, hf, he])⟩, ?_⟩
  rintro j ⟨hj, hj'⟩
  exact Q.hom_ext_test ht hj hl (fun i => (he i).symm ▸ by rw [← hj', AlgHom.comp_apply,hf])

end Polybox
end OAI.AlgebraicGeometry.Langlands
