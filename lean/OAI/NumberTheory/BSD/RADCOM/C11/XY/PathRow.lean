module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.CanonCode
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Sec
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Adjunction

/-! Actual path evaluations via generators after choosing frames. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open CategoryTheory AG AG.Space C11EC

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I : Type} [Fintype I]
variable (P : GaugeOp W I) (a : I → Γ) (w : I → ℤ)

section

variable {A : Type} [CommRing A] [Algebra KB A]
local notation "Y" => Spec KB A
local notation "X" => M.prod (Spec KB A)

theorem gen_rel
    {d : ℕ} {L : Line X} {V : Bundle Y (Fin d)} {r : Matrix Unit (Fin d) (X).Fn}
    (hr : RelRow L V r) {e} (he : V.Frame e) :
    let g := (r * e.map (snd M Y).comap) ()
    (∀ i, g i ∈ L.sects) ∧
    ∀ f ∈ L.sects, ∃ b : Fin d → A, f = ∑ i, g i * scalar (b i) := by
  constructor
  · have h := Bundle.mul_mem hr.mem (Bundle.comap_mem (snd M Y) he.mem)
    rw [Bundle.pull_free, Bundle.mem_from_free] at h
    intro i S t
    have h' := Matrix.ext_iff.mpr (h t) () i
    rw [Matrix.mul_apply, Fintype.sum_unique] at h'
    exact h'
  · intro f hf
    obtain ⟨s,h⟩ := hr.global_bijective.2 ⟨f,hf⟩
    let b := e⁻¹ * s.val
    have m : ∀ i j, b i j ∈ (Y).Reg :=
      Bundle.mem_free_free.mp (Bundle.mul_mem he.inv_mem s.property)
    have eb : s.val = e * b := by rw [← Matrix.mul_assoc, he.mul_inv, Matrix.one_mul]
    refine ⟨fun i => Spec.coeff (b i ()), (congrArg Subtype.val h.symm).trans ?_⟩
    rw [hr.globalMap_val, eb, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.mul_apply]
    simp [scalar, Spec.coord_coeff (m _ _)]

end

local notation "PathSpace" => M.prod P.aff

def param : PathSpace ⟶ M.prod (mp I) :=
  Hom.prod (𝟙 M) P.y

def actual (L : Line M) : Line PathSpace :=
  (family (path a w) L).pull (param P)

def gen (L : Line M) (q : ℤ) : Fin q.toNat → (PathSpace).Fn :=
  ((testEval (path a w) L q.toNat).map (param P).comap *
    (P.frame (pathVB a w L q)).map (snd M _).comap) ()

lemma actual_pull {L : Line M} {q} (h : IsTwist L q) (r) :
    (actual P a w L).pull (atPoint (tor r)) =
      (torLine (pathT a w r)).pull P.y := by
  rw [← family_path_at a w h]; rfl

lemma gen_spec [PathFacts] {L : Line M} {q} (h : IsTwist L q) (hq : 0 < q) :
    (∀ i, gen P a w L q i ∈ (actual P a w L).sects) ∧
    ∀ f ∈ (actual P a w L).sects, ∃ b : Fin q.toNat → P.A,
      f = ∑ i, gen P a w L q i * scalar (b i) := by
  have g := gen_rel ((PathFacts.hasRel_path h hq a w).pull P.y)
    (P.frame_spec (pathVB a w L q))
  exact g

lemma actual_generated [PathFacts] {L : Line M} {q} (h : IsTwist L q) (hq : 0 < q) :
    Generated (actual P a w L) q.toNat := ⟨_, gen_spec P a w h hq⟩

local notation "c" => Spec.coord KB P.A

lemma read_gen (t : I → Γ) {J : Type} [Fintype J] [DecidableEq J] {V : Bundle (mp I) J}
    {b} (hb : b ∈ V.hom (torLine t).bundle) (i) :
    (b.map P.y.comap * P.frame V) () i =
      P.base t * c (P.readMat (P.frame V) (P.baseMat t) b () i) := by
  have h := ((P.frame_spec V).mem_iff (P.baseMat_spec t) _).mp (Bundle.comap_mem P.y hb)
  have he :
      P.baseMat t * (P.readMat (P.frame V) (P.baseMat t) b).map c =
        b.map P.y.comap * P.frame V := by
    rw [Spot.readMat, Spec.map_coeff_coord _ h, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, (P.baseMat_spec t).mul_inv, Matrix.one_mul]
  rw [←he, Matrix.mul_apply,Fintype.sum_unique]; rfl

def coeffRow (L : Line M) (q : ℤ) (r : Γ) (i : Fin q.toNat) : P.A :=
  P.readMat (P.frame (pathVB a w L q)) (P.baseMat (pathT a w r)) (pathRow a w L q r) () i

lemma secMat_eq (L : Line M) (q : ℤ) (r : Γ) (i) :
    P.secMat a w L q r i =
      P.gauge (pathT a w r) * P.act (coeffRow P a w L q r i) := rfl

variable [PathFacts]

lemma gen_at {L : Line M} {q} (h : IsTwist L q) (hq : 0 < q) (r) (i) :
    (atPoint (tor r)).comap (gen P a w L q i) =
      P.base (pathT a w r) * c (coeffRow P a w L q r i) := by
  rw [gen, Matrix.mul_apply, map_sum]
  simp_rw [map_mul]
  exact read_gen P _ (pathRow_mem_of_hasRel _ _ h (PathFacts.hasRel_path h hq a w) r) i

lemma actual_eval {L : Line M} {q} (h : IsTwist L q) (hq : 0 < q)
    {f} (hf : f ∈ (actual P a w L).sects) :
    ∃ v : Γ → P.A,
      (∀ r, (atPoint (tor r)).comap f = P.base (pathT a w r) * c (v r)) ∧
      ∃ b, ∀ r, P.gauge (pathT a w r) * P.act (v r) = (P.secMat a w L q).mulVec b r := by
  obtain ⟨b,rfl⟩ := (gen_spec P a w h hq).2 f hf
  refine ⟨fun r => ∑ i, coeffRow P a w L q r i * b i, ?_, fun i => P.act (b i), ?_⟩
  · intro r
    simp only [map_sum,map_mul,gen_at P a w h hq,scalar_at,Finset.mul_sum,mul_assoc]
  · intro r
    simp only [map_sum,map_mul,Matrix.mulVec,dotProduct,secMat_eq,Finset.mul_sum,mul_assoc]

end OAI.NumberTheory.BSD.RADCOM.C11.XY
