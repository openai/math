module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lattice

/-!
Evaluation of Betti classes in dual cycle coordinates.
On an abelian variety, this identifies degree one.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD Plate Sing
open scoped BSD.Common.Analytic
open _root_.Matrix Matrix

public noncomputable section

namespace BSD.Common.GS
variable (E : GS ℚ) [E.IsAV] (b : ℚ →+* ℂ)
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {R : Type} [CommRing R]

/-- The loop of an integral cycle. -/
@[expose] def perLoop (x : E.cofShape → ℤ) : PathQ (0 : E.pt b) 0 :=
  ((PathQ.mk (Path.segment 0 (E.perZ x))).push
    (E.expB_isCoveringMap b).continuous).cast (map_zero _).symm (E.expB_perZ b x).symm

lemma mono_perLoop_add (x y) :
    (E.expB_isCoveringMap b).monodromy (E.perLoop b y)
      ⟨E.perZ x,E.expB_perZ b x⟩ = ⟨E.perZ (x+y),E.expB_perZ b _⟩ := by
  exact Arc.mono_add (E.expB_isCoveringMap b) _ _ _ (E.expB_perZ b x)
    (E.expB_perZ b y) (E.expB_perZ b (x+y)) (map_add ..)

lemma eq_perLoop_iff (p) (x) :
    p = E.perLoop b x ↔
      (E.expB_isCoveringMap b).monodromy p ⟨0,map_zero _⟩ =
        ⟨E.perZ x,E.expB_perZ b _⟩ := by
  exact Arc.eq_run_iff (E.expB_isCoveringMap b) _ _ (E.expB_perZ b x)

lemma perLoop_bijective : Function.Bijective (E.perLoop b) := by
  constructor
  · intro x y e
    have h := congrArg Subtype.val (((E.eq_perLoop_iff b _ x).mp rfl).symm.trans
      ((E.eq_perLoop_iff b _ _).mp e))
    change E.perZ x = E.perZ y at h
    ext i
    apply Int.cast_injective (α := ℝ)
    rw [← perFrame_repr_perZ, ← perFrame_repr_perZ, h]
  · intro p
    obtain ⟨x,hx⟩ := E.exists_perZ b
      ((E.expB_isCoveringMap b).monodromy p ⟨0,map_zero _⟩).2
    exact ⟨x, ((E.eq_perLoop_iff ..).mpr (Subtype.ext hx.symm)).symm⟩

lemma perLoop_add (x y) :
    E.perLoop b (x+y) = (E.perLoop b x).trans (E.perLoop b y) := by
  rw [eq_comm, eq_perLoop_iff, IsCoveringMap.monodromy_trans_apply,
    (E.eq_perLoop_iff ..).mp rfl, mono_perLoop_add]

/-- Fundamental group in cycle coordinates. -/
def perFund :
    Multiplicative (E.cofShape → ℤ) ≃* FundamentalGroup (E.pt b) 0 where
  __ := Equiv.ofBijective
    (fun x : Multiplicative (E.cofShape → ℤ) ↦ (E.perLoop b x.toAdd : FundamentalGroup (E.pt b) 0))
    (by exact E.perLoop_bijective b)
  map_mul' x y := by
    change E.perLoop b (_ + _) = _
    rw [add_comm, perLoop_add]
    rfl

lemma pathConnected_pt : PathConnectedSpace (E.pt b) :=
  (E.expB_surjective b).pathConnectedSpace (E.expB_isCoveringMap b).continuous

variable (M) in
/-- Readout of a Betti class in dual cycle coordinates. -/
def skim : Betti (E.pt b) M →+ (E.cofShape → M) :=
  AddMonoidHom.pi (fun i ↦ evalLoop (E.perLoop b (Pi.single i 1)))

lemma skim_apply (a : Betti (E.pt b) M) (i) :
    E.skim b M a i = evalLoop (E.perLoop b (Pi.single i 1)) a := by rfl

lemma skim_part (j) (a : Betti (E.pt b) M) :
    E.skim b M ((Betti (E.pt b) M).part j a) = if j = 1 then E.skim b M a else 0 := by
  ext i; rw [skim_apply, evalLoop_part]; split <;> rfl

lemma skim_bCoeff (f : M →+ N) (a) :
    E.skim b N (bCoeff _ f a) = f ∘ E.skim b M a := by
  ext; simp [skim_apply]

lemma skim_smul [Module R M] (r : R) (a) :
    E.skim b M (r • a) = r • E.skim b M a := by
  ext; simp [skim_apply]

lemma evalLoop_perLoop (x) (a : Betti (E.pt b) M) :
    evalLoop (E.perLoop b x) a = ∑ i, x i • E.skim b M a i := by
  let u : (E.cofShape → ℤ) →+ M :=
    AddMonoidHom.mk' (fun y ↦ evalLoop (E.perLoop b y) a)
      (fun y z ↦ by rw [perLoop_add, evalLoop_trans])
  change u x = ∑ i, x i • u (Pi.single i 1)
  simp only [← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [← map_sum, Finset.univ_sum_single]

lemma evalLoop_perLoop' (x) (a : Betti (E.pt b) R) :
    evalLoop (E.perLoop b x) a = (Int.castRingHom R ∘ x) ⬝ᵥ E.skim b R a := by
  simp [evalLoop_perLoop, dotProduct]

lemma skim_ext {a a' : Betti (E.pt b) M} (ha : (Betti (E.pt b) M).Deg 1 a)
    (ha' : (Betti (E.pt b) M).Deg 1 a') (h : E.skim b M a = E.skim b M a') :
    a = a' := by
  have := E.pathConnected_pt b
  apply evalLoop_ext 0 ha ha'
  intro p
  obtain ⟨x,rfl⟩ := (E.perLoop_bijective b).surjective p
  rw [evalLoop_perLoop, evalLoop_perLoop, h]

private lemma skim_surj (z : E.cofShape → M) :
    ∃ a, (Betti (E.pt b) M).Deg 1 a ∧ E.skim b M a = z := by
  let u : (E.cofShape → ℤ) →+ M :=
    AddMonoidHom.mk' (fun x ↦ ∑ i, x i • z i)
      (fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib])
  have hu (i) : u (Pi.single i 1) = z i := by
    change (∑ j, (Pi.single i 1 : E.cofShape → ℤ) j • z j) = _
    simp [Pi.single_apply, ite_smul]
  have := E.pathConnected_pt b
  obtain ⟨a,ha,e⟩ := (existsUnique_loopHom ((AddMonoidHom.toMultiplicative u).comp
    (E.perFund b).symm.toMonoidHom)).exists
  refine ⟨a,ha,funext fun i ↦ ?_⟩
  change (loopHom 0 a ((E.perFund b) (.ofAdd (Pi.single i 1)))).toAdd = _
  rw [e, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  exact hu i

variable (M) in
/-- Build degree one class from dual coordinates. -/
def unskim : (E.cofShape → M) →+ Betti (E.pt b) M :=
  AddMonoidHom.mk' (fun z ↦ (E.skim_surj b z).choose) fun x y ↦
    E.skim_ext b ((E.skim_surj b (x+y)).choose_spec.1)
      ((E.skim_surj b x).choose_spec.1.add (E.skim_surj b y).choose_spec.1)
      (by rw [map_add,(E.skim_surj b x).choose_spec.2,(E.skim_surj b y).choose_spec.2];
          exact (E.skim_surj b _).choose_spec.2)

lemma deg_unskim (z) : (Betti (E.pt b) M).Deg 1 (E.unskim b M z) :=
  (E.skim_surj b _).choose_spec.1

lemma skim_unskim (z) : E.skim b M (E.unskim b M z) = z :=
  (E.skim_surj b _).choose_spec.2

lemma unskim_skim (a) :
    E.unskim b M (E.skim b M a) = (Betti (E.pt b) M).part 1 a :=
  E.skim_ext b (E.deg_unskim ..) (DG.deg_part ..) (by rw [skim_unskim, skim_part, _root_.ite_eq_left rfl])

lemma bCoeff_unskim (f : M →+ N) (z) :
    bCoeff _ f (E.unskim b M z) = E.unskim b N (f ∘ z) :=
  E.skim_ext b ((bCoeff _ f).deg₀ (E.deg_unskim ..)) (E.deg_unskim ..)
    (by rw [skim_bCoeff, skim_unskim, skim_unskim])

lemma unskim_smul [Module R M] (r : R) (z) :
    E.unskim b M (r • z) = r • E.unskim b M z := by
  rw [← bCoeff_scale, bCoeff_unskim]; rfl

lemma evalLoop_perLoop_bPull (b' : ℚ →+* ℂ) (x y)
    {f : E.pt b → E.pt b'} (hf : Continuous f)
    (h : ∀ t : ℝ, f (E.expB b (t • E.perZ x)) = E.expB b' (t • E.perZ y))
    (a : Betti (E.pt b') M) :
    evalLoop (E.perLoop b x) (bPull hf M a) = evalLoop (E.perLoop b' y) a := by
  exact Arc.evalLoop_bPull (E.expB_isCoveringMap b) (E.expB_isCoveringMap b') hf
    (E.expB_perZ b x) (E.expB_perZ b' y) h a

lemma skim_bPull_nsmul (n : ℕ) (a) :
    E.skim b M (bPull (continuous_id'.const_smul n) M a) = n • E.skim b M a := by
  ext i
  rw [Pi.smul_apply, skim_apply, E.evalLoop_perLoop_bPull b b _ (n • (Pi.single i 1))]
  · rw [evalLoop_perLoop]
    simp [Pi.single_apply, ite_smul]
  intro t
  change n • E.expB b _ = _
  rw [map_nsmul, smul_comm t n, map_nsmul]

lemma bPull_nsmul (n : ℕ) {a} (ha : (Betti (E.pt b) M).Deg 1 a) :
    bPull (continuous_id'.const_smul n) M a = n • a :=
  E.skim_ext b ((bPull _ _).deg₀ ha) (by rw [DG.Deg, map_nsmul, ha.eq])
    (by rw [skim_bPull_nsmul,map_nsmul])

lemma skim_bPull_conj (b' : ℚ →+* ℂ)
    (h : Complex.conjAe.toRingHom.comp b = b') (a) :
    E.skim b R (bPull (E.continuous_map _ h Complex.continuous_conj) R a) =
      (E.cof.conj.castInt R)ᵀ *ᵥ E.skim b' R a := by
  ext i
  rw [skim_apply, E.evalLoop_perLoop_bPull b b' _ (E.cof.conj *ᵥ Pi.single i 1)]
  · rw [mulVec_single_one,evalLoop_perLoop']
    simp [mulVec, dotProduct]
    rfl
  intro t
  rw [E.conj_expB, perZ_cof_conj, ← lieMirror_apply, ← lieMirror_apply, map_smul]

variable (R) in
/-- Basis of degree-one classes dual to the period basis. -/
def perDual (i : E.cofShape) : Betti (E.pt b) R := E.unskim b R (Pi.single i 1)

lemma deg_perDual (i) : (Betti (E.pt b) R).Deg 1 (E.perDual b R i) := E.deg_unskim ..

lemma skim_perDual (i) : E.skim b R (E.perDual b R i) = Pi.single i 1 := E.skim_unskim ..

lemma evalLoop_perDual (x i) :
    evalLoop (E.perLoop b x) (E.perDual b R i) = x i := by
  rw [evalLoop_perLoop', skim_perDual, dotProduct_single_one]; rfl

lemma bCoeff_perDual {S : Type} [CommRing S] (f : R →+* S) (i) :
    bCoeff _ f.toAddMonoidHom (E.perDual b R i) = E.perDual b S i := by
  rw [perDual,bCoeff_unskim,perDual]
  congr 1
  ext j
  by_cases j = i
  · subst j; simp
  · simp [*]

lemma sum_smul_perDual (z : E.cofShape → R) :
    ∑ i, z i • E.perDual b R i = E.unskim b R z := by
  simp only [perDual, ← unskim_smul, ← map_sum, ← Pi.single_smul,
    smul_eq_mul, mul_one, Finset.univ_sum_single]

lemma sum_skim_perDual (a) :
    ∑ i, E.skim b R a i • E.perDual b R i = (Betti (E.pt b) R).part 1 a := by
  rw [sum_smul_perDual, unskim_skim]

end BSD.Common.GS

end
end OAI.NumberTheory.BirchSwinnertonDyer
