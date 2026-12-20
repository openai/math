module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Expansion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Scalar

/-!
# Algebra of meromorphic sections

Direct from definition via twist by powers of the pole divisor. No
neutrality needed here, only `ExpansionLaw`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}


open Scheme Jet Matrix

section
omit [IsAlgClosed k]

/-- Pole section yw as ordinary raw vector on D. -/
def pole (n : ℕ) : (P.D n).Raw := P.F.axisD .Y n * P.F.axisD .W n

lemma reg_pole : (P.HD n ^ 2).Reg (P.pole n) := by
  rw [pow_two]
  exact (P.F.reg_y.pull _).mul (P.F.reg_w.pull _)

lemma reg_pole_pow (m : ℕ) : (P.HD n ^ (2*m)).Reg (P.pole n ^ m) := by
  rw [pow_mul]; exact P.reg_pole.pow m

lemma reg_xR0 : ((P.D n).tl (P.HD n)).Reg (P.xR0 n) := by
  have h := P.F.reg_x
  rw [P.split.hx_eq] at h
  exact (h.pull _).tl

lemma reg_axisR0 (b) : ((P.D n).tl (P.HD n)).Reg (P.axisR0 b n) :=
  ((P.F.reg_axis b).pull _).tl

lemma pole_rawR0 : (P.D n).rawR0 (P.pole n) = P.axisR0 .Y n * P.axisR0 .W n := map_mul ..

end

variable [ExpansionLaw] {I J : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma expn_pole : P.expn n ((P.D n).rawR0 (P.pole n)) = prodAxis := by
  rw [pole_rawR0, map_mul, expn_axisR0, expn_axisR0, axis_mul_axis (by decide)]

variable {E : (P.D n).TB I} {F : (P.D n).TB J}
  {z z' : I → Jet k (Mark d) n}

open Filter in
lemma eventually_of_mer (hz : z ∈ P.mer E) :
    ∀ᶠ m : ℕ in atTop, ∃ r, (E.twist (P.HD n ^ (2*m))).Reg r ∧
      ∀ i, P.expn n (r i) = prodAxis ^ m * z i := by
  unfold mer at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, r, h, e⟩ := hz
    filter_upwards [eventually_ge_atTop m] with m' hm
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.mul_add, pow_add, ← TB.twist_twist]
    refine ⟨_, h.smul_twist (P.reg_pole_pow a), fun i ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, map_pow, map_mul, map_pow, expn_pole,
      P.hasExpansion_iff.mp (e i), ← mul_assoc, ← pow_add, Nat.add_comm]
  | zero =>
    exact Eventually.of_forall fun m ↦ ⟨0, TB.reg_zero _, fun i ↦ by simp⟩
  | add _ _ _ _ hx hy =>
    filter_upwards [hx, hy] with m ⟨_,h,e⟩ ⟨_,h',e'⟩
    exact ⟨_, h.add h', fun i ↦ by rw [Pi.add_apply, map_add, e, e', Pi.add_apply, mul_add]⟩
  | smul a _ _ hx =>
    let := (P.baseD n).algR0
    filter_upwards [hx] with m ⟨_,h,e⟩
    exact ⟨_, h.smul (P.baseD n) a,
      fun i ↦ by rw [Pi.smul_apply, expn_smul, e, Pi.smul_apply, mul_smul_comm]⟩

lemma mem_mer_iff :
    z ∈ P.mer E ↔ ∃ m : ℕ, ∃ r, (E.twist (P.HD n ^ (2*m))).Reg r ∧
      ∀ i, P.expn n (r i) = prodAxis ^ m * z i := by
  constructor
  · intro hz
    exact (P.eventually_of_mer hz).exists
  · rintro ⟨m, r, h, e⟩
    exact Submodule.subset_span ⟨m, r, h, fun i ↦ P.hasExpansion_iff.mpr (e i)⟩

lemma expn_mem_mer {r} (hr : E.Reg r) : (fun i ↦ P.expn n (r i)) ∈ P.mer E := by
  rw [mem_mer_iff]
  exact ⟨0, r, by simpa, by simp⟩

lemma secExp_mem_mer (s : E.sec (P.baseD n)) : P.secExp E s ∈ P.mer E :=
  P.expn_mem_mer s.property

lemma mer_hom {A} (h : E.Hom F A) (hz : z ∈ P.mer E) :
    (A.map (P.expn n)) *ᵥ z ∈ P.mer F := by
  obtain ⟨m, r, hr, e⟩ := P.mem_mer_iff.mp hz
  refine P.mem_mer_iff.mpr ⟨m, _, (h.twist _).mulVec hr, fun i ↦ ?_⟩
  rw [RingHom.map_mulVec,
    show P.expn n ∘ r = (prodAxis ^ m : Jet k (Mark d) n) • z from funext e, mulVec_smul]
  rfl

lemma mer_reindex (e : I ≃ J) (hz : z ∈ P.mer E) :
    z ∘ e.symm ∈ P.mer (E.reindex e) := by
  obtain ⟨m,r,h,hr⟩ := P.mem_mer_iff.mp hz
  exact P.mem_mer_iff.mpr ⟨m, r ∘ e.symm, by simpa using h.reindex e, fun i ↦ hr _⟩

local notation "Jt" => Jet k (Mark d) n

variable {L M : (P.D n).Line} {u v : Jet k (Mark d) n}

lemma mem_merLine_iff :
    u ∈ P.merLine n L ↔ ∃ m : ℕ, ∃ r,
      ((P.D n).tl (L * P.HD n ^ (2*m))).Reg r ∧ P.expn n r = (prodAxis : Jt) ^ m * u := by
  rw [mem_merLine, mem_mer_iff]
  simp only [TB.twist_twist]
  constructor
  · rintro ⟨m,r,h,e⟩
    exact ⟨m, r (), TL.reg_bundle.mp h, e ()⟩
  · rintro ⟨m,r,h,e⟩
    exact ⟨m, fun _ ↦ r, TL.reg_bundle.mpr h, fun _ ↦ e⟩

lemma expn_mem_merLine {r} (hr : ((P.D n).tl L).Reg r) : P.expn n r ∈ P.merLine n L :=
  P.mem_merLine_iff.mpr ⟨0, r, by simpa, by simp⟩

lemma mer_smul (hu : u ∈ P.merLine n L) (hz : z ∈ P.mer E) :
    u • z ∈ P.mer (E.twist L) := by
  obtain ⟨m,s,hs,es⟩ := P.mem_merLine_iff.mp hu
  obtain ⟨a,r,hr,er⟩ := P.mem_mer_iff.mp hz
  refine P.mem_mer_iff.mpr ⟨m+a, s • r, ?_, ?_⟩
  · rw [TB.twist_twist, Nat.mul_add, pow_add, ← mul_assoc,
      mul_comm, ← TB.twist_twist]
    exact hr.smul_tw hs
  · intro i
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, es, er, pow_add]
    exact mul_mul_mul_comm ..

lemma merLine_mul (hu : u ∈ P.merLine n L) (hv : v ∈ P.merLine n M) :
    u*v ∈ P.merLine n (L*M) := by
  rw [mem_merLine, mul_comm L, ← TB.twist_twist]
  exact P.mer_smul hu (P.mem_merLine.mp hv)

lemma one_mem_merLine : 1 ∈ P.merLine n 1 := by
  rw [← (P.expn n).map_one]
  apply P.expn_mem_merLine
  simp [TL.Reg]

lemma merLine_pow (hu : u ∈ P.merLine n L) (a : ℕ) : u^a ∈ P.merLine n (L^a) := by
  induction a with
  | zero => simpa using (P.one_mem_merLine (n := n))
  | succ a ih => rw [pow_succ, pow_succ]; exact P.merLine_mul ih hu

lemma x_mem_merLine : Jet.x ∈ P.merLine n (P.HD n) := by
  simpa using P.expn_mem_merLine P.reg_xR0

lemma axis_mem_merLine (b) : Jet.axis b ∈ P.merLine n (P.HD n) := by
  simpa using P.expn_mem_merLine (P.reg_axisR0 b)

lemma one_HD_mem_merLine : 1 ∈ P.merLine n (P.HD n) := by
  rw [← axis_Y_add_W]
  exact add_mem (P.axis_mem_merLine _) (P.axis_mem_merLine _)

lemma prodAxis_pow_smul_mer_iff (a : ℕ) :
    (prodAxis ^ a : Jt) • z ∈ P.mer (E.twist (P.HD n ^ (2*a))) ↔ z ∈ P.mer E := by
  constructor
  · intro hz
    obtain ⟨m,r,h,e⟩ := P.mem_mer_iff.mp hz
    rw [TB.twist_twist, mul_comm, ← pow_add, ← Nat.mul_add] at h
    refine P.mem_mer_iff.mpr ⟨_, r, h, fun i ↦ ?_⟩
    rw [e, Pi.smul_apply, smul_eq_mul, pow_add, mul_assoc]
  · intro hz
    apply P.mer_smul _ hz
    rw [← axis_mul_axis (b := .Y) (b' := .W) (by decide), pow_mul]
    exact P.merLine_pow (by rw [pow_two]
                            exact P.merLine_mul (P.axis_mem_merLine _) (P.axis_mem_merLine _)) _

lemma axis_pow_smul_mer_iff (b) (a : ℕ) :
    (Jet.axis b ^ a : Jt) • z ∈ P.mer (E.twist (P.HD n ^ a)) ↔ z ∈ P.mer E := by
  constructor
  · intro hz
    obtain ⟨c,hc⟩ : ∃ c, c ≠ b := by cases b; exact ⟨.W, by decide⟩; exact ⟨.Y, by decide⟩
    rw [← P.prodAxis_pow_smul_mer_iff a, ← axis_mul_axis hc, mul_pow, mul_smul,
      two_mul, pow_add, ← TB.twist_twist]
    exact P.mer_smul (P.merLine_pow (P.axis_mem_merLine _) _) hz
  · exact P.mer_smul (P.merLine_pow (P.axis_mem_merLine _) _)

lemma prodAxis_pow_mul_merLine_iff (a : ℕ) :
    prodAxis ^ a * u ∈ P.merLine n (L * P.HD n ^ (2*a)) ↔ u ∈ P.merLine n L := by
  rw [mem_merLine, mem_merLine, ← TB.twist_twist]
  exact P.prodAxis_pow_smul_mer_iff a

lemma axis_pow_mul_merLine_iff (b) (a : ℕ) :
    Jet.axis b ^ a * u ∈ P.merLine n (L * P.HD n ^ a) ↔ u ∈ P.merLine n L := by
  rw [mem_merLine, mem_merLine, ← TB.twist_twist]
  exact P.axis_pow_smul_mer_iff b a

lemma mer_dual_dot (hz : z ∈ P.mer (E.dual.twist L)) (hz' : z' ∈ P.mer E) :
    z ⬝ᵥ z' ∈ P.merLine n L := by
  obtain ⟨m,r,h,e⟩ := P.mem_mer_iff.mp hz
  rw [TB.twist_twist] at h
  let M := L * P.HD n ^ (2*m)
  let A : Matrix Unit I (P.D n).R0 := of fun _ ↦ r
  have hA : E.Hom ((1 : (P.D n).TB Unit).twist M) A := by
    rw [← TB.hom_tw_iff (L := (P.D n).tl M⁻¹)]
    change (E.twist M⁻¹).Hom (((1 : (P.D n).TB Unit).twist M).twist M⁻¹) A
    rw [TB.twist_twist, mul_inv_cancel, TB.twist_one, TB.hom_to_one_row,
      TB.dual_twist, inv_inv]
    exact fun _ ↦ h
  rw [← P.prodAxis_pow_mul_merLine_iff m, mem_merLine]
  convert P.mer_hom hA hz' using 1
  funext i
  simp [A, mulVec, dotProduct, e, mul_assoc, Finset.mul_sum]

private lemma mem_single {T : (P.D n).TL} (hz : z ∈ P.mer ((1 : (P.D n).TB I).tw T))
    (i : I) (j : J) :
    Pi.single j (z i) ∈ P.mer ((1 : (P.D n).TB J).tw T) := by
  have h : (1 : (P.D n).TB I).Hom (1 : (P.D n).TB J) (Matrix.single j i 1) := by
    simp [TB.Hom, Matrix.map_single]
  have := P.mer_hom (h.tw _) hz
  rw [Matrix.map_single, single_mulVec, _root_.map_one, one_mul] at this
  exact this

lemma mem_mer_one_twist_iff :
    z ∈ P.mer ((1 : (P.D n).TB I).twist L) ↔ ∀ i, z i ∈ P.merLine n L := by
  simp only [mem_merLine]
  constructor
  · intro hz i
    convert P.mem_single hz i () using 1
    funext ⟨⟩
    rw [Pi.single_eq_same]
  · intro h
    rw [← Finset.univ_sum_single z]
    exact Submodule.sum_mem _ (fun i _ ↦ P.mem_single (h i) () i)

lemma mem_mer_one_iff : z ∈ P.mer 1 ↔ ∀ i, z i ∈ P.merLine n 1 := by
  rw [← mem_mer_one_twist_iff, TB.twist_one]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
