module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Defs

/-! Uniform families and automatic boundedness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X) {ι : Type*} {f g : ι → X}

/-- Locally bounded with cost rates independent of the coordinate. -/
def Thermal (f : ι → X) : Prop :=
  ∀ c : ℝ≥0∞, 0 < c → ∃ r, ∀ i, A.fee (f i) r ≤ c

variable {A} in
theorem Thermal.add (hf : A.Thermal f) (hg : A.Thermal g) :
    A.Thermal (fun i => f i + g i) := by
  intro c hc
  have : 0 < c / 2 := ENNReal.half_pos hc.ne'
  obtain ⟨r,h⟩ := hf _ this
  obtain ⟨s,j⟩ := hg _ this
  exact ⟨_, fun i =>
    (A.fee_add ..).trans ((add_le_add (h i) (j i)).trans (ENNReal.add_halves _).le)⟩

variable {A} in
theorem Thermal.sub (hf : A.Thermal f) (hg : A.Thermal g) :
    A.Thermal (fun i => f i - g i) := by
  simp only [sub_eq_add_neg]
  refine hf.add fun c hc => ?_
  simpa only [fee_neg] using hg c hc

variable {A} in
theorem Thermal.smul (hf : A.Thermal f) (m : E.M) :
    A.Thermal (fun i => m • f i) := by
  intro c hc
  obtain ⟨r,h⟩ := hf c hc
  exact ⟨_, fun i => (A.fee_smul ..).trans (h i)⟩

theorem eq_zero_thermal (x : X) (h : A.Thermal (fun n : ℤ => n • x)) : x = 0 := by
  rw [← mem_singleton_iff, ← A.sep]
  refine A.right fun r hr => A.fee_zero_iff.mp ?_
  refine nonpos_iff_eq_zero.mp (le_of_forall_pos_le_add fun c hc => ?_)
  rw [zero_add]
  obtain ⟨s,w⟩ := h c hc
  obtain ⟨n,v⟩ := exists_nat_gt (s/r)
  have hn : (0 : ℝ≥0) < n := zero_le.trans_lt v
  rw [← A.fee_nsmul (show 0 < n by exact_mod_cast hn), ← natCast_zsmul]
  exact (A.fee_anti _ ((div_lt_iff₀ hr).mp v).le).trans (w n)

variable {Y : Type} [AddCommGroup Y] [Module E.R Y]
variable (B : ACloud E Y)

/-- Automatic boundedness on balls. -/
theorem automatic (f : A.tame →ₗ[E.R] B.tame) (r : ℝ≥0) (c : ℝ≥0∞) (hc : 0 < c) :
    ∃ s, ∀ x : A.tame, x.val ∈ A.ball r → B.fee (f x) s ≤ c := by
  obtain empty|⟨x,h⟩ := A.compact r
  · exact (show False by simpa [empty] using A.zero r).elim
  have hx : x ∈ A.ball r := h ▸ MulAction.mem_orbit_self _
  let a : A.tame := ⟨x, A.bounded hx⟩
  obtain ⟨s,hf⟩ := (f a).property c hc
  refine ⟨s, fun b hb => ?_⟩
  rw [← h] at hb
  obtain ⟨m,hm⟩ := hb
  have : b = E.of m • a := Subtype.ext hm.symm
  rw [this, f.map_smul]
  exact (B.fee_smul ..).trans hf

theorem fee_map (f : A.tame →ₗ[E.R] B.tame) {r s : ℝ≥0} {c : ℝ≥0∞}
    (h : ∀ x : A.tame, x.val ∈ A.ball r → B.fee (f x) s ≤ c)
    (x : A.tame) :
    B.fee (f x) s ≤ A.fee x r + c := by
  unfold fee
  refine E.payBind le_rfl fun m hm => ?_
  specialize h (E.of m • x) hm
  rw [f.map_smul] at h
  simp only [mul_smul]
  exact h

theorem map_thermal (f : A.tame →ₗ[E.R] B.tame) (u : ι → A.tame)
    (h : A.Thermal fun i => (u i).val) : B.Thermal (fun i => (f (u i)).val) := by
  intro c hc
  obtain ⟨r,j⟩ := h _ (ENNReal.half_pos hc.ne')
  obtain ⟨s,k⟩ := A.automatic B f r _ (ENNReal.half_pos hc.ne')
  exact ⟨s, fun i => (A.fee_map B f k (u i)).trans
    ((add_le_add_left (j i) _).trans (ENNReal.add_halves _).le)⟩

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
