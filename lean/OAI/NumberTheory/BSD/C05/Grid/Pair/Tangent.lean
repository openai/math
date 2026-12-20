module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Topology

/-!
# Tangent comparison and freezing

If effective width increases, actual width does too modulo a multiple of the
cost and an arbitrarily small perturbation. On a split face, the effective
width only sees the left block when the right face is a point.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

open Matrix in
theorem Face.eff_eq_block_left {ι κ : Type*} [Finite ι] [Finite κ]
    (F : Face ι ℝ) {P : Face κ ℝ} (hp : P.dim = 0)
    {A B : Herm (ι ⊕ κ) ℝ} (he : A.res Sum.inl = B.res Sum.inl) :
    (F.block P).eff A = (F.block P).eff B := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [((F.isTangent_tangent ℝ).block (P.isTangent_tangent ℝ)).eff_eq_iff]
  apply Herm.mat_injective
  rw [Herm.mat_push, Herm.mat_push]
  have he' (i j : ι) : A.mat (.inl i) (.inl j) = B.mat (.inl i) (.inl j) :=
    congrArg (fun X => X.mat i j) he
  have : IsEmpty (Fin P.dim) := by rw [hp]; infer_instance
  ext (i|i) (j|j)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, he']
  · exact isEmptyElim j
  · exact isEmptyElim i
  · exact isEmptyElim i

namespace C05

variable {ι κ σ : Bool → Type}
variable [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] [∀ i, Finite (σ i)]

namespace DFace
variable {f : DFace ι} {U W : DWidth ι}

theorem exists_le_add_smul_cost (h : f.PD (W - U)) :
    ∃ t : ℝ, 0 ≤ t ∧ U ≤ W + t • f.cost := by
  obtain ⟨t, ht, hp⟩ := h.exists_nonneg_pd_cost
  rw [sub_add_eq_add_sub] at hp
  exact ⟨t, ht, sub_nonneg.mp hp.nonneg⟩

theorem exists_le_add_eps (h : f.eff U ≤ f.eff W) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ U ≤ W + ε • 1 + t • f.cost := by
  refine exists_le_add_smul_cost ((f.pd_one.smul he).mono_eff ?_)
  rw [eff_sub, eff_add, le_sub_iff_add_le, add_comm]
  exact add_le_add_left h _

open Filter Topology in
theorem le_of_eff_le {F : DWidth ι → ℝ}
    (hm : Monotone F) (hc : ContinuousAt F W)
    (hn : ∀ V (t : ℝ), F (V + t • f.cost) = F V)
    (h : f.eff U ≤ f.eff W) : F U ≤ F W := by
  have ht : Tendsto (fun ε : ℝ => W + ε • 1) (𝓝[>] 0) (𝓝 W) := by
    simpa using (tendsto_const_nhds (x := W)).add
      ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).smul
        (tendsto_const_nhds (x := (1 : DWidth ι))))
  refine ge_of_tendsto (hc.tendsto.comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨t, _, hle⟩ := exists_le_add_eps h he
  exact (hm hle).trans_eq (hn _ _)

theorem eff_add_cost (f : DFace ι) (U) (t : ℝ) :
    f.eff (U + t • f.cost) = f.eff U := by
  rw [eff_add, eff_smul, eff_cost, smul_zero, _root_.add_zero]

theorem eff_eq_block_left (f : DFace ι) {p : DFace κ} (hp : p.Point)
    {U V : DWidth (DSum ι κ)} (he : U.res .inl = V.res .inl) :
    (f.block p).eff U = (f.block p).eff V :=
  funext fun i => Face.eff_eq_block_left _ (point_iff.mp hp i) (congrFun he i)

end DFace

namespace DIso

variable (s : DIso (DSum ι κ) σ)

/-- Left principal block in the split coordinates. -/
def leftWidth (W : DWidth σ) : DWidth ι :=
  (W.lift s.symm.toEmb).res .inl

@[simp] theorem leftWidth_joinWidth (U V) :
    s.leftWidth (s.joinWidth U V) = U := by
  rw [leftWidth, joinWidth_eq, DWidth.lift_symm]
  rfl

@[simp] theorem id_leftWidth (W : DWidth (DSum ι κ)) :
    (id _).leftWidth W = W.res .inl := by
  rw [leftWidth]
  have h := (id (DSum ι κ)).symm_comp
  rw [comp_id] at h
  rw [h, id_toEmb, DWidth.lift_id]

open DFace

variable (f : DFace ι) {p : DFace κ} (hp : p.Point)
include hp

theorem eff_eq_join_left {U V} (he : s.leftWidth U = s.leftWidth V) :
    (s.joinFace f p).eff U = (s.joinFace f p).eff V := by
  have := eff_eq_lift (f.eff_eq_block_left hp he) s.toEmb
  rwa [DWidth.lift_symm', DWidth.lift_symm', ← joinFace_eq] at this

theorem eff_leftWidth (W V) :
    (s.joinFace f p).eff W =
      (s.joinFace f p).eff (s.joinWidth (s.leftWidth W) V) :=
  s.eff_eq_join_left f hp (s.leftWidth_joinWidth ..).symm

theorem eff_le_of_leftWidth {U V}
    (h : f.eff (s.leftWidth U) ≤ f.eff (s.leftWidth V)) :
    (s.joinFace f p).eff U ≤ (s.joinFace f p).eff V := by
  rw [s.eff_leftWidth f hp U 0, s.eff_leftWidth f hp V 0]
  exact s.eff_le_join h le_rfl

theorem cap_leftWidth (W) :
    (s.joinFace f p).cap W = s.scale * (f.cap (s.leftWidth W) * p.b) := by
  rw [cap_congr (s.eff_leftWidth f hp W 0), cap_joinFace, hp.cap]

theorem pd_leftWidth (W) :
    (s.joinFace f p).PD W ↔ f.PD (s.leftWidth W) := by
  rw [pd_congr (s.eff_leftWidth f hp W 0), pd_joinFace, and_iff_left (hp.pd _)]

end DIso
end C05
end OAI.NumberTheory.BSD
