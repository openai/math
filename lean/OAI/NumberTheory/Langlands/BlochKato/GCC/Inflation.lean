module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Label
public import OAI.NumberTheory.Langlands.ParamInd

/-! # Inflation from normalized compact group to curve group -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

variable {E : Type} [Field E] [NumberField E] {d : ClosureHom ℚ E}

namespace Cover

variable (c : Cover K G)

def proj (e : ClosureHom ℚ F) : ZF K e →ₜ* KF G e :=
  (c.map e).comp (.snd ..)

lemma proj_surjective (e : ClosureHom ℚ F) : Function.Surjective (c.proj e) := by
  intro y
  obtain ⟨x, rfl⟩ := c.map_surj e y
  exact ⟨(1, x), rfl⟩

variable (a : MotionArc G e d)

def upperArc : MotionArc K e d where
  f := a.f
  k := (c.surj a.k).choose
  eq := by rw [← c.gal, (c.surj _).choose_spec]; exact a.eq

omit [NumberField F] [NumberField E] in
private lemma upper_k : c.π (c.upperArc a).k = a.k := (c.surj _).choose_spec

private lemma upper_comm (x : ZF K d) :
    c.proj e ((c.upperArc a).map x) = a.mapK (c.proj d x) := by
  apply Subtype.ext
  simp [proj, upper_k]

lemma proj_res (Y : Param (KF G e)) :
    (Y.comp a.mapK).comp (c.proj d) = (Y.comp (c.proj e)).comp (c.upperArc a).map := by
  ext x
  simp [upper_comm]

lemma proj_ind (Y : Param (KF G d)) :
    (Y.ind a.mapK).comp (c.proj e) = (Y.comp (c.proj d)).ind (c.upperArc a).map := by
  refine Y.ind_restrict ⟨a.mapK_isOpenEmbedding, inferInstance⟩
    ⟨(c.upperArc a).map_isOpenEmbedding, inferInstance⟩ 1 ?_ ?_ ?_
  · simp [upper_comm]
  · intro z
    obtain ⟨x, rfl⟩ := c.proj_surjective e z
    exact ⟨x, 1, by simp⟩
  · intro t h H
    have H' : c.π t.2 = a.k * h * a.k⁻¹ :=
      by simpa [proj] using congrArg Subtype.val (show c.proj e t = a.mapK h by simpa using H)
    let z : K := (c.upperArc a).k⁻¹ * t.2 * (c.upperArc a).k
    have hz : c.π z = h := by simp [z, mul_assoc, upper_k, H']
    have : z ∈ KF K d := by rw [← c.mem_iff, hz]; exact h.property
    refine ⟨(t.1, ⟨z, this⟩), Prod.ext rfl (Subtype.ext ?_), Subtype.ext hz⟩
    simp [z, mul_assoc]

end Cover

lemma arcK_good (a : MotionArc G e d) : Param.GoodInd a.mapK :=
  ⟨a.mapK_isOpenEmbedding, inferInstance⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC
