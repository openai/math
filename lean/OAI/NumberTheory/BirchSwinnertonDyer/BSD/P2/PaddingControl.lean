module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistControl


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Seam

instance : Apart Seam where
  apart p q := ∀ z, p z = 0 ∨ q z = 0
  symm _ _ h z := (h z).symm
  zero_left _ _ := .inl rfl

lemma apart_def (p q : Seam) : apart p q ↔ ∀ z, p z = 0 ∨ q z = 0 := .rfl

instance : SeamFlip Seam where
  rev := {
    toFun := transpose
    map_zero' := by ext; simp only [toProfile_transpose, Profile.transpose_apply,
      toProfile_zero, Profile.zero_apply, mul_zero]
    map_add' p q := by
      ext
      simp only [toProfile_transpose, toProfile_add, Profile.transpose_apply,
        Profile.add_apply, mul_add]
    monotone' := by
      intro p q h z
      change p.transpose z ≤ q.transpose z
      simp only [toProfile_transpose, Profile.transpose_apply]
      exact mul_le_mul_of_nonneg_left (h _) (inv_nonneg.mpr z.R_pos.le)
  }
  rev_rev := transpose_transpose

lemma rev_eq (p : Seam) : rev p = p.transpose := rfl
@[simp] lemma toProfile_rev (p : Seam) : (rev p).toProfile = p.toProfile.transpose := rfl

lemma apart_rev {p q : Seam} (h : apart p q) : apart (rev p) (rev q) := by
  intro z
  rcases h z⁻¹ with h | h
  · left
    rw [toProfile_rev, Profile.transpose_apply, h, mul_zero]
  · right
    rw [toProfile_rev, Profile.transpose_apply, h, mul_zero]

end Seam

variable {I J : Type} {u : I → ℝ} {v : J → ℝ}
  {p q : I → Seam} {a b : ℝ}

namespace Seam

/-- Common decay bound; the level condition is separate. -/
structure CtrlDecay (u : I → ℝ) (p : I → Seam) (a : ℝ) : Prop where
  decay (i : I) : (p i).HasDecay a
  norm (k : ℕ) : ExpLin u (fun i => (p i).decayNorm a k)

lemma expLin_norm_of_le {k : ℕ} {g : I → ℝ} (hg : ExpLin u g)
    (h : ∀ i, (p i).decayNorm a k ≤ g i) :
    ExpLin u (fun i => (p i).decayNorm a k) := by
  apply hg.of_le'
  intro i
  rw [abs_of_nonneg ((p i).decayNorm_nonneg a k)]
  exact h i

namespace CtrlDecay

lemma mono (hp : CtrlDecay u p a) (h : b ≤ a) : CtrlDecay u p b where
  decay i := (hp.decay i).mono h
  norm k := expLin_norm_of_le (hp.norm k) (fun i => (hp.decay i).norm_mono h k)

lemma const (u : I → ℝ) {p : Seam} (hp : p.HasDecay a) :
    CtrlDecay u (fun _ => p) a where
  decay _ := hp
  norm _ := ExpLin.const _ _

lemma add (hp : CtrlDecay u p a) (hq : CtrlDecay u q a) :
    CtrlDecay u (fun i => p i + q i) a where
  decay i := (hp.decay i).add (hq.decay i)
  norm k := expLin_norm_of_le ((hp.norm k).add (hq.norm k))
    (fun i => (hp.decay i).norm_add (hq.decay i) k)

lemma sub (hp : CtrlDecay u p a) (hq : CtrlDecay u q a) :
    CtrlDecay u (fun i => p i - q i) a where
  decay i := (hp.decay i).sub (hq.decay i)
  norm k := expLin_norm_of_le ((hp.norm k).add (hq.norm k))
    (fun i => (hp.decay i).norm_sub (hq.decay i) k)

lemma neg (hp : CtrlDecay u p a) :
    CtrlDecay u (fun i => -p i) a where
  decay i := (hp.decay i).neg
  norm k := expLin_norm_of_le (hp.norm k)
    (fun i => (hp.decay i).norm_neg k)

lemma transpose (hp : CtrlDecay u p a) :
    CtrlDecay u (fun i => (p i).transpose) a where
  decay i := (hp.decay i).transpose
  norm k := expLin_norm_of_le (hp.norm k)
    (fun i => (hp.decay i).norm_transpose k)

lemma smul (hp : CtrlDecay u p a) {c : I → ℝ} (hc : ExpLin u c) :
    CtrlDecay u (fun i => c i • p i) a where
  decay i := (hp.decay i).smul (c i)
  norm k := expLin_norm_of_le (hc.abs.mul (hp.norm k))
    (fun i => (hp.decay i).norm_smul (c i) k)

lemma U (hp : CtrlDecay u p a) {z : I → TimeAxis} (hz : Lin u (fun i => (z i).t)) :
    CtrlDecay u (fun i => (p i).U (z i)) a where
  decay i := (hp.decay i).U (z i)
  norm k := expLin_norm_of_le ((hz.abs.const_mul |a|).exp.mul (hp.norm k))
    (fun i => (hp.decay i).norm_U (z i) k)

lemma left (hp : CtrlDecay u p a) {z : I → TimeAxis} (hz : Lin u (fun i => (z i).t)) :
    CtrlDecay u (fun i => (p i).left (z i)) a where
  decay i := (hp.decay i).left (z i)
  norm k := expLin_norm_of_le ((hz.div_const 2).exp.mul
    ((hz.abs.const_mul |a|).exp.mul (hp.norm k)))
    (fun i => (hp.decay i).norm_left (z i) k)

lemma right (hp : CtrlDecay u p a) {z : I → TimeAxis} (hz : Lin u (fun i => (z i).t)) :
    CtrlDecay u (fun i => (p i).right (z i)) a where
  decay i := (hp.decay i).right (z i)
  norm k := expLin_norm_of_le ((hz.div_const 2).exp.mul
    ((hz.abs.const_mul |a|).exp.mul (hp.norm k)))
    (fun i => (hp.decay i).norm_right (z i) k)

lemma reindex (hp : CtrlDecay u p a) (r : J → I) (hr : Lin v (u ∘ r)) :
    CtrlDecay v (fun j => p (r j)) a where
  decay _ := hp.decay _
  norm k := ((hp.norm k).comp r).mono hr

lemma ite (hp : CtrlDecay u p a) (hq : CtrlDecay u q a)
    (t : I → Prop) [DecidablePred t] :
    CtrlDecay u (fun i => if t i then p i else q i) a where
  decay i := by split; exact hp.decay i; exact hq.decay i
  norm k := (ExpLin.ite t (hp.norm k) (hq.norm k)).congr (fun _ => by split <;> rfl)

end CtrlDecay

instance : Controls Seam where
  controlled u p :=
    (∃ F, ∀ i, (p i).AtLevel F) ∧ ∃ a > 1 / 2, CtrlDecay u p a
  const u p := by
    obtain ⟨F, hF⟩ := p.level
    obtain ⟨_, ha, hp⟩ := p.smooth
    exact ⟨⟨F, fun _ => hF⟩, _, ha, .const u hp⟩
  add := by
    rintro _ _ _ _ ⟨⟨F, hF⟩, _, ha, hp⟩ ⟨⟨K, hK⟩, _, hb, hq⟩
    exact ⟨⟨F ⊔ K, fun i => ((hF i).mono le_sup_left).add ((hK i).mono le_sup_right)⟩, _,
      lt_min ha hb, (hp.mono (min_le_left ..)).add (hq.mono (min_le_right ..))⟩
  neg := by
    rintro _ _ _ ⟨⟨F, hF⟩, _, ha, hp⟩
    exact ⟨⟨F, fun i => (hF i).neg⟩, _, ha, hp.neg⟩
  ite := by
    rintro _ _ _ _ t _ ⟨⟨F, hF⟩, _, ha, hp⟩ ⟨⟨K, hK⟩, _, hb, hq⟩
    refine ⟨⟨F ⊔ K, fun i => ?_⟩, _,
      lt_min ha hb, (hp.mono (min_le_left ..)).ite (hq.mono (min_le_right ..)) t⟩
    dsimp only
    split
    · exact (hF i).mono le_sup_left
    · exact (hK i).mono le_sup_right
  reindex := by
    rintro _ _ _ _ _ r hr ⟨⟨F, hF⟩, _, ha, hp⟩
    exact ⟨⟨F, fun _ => hF _⟩, _, ha, hp.reindex r hr⟩

lemma controlled_iff :
    Controlled u p ↔ (∃ F, ∀ i, (p i).AtLevel F) ∧ ∃ a > 1 / 2, CtrlDecay u p a := .rfl

end Seam

namespace Controlled

lemma seam_level (hp : Controlled u p) : ∃ F, ∀ i, (p i).AtLevel F := hp.1

lemma seam_decay (hp : Controlled u p) : ∃ a > 1 / 2, Seam.CtrlDecay u p a := hp.2

lemma seam_decay_of_le (hp : Controlled u p) (ha : a ≤ 1 / 2) : Seam.CtrlDecay u p a := by
  obtain ⟨_, hb, h⟩ := hp.seam_decay
  exact h.mono (ha.trans hb.le)

lemma seam_transpose (hp : Controlled u p) :
    Controlled u (fun i => (p i).transpose) := by
  obtain ⟨⟨F, hF⟩, _, ha, hp⟩ := hp
  exact ⟨⟨F, fun i => (hF i).transpose⟩, _, ha, hp.transpose⟩

lemma seam_smul (hp : Controlled u p) {c : I → ℝ} (hc : ExpLin u c) :
    Controlled u (fun i => c i • p i) := by
  obtain ⟨⟨F, hF⟩, _, ha, hp⟩ := hp
  exact ⟨⟨F, fun i => (hF i).smul (c i)⟩, _, ha, hp.smul hc⟩

lemma seam_U (hp : Controlled u p) {z : I → TimeAxis} (hz : Lin u (fun i => (z i).t)) :
    Controlled u (fun i => (p i).U (z i)) := by
  obtain ⟨⟨F, hF⟩, _, ha, hp⟩ := hp
  exact ⟨⟨F, fun i => (hF i).U (z i)⟩, _, ha, hp.U hz⟩

lemma seam_left (hp : Controlled u p) {z : I → TimeAxis} (hz : Lin u (fun i => (z i).t)) :
    Controlled u (fun i => (p i).left (z i)) := by
  obtain ⟨⟨F, hF⟩, _, ha, hp⟩ := hp
  exact ⟨⟨F, fun i => (hF i).left (z i)⟩, _, ha, hp.left hz⟩

lemma seam_right (hp : Controlled u p) {z : I → TimeAxis} (hz : Lin u (fun i => (z i).t)) :
    Controlled u (fun i => (p i).right (z i)) := by
  obtain ⟨⟨F, hF⟩, _, ha, hp⟩ := hp
  exact ⟨⟨F, fun i => (hF i).right (z i)⟩, _, ha, hp.right hz⟩

end Controlled

namespace Seam

instance : ControlsFlip Seam where
  rev_control := Controlled.seam_transpose

instance : ControlsSMul Seam where
  smul_control hc hp := hp.seam_smul hc

/-- Compact support within the linear budget. Independent of smooth control. -/
def Short (u : I → ℝ) (p : I → Seam) : Prop :=
  ∃ L, Lin u L ∧ ∀ i z, p i z ≠ 0 → |z.t| ≤ L i

namespace Short

lemma compact (hp : Short u p) (i : I) : (p i).Compact := by
  obtain ⟨_, _, h⟩ := hp
  exact ⟨_, h i⟩

lemma const (u : I → ℝ) {p : Seam} (hp : p.Compact) : Short u (fun _ => p) := by
  obtain ⟨L, h⟩ := hp
  exact ⟨_, Lin.const u L, fun _ => h⟩

lemma zero : Short u (fun _ => 0) :=
  .const _ ⟨0, by simp⟩

lemma reindex (hp : Short u p) (r : J → I) (hr : Lin v (u ∘ r)) :
    Short v (fun j => p (r j)) := by
  obtain ⟨_, hL, h⟩ := hp
  exact ⟨_, (hL.comp r).mono hr, fun _ => h _⟩

lemma of_support (hp : Short u p) (h : ∀ i z, p i z = 0 → q i z = 0) : Short u q := by
  obtain ⟨_, hL, hp⟩ := hp
  exact ⟨_, hL, fun i z hz => hp i z (mt (h i z) hz)⟩

lemma of_support₂ {r : I → Seam} (hp : Short u p) (hq : Short u q)
    (h : ∀ i z, p i z = 0 → q i z = 0 → r i z = 0) : Short u r := by
  obtain ⟨_, hL, hp⟩ := hp
  obtain ⟨_, hM, hq⟩ := hq
  refine ⟨_, hL.max hM, fun i z hz => ?_⟩
  by_cases h' : p i z = 0
  · exact (hq i z (mt (h i z h') hz)).trans (le_max_right ..)
  · exact (hp i z h').trans (le_max_left ..)

lemma add (hp : Short u p) (hq : Short u q) : Short u (fun i => p i + q i) :=
  hp.of_support₂ hq (by simp +contextual)

lemma sub (hp : Short u p) (hq : Short u q) : Short u (fun i => p i - q i) :=
  hp.of_support₂ hq (by simp +contextual)

lemma neg (hp : Short u p) : Short u (fun i => -p i) :=
  hp.of_support (by simp)

lemma smul (hp : Short u p) (c : I → ℝ) : Short u (fun i => c i • p i) :=
  hp.of_support (by simp +contextual)

lemma transpose (hp : Short u p) : Short u (fun i => (p i).transpose) := by
  obtain ⟨_, hL, hp⟩ := hp
  refine ⟨_, hL, fun i z hz => ?_⟩
  have : p i z⁻¹ ≠ 0 := fun h => hz (by simp [h])
  simpa using hp i z⁻¹ this

lemma rev (hp : Short u p) : Short u (fun i => rev (p i)) := hp.transpose

lemma left (hp : Short u p) {z : I → TimeAxis} (hz : Lin u (fun i => (z i).t)) :
    Short u (fun i => (p i).left (z i)) := by
  obtain ⟨_, hL, hp⟩ := hp
  refine ⟨_, hL.add hz.abs, fun i x hx => ?_⟩
  refine le_trans ?_ (add_le_add (hp i ((z i)⁻¹ * x) hx) le_rfl)
  simpa [add_comm, sub_eq_add_neg] using abs_add_le (x.t - (z i).t) (z i).t

lemma right (hp : Short u p) {z : I → TimeAxis} (hz : Lin u (fun i => (z i).t)) :
    Short u (fun i => (p i).right (z i)) := by
  obtain ⟨_, hL, hp⟩ := hp
  refine ⟨_, hL.add hz.abs, fun i x hx => ?_⟩
  refine le_trans ?_ (add_le_add (hp i (x * (z i)⁻¹) hx) le_rfl)
  simpa [sub_eq_add_neg] using abs_add_le (x.t - (z i).t) (z i).t

lemma U (hp : Short u p) {z : I → TimeAxis} (hz : Lin u (fun i => (z i).t)) :
    Short u (fun i => (p i).U (z i)) :=
  (hp.right hz).smul (fun i => Real.exp (-(z i).t / 2))

lemma ctrlDecay_all (hs : Short u p) (hp : CtrlDecay u p a) (b : ℝ) : CtrlDecay u p b := by
  obtain ⟨L, hl, hs⟩ := hs
  let M (i : I) := Real.exp (|b - a| * L i)
  have hM (i) : 0 ≤ M i := Real.exp_nonneg _
  have hw (i : I) (g : GQ) (x : ℝ) (hx : (p i).signal g x ≠ 0) :
      Real.exp ((b - a) * |x|) ≤ M i := by
    have := hs i ⟨x, g⟩ (right_ne_zero_of_mul hx)
    exact Real.exp_le_exp.mpr
      (mul_le_mul (le_abs_self _) this (abs_nonneg _) (abs_nonneg _))
  exact {
    decay i := (hp.decay i).decay.weight (hM i) (hw i)
    norm k := expLin_norm_of_le ((hl.const_mul |b - a|).exp.mul (hp.norm k))
      (fun i => (hp.decay i).decay.norm_weight (hM i) (hw i) k)
  }

lemma ctrlDecay (hs : Short u p) (hp : Controlled u p) (b : ℝ) : CtrlDecay u p b :=
  hs.ctrlDecay_all (hp.seam_decay_of_le le_rfl) b

lemma controlled (hs : Short u p) (hl : ∃ F, ∀ i, (p i).AtLevel F)
    (hp : CtrlDecay u p a) : Controlled u p :=
  ⟨hl, 1, by norm_num, hs.ctrlDecay_all hp 1⟩

end Short

end Seam

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
