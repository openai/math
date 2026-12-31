module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Away

/-!
# Light: sums over off-place increments

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}

variable {v : Place ℚ} {c : Bool → Pole K}

def drift (p : Film K E A D) (v : Place ℚ) (W : D → Submodule E.R A) (d : D) :=
  ⨆ c, ⨆ (_ : Away v c), W (d + p.cut c)

variable {W U : D → Submodule E.R A}

def Grows (p : Film K E A D) (W : D → Submodule E.R A) : Prop :=
  ∀ ⦃c⦄, 0 ≤ c → ∀ d, W d ≤ W (d + p.cut c)

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma drift_sup :
    p.drift v (fun d => W d ⊔ U d) d = p.drift v W d ⊔ p.drift v U d := by
  simp_rw [drift,iSup_sup_eq]

lemma drift_le (h : ∀ d, W d ≤ U d) : p.drift v W d ≤ p.drift v U d :=
  iSup_mono fun _ => iSup_mono fun _ => h _

lemma le_drift_cut (s : Away v c) : W (d + p.cut c) ≤ p.drift v W d :=
  le_iSup₂_of_le c s le_rfl

lemma le_drift : W d ≤ p.drift v W d :=
  le_iSup₂_of_le 0 Away.zero (by simp)

lemma Grows.move (g : p.Grows W) (s : Away v c) (d) :
    p.drift v W (d + p.cut c) = p.drift v W d := by
  refine le_antisymm (iSup₂_le fun t h => ?_) (iSup₂_le fun t h => ?_)
  · rw [add_assoc,← cut_add]
    exact le_drift_cut (s.add h)
  · refine le_trans ?_ (le_drift_cut h)
    rw [add_right_comm d (p.cut c)]
    exact g s.nonneg _

lemma Grows.drift_mem (g : p.Grows W) {x} (h : x ∈ p.drift v W d) :
    ∃ c, Away v c ∧ x ∈ W (d + p.cut c) := by
  have : Nonempty {c : Bool → Pole K // Away v c} := ⟨⟨0,Away.zero⟩⟩
  rw [drift,iSup_subtype', Submodule.mem_iSup_of_directed] at h
  · obtain ⟨⟨_,s⟩,k⟩ := h
    exact ⟨_,s,k⟩
  · rintro ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨⟨_,hi.add hj⟩, ?_,?_⟩
    · dsimp
      rw [cut_add, ← add_assoc]
      exact g hj.nonneg _
    · dsimp
      rw [add_comm i,cut_add, ← add_assoc]
      exact g hi.nonneg _

lemma Grows.sup (g : p.Grows W) (h : p.Grows U) :
    p.Grows (fun d => W d ⊔ U d) :=
  fun _ t d => sup_le_sup (g t d) (h t d)

lemma Grows.shift (g : p.Grows W) (s : D) : p.Grows (fun d => W (d-s)) := by
  intro c hc d
  dsimp
  rw [add_sub_right_comm]
  exact g hc _

lemma drift_shift (s : D) : p.drift v (fun d => W (d-s)) d = p.drift v W (d-s) := by
  simp_rw [drift, add_sub_right_comm _ _ s]

lemma le_wAway : p.w d ≤ p.wAway v d := le_drift
lemma le_zAway : p.z F d ≤ p.zAway v F d := le_drift

lemma drift_pair : p.drift v (p.pair a b) d = p.duo v a b d := by
  unfold pair
  rw [drift_sup,drift_shift,drift_shift]
  rfl

end

namespace Lit
variable (l : p.Lit R)
include l

lemma grows_w : p.Grows p.w := fun _ => l.grow
lemma grows_z (g : Gentle F) : p.Grows (p.z F) := fun _ => l.z_grow g
lemma grows_pair (a b) : p.Grows (p.pair a b) := (l.grows_w.shift _).sup (l.grows_w.shift _)
lemma grows_joint (g : Gentle F) (a b) : p.Grows (p.joint a b F) :=
  ((l.grows_z g).sup (l.grows_w.shift _)).sup (l.grows_w.shift _)

lemma move_w (s : Away v c) (d) : p.wAway v (d + p.cut c) = p.wAway v d :=
  l.grows_w.move s d

lemma move_z (g : Gentle F) (s : Away v c) (d) :
    p.zAway v F (d + p.cut c) = p.zAway v F d :=
  (l.grows_z g).move s d

lemma zAway_le (g : Gentle F) (v d) : p.zAway v F d ≤ p.wAway v d :=
  drift_le (l.z_le g)

lemma zAway_anti (f : Gentle F) (g : Gentle G) (h : F ≤ G) (v d) :
    p.zAway v G d ≤ p.zAway v F d :=
  drift_le (l.z_anti f g h)

lemma zAway_zero [R.Valid] (v d) : p.zAway v 0 d = p.wAway v d := by
  simp_rw [zAway,l.z_zero]
  rfl

lemma widen_away (v d r) : ∃ c, Away v c ∧ p.Wide r (d + p.cut c) := by
  obtain ⟨t,k⟩ := exists_gt (max 0 (max (r-p.u d) (r-p.v d)))
  obtain ⟨h,x,y⟩ := (max_lt_iff.mp k).imp_right max_lt_iff.mp
  obtain ⟨a,o,w⟩ := fresh_coin (pin_base_nonneg (K := K) (v := v)) h.le
  refine ⟨fun _ => a,fun _ => o,?_⟩
  rw [Wide,cut,← add_assoc,l.u_add_y,l.u_add_x,l.v_add_y,l.v_add_x,w]
  constructor <;> linarith

lemma drift_high (g : p.Grows W) (r : ℝ) {T : Submodule E.R A}
    (h : ∀ c, Away v c → p.Wide r (d + p.cut c) → W (d + p.cut c) ≤ T) :
    p.drift v W d ≤ T := by
  refine iSup₂_le fun c s => ?_
  obtain ⟨j,k,t⟩ := l.widen_away v (d + p.cut c) r
  refine (g k.nonneg _).trans ?_
  rw [add_assoc,← cut_add] at t ⊢
  exact h _ (s.add k) t

lemma guard_away {P : Profile K}
    (p' : Gentle P) (f : Gentle F) (g : Gentle G) (s : Away v c)
    (h : R.catalog.PulseGuard (F,0) (G,0) (P,c) r) (d) :
    p.zAway v P d ≤ p.zAway v F d ⊔ p.zAway v G d := by
  have e := l.move_z p' s (d - p.cut c)
  rw [sub_add_cancel] at e
  rw [e]
  change p.drift v (p.z P) _ ≤ _
  rw [← drift_shift]
  refine l.drift_high ((l.grows_z p').shift _) r (fun j k w => ?_)
  have u := l.guard h f g p' w.1 w.2
  simp only [cut_zero,sub_zero] at u
  exact u.trans (sup_le_sup (le_drift_cut k) (le_drift_cut k))

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
