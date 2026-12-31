module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.RoomAction

/-!
# Lifting scope invariance to room isometries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W] {R : Scope L W}
variable [RoomAPI] (h : R.Valid)
variable {G : Type} [Group G] [MulAction G W] (i : R.Invariant G) (g : G)

include h

lemma Valid.pt_dense : DenseRange R.pt :=
  h.fm.dense_pt.mono (Set.image_subset_range ..)

include i

private lemma gap_pt {u v} (hu : R.Sees u) (hv : R.Sees v) :
    gap (R.pt (g • u)) (R.pt (g • v)) = gap (R.pt u) (R.pt v) := by
  rw [h.gap_pt (i.sees_smul g hu) (i.sees_smul g hv), h.gap_pt hu hv,
    gapAt, gapAt, ← i.smul_inf, i.height_smul g hu, i.height_smul g (h.sees_inf hu hv)]

lemma Invariant.shift_pt {v} (hv : R.Sees v) {t} (ht : 0 ≤ t) :
    R.pt (g • R.slide v t) = shift (R.pt (g • v)) t := by
  rw [← h.fm.pt_slide (i.sees_smul g hv) ht]
  exact (h.pt_eq_iff (i.sees_smul g (h.sees_slide hv ht))
    (h.sees_slide (i.sees_smul g hv) ht)).mpr (i.smul_slide g hv ht)

open MeasureTheory in
private lemma int {u v} (hu : R.Sees u) (hv : R.Sees v) :
    ∫ t in Set.Ici (0:ℝ), gap (R.pt (g • u)) (shift (R.pt (g • v)) t) =
    ∫ t in Set.Ici (0:ℝ), gap (R.pt u) (shift (R.pt v) t) := by
  apply setIntegral_congr_fun measurableSet_Ici
  intro t ht
  dsimp
  rw [← i.shift_pt h g hv ht, gap_pt h i g hu (h.sees_slide hv ht), h.fm.pt_slide hv ht]

lemma Invariant.pt_base (t) : R.pt (g • R.base t) = R.pt (R.base t) :=
  (h.pt_eq_iff (i.sees_smul g (h.sees_base _)) (h.sees_base _)).mpr (i.smul_base g t)

private lemma exists_alt (u) : ∃ v, R.Sees v ∧ R.pt v = R.pt u ∧ R.pt (g • v) = R.pt (g • u) := by
  by_cases hu : R.Sees u
  · exact ⟨u,hu,rfl,rfl⟩
  · have hs : ¬ R.Sees (g • u) := fun hs => hu (by simpa using i.sees_smul g⁻¹ hs)
    exact ⟨_,h.sees_base 0, by rw [h.fm.pt_base,h.fm.pt_else hu,shift_zero],
      by rw [i.pt_base h, h.fm.pt_base, h.fm.pt_else hs, shift_zero]⟩

private lemma dist_pt (u v) :
    dist (R.pt (g • u)) (R.pt (g • v)) = dist (R.pt u) (R.pt v) := by
  obtain ⟨a,ha,ea,ga⟩ := exists_alt h i g u
  obtain ⟨b,hb,eb,gb⟩ := exists_alt h i g v
  rw [← ga, ← gb, ← ea, ← eb, dist_eq_d₂, dist_eq_d₂, d₂, d₂,
    int h i g ha hb, int h i g hb ha]

private lemma exists_iso : ∃ f : R.Room → R.Room, Isometry f ∧
    ∀ u, f (R.pt u) = R.pt (g • u) := by
  have d : Dense (Set.range R.pt) := h.pt_dense
  choose z ez using fun p : Set.range R.pt => p.property
  let f p := R.pt (g • z p)
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [show dist x y = dist x.val y.val from rfl]
    simp only [f, dist_pt h i, ez]
  have e (u) : d.extend f (R.pt u) = R.pt (g • u) := by
    let p : Set.range R.pt := ⟨_,u,rfl⟩
    rw [show R.pt u = p.val by rfl, d.extend_eq iso.continuous p]
    apply dist_eq_zero.mp
    simp [f, dist_pt h i, ez, p]
  refine ⟨_, Isometry.of_dist_eq ?_, e⟩
  have c := (d.uniformContinuous_extend iso.uniformContinuous).continuous
  exact isClosed_property2 h.pt_dense (isClosed_eq
    ((c.comp continuous_fst).dist (c.comp continuous_snd)) (continuous_fst.dist continuous_snd))
      (fun _ _ => by rw [e, e, dist_pt h i])

private lemma exists_action : ∃ a, R.Induces G a := by
  choose f iso e using exists_iso h i
  let a : MulAction G R.Room := {
    smul := f
    one_smul := isClosed_property h.pt_dense (isClosed_eq (iso _).continuous continuous_id)
      (fun _ => by change f _ _ = _; rw [e,one_smul])
    mul_smul g k := isClosed_property h.pt_dense (isClosed_eq (iso _).continuous
      ((iso g).continuous.comp (iso k).continuous)) (fun _ => by
        change f _ _ = f g (f k _); rw [e,e,e,mul_smul])
  }
  refine ⟨a,e,fun g => ?_,fun g => (iso g).dist_eq⟩
  change f g 0 = 0
  simpa [i.pt_base h,h.fm.pt_base] using e g (R.base 0)

lemma Invariant.induces : R.Induces G (R.liftAction G) := by
  rw [liftAction, dite_eq_left (exists_action h i)]
  exact (exists_action h i).choose_spec

omit h i

lemma actionAPI_of_roomAPI : ActionAPI where
  induced h _ := fun i => Invariant.induces h i

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
