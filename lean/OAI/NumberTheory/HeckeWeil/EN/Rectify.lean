module
public import OAI.NumberTheory.HeckeWeil.EN.EmClosure

/-!
# Rectification by metric projection

For a self-emitting target we repair any single reading, with distance
bounded by the displacement. There is no lower cap assumption.

Idea. Add an independent third factor in the same target state. The
enlarged variational problem still has the same minimum, by spectator
projection. A shear into one target now produces a second minimizer, thus
acts trivially there.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

open OAI.NumberTheory.Transcendence.Schanuel.CAT

/-- Hold the right factor at a fixed value. -/
abbrev face (A : Reg s) (y : G B) : Set (G (A ×ₑ B)) :=
  Set.range (fun x => x ⊗ₑ y)

lemma face_proj (x : G (A ×ₑ B)) (y : G B) :
    ∃ w, Projects (face A y) x (w ⊗ₑ y) := by
  have cv : Geoconvex (face A y) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t
    rw [chord_tensor, chord_same]
    exact ⟨_, rfl⟩
  have is : Isometry (fun a : G A => a ⊗ₑ y) :=
    Isometry.of_dist_eq (fun _ _ => dist_tensor_left ..)
  have h := cv.projects is.isClosedEmbedding.isClosed_range.isComplete ⟨_, 0, rfl⟩ x
  obtain ⟨w, e⟩ := h.mem
  dsimp only at e
  exact ⟨w, e.symm ▸ h⟩

variable [ProjLaw G]

lemma face_proj_spectator {x : G (A ×ₑ B)} {y : G B} {w}
    (h : Projects (face A y) x (w ⊗ₑ y)) (z : G C) :
    Projects (face _ y) ((Gate.last _ _ _).act (x ⊗ₑ z)) ((w ⊗ₑ z) ⊗ₑ y) := by
  obtain ⟨u, hu⟩ := face_proj ((Gate.last _ _ _).act (x ⊗ₑ z)) y
  suffices (w ⊗ₑ z) ⊗ₑ y = u ⊗ₑ y by rwa [this]
  refine hu.unique ⟨_, rfl⟩ ?_
  rw [← Gate.act_last, Gate.dist_act, dist_tensor_left, Gate.dist_act_eq, Gate.symm_last]
  apply le_trans _ (dist_split_fst ..)
  rw [split_tensor, split_last]
  exact h.dist_le ⟨_, rfl⟩

lemma rectify_any (x : G A) (f : Value A B) (y : G B)
    (hy : Emit y (Value.id _) y) :
    ∃ w : G A, Emit w f y ∧ dist w x ≤ disp x f y := by
  let S := Gate.shear f
  obtain ⟨w, h⟩ := face_proj (S.act (x ⊗ₑ y)) y
  refine ⟨w, ?_, ?_⟩
  case refine_2 =>
    have d := h.sq_le (show x ⊗ₑ y ∈ _ from ⟨_, rfl⟩)
    rw [dist_tensor_left, dist_comm _ (x ⊗ₑ y)] at d
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) d) dist_nonneg
  -- In order A B₁ B₂: T adds f(a) − b₁ to b₂. It fixes x lifted
  -- with shear into B₁; it acts on w lifted without shear just like
  -- shear into B₂. Thus the sheared point is still optimal, with B₂
  -- the spectator. (We use L to go between this order and A B₂ B₁,
  -- the latter appropriate for the minimization problem.)
  apply (tensor_inj _ _ y y).mp ?_ |>.1
  refine (face_proj_spectator h y).unique ⟨_, rfl⟩ ?_
  let L := Gate.last A B B
  let T := Gate.shear ((f ∘ₑ Value.fst A B) - Value.snd A B)
  have hm (a : G A) : Emit (a ⊗ₑ y) (-(Value.snd A B)) y := (hy.snd a).neg
  have fix : Emit (S.act (x ⊗ₑ y)) ((f ∘ₑ Value.fst A B) - Value.snd A B) y := by
    rw [emit_act_iff, show ((f ∘ₑ Value.fst A B) - Value.snd A B) ∘ₑ S.val =
      -(Value.snd A B) by funext; simp [S]]
    exact hm x
  have mov : T.act ((w ⊗ₑ y) ⊗ₑ y) = L.act (S.act (w ⊗ₑ y) ⊗ₑ y) := by
    have e : T =
        (((Gate.shear (-(Value.snd A B))).trans L).trans (S.prod (.refl _))).trans L := by
      apply Gate.ext; intro i p
      ext <;> simp [S, T, L, Gate.last]
      abel
    rw [e, Gate.act_trans, Gate.act_trans, Gate.act_trans, hm w]
    simp [L]
  rw [Gate.dist_act_eq, Gate.symm_last, Gate.dist_act_eq, Gate.symm_last,
    Gate.act_last, ← mov]
  exact le_of_eq (by nth_rw 1 [← show T.act _ = _ from fix]; rw [Gate.dist_act])

lemma rectify (x : G A) (f : Value A B) (y : Em G B) :
    ∃ w : G A, Emit w f y.val ∧ dist w x ≤ disp x f y.val :=
  rectify_any x f y.val (member_self y.mem)

lemma lower_rectify (x : G A) (a : ℝ) :
    ∃ w : G A, Lower w a ∧ dist w x ≤ disp x (Value.id A) (anchor a) :=
  rectify_any x _ _ (emit_anchor _ le_rfl)

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
