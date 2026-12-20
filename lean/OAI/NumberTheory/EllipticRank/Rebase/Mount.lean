module
public import OAI.NumberTheory.EllipticRank.Rebase.Raw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}
open OAI.NumberTheory.RankCircuits.HX.Obj
variable {X Y Z W : C.Obj} {S : X.Sub} {T : Y.Sub}
variable {p : S.obj ⟶ₕ Z} {q : T.obj ⟶ₕ W}

/-- Push through a tray. -/
def drip (p : S.obj ⟶ₕ Z) (U : X.Sub) :=
  p.image (S.inc.preimage U)

@[legal] theorem legal_drip : Legal (@drip G kx C) := by unfold drip; legal

theorem drip_mono (p : S.obj ⟶ₕ Z) : Monotone (drip p) :=
  fun _ _ h => p.image_mono (S.inc.preimage_mono h)

namespace Mounts
variable {f : X ⟶ₕ Y} {g : Z ⟶ₕ W}

theorem moves (h : Mounts f g p q) : f.image S ≤ T := h.choose

theorem lift (h : Mounts f g p q) {s} (x : S.obj.El s) :
    ∃ y, T.inc y = f (S.inc x) ∧ q y = g (p x) := by
  refine ⟨_, Hom.inc_subMap f S T h.choose x, ?_⟩
  simpa using Hom.congr h.choose_spec x

theorem of_lift (h : ∀ x : S.obj.El ⊤, ∃ y, T.inc y = f (S.inc x) ∧ q y = g (p x)) :
    Mounts f g p q := by
  have h' : f.image S ≤ T := by
    rw [Hom.image_le, ← leAt_top]
    intro x hx
    obtain ⟨y,e,_⟩ := h (S.inObj x hx)
    rw [Sub.inc_inObj] at e
    rw [Hom.mem_preimage, ← e]
    exact T.inc_mem _
  refine ⟨h', ?_⟩
  ext x
  obtain ⟨y,e,k⟩ := h x
  rw [Hom.comp_apply, Hom.comp_apply, ← k]
  exact congrArg _ (T.inc_injective (by simp [e]))

theorem drip_le (h : Mounts f g p q) {U V} (e : f.image U ≤ V) :
    g.image (drip p U) ≤ drip q V := by
  rw [Hom.image_le]
  intro _ x hx
  obtain ⟨x,hx1,rfl⟩ := Hom.mem_image.mp hx
  obtain ⟨y,a,b⟩ := h.lift x
  rw [Hom.mem_preimage, ← b]
  apply q.mem_image_of_mem
  rw [Hom.mem_preimage,a]
  exact e (f.mem_image_of_mem (Hom.mem_preimage.mp hx1))

end Mounts

variable [C.Rolls]

/-- Quotient to model a length-B bar when starting from length 2B. -/
structure Wrap (p : S.obj ⟶ₕ Z) (B : G.R) : Prop where
  onto : p.Surjective
  swells : X.rollIm B ≤ S
  ker : p.ker = S.obj.rollIm B

namespace Wrap
variable {B m k : G.R} (w : Wrap p B)
variable {U : X.Sub}
include w

theorem ker_slice (h : X.Free (2*B) k) (u : U.Free (2*B) m) :
    S.inc.preimage U ⊓ p.ker = (S.inc.preimage U).roll B := by
  rw [w.ker]
  apply le_antisymm _ (le_inf (Sub.roll_le_self ..) (Sub.roll_le_rollIm ..))
  intro s x hx
  obtain ⟨xu,xi⟩ := Sub.mem_inf.mp hx
  obtain ⟨y,rfl⟩ := mem_rollIm.mp xi
  rw [Hom.mem_preimage, Hom.apply_roll] at xu
  obtain ⟨x,xu,e⟩ := Sub.mem_roll.mp (show (S.inc y).roll B ∈ₕ U.roll B by
    rw [← u.inf_rollIm h]
    exact Sub.mem_inf.mpr ⟨xu,mem_rollIm.mpr ⟨_,rfl⟩⟩)
  have d : x - S.inc y ∈ₕ S := by
    apply w.swells
    rw [h.im, show 2*B-B=B by ring, mem_rollKer]
    simp [e]
  have xs : x ∈ₕ S := by simpa using S.add_mem d (S.inc_mem y)
  refine Sub.mem_roll.mpr ⟨S.inObj x xs, by simpa, S.inc_injective (by simpa)⟩

theorem free_drip (h : X.Free (2*B) k) (u : U.Free (2*B) m) :
    (drip p U).Free B m := by
  let D := S.inc.preimage U
  have b : 0 ≤ B := by linarith [h.nonneg]
  have d {t} (t0 : 0 ≤ t) (tb : t ≤ B) : D.depth t = t*m := by
    have i : X.rollKer t ≤ S := by
      rw [h.ker]
      exact le_trans (Sub.roll_anti _ (by linarith)) w.swells
    have g : (S.inc.image D).depth t = U.depth t := by
      unfold D
      rw [Hom.image_preimage, Sub.inc_range, Sub.depth_ker, Sub.depth_ker]
      rw [inf_comm S U, inf_assoc, inf_eq_right.mpr i]
    rw [u.depth, max_eq_left t0, min_eq_left (by linarith),
      Sub.depth, ← Hom.image_roll, S.inc_injective.dim_image, S.inc_injective.dim_image] at g
    exact g

  apply Sub.free_of_interval b
  intro t t0 tb
  have i : D.roll t ⊓ p.ker = D.roll B :=
    le_antisymm ((inf_le_inf_right _ (Sub.roll_le_self ..)).trans (w.ker_slice h u).le)
      (le_inf (Sub.roll_anti D tb) ((w.ker_slice h u).ge.trans inf_le_right))
  change ((p.image D).roll t).dim = _
  rw [Sub.dim_roll_image, Sub.leak, i]
  have := d t0 tb; have := d b le_rfl
  unfold Sub.depth at *
  linarith

end Wrap

theorem wrap_crop {B : G.R} (b : 0 ≤ B) (X : C.Obj) : Wrap (X.cropProj (B/2) B) B :=
  ⟨Sub.proj_surjective _, Sub.roll_anti _ (by linarith), Sub.proj_ker _⟩

end OAI.NumberTheory.RankCircuits.Square
