module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Curtain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Below

/-!
# Matching K for all decreases

Although scalar reconstruction requires recognizing K only on green
twists, we now record the resulting identity everywhere. This is central
to extending Sat and to recovering modes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Track.Screen
open P2 SharedCat Log
open scoped Cut

variable {p : Nat.Primes} {I : Type} [Finite I] {C : Type*} [Category* C] [Abelian C]
variable [Length C]
variable (F : Screen p I C) [F.Valid]

private lemma passive {D E : Root I} (le : D ≤ E) (a : Cut (Plain I))
    (e : E - (sprout a).val = D) : Mono (F.inc le) := by
  subst D
  exact F.mono_plain E a

private lemma move_gap {D} {U T : Plain I} (l : D ≤ zoom p U) (i : U ≤ T) (r : Pole) :
    Mono (F.inc ((hang_le r U T).mpr i)) ∧
    (F.K (hang r U) (gap l)).push (F.inc ((hang_le ..).mpr i)) =
      F.K (hang r T) (gap (l.trans (map_rel _ i))) := by
  let a : Cut (Plain I) := ⟨T - U, sub_nonneg.mpr i⟩
  have e : hang r T - (sprout a).val = hang r U := by
    rw [hang_sub_sprout]
    exact congrArg (hang r) (sub_sub_cancel T U)
  refine ⟨F.passive _ a e,?_⟩
  rw [F.push_K _ a e]
  congr 1
  apply Subtype.ext
  change zoom p (T - U) + (zoom p U - D) = zoom p T - D
  rw [map_sub]; abel

end BSD.P3.Track.Screen

namespace BSD.P3.Track
open P2 SharedCat Log Refinement
open scoped RootOrder

attribute [local irreducible] QSlot
attribute [local instance 2000] Preorder.smallCategory

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
    (M : Refinement R z c p) (n : ℕ)
    {I : Type} [Finite I] [LinearOrder I]
    (B : AxBlock (Axis z) I)
    {D : Fine p I} {U : Plain I}

local notation "Q" => poolTest R c n B.booth
local notation "V" => film R c p n B.booth

open Subobject
open scoped Cut

attribute [-instance] hasImage_comp_iso

variable {σ : SeatMode p} {Xf : M.Chain} [(Xf n).GoodFrame]
  (h : Xf = (clothAt M σ).level)

local notation "S" => panel M n B σ

private def Match (l : D ≤ zoom p U) : Prop :=
  footprint M n B h l =
    ((S).K (hang R.ref U) (gap l)).fmap Tray.fold

private lemma match_up {T} (l : D ≤ zoom p U) (i : U ≤ T) :
    Match M n B h l ↔ Match M n B h (l.trans (map_rel _ i)) := by
  obtain ⟨m,e⟩ := (S).move_gap l i R.ref
  unfold Match
  rw [← footprint_up M n B h l i, ← e, fmap_push]
  exact (push_injective (Tray.fold.map ((S).inc ((hang_le ..).mpr i)))).eq_iff.symm

private def Matches (D : Fine p I) : Prop :=
  ∀ ⦃U⦄ (l : D ≤ zoom p U), Match M n B h l

private lemma matches_of {l : D ≤ zoom p U} (m : Match M n B h l) :
    Matches M n B h D := by
  intro T k
  obtain ⟨_,i,j⟩ := exists_ge_ge U T
  exact (match_up M n B h k j).mpr ((match_up M n B h l i).mp m)

private lemma matches_green (d : D.Green) : Matches M n B h D := by
  have t := Tight.of_cap R.ref D
  exact matches_of M n B h (l := t.le) (pinhole_green M n B h d (t.green d) t.le)

private lemma matches_square {x y : Cut (Fine p I)} (e : Screen.Seesaw x y)
    (left : Matches M n B h (D + x.val)) (right : Matches M n B h (D + y.val)) :
    Matches M n B h D := by
  have fr := (Xf n).frame_min B
  have sh := (Xf n).isSheaf B
  have c : CartSq (Γ ((Xf n).mat B)) x y := by
    cases e with
    | contact e => exact (fr.cartSq sh e).sections
    | unary i e => exact (sh.cartSq (SlotAcyclic.nonneg (fr.cr i e))).sections
  let H := D + x.val + y.val
  have a : D ≤ D + x.val := le_add_of_nonneg_right x.property
  have b : D ≤ D + y.val := le_add_of_nonneg_right y.property
  have r : D + x.val ≤ H := le_add_of_nonneg_right y.property
  have s : D + y.val ≤ H := add_le_add_left a _
  obtain ⟨U,l⟩ : ∃ U, H ≤ zoom p U := ⟨_, (Tight.of_cap R.ref H).le⟩
  have dx : gap (s.trans l) = gap l + x := by
    apply Subtype.ext; change _ - _ = _ - (_ + _) + _; abel
  have dy : gap (r.trans l) = gap l + y := by
    apply Subtype.ext; change _ - _ = _ - (_ + _) + _; abel
  have d : gap (a.trans (r.trans l)) = gap l + x + y := by
    apply Subtype.ext; change _ - _ = _ - (_ + _) + _ + _; abel
  apply matches_of M n B h (l := a.trans (r.trans l))
  have u := left (r.trans l)
  have v := right (s.trans l)
  unfold Match at u v ⊢
  rw [footprint_square M n B h a b r s l (c.at' rfl rfl rfl ..),u,v]
  erw [← fmap_inf,dy,dx,d,inf_comm,(S).K_meet _ _ e]

/-- Through the pinhole the refined subobject corresponds at measurement
to K, now for **all** refined and ordinary twists. -/
theorem pinhole_image (l : D ≤ zoom p U) :
    imageSubobject ((Q).map (pinhole M n B h l)) =
      ((S).K (hang R.ref U) (gap l)).fmap Tray.fold := by
  suffices m : Matches M n B h D from m l
  exact below D (fun _ => matches_green M n B h)
    (fun _ i _ _ ha => matches_square M n B h (.unary i ha))
    (fun _ _ _ _ _ ij sep => matches_square M n B h (.contact (.separated ij sep)))

/-- Characterization of the new decreases (absolute mode). -/
theorem aperture_image (l : D ≤ zoom p U) :
    imageSubobject ((Q).map (aperture M n B l)) =
      ((panel M n B .absolute).K (hang R.ref U) (gap l)).fmap Tray.fold := by
  rw [aperture_eq,pinhole_image]

theorem curtain_iso_measured (U : Plain I) :
    IsIso ((Q).map (curtain M n B U)) := by
  have top := aperture_image M n B (le_refl (zoom p U))
  erw [show gap (le_refl (zoom p U)) = 0 from Subtype.ext (sub_self _),
    Screen.K_zero,fmap_top,image_eq_top_iff,aperture,Functor.map_comp] at top
  have : Epi ((Q).map (curtain M n B U)) := @epi_of_epi _ _ _ _ _ _ _ top
  exact Balanced.isIso_of_mono_of_epi _

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
