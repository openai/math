module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Parcel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Kiosk

/-! Closing the lens-map and principal part properties. -/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Album

variable {R : Type} [Ring R] {W : Nominal R} {B : Album W}
variable {M N T T' : Coef} {a : Dye M} {a' : Dye N} {l : Lens T M} {l' : Lens T' N}

variable (o : B.Basic) (s : B.Sky)
include o s

private lemma illuminated (ha : a.Action) {v} (h : l.Good a v)
    (X : Test) {i j} (hi : i ∈ X.face) (hj : j ∈ X.face) (g t) :
    B.At g (B.flash a v l X i j t)
      (B.nomL M X v (W.map ((a (g X.root)).comp (l (g i) (g j))) t)) := by
  unfold flash
  refine s.beam_at o ⟨⟨?_,?_⟩,?_⟩ g t
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have p := ha.locallyConstant.comp_continuous (continuous_apply X.root (A:=fun _ => AbsGal ℚ))
    have q := h.locallyConstant.comp_continuous ((continuous_apply i (A:=fun _ => AbsGal ℚ)).prodMk (continuous_apply j))
    filter_upwards [p.eventually_eq x, q.eventually_eq x] with y e eq
    unfold Function.uncurry at eq
    dsimp at *
    rw [e,eq]
  · intro x y d
    rw [d i hi,d j hj,d _ X.rooted]
  · intro x σ
    ext z
    rw [AddMonoidHom.comp_apply, h.equiv, ←ha.mul,mul_inv_cancel_right]
    rfl

private lemma count_cross (nom : W.Exact) {P : Finset VPlace} (v : ↥P)
    (ha : a.Action) (ha' : a'.Action) (k : l.Good a v) (k' : l'.Good a' v)
    {e : T →+ T'} {f : M →+ N} (hf : a.Maps a' f) (he : l.Maps l' e f)
    (D) (X : Fan)
    (left : ∀ {Y} (m : X ≤ Y) y,
      B.send P a m ((B.curve M Y.test).mkP P _ y) = (B.curve M X.test).mkP P _
        (fun w => (B.switch a (Fan.test_mono m)).loc w (y w)))
    (right : ∀ {Y} (m : X ≤ Y) y,
      B.send P a' m ((B.curve N Y.test).mkP P _ y) = (B.curve N X.test).mkP P _
        (fun w => (B.switch a' (Fan.test_mono m)).loc w (y w)))
    (i j ki kj x) :
    B.mapP P f X (B.score P a v l D X i j ki kj x) =
      B.score P a' v l' D X i j ki kj (B.mapPaper P D e f x) := by
  have d {Y} (m : X ≤ Y) y :
      B.mapP P f X (B.send P a m y) = B.send P a' m (B.mapP P f Y y) := by
    obtain ⟨z,rfl⟩ := Curve.mkP_surj y
    rw [left, o.mapP_mk, o.mapP_mk, right]
    congr 1
    exact funext fun w => congrArg (fun t => t.loc w (z w))
      (o.switch_cross ha ha' (Fan.test_mono m) hf).symm
  have hi : i.val ∈ X.test.face := ki.1 (Fan.vertex i).rooted
  have hj : j.val ∈ X.test.face := kj.1 (Fan.vertex j).rooted
  have flash t :
      (B.map f X.test).loc v (B.flash a v l X.test i j t) =
        B.flash a' v l' X.test i j (W.map e t) := by
    refine o.at_ext fun g => (o.at_map f (illuminated o s ha k X.test hi hj g t)).trans ?_
    refine At.trans ?_ (illuminated o s ha' k' X.test hi hj g _).symm
    have eq u b c : f.comp ((a u).comp (l b c)) = ((a' u).comp (l' b c)).comp e := by
      ext; simp only [AddMonoidHom.comp_apply, he _ _ _, hf _ _]
    rw [o.map_nomL, ← nom.comp, eq, nom.comp]
    exact at_refl _
  have light y :
      B.mapP P f X ((B.fil M X.test).light P v y) =
        (B.fil N X.test).light P v ((B.map f X.test).loc v y) := by
    unfold Curve.Fil.light
    rw [LinearMap.comp_apply,LinearMap.comp_apply,o.mapP_mk]
    congr 1
    funext w
    by_cases e : w = v
    · subst w; simp
    · simp [e]
  rw [score_apply, score_apply, map_sub, map_sub,d,d,light,flash]
  rfl

end Album

namespace Spine
open Album
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

variable (r : Radiance S) (m : J.Market) (o : J.album.Basic) (s : J.album.Sky)
include m o

private lemma send {a : Dye M} {P h} {U V : Fan} (c : Scene P h) (ha : a.Good P) (d : U.Short h)
    (k : U ≤ V) (x) :
    J.album.send P a k ((J.album.curve M V.test).mkP P _ x) =
      (J.album.curve M U.test).mkP P _
        (fun v => (J.album.switch a (Fan.test_mono k)).loc v (x v)) := by
  apply Curve.Fil.proj_mk
  intro z hz
  rw [Submodule.mem_comap,Curve.Fil.mem_mer]
  intro v n
  rw [← Curve.Hom.comm]
  exact m.sw_disk o c ha n d (Fan.test_mono k) (((J.fil _ _).mem_mer.mp hz) v n)

include r s

theorem operates : J.album.Operates where
  toBasic := o
  exact := r.exact_nominal
  mapP_id P M _ := J.post_id P M _
  mapP_add f g P _ := J.post_add P f g _
  mapP_comp g f P _ := J.post_comp P g f _
  mapP_exact f g P _ := J.post_exact P r f g _
  send_mk := J.send m o
  flash_ok ha l X _ _ i j := illuminated o s ha l X i j
  mapP_score c ha ha' l l' _ _ f e D X d :=
    count_cross o s r.exact_nominal _ ha.toAction ha'.toAction l l' f e D X
      (J.send m o c ha d) (J.send m o c ha' d)

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
