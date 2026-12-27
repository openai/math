module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Audience
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Gamma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable (T : Tape A) {a b : ℝ}

/-- Test image is generically negligible outside B. -/
def Balcony (F : Level) (W : Cut (T.obj a ⊗ X)) (B : Cut X) : Prop :=
  ∀ (J : Concert F) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    dirDist (pushCut (T.eval a (J.beat n) ▷ X) W) (cylR _ B) ≤ ε * J.m n

private abbrev rel (I B : Subobject X) := dirDist (liftCut I) (liftCut B)

private lemma stack {X : A.C} (I : Subobject X) {B M : Subobject X} (h : B ≤ M) :
    dgap I B = dgap I M + dgap (I ⊓ M) B ∧ rel I B = rel I M + rel (I ⊓ M) B := by
  have e : I ⊓ M ⊓ B = I ⊓ B := by rw [inf_assoc, inf_of_le_right h]
  constructor
  · rw [dgap_eq, dgap_eq, dgap_eq, e]; ring
  · unfold rel dirDist
    rw [← liftCut_inf, ← liftCut_inf, ← liftCut_inf, e]; ring

private lemma push_chi (I : Subobject X) (f : X ⟶ Y) (a) :
    subchi (I.push f) a = dgap I (kernelSubobject f) + a * rel I (kernelSubobject f) := by
  have e := subchi_push f I a
  rw [subchi, chi, ← size_liftCut,
    subchi, chi, ← size_liftCut, liftCut_inf] at e
  rw [dgap_eq, rel, dirDist, subdeg, subdeg]
  linarith only [e]

private abbrev pillar (Y : A.C) (M : Subobject X) : Subobject (Y ⊗ X) :=
  Subobject.tensor ⊤ M

private lemma slice [TensorSlope A] [Bundle Y] {I : Subobject (Y ⊗ X)}
    {M : Subobject X} (h : I ≤ pillar Y M) (B : Subobject X)
    [Bundle (M.push B.proj : A.C)] (a c : ℝ) :
    dgap I (pillar Y B) + (c-a) * rel I (pillar Y B) ≤
      H0 Y (-a) * mass (M.push B.proj : A.C) + mass Y * H0 (M.push B.proj : A.C) c := by
  rw [pillar, top_tensor_kernel, ← push_chi, sub_eq_neg_add]
  refine le_trans ?_ (H0_tensor_le ..)
  let S := pillar Y (M.push B.proj)
  have e : H0 (S : A.C) (-a+c) = H0 (Y ⊗ (M.push B.proj : A.C)) (-a+c) := by
    rw [show S = _ from top_tensor_image .., imageSubobject_mono]
    exact H0_iso (Subobject.underlyingIso _) _
  rw [← e]
  apply subchi_le_H0_sub
  exact (Subobject.push_mono _ h).trans_eq (Subobject.push_tensor_whiskerLeft ..)

private abbrev tower (L : Subobject X) (b : ℝ) : Subobject X :=
  (geSub (L : A.C) (-b)).push L.arrow

private lemma tower_le (L : Subobject X) (b) : tower L b ≤ L :=
  (Subobject.push_mono _ le_top).trans_eq (Subobject.push_arrow_top _)

private lemma tower_H0 (L : Subobject X) (b) :
    H0 (L.push (tower L b).proj : A.C) b = 0 := by
  have win : subchi (tower L b) b = H0 (L : A.C) b := by
    rw [tower, subchi_push_of_mono]
    simpa using subchi_geSub (L : A.C) (-b)
  refine le_antisymm (H0_sub_le_of_le fun R h ↦ ?_) (H0_nonneg ..)
  have le : R.pull (tower L b).proj ≤ L := by
    apply (Subobject.pull_mono _ h).trans
    rw [Subobject.pull_push, ← Subobject.pull_bot, Subobject.pull_proj_bot]
    exact sup_le (tower_le ..) le_rfl
  have g := subchi_le_H0_sub le b
  rw [subchi_pull_proj, win] at g
  linarith

private lemma fence [Bundle X] [TensorSlope A] [Bundle Y]
    (M : Subobject X) (s : Cut X)
    (I : Subobject (Y ⊗ X)) {e : ℝ} (h : GapLE I (pillar Y M) e)
    (pos : ∀ Z, 0 ≤ dgap I Z)
    (a b c : ℝ) :
    let L := M ⊓ sat s
    let B := tower L b
    let K : A.C := L.push B.proj
    let Q : A.C := M.push (sat s).proj
    (b-a) * rel I (pillar Y B) ≤
      H0 Y (-a) * (mass K + mass Q) + mass Y * H0 Q c +
      (b-c) * rel I (pillar Y (sat s)) + e := by
  intro L B K Q
  let J := I ⊓ pillar Y M
  have keep : liftCut J = liftCut I := (liftCut_inf ..).trans (inf_eq_left.mpr h.lift)
  have lo : -e ≤ dgap J (pillar Y B) := by
    have bm : pillar Y B ≤ pillar Y M :=
      Subobject.tensor_mono le_rfl ((tower_le ..).trans inf_le_left)
    have p := pos (pillar Y B)
    rw [(stack I bm).1] at p
    change 0 ≤ dgap I _ + dgap J _ at p
    linarith only [p,h.le]
  have zero : H0 K b = 0 := tower_H0 L b
  have : Bundle (sat s).quot := (saturated_sat _).bundle
  have : Bundle Q := by unfold Q; infer_instance
  have : Bundle (L.push B.proj : A.C) :=
    SlopesLE.bundle (s := -b) (by rw [SlopesLE, neg_neg]; exact zero)

  have bn : pillar Y B ≤ pillar Y (sat s) :=
    Subobject.tensor_mono le_rfl ((tower_le ..).trans inf_le_right)
  have e₁ (Z) : rel I Z = rel J Z := by rw [rel, rel, keep]
  rw [e₁ _, e₁ _, (stack J bn).2]
  rw [(stack J bn).1] at lo
  have j : J ≤ pillar Y M := inf_le_right
  have z : J ⊓ pillar Y (sat s) ≤ pillar Y L :=
    (inf_le_inf_right _ j).trans_eq (top_tensor_inf ..).symm
  have below := slice z B a b
  have above := slice j (sat s) a c
  linear_combination below + above + lo + mass Y * zero

variable [Shifts A] [H.Good A] {T} [T.Good] [Neutral X] {s : Cut X}

lemma balcony_Γ (hs : T.Core F s) (J : Concert F) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ a {W : Cut (T.obj a ⊗ X)}, W ≤ T.Γ a s →
      dirDist (pushCut (T.eval a (J.beat n) ▷ X) W) (cylR _ s) ≤ e * J.m n := by
  obtain ⟨δ,hδ,k⟩ := hs.Γ_leak he
  filter_upwards [J.within hδ] with n hn a W hw
  specialize k a 1 (Profile.Regular.zero (F := F)).basic Profile.Regular.zero.atLevel
    (J.regular n).basic (J.regular n).atLevel hn
  rw [kernel_zero, cylL, tensorCut_top_top, inf_top_eq, zero_add, hs.tr_one] at k
  rw [dirDist_pushCut, pull_eval_cyl (J.echo T n), mul_comm]
  exact (dirDist_mono hw le_rfl).trans k

lemma Reads.optimizer {M : Subobject X} {W : Cut (T.obj a ⊗ X)}
    (h : T.Reads F W M) (hs : T.Core F s) (hr : Rational s) (hw : W ≤ T.Γ a s)
    (ha : 0 < a) (hb : a < b) :
    ∃ B : Cut X, T.Balcony F W B ∧
      size B = size (geCut ((M ⊓ sat s : Subobject X) : A.C) (-b)) := by
  let := tensorSlope_good A
  let L := M ⊓ sat s
  let B := tower L b
  refine ⟨liftCut B, ?_, ?_⟩
  · intro J ε hε
    let K : A.C := L.push B.proj
    let Q : A.C := M.push (sat s).proj
    have : Bundle (sat s).quot := (saturated_sat _).bundle
    have : Bundle Q := by unfold Q; infer_instance
    let u := (b-a)*ε/2
    have hu : 0 < u := half_pos (mul_pos (sub_pos.mpr hb) hε)
    obtain ⟨c,hc,hcb⟩ := (((lim_H0 Q).eventually (ge_mem_nhds hu)).and
      (eventually_le_atBot b)).exists
    change H0 Q c ≤ u at hc
    let D := mass K + mass Q + (b-c) + 1
    have m := add_nonneg (mass_nonneg K) (mass_nonneg Q)
    have z := sub_nonneg.mpr hcb
    have D0 : 0 < D := by unfold D; positivity
    have pos := div_pos hu D0
    filter_upwards [h.leak J _ pos, J.little T ha pos, balcony_Γ hs J pos] with n leak lit k
    let Y := T.slot a (J.beat n)
    let f := T.eval a (J.beat n) ▷ X
    let I := (sat W).push f
    have r (P : Subobject X) : rel I (pillar Y P) =
        dirDist (pushCut f W) (cylR Y (liftCut P)) := by
      rw [rel, show I = _ from rfl, liftCut_push, h.clear.rational.liftCut_sat,
        pillar, liftCut_tensor, liftCut_top]
      rfl
    have jp (P) : 0 ≤ dgap I P := by
      rw [show I = _ from rfl, dgap_push, dgap_eq, subdeg_sat, h.clear.2]
      exact sub_nonneg.mpr (subdeg_nonpos _)
    rw [← r]
    refine le_of_mul_le_mul_left ((fence M s I leak jp a b c).trans ?_) (sub_pos.mpr hb)
    rw [J.mass_slot, r, hr.liftCut_sat]
    refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right lit m)
      (mul_le_mul_of_nonneg_left hc (J.pos n).le))
        (mul_le_mul_of_nonneg_left (k a hw) z)) le_rfl).trans_eq ?_
    have de : u/D * (mass K + mass Q + (b-c)+1) = u := div_mul_cancel₀ _ D0.ne'
    have ue : u = (b-a)*ε/2 := rfl
    linear_combination J.m n * de + 2 * J.m n * ue
  · unfold B tower
    rw [liftCut_push, size_pushCut_mono, liftCut_geSub]

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
