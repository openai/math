module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Interval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Part.PartOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-! # Single-scale interval estimates -/

@[expose] public section
noncomputable section
universe u

/-! ## Log balls for the interval estimates -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Det.Impl

open CategoryTheory Filter BSD.P3.Vol Probe Probe.RAb
open scoped ENNReal Topology

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z W : Ban 𝕜 P}

/-- Log ball. -/
def B (X : Ban 𝕜 P) (a : ℝ) := X.ball (Real.exp a)

def K (f : X ⟶ Y) (a : ℝ) := (B X a).image f.hom

def Cy (g : Y ⟶ Z) (a : ℝ) :=
  B Y a ⊓ (⊥ : Z.obj.Part).preimage g.hom

def A (g : Y ⟶ Z) (a b : ℝ) :=
  B Y a ⊓ (B Z b).preimage g.hom

def T (f : X ⟶ Y) (a b : ℝ) := K f a + B Y b

variable {a b c : ℝ} (f : X ⟶ Y) (g : Y ⟶ Z)

lemma B_zero : B X 0 = X.ball 1 := by simp [B]

lemma B_mono (h : a ≤ b) : B X a ≤ B X b :=
  X.gauge.ball_mono (Real.exp_le_exp.mpr h)

lemma K_mono (h : a ≤ b) : K f a ≤ K f b :=
  Part.image_mono _ (B_mono h)

lemma Cy_mono (h : a ≤ b) : Cy g a ≤ Cy g b :=
  inf_le_inf (B_mono h) le_rfl

lemma T_mono {b' : ℝ} (h : a ≤ b) (hc : c ≤ b') : T f a c ≤ T f b b' :=
  add_le_add (K_mono _ h) (B_mono hc)

lemma B_neg (X : Ban 𝕜 P) (a : ℝ) : -B X a = B X a := X.gauge.neg_ball _

lemma B_add (ha : a+1 ≤ c) (hb : b+1 ≤ c) :
    B X a + B X b ≤ B X c := by
  refine (X.gauge.add_ball (Real.exp_pos _).le (Real.exp_pos _).le).trans (X.gauge.ball_mono ?_)
  calc
    _ ≤ Real.exp (c-1) + Real.exp (c-1) :=
      add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
    _ ≤ Real.exp (c-1) * Real.exp 1 := by
      nlinarith [Real.add_one_le_exp 1, Real.exp_pos (c-1)]
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

lemma B_sub (ha : a+1 ≤ c) (hb : b+1 ≤ c) :
    B X a - B X b ≤ B X c := by
  simpa only [sub_eq_add_neg, B_neg] using B_add (X := X) ha hb

lemma K_sub (ha : a+1 ≤ c) (hb : b+1 ≤ c) :
    K f a - K f b ≤ K f c := by
  rw [K,K,← Part.image_sub]
  exact Part.image_mono _ (B_sub ha hb)

lemma Cy_add (ha : a+1 ≤ c) (hb : b+1 ≤ c) :
    Cy g a + Cy g b ≤ Cy g c := by
  apply Part.add_le_iff.mpr
  simp only [Cy, Part.inf_apply, Part.preimage_apply, Part.bot_apply]
  rintro U y y' ⟨hy,e⟩ ⟨hy',e'⟩
  exact ⟨B_add ha hb (Part.mem_add hy hy'), by simp [e,e']⟩

def dil (X : Ban 𝕜 P) (a : ℝ) := X.scalar (Real.exp a)

lemma dil_B (h : b+a ≤ c) :
    (B X a).image (dil X b) ≤ B X c := by
  unfold dil
  simpa [B, Ban.ball, Ban.scalar, X.gauge.image_ball_scalar, ← Real.exp_add]
    using B_mono (X := X) h

lemma dil_K (h : b+a ≤ c) :
    (K f a).image (dil Y b) ≤ K f c := by
  rw [K, ← Part.image_comp, dil, ← f.comm, Part.image_comp]
  exact Part.image_mono _ (dil_B h)

lemma dil_Cy (h : b+a ≤ c) :
    (Cy g a).image (dil Y b) ≤ Cy g c := by
  rw [Part.image_le_iff]
  simp only [Cy, Part.inf_apply, Part.preimage_apply, Part.bot_apply]
  rintro U y ⟨hy,e⟩
  exact ⟨dil_B h (Part.mem_image _ hy), by simp [dil, e]⟩

lemma dil_A {a' c' : ℝ} (h : b+a ≤ c) (h' : b+a' ≤ c') :
    (A g a a').image (dil Y b) ≤ A g c c' := by
  rw [Part.image_le_iff]
  simp only [A, Part.inf_apply, Part.preimage_apply]
  rintro U y ⟨hy,e⟩
  refine ⟨dil_B h (Part.mem_image _ hy), ?_⟩
  rw [dil, g.apply_scalar]
  exact dil_B h' (Part.mem_image _ e)

lemma dil_T {a' c' : ℝ} (h : b+a ≤ c) (h' : b+a' ≤ c') :
    (T f a a').image (dil Y b) ≤ T f c c' := by
  rw [T, Part.image_add]
  exact add_le_add (dil_K f h) (dil_B h')

lemma dil_cancel (X : Ban 𝕜 P) (h : b+a=0) :
    dil X a ≫ dil X b = 𝟙 _ := by
  simp [dil, ← X.scalar.mul, ← RCLike.ofReal_mul, ← Real.exp_add, h]

variable [P.Saturated]

lemma co_B (h0 : ocost f c = 0) (h : c+a ≤ b) :
    (B X a).image f.hom ≤ B Y b := by
  have hb := (Ban.ocost_scaled_eq_zero_iff (Real.exp_pos a)).mp h0
  rw [← Real.exp_add] at hb
  exact hb.trans (B_mono h)

lemma h_ocost (he : c+a=b) :
    h (B X a) ((B Y b).preimage f.hom) = ocost f c := by
  rw [Ban.ocost_scaled_preimage _ _ (Real.exp_pos a), ← Real.exp_add, he]
  rfl

end BSD.P3.Det.Impl


namespace BSD.P3.Det.Impl

open CategoryTheory Filter BSD.P3.Vol Probe Probe.RAb
open scoped ENNReal Topology

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z W : Ban 𝕜 P}

section
variable {S T : P.RAb} {A B C : S.Part} {D E : T.Part}

lemma impose (h0 : A ⊓ C ≤ B) :
    h A B ≤ h A C :=
  (h_anti_right _ h0).trans (h_inf_self ..).le

lemma h_retract {p : S ⟶ T} {q : T ⟶ S} (e : p ≫ q = 𝟙 _)
    (ha : A.image p ≤ D) (hb : E.image q ≤ B) :
    h A B ≤ h D E := by
  have hs : A ≤ D.image q := by
    simpa [← Part.image_comp, e] using Part.image_mono q ha
  exact (h_mono hs hb).trans (h_image_le ..)

lemma h_add_r (A B C : S.Part) :
    h (A+C) (B+C) ≤ h A B := by
  simpa using h_add_add_le A C B C
end

section
variable (f : X ⟶ Y) (g : Y ⟶ Z)

lemma fill_eq (a : ℝ) : fill f g a = h (Cy g 0) (K f a) := by
  rw [Cy, B_zero]
  rfl

lemma alpha_eq (a b : ℝ) :
    alpha f g a b = h (A g 0 (-b)) (T f a (a-b)) := by
  rw [A, B_zero]
  rfl

lemma h_Cy (a b : ℝ) : h (Cy g a) (K f b) = fill f g (b-a) := by
  rw [fill_eq]
  exact le_antisymm
    (h_retract (dil_cancel Y (add_neg_cancel a)) (dil_Cy _ (by linarith)) (dil_K _ (by linarith)))
    (h_retract (dil_cancel Y (neg_add_cancel a)) (dil_Cy _ (by linarith)) (dil_K _ (by linarith)))

lemma h_A (a b s : ℝ) :
    h (A g s (s-b)) (T f (a+s) (a+s-b)) ≤ alpha f g a b := by
  rw [alpha_eq]
  exact h_retract (dil_cancel Y (add_neg_cancel s))
    (dil_A _ (by linarith) (by linarith)) (dil_T _ (by linarith) (by linarith))

theorem fill_mono {a a' : ℝ} (ha : a ≤ a') :
    fill f g a' ≤ fill f g a := by
  rw [fill_eq, fill_eq]
  exact h_anti_right _ (K_mono _ ha)

theorem alpha_mono {a a' : ℝ} (ha : a ≤ a') (b : ℝ) :
    alpha f g a' b ≤ alpha f g a b := by
  rw [alpha_eq, alpha_eq]
  exact h_anti_right _ (T_mono _ ha (sub_le_sub ha le_rfl))

end

section Change
variable [P.Saturated]

private lemma change_l (g g' : Y ⟶ Z) (b : ℝ) :
    h (A g 0 (-b)) (A g' 1 (1-b)) ≤ ocost (g-g') (-b) := by
  rw [← h_ocost _ (add_zero _)]
  refine le_trans ?_ (h_mono_left (show A g 0 (-b) ≤ B Y 0 from inf_le_left) _)
  apply impose
  rintro U y ⟨⟨hy,hgy⟩,hdy⟩
  refine ⟨B_mono zero_le_one hy, ?_⟩
  rw [Part.preimage_apply] at hgy hdy ⊢
  have hs : B Z (-b) - B Z (-b) ≤ B Z (1-b) := B_sub (by linarith) (by linarith)
  simpa using hs (Part.mem_sub hgy hdy)

private lemma change_r (f f' : X ⟶ Y) (a b : ℝ) :
    h (T f' a (a-b)) (T f (a+1) (a+1-b)) ≤ ocost (f-f') (-b) := by
  let U := T f (a+1) (a-b)
  have ht : U + B Y (a-b) ≤ T f (a+1) (a+1-b) := by
    unfold U T
    rw [add_assoc]
    exact add_le_add le_rfl (B_add (by linarith) (by linarith))
  refine (h_anti_right _ ht).trans ((h_add_r ..).trans ?_)
  rw [K, h_image, ← h_ocost _ (show -b+a = a-b by ring)]
  apply impose
  rintro V x ⟨hx,hd⟩
  rw [Part.preimage_apply] at hd ⊢
  have hk : K f (a+1) (f.hom x) :=
    Part.mem_image _ (B_mono (by linarith) hx)
  have he := Part.mem_sub hk hd
  rw [sub_eq_add_neg, B_neg] at he
  unfold U T
  simpa using he

lemma alpha_change_g (f : X ⟶ Y) (g g' : Y ⟶ Z) (a b : ℝ) :
    alpha f g (a+1) b ≤ alpha f g' a b + ocost (g-g') (-b) := by
  rw [alpha_eq, add_comm (alpha ..)]
  exact (h_triangle ..).trans (add_le_add (change_l ..) (h_A _ _ _ _ _))

lemma alpha_change_f (f f' : X ⟶ Y) (g : Y ⟶ Z) (a b : ℝ) :
    alpha f g (a+1) b ≤ alpha f' g a b + ocost (f-f') (-b) := by
  rw [alpha_eq, alpha_eq]
  exact (h_triangle ..).trans (add_le_add le_rfl (change_r ..))

theorem alpha_change (f f' : X ⟶ Y) (g g' : Y ⟶ Z) (a b : ℝ) :
    alpha f g (a+2) b ≤ alpha f' g' a b + ocost (f-f') (-b) + ocost (g-g') (-b) := by
  rw [show a+2 = a+1+1 by ring]
  exact (alpha_change_g f g g' (a+1) b).trans (add_le_add (alpha_change_f ..) le_rfl)

variable {X' Y' Z' : Ban 𝕜 P}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    {i : Y ⟶ Y'} {j : Z ⟶ Z'} {p : X' ⟶ X} {q : Y' ⟶ Y} {d : ℝ}

private lemma K_retract (hfp : f' ≫ q = p ≫ f)
    (hp : ocost p d = 0) (a : ℝ) :
    (K f' a).image q.hom ≤ K f (a+d) := by
  rw [K, ← Part.image_comp, ← Ban.comp_hom, hfp, Ban.comp_hom, Part.image_comp]
  exact Part.image_mono _ (co_B _ hp (add_comm _ _).le)

private lemma in_retract (hgi : g ≫ j = i ≫ g') (hi : ocost i 0 = 0)
    {C : Z.obj.Part} {C' : Z'.obj.Part} (hj : C.image j.hom ≤ C') :
    (B Y 0 ⊓ C.preimage g.hom).image i.hom ≤ B Y' 0 ⊓ C'.preimage g'.hom := by
  rw [Part.image_le_iff]
  rintro U y ⟨hy,hgy⟩
  refine ⟨co_B _ hi (add_zero _).le (Part.mem_image _ hy), ?_⟩
  rw [Part.preimage_apply, ← RAb.comp_apply, ← Ban.comp_hom, ← hgi, Ban.comp_hom, RAb.comp_apply]
  exact hj (Part.mem_image _ hgy)

theorem fill_retract
    (hgi : g ≫ j = i ≫ g') (hfp : f' ≫ q = p ≫ f) (hiq : i ≫ q = 𝟙 _)
    (hi : ocost i 0 = 0) (hp : ocost p d = 0) (a : ℝ) :
    fill f g (a+d) ≤ fill f' g' a := by
  rw [fill_eq, fill_eq]
  have he : i.hom ≫ q.hom = 𝟙 _ := congrArg Ban.Hom.hom hiq
  exact h_retract he (in_retract hgi hi (by simp)) (K_retract hfp hp a)

theorem alpha_retract
    (hgi : g ≫ j = i ≫ g') (hfp : f' ≫ q = p ≫ f) (hiq : i ≫ q = 𝟙 _)
    (hi : ocost i 0 = 0) (hj : ocost j 0 = 0)
    (hp : ocost p d = 0) (hq : ocost q d = 0) (a b : ℝ) :
    alpha f g (a+d) b ≤ alpha f' g' a b := by
  rw [alpha_eq, alpha_eq]
  have he : i.hom ≫ q.hom = 𝟙 _ := congrArg Ban.Hom.hom hiq
  refine h_retract he (in_retract hgi hi (co_B _ hj (zero_add _).le)) ?_
  rw [T,Part.image_add]
  exact add_le_add (K_retract hfp hp a) (co_B _ hq (by linarith))

end Change

/-! ## Bound by the decrease of filling costs -/

section Diff
variable {f : X ⟶ Y} {g : Y ⟶ Z} {i : Z ⟶ W} {a b r : ℝ}

/-- Pay to subtract a small element with the same differential. -/
private lemma diff_correct (hr : r ≤ 0) :
    h (A g 0 (-b)) (Cy g 1 + B Y r) ≤ h ((A g 0 (-b)).image g.hom) (K g r) := by
  rw [h_image]
  apply impose
  rintro U y ⟨⟨hy,_⟩, hz⟩
  rw [Part.preimage_apply, K, Part.image_apply] at hz
  apply Part.of_loc
  refine hz.mono ?_
  rintro V p ⟨x,hx,e⟩
  have hsub : B Y 0 - B Y r ≤ B Y 1 := B_sub (by linarith) (by linarith)
  have hc : Cy g 1 (Y.obj.res p y - x) := by
    refine ⟨hsub (Part.mem_sub ((B Y 0).res p hy) hx), ?_⟩
    simp [e]
  simpa using Part.mem_add hc hx

private lemma diff_image (hgi : g ≫ i = 0) (hr : r ≤ 0) :
    h ((A g 0 (-b)).image g.hom) (K g r) + fill g i (b+1) ≤ fill g i (r+b-1) := by
  let U := (A g 0 (-b)).image g.hom
  have hy : U ≤ K g 0 := Part.image_mono _ inf_le_left
  have hz : U ≤ Cy i (-b) := by
    apply Part.image_le_iff.mpr
    rintro V y ⟨_,hy'⟩
    refine ⟨hy',?_⟩
    rw [Part.preimage_apply, ← RAb.comp_apply, ← Ban.comp_hom, hgi]
    simp
  have hs : Cy i (-b) + U ≤ Cy i (-b+1) :=
    (add_le_add le_rfl hz).trans (Cy_add _ le_rfl le_rfl)
  have ht : K g r - U ≤ K g 1 :=
    (Part.sub_mono le_rfl hy).trans (K_sub _ (by linarith) (by linarith))
  rw [add_comm]
  calc
    _ ≤ h (Cy i (-b)) (K g r - U) + h U (K g r) := by
      refine add_le_add (le_trans ?_ (h_anti_right _ ht)) le_rfl
      rw [h_Cy, show 1 - -b = b+1 by ring]
    _ ≤ _ := by
      refine (h_shear ..).trans ((h_mono_left hs _).trans ?_)
      rw [h_Cy, show r-(-b+1) = r+b-1 by ring]

private lemma diff_first (hgi : g ≫ i = 0) (hab : a ≤ b) (hr : r = a-b-2) :
    h (A g 0 (-b)) (Cy g 1 + B Y r) + fill g i (b+5) ≤ fill g i (a-5) :=
  (add_le_add (diff_correct (by linarith)) (fill_mono _ _ (by linarith))).trans
    ((diff_image hgi (by linarith)).trans (fill_mono _ _ (by linarith)))

private lemma diff_cycle {d : ℝ} (hr : r ≤ d) :
    h (Cy g d) (K f a - Cy g r) + fill f g (a-r) ≤ fill f g (a-(d+1)) := by
  rw [← h_Cy, ← h_Cy]
  exact (h_shear ..).trans (h_mono_left (Cy_add _ le_rfl (by linarith)) _)

/-- On the resulting cycle, pay to fill up to small error. -/
private lemma diff_second (hab : a ≤ b) (hr : r = a-b-2) :
    h (Cy g 1 + B Y r) (T f a (a-b)) + fill f g (b+5) ≤ fill f g (a-5) := by
  have ht : (K f a - Cy g r) + B Y r ≤ T f a (a-b) := by
    rw [sub_eq_add_neg, add_assoc]
    apply add_le_add le_rfl
    have hu : -Cy g r ≤ B Y r :=
      (Part.neg_mono inf_le_left).trans (B_neg _ _).le
    exact (add_le_add hu le_rfl).trans (B_add (by linarith) (by linarith))
  refine le_trans (add_le_add ((h_anti_right _ ht).trans (h_add_r ..))
    (fill_mono _ _ ?_)) ((diff_cycle (by linarith)).trans (fill_mono _ _ (by linarith)))
  linarith

theorem alpha_le_fill_diff (_hfg : f ≫ g = 0) (hgi : g ≫ i = 0) (hab : a ≤ b) :
    alpha f g a b + fill f g (b+5) + fill g i (b+5) ≤
      fill f g (a-5) + fill g i (a-5) := by
  rw [alpha_eq]
  refine (add_le_add (add_le_add (h_triangle _ (Cy g 1 + B Y (a-b-2)) _) le_rfl) le_rfl).trans ?_
  refine le_trans ?_ (add_le_add (diff_second hab rfl) (diff_first hgi hab rfl))
  exact le_of_eq (by ac_rfl)

end Diff


variable (f : X ⟶ Y)

def lowerInterval := alpha (0 : X ⟶ X) f
def upperInterval := alpha f (0 : Y ⟶ Y)

lemma lower_eq (a b : ℝ) :
    lowerInterval f a b = h (A f 0 (-b)) (B X (a-b)) := by
  have t : K (0 : X ⟶ X) a = ⊥ := bot_unique <| Part.image_le_iff.mpr (by simp)
  rw [lowerInterval, alpha_eq, T, t, Part.bot_add]

lemma upper_eq (a b : ℝ) :
    upperInterval f a b = h (B Y 0) (T f a (a-b)) := by
  rw [upperInterval, alpha_eq]
  congr 1
  ext; simp [A]

private lemma B_K (a b : ℝ) :
    h (B Y a) (K f b) = liftCost f (b-a) := by
  rw [liftCost, ← h_Cy]
  congr 1
  ext; simp [Cy]

/-- Even without invertibility. -/
lemma lower_lift (a b : ℝ) :
    liftCost f a ≤ liftCost f b + lowerInterval f a b := by
  have t := h_triangle_inf (B Y (-b)) (K f 0) (K f (a-b))
  rw [B_K, B_K, sub_neg_eq_add, sub_add_cancel, sub_neg_eq_add, zero_add] at t
  refine t.trans (add_le_add le_rfl ?_)
  rw [inf_comm, K, ← Part.image_inf_preimage, lower_eq]
  exact h_image_le ..

lemma lower_drop [IsIso f] {a b : ℝ} (hab : a ≤ b) :
    lowerInterval f a b + liftCost f (b+1) ≤ liftCost f (a-1) := by
  have d := diff_image (g := f) (i := (0 : Y ⟶ Y)) (b := b) (by simp) (sub_nonpos.mpr hab)
  rw [sub_add_cancel] at d
  refine le_trans (add_le_add ?_ le_rfl) d
  rw [lower_eq]
  have e : f.hom ≫ (inv f).hom = 𝟙 _ := congrArg Ban.Hom.hom (IsIso.hom_inv_id f)
  exact h_retract e le_rfl (by rw [K, ← Part.image_comp, e]; simp)

lemma upper_drop {a b : ℝ} (hab : a ≤ b) :
    upperInterval f a b + liftCost f b ≤ liftCost f (a-1) := by
  have c (r : ℝ) : Cy (0 : Y ⟶ Y) r = B Y r := by ext; simp [Cy]
  have d := diff_cycle (f := f) (g := (0 : Y ⟶ Y)) (a := a) (sub_nonpos.mpr hab)
  rw [c, c, sub_eq_add_neg (K f _), B_neg, sub_sub_cancel, zero_add] at d
  rw [upper_eq]
  exact d

variable [P.Saturated]

lemma lower_change (g : X ⟶ Y) (a b : ℝ) :
    lowerInterval f (a+1) b ≤ lowerInterval g a b + ocost (f-g) (-b) :=
  alpha_change_g ..

lemma upper_change (g : X ⟶ Y) (a b : ℝ) :
    upperInterval f (a+1) b ≤ upperInterval g a b + ocost (f-g) (-b) :=
  alpha_change_f ..

end BSD.P3.Det.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
