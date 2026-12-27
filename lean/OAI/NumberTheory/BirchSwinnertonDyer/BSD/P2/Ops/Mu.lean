module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Receipt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Cue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Shift


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

open Canvas Mixed

variable {K : Type} {P : K → Pencil} {x y : K → ℚ}

namespace Twist

lemma total_sum {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (t : ι → Twist P) (f : TSec P → ℚ≥0 → M) :
    total (∑ i ∈ s, t i) f = ∑ i ∈ s, (t i).total f := by
  classical
  induction s using Finset.induction_on <;> simp_all

variable (P)

def slide (x : K → ℚ) (i : K) : ℚ≥0 :=
  ⟨max (x i) 0 / (P i).deg, by positivity⟩

lemma slide_eq (hx : 0 ≤ x) (i) : (slide P x i : ℚ) = x i / (P i).deg := by
  simp [slide, max_eq_left (show 0 ≤ x i from hx i)]

lemma slide_takes (hx : 0 ≤ x) (i n) :
    takes (slide P x i) n = degrees P x n i := by
  simp [takes, copies, slide_eq _ hx, degrees, Pencil.power, div_mul_eq_mul_div]

def enlarge {P : K → Pencil} (t : Twist P) (L : ℝ) : Rectangle K :=
  (L • Pole.H, t.width)

lemma enlarge_add {P : K → Pencil} (t s : Twist P) (L M) :
    (t+s).enlarge (L+M) = t.enlarge L + s.enlarge M := by
  simp [enlarge, add_smul]

variable [Fintype K]

def shiftX (x : K → ℚ) : Twist P := ∑ i, twist (.X P i) (slide P x i)
def shiftY (y : K → ℚ) : Twist P := ∑ i, twist (.Y P i) (slide P y i)

lemma width_shiftX (hx : 0 ≤ x) : (shiftX P x).width = x := by
  classical
  ext i
  have : ((P i).deg:ℚ) ≠ 0 := by exact_mod_cast (P i).deg_pos.ne'
  simp [shiftX, width, total_sum, slide_eq _ hx, TSec.width_X, Pi.single_apply, this]

@[simp] lemma height_shiftX (x) : (shiftX P x).height = 0 := by
  simp [shiftX, height, total_sum]

lemma width_shiftY (hx : 0 ≤ x) : (shiftY P x).width = x := by
  classical
  ext i
  have : ((P i).deg:ℚ) ≠ 0 := by exact_mod_cast (P i).deg_pos.ne'
  simp [shiftY, width, total_sum, slide_eq _ hx, TSec.width_Y, Pi.single_apply, this]

@[simp] lemma height_shiftY (x) : (shiftY P x).height = 0 := by
  simp [shiftY, height, total_sum]

variable {P} {t s : Twist P}

def sharp (t : Twist P) : Rectangle K := t.cost.1

lemma sharp_def (t : Twist P) : t.sharp = t.enlarge t.height := rfl

@[simp] lemma sharp_zero : sharp (0 : Twist P) = 0 := by simp [sharp]
lemma sharp_add (t s : Twist P) : (t+s).sharp = t.sharp + s.sharp := by simp [sharp, cost_add]

lemma sharp_le {L} (h : t.height ≤ L) : t.sharp ≤ t.enlarge L :=
  ⟨smul_le_smul_of_nonneg_right h Pole.H_nonneg, le_rfl⟩

def play (t : Twist P) (n : ℕ) : Sec P :=
  (t.atIndex n.factorial).s

@[simp] lemma play_zero : play (0 : Twist P) = 1 := by funext; simp [play]

@[simp] lemma play_twist (σ : TSec P) (r) :
    (twist σ r).play = fun n => σ.s ^ takes r n := by funext; simp [play, takes]

lemma play_add (t s : Twist P) : (t+s).play = t.play * s.play := by funext; simp [play]

lemma play_sum {ι : Type*} (s : Finset ι) (t : ι → Twist P) :
    play (∑ i ∈ s, t i) = ∏ i ∈ s, (t i).play := by
  classical
  induction s using Finset.induction_on <;> simp_all [play_add]

lemma clears_play : t.Clears s ↔ t.play =ᶠ[atTop] s.play :=
  eventually_congr (Eventually.of_forall fun _ => TSec.s_injective.eq_iff.symm)

lemma Clears.play (h : t.Clears s) : t.play =ᶠ[atTop] s.play :=
  clears_play.mp h

variable (P)

omit [Fintype K] in
private lemma mxy (a b : K → ℕ) :
    (TSec.monomial P a b).s = Sec.XY P a b := by
  rw [TSec.monomial, TSec.s_ofMon, Sec.XY]
  congr 1; ext <;> simp [PencilMon.shift, PencilData.mOne, PencilData.mGen]

lemma play_shiftX (hx : 0 ≤ x) (n) :
    (shiftX P x).play n = Sec.XY P (degrees P x n) 0 := by
  simp [shiftX, play_sum, slide_takes _ hx, ←mxy, TSec.monomial_eq]

lemma Clears.shiftX_zero : (shiftX P 0).Clears 0 := by
  rw [clears_play]
  exact Eventually.of_forall fun n => by simp [play_shiftX _ le_rfl]

lemma Clears.shiftX_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (shiftX P (x+y)).Clears (shiftX P x + shiftX P y) := by
  rw [clears_play]
  filter_upwards [deg_plus P hx hy] with n e
  rw [play_add, Pi.mul_apply, play_shiftX _ (add_nonneg hx hy),
    play_shiftX _ hx, play_shiftX _ hy, ← Sec.XY_add, e, add_zero]

lemma play_shiftY (hx : 0 ≤ x) (n) :
    (shiftY P x).play n = Sec.XY P 0 (degrees P x n) := by
  simp [shiftY, play_sum, slide_takes _ hx, ←mxy, TSec.monomial_eq]

lemma Clears.shiftY_zero : (shiftY P 0).Clears 0 := by
  rw [clears_play]
  exact Eventually.of_forall fun n => by simp [play_shiftY _ le_rfl]

lemma Clears.shiftY_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (shiftY P (x+y)).Clears (shiftY P x + shiftY P y) := by
  rw [clears_play]
  filter_upwards [deg_plus P hx hy] with n e
  rw [play_add, Pi.mul_apply, play_shiftY _ (add_nonneg hx hy),
    play_shiftY _ hx, play_shiftY _ hy, ← Sec.XY_add, e, add_zero]

private lemma travel_deg (a : K → ℕ) (r : ℚ≥0) :
    ∀ᶠ n in atTop, degrees P (travel P a r) n = takes r n • a := by
  have h : (fun i => (r:ℚ) * ((TSec.monomial P a 0).width i:ℚ)) = travel P a r := by
    ext; simp [TSec.width, travel]; ring
  simpa only [h, TSec.weight_monomial, add_zero] using takes_degrees (TSec.monomial P a 0) r

lemma Clears.monomial (a b : K → ℕ) (r : ℚ≥0) :
    (twist (.monomial P a b) r).Clears
      (shiftX P (travel P a r) + shiftY P (travel P b r)) := by
  rw [clears_play]
  have nn c : 0 ≤ travel P c r := fun k => by
    change (0:ℚ) ≤ travel ..
    unfold travel; positivity
  filter_upwards [travel_deg P a r, travel_deg P b r] with n hx hy
  rw [play_add, Pi.mul_apply, play_shiftX _ (nn _), play_shiftY _ (nn _), play_twist,
    ← Sec.XY_add, hx, hy, add_zero, zero_add, mxy]
  dsimp only
  generalize takes r n = k
  induction k with
  | zero => simp
  | succ _ ih => rw [pow_succ, ih, ←Sec.XY_add, succ_nsmul, succ_nsmul]

end Twist

namespace Mixed

open Twist

variable [Fintype K] {X Y Z : Rectangle K} {t s : Twist P}

lemma pen_lvl (P : K → Pencil) : ∀ᶠ F in atTop, ∀ i, (P i).AtLevel F :=
  eventually_all.mpr fun _ => Pencil.eventually_atLevel _

lemma play_receipt (t : Twist P) : ∀ᶠ F in atTop, Receipt F t.play t.sharp := by
  induction t using Twist.induction with
  | zero => rw [play_zero, sharp_zero]; exact Eventually.of_forall fun _ => Receipt.one
  | step t σ r ih =>
    filter_upwards [ih, pen_lvl P, σ.s.eventually_atLevel] with F ih hP hσ
    rw [play_add, sharp_add]
    apply ih.mul hP
    simpa [sharp_def, enlarge] using takes_receipt hP σ hσ r

/-- A twist that can be applied from `X` to `Y`, with space left for endpoint padding. -/
structure Maps (X Y : Rectangle K) (t : Twist P) : Prop where
  wide : X.2 + t.width ≤ Y.2
  fits : ∀ᶠ F in atTop, Receipt F t.play (std Y.1 - std X.1, t.width)

lemma Maps.basic (h : X + t.sharp ≤ Y) : Maps X Y t := by
  refine ⟨h.2, ?_⟩
  have hp := std_mono h.1
  change std (X.1 + t.height • Pole.H) ≤ _ at hp
  rw [map_add, std_pin (Pole.isPin_H.smul _)] at hp
  filter_upwards [play_receipt t] with F hF
  exact hF.raise (fun v => le_sub_left_of_add_le hp _) rfl

lemma Maps.zero (h : X ≤ Y) : Maps X Y (0 : Twist P) :=
  .basic (by simpa using h)

lemma Maps.scalar (P : K → Pencil) (X : Rectangle K) {a : Qbar}
    (ha : IsIntegral ℤ a) (hne : a ≠ 0) (r) :
    Maps X (X + (Bar.scalar a r).1) (twist (.scalar P ha hne) r) := by
  have e : (twist (.scalar P ha hne) r).width = 0 := by simp [Pi.zero_def]
  constructor
  · rw [e]; exact le_rfl
  · rw [e, play_twist]
    simp only [Prod.fst_add, Bar.scalar, Bar.rent, map_add, add_sub_cancel_left,
      std_pin ((Pole.isPin_growth _).smul _)]
    filter_upwards [pen_lvl P, (TSec.scalar P ha hne).s.eventually_atLevel] with F hP h
    exact takes_scalar hP ha hne h r

lemma Maps.comp (h : Maps X Y t) (k : Maps Y Z s) : Maps X Z (t+s) := by
  constructor
  · rw [width_add, ←add_assoc]
    exact (add_le_add h.wide le_rfl).trans k.wide
  · filter_upwards [h.fits, k.fits, pen_lvl P] with F h k p
    rw [play_add, width_add]
    simpa [sub_add_sub_cancel'] using h.mul p k

/-- Y-pad to fill out exactly the width. -/
def padded (X Y : Rectangle K) (t : Twist P) :=
  t + shiftY P (Y.2 - (X.2 + t.width))

lemma Maps.padded_fit (h : Maps X Y t) :
    ∀ᶠ F in atTop, Receipt F (padded X Y t).play (std Y.1 - std X.1, Y.2 - X.2) := by
  filter_upwards [h.fits, pen_lvl P, play_receipt (shiftY P (Y.2 - (X.2 + t.width)))]
    with F hf p hs
  have e : t.width + (Y.2 - (X.2 + t.width)) = Y.2 - X.2 := by abel
  simpa [padded, play_add, sharp_def, enlarge, width_shiftY _ (sub_nonneg.mpr h.wide), e]
    using hf.mul p hs

variable [DecidableEq K]

/-- Cleared multiplication on factorial scales (with any extra width
padded by `Y` powers). -/
def mu (u : Factorial) (F : Level) (X Y : Rectangle K) (t : Twist P) :
    tape P u F X ⟶ tape P u F Y :=
  stamp u F X Y (padded X Y t).play

variable (u : Factorial)

omit [DecidableEq K] in
lemma Maps.ready (h : Maps X Y t) :
    ∀ᶠ F in atTop, Ready u F X Y (padded X Y t).play := by
  filter_upwards [h.padded_fit, std_valid X.1, std_valid Y.1, pen_lvl P] with F k x y p
  exact k.ready p x y le_rfl _

lemma Maps.mono_mu (h : Maps X Y t) :
    ∀ᶠ F in atTop, Mono (mu u F X Y t) := by
  filter_upwards [h.ready u, h.padded_fit] with F h k
  exact h.stamp_mono k.girth (Eventually.of_forall fun n => (TSec.ne _))

lemma mu_comp (h : Maps X Y t) (k : Maps Y Z s) :
    ∀ᶠ F in atTop, mu u F X Y t ≫ mu u F Y Z s = mu u F X Z (t+s) := by
  filter_upwards [h.ready u, h.padded_fit, k.ready u] with F a b c
  rw [mu, mu, mu, a.stamp_comp b.girth c, ←play_add]
  have e : (padded X Z (t+s)).Clears (padded X Y t + padded Y Z s) := by
    unfold padded
    rw [width_add, show Z.2 - (X.2 + (t.width + s.width)) =
      (Y.2 - (X.2 + t.width)) + (Z.2 - (Y.2 + s.width)) by abel]
    rw [add_add_add_comm t (shiftY ..)]
    exact (.add (.refl _) (.shiftY_add _ (sub_nonneg.mpr h.wide) (sub_nonneg.mpr k.wide)))
  exact stamp_congr e.symm.play

variable {u} in
lemma Descends.push {S : ∀ F, Subobject (tape P u F X)}
    (h : Descends S) (k : Maps X Y t) :
    Descends (fun F => (S F).push (mu u F X Y t)) :=
  h.anchor (k.ready _)

variable (F : Level)

lemma mu_clears (h : t.Clears s) :
    mu u F X Y t = mu u F X Y s := by
  have e : (padded X Y t).Clears (padded X Y s) := by
    rw [padded, padded, h.width]; exact h.add (.refl _)
  exact stamp_congr e.play

lemma mu_add_Y (hx : 0 ≤ x) (hy : X.2 + t.width + x ≤ Y.2) :
    mu u F X Y (t + shiftY P x) = mu u F X Y t := by
  have e : (padded X Y t).Clears (padded X Y (t+shiftY P x)) := by
    rw [padded, padded, width_add, width_shiftY _ hx, ←add_assoc X.2, add_assoc t]
    apply Clears.add (.refl _)
    have d : x + (Y.2 - (X.2 + t.width + x)) = Y.2 - (X.2 + t.width) := by abel
    simpa only [d] using Clears.shiftY_add P hx (sub_nonneg.mpr hy)
  exact stamp_congr e.symm.play

lemma mu_play (e : X.2 + t.width = Y.2) :
    mu u F X Y t = stamp u F X Y t.play := by
  rw [mu, padded, e, sub_self]
  have c : (t+shiftY P 0).Clears t := by simpa using (Clears.refl t).add (.shiftY_zero _)
  exact stamp_congr c.play

variable (P) {F}

lemma mu_id (X : Rectangle K) :
    ∀ᶠ F in atTop, mu u F X X (0 : Twist P) = 𝟙 _ := by
  filter_upwards [std_valid X.1] with F h
  rw [mu_play _ _ (by simp), play_zero, stamp_id h]

lemma mu_pin {p q : Pole} (h : p ≤ q) (a : K → ℚ) :
    ∀ᶠ F in atTop, mu u F (p, a) (q, a) (0 : Twist P) = roomIncl _ _ _ _ := by
  filter_upwards [std_valid p, std_valid q] with F hp hq
  rw [mu_play _ _ (by simp), play_zero, stamp_one _ _ _ hp hq (std_mono h)]

lemma mu_shift {a A : K → ℚ} (s : Shift a A) (p : Pole) :
    ∀ᶠ F in atTop, mu u F (p, a) (p, A) (shiftX P s.x) = s.hom P (cv u F) (std p) := by
  classical
  have d : A - (a + s.x) = s.y := sub_eq_iff_eq_add.mpr (s.add.symm.trans (by abel))
  have e : (padded (p, a) (p, A) (shiftX P s.x)).play = s.xy P := by
    funext n
    simp [padded, play_add, width_shiftX _ s.x_nonneg, d, play_shiftX _ s.x_nonneg,
      play_shiftY _ s.y_nonneg, ←Sec.XY_add, Shift.xy]
  have i : ink a A (s.xy P) = s.mat P := by
    funext n
    apply Matrix.ext_of_mulVec_single; intro
    rw [ink_mulVec]
    exact funext fun _ => coeff_raise ..
  filter_upwards [std_valid p] with F hp
  have h : Ready u F (p, a) (p, A) (s.xy P) := ⟨hp, hp, by rw [i]; exact s.matBound ..⟩
  rw [mu, e, h.stamp_eq, i]
  rfl

end Mixed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
