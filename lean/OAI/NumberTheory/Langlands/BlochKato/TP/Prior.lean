module

public import OAI.NumberTheory.Langlands.PinAPI
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Seam

/-!
# Single tape priors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections FundamentalCurve Filter

namespace Pole
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

/-- Nonnegative pole at this level. -/
structure Valid (q : LieQuotient K) (p : Pole K) : Prop where
  fits : Fits q p
  nonneg : 0 ≤ p

variable {q : LieQuotient K} {p r : Pole K}

/-- Anchor depth profile. -/
def depth (p : Pole K) : Profile K :=
  Anchor.profile (show 0 ≤ p.2 ⊔ 0 from le_sup_right)

lemma depth_apply (hp : 0 ≤ p) (x : TimeGroup K) : depth p x = p.2 x :=
  max_eq_left (hp.2 x)

@[simp] lemma depth_pin (p : Pin) : depth (pin K p) = 0 :=
  Profile.ext fun _ ↦ max_self _

@[simp] lemma depth_anchor {a : Anchor K} (h : 0 ≤ a) :
    depth (anchor a) = Anchor.profile h :=
  Profile.ext fun x ↦ max_eq_left (h x)

lemma width_add_mass_depth (hp : 0 ≤ p) :
    Pin.width p.1 + (depth p).mass = width p := by
  rw [depth, Anchor.mass_profile, sup_eq_left.mpr (show 0 ≤ p.2 from hp.2)]
  rfl

@[simp] lemma depth_sup (p r : Pole K) :
    depth (p ⊔ r) = depth p ⊔ depth r := by
  ext x
  change (p.2 x ⊔ r.2 x) ⊔ 0 = (p.2 x ⊔ 0) ⊔ (r.2 x ⊔ 0)
  rw [sup_sup_sup_comm _ (0 : ℝ), sup_idem]

lemma depth_jordan (p : Pole K) : (depth p).Jordan :=
  Anchor.jordan_profile _

namespace Fits

lemma fst (hp : Fits q p) : p.1.Fits q := hp.pin

lemma depth (hp : Fits q p) : OnLevel q p.depth :=
  hp.anchor.map (· ⊔ 0)

lemma neg (hp : Fits q p) : Fits q (-p) where
  pin := hp.pin.imp fun _ ⟨a, h⟩ ↦ ⟨a, h.neg⟩
  anchor := hp.anchor.map (- ·)

lemma smul (hp : Fits q p) (t : ℝ) : Fits q (t • p) where
  pin := hp.pin.imp fun _ ⟨a, h⟩ ↦ ⟨a, h.smul t⟩
  anchor := hp.anchor.map (t * ·)

lemma add (hp : Fits q p) (hr : Fits q r) : Fits q (p + r) where
  pin := hp.fst.add hr.fst
  anchor := hp.anchor.map₂ hr.anchor (· + ·)

lemma sup (hp : Fits q p) (hr : Fits q r) : Fits q (p ⊔ r) where
  pin := hp.fst.sup hr.fst
  anchor := hp.anchor.map₂ hr.anchor max

lemma inf (hp : Fits q p) (hr : Fits q r) : Fits q (p ⊓ r) := by
  simpa [neg_sup] using (hp.neg.sup hr.neg).neg

lemma sub (hp : Fits q p) (hr : Fits q r) : Fits q (p - r) := by
  simpa [sub_eq_add_neg] using hp.add hr.neg

lemma zero : Fits q 0 where
  pin := Pin.fits_zero q
  anchor := fun _ _ _ ↦ rfl

lemma eventually (p : Pole K) : ∀ᶠ q in atTop, Fits q p := by
  obtain ⟨F, h⟩ := p.1.eventually_galois.exists
  filter_upwards [eventually_ge_atTop (LieQuotient.artin K F), p.2.cylindrical.eventually]
    with q hq ha
  exact ⟨⟨_, hq, h⟩, ha⟩

end Fits

@[simp] lemma fits_pin (p : Pin) :
    Fits q (pin K p) ↔ p.Fits q :=
  ⟨fun h ↦ h.pin, fun h ↦ ⟨h, fun _ _ _ ↦ rfl⟩⟩

@[simp] lemma valid_pin (p : Pin) :
    Valid q (pin K p) ↔ p.Fits q ∧ 0 ≤ p :=
  ⟨fun h ↦ ⟨h.fits.pin, h.nonneg.1⟩, fun ⟨h, k⟩ ↦ ⟨(fits_pin _).mpr h, ⟨k, le_rfl⟩⟩⟩

lemma fits_pin_base (v : Place ℚ) : Fits q (pin K (Pin.base v)) :=
  (fits_pin _).mpr ⟨⊥, artin_bot_le q, Pin.through_base ..⟩

lemma fits_pin_H : Fits q (pin K Pin.H) := fits_pin_base _

lemma valid_pin_base (v : Place ℚ) : Valid q (pin K (Pin.base v)) :=
  ⟨fits_pin_base _, ⟨Pin.base_nonneg _, le_rfl⟩⟩

lemma valid_pin_H : Valid q (pin K Pin.H) := valid_pin_base _

@[simp] lemma fits_anchor (a : Anchor K) :
    Fits q (anchor a) ↔ OnLevel q a :=
  ⟨fun h ↦ h.anchor, fun h ↦ ⟨Pin.fits_zero q, h⟩⟩

@[simp] lemma valid_anchor (a : Anchor K) :
    Valid q (anchor a) ↔ OnLevel q a ∧ 0 ≤ a :=
  ⟨fun h ↦ ⟨h.fits.anchor, h.nonneg.2⟩, fun ⟨h, k⟩ ↦ ⟨(fits_anchor _).mpr h, ⟨le_rfl, k⟩⟩⟩

namespace Valid

lemma width_nonneg (hp : Valid q p) : 0 ≤ width p := Pole.width_nonneg hp.nonneg

lemma zero : Valid q 0 := ⟨.zero, le_rfl⟩

lemma of_le (hp : Valid q p) {q' : LieQuotient K} (h : q ≤ q') : Valid q' p :=
  ⟨hp.fits.of_le h, hp.nonneg⟩

lemma add (hp : Valid q p) (hr : Valid q r) : Valid q (p + r) :=
  ⟨hp.fits.add hr.fits, add_nonneg hp.nonneg hr.nonneg⟩

lemma sub (hp : Valid q p) (hr : Valid q r) (h : r ≤ p) : Valid q (p - r) :=
  ⟨hp.fits.sub hr.fits, sub_nonneg.mpr h⟩

lemma smul (hp : Valid q p) {c : ℝ} (hc : 0 ≤ c) : Valid q (c • p) :=
  ⟨hp.fits.smul _, smul_nonneg hc hp.nonneg⟩

lemma sup (hp : Valid q p) (hr : Valid q r) : Valid q (p ⊔ r) :=
  ⟨hp.fits.sup hr.fits, le_sup_of_le_left hp.nonneg⟩

lemma inf (hp : Valid q p) (hr : Valid q r) : Valid q (p ⊓ r) :=
  ⟨hp.fits.inf hr.fits, le_inf hp.nonneg hr.nonneg⟩

end Valid

lemma Fits.diff (hp : Fits q p) (hr : Fits q r) (h : r ≤ p) : Valid q (p - r) :=
  ⟨hp.sub hr, sub_nonneg.mpr h⟩

end Pole

namespace Deck

open scoped Ac

variable {B : Base} {T : Tower B} {q : LieQuotient T.K} (X Y : Deck q)

/-- Requiring prior vanishing. -/
def prior (p : Pole T.K) : X.source.Cut :=
  kPin q X.label X.w p.1 ⊓ X.ker p.depth

variable [B.Valid]

/-- Square on the seam. -/
def Z (f : Profile T.K) (p r : Pole T.K) : Sb (X.space ⊗ₒ Y.space) :=
  ((X.prior p).tensor (Y.prior r)) ⊓ X.J Y f

end Deck

/-- Prior rank measurement. -/
class PriorAPI : Prop extends MasterAPI, KnobAPI where
  width {B : Base} [B.Valid] {T : Tower B} [T.Valid] [B.R.NeutralTensor] [SecondCountableTopology T.K]
    {q : LieQuotient T.K} (X : Deck q) (hx : 0 ≤ X.w) {p : Pole T.K} (hp : Pole.Valid q p) :
    rk (X.prior p) = max (X.w - Pole.width p) 0

namespace Deck

open CategoryTheory.Langlands

open scoped Ac
variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [B.R.NeutralTensor]
  [SecondCountableTopology T.K]
  {q : LieQuotient T.K} (X Y : Deck q) (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w)
  {p r p' r' : Pole T.K}

include hx
section

variable [MasterAPI] [KnobAPI]

omit [KnobAPI] [B.R.NeutralTensor] in
lemma prior_pin (p : Pin) :
    X.prior (Pole.pin T.K p) = kPin q X.label X.w p := by
  simp [prior, X.ker_zero hx]

omit [MasterAPI] in
lemma prior_anchor {a : Anchor T.K} (ha : 0 ≤ a) :
    X.prior (Pole.anchor a) = X.ker (Anchor.profile ha) := by
  simp [prior, ha, (X.valid.knob hx).zero]

lemma prior_zero : X.prior 0 = ⊤ := by
  simpa only [map_zero, (X.valid.knob hx).zero] using X.prior_pin hx 0

lemma prior_sup (hp : Pole.Valid q p) (hr : Pole.Valid q r) :
    X.prior (p ⊔ r) = X.prior p ⊓ X.prior r := by
  unfold prior
  rw [Prod.fst_sup, (X.valid.knob hx).sup hp.nonneg.1 hp.fits.fst hr.nonneg.1 hr.fits.fst,
    Pole.depth_sup, X.ker_sup hx hp.fits.depth hr.fits.depth, inf_inf_inf_comm]

lemma prior_anti (hp : Pole.Valid q p) (hr : Pole.Valid q r) (h : p ≤ r) :
    X.prior r ≤ X.prior p := by
  simpa [sup_eq_right.mpr h] using (X.prior_sup hx hp hr).le.trans inf_le_left

variable {q' : LieQuotient T.K}

lemma lower_prior (h : q' ≤ q) (hp : Pole.Valid q' p) :
    (X.lower h).prior p = X.prior p := by
  unfold prior
  rw [X.lower_ker h hp.fits.depth]
  exact congrArg (· ⊓ _) ((X.valid.knob hx).post h hp.nonneg.1 hp.fits.fst)

lemma prior_lower (hp : Pole.Valid q p) :
    X.w - Pole.width p ≤ rk (X.prior p) := by
  rw [prior, ← Pole.width_add_mass_depth hp.nonneg]
  have h₁ := rk_sup_add_rk_inf (kPin q X.label X.w p.1) (X.ker p.depth)
  have h₂ : rk (kPin q X.label X.w p.1 ⊔ X.ker p.depth) ≤ X.w :=
    (rk_mono le_top).trans (X.top_rk hx).le
  rw [(X.valid.knob hx).rank hp.nonneg.1 hp.fits.fst, X.mult, one_mul,
    X.ker_rk hx hp.fits.depth] at h₁
  linarith [le_max_left (X.w - Pin.width p.1) 0, le_max_left (X.w - p.depth.mass) 0]

include hy
variable {f g : Profile T.K}

lemma Z_master (f : Profile T.K) : X.Z Y f 0 0 = X.J Y f := by
  simp [Z, X.prior_zero hx, Y.prior_zero hy]

omit [B.R.NeutralTensor] [KnobAPI] in
lemma Z_zero (p r : Pole T.K) :
    X.Z Y 0 p r = (X.prior p).tensor (Y.prior r) := by
  simp [Z, X.J_zero Y hx hy]

lemma Z_sup (hf : OnLevel q f) (h : Continuous f)
    (hg : OnLevel q g) (h' : Continuous g)
    (hp : Pole.Valid q p) (hr : Pole.Valid q r)
    (hp' : Pole.Valid q p') (hr' : Pole.Valid q r') :
    X.Z Y (f ⊔ g) (p ⊔ p') (r ⊔ r') =
      X.Z Y f p r ⊓ X.Z Y g p' r' := by
  simp only [Z, X.J_sup Y hx hy hf h hg h', X.prior_sup hx hp hp', Y.prior_sup hy hr hr',
    Sb.tensor_eq_inf, (tLeft_exact _).sub_inf, (tRight_exact _).sub_inf]
  rw [inf_inf_inf_comm ((tRight _).sub _), inf_inf_inf_comm]

lemma lower_Z (h : q' ≤ q) (hf : OnLevel q' f) (hc : Continuous f)
    (hp : Pole.Valid q' p) (hr : Pole.Valid q' r) :
    (X.lower h).Z (Y.lower h) f p r = X.Z Y f p r := by
  unfold Z
  rw [X.lower_J Y hx hy h hf hc, X.lower_prior hx h hp, Y.lower_prior hy h hr]

omit [B.R.NeutralTensor] [KnobAPI] in
lemma Z_dual (hf : OnLevel q f) (h : Continuous f) (p r : Pole T.K) :
    (tBraid _ _).sub (X.Z Y f p r) = Y.Z X f.dual r p := by
  rw [Z, OrderIso.map_inf, X.J_dual Y hx hy hf h, Z]
  exact congrArg (· ⊓ _) (Sb.braid_push_tensor ..)

end
variable [PriorAPI]

lemma prior_rk (hp : Pole.Valid q p) : rk (X.prior p) = max (X.w - Pole.width p) 0 :=
  PriorAPI.width X hx hp

lemma prior_rank (hp : Pole.Valid q p) (h : Pole.width p ≤ X.w) :
    rk (X.prior p) = X.w - Pole.width p :=
  (X.prior_rk hx hp).trans (max_eq_left (sub_nonneg.mpr h))

lemma prior_bot (hp : Pole.Valid q p) (h : X.w ≤ Pole.width p) : X.prior p = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  simp [X.prior_rk hx hp, h]

omit hx in
lemma prior_inf (hp : Pole.Valid q p) (hr : Pole.Valid q r)
    (h : Pole.width (p ⊔ r) ≤ X.w) :
    X.prior (p ⊓ r) = X.prior p ⊔ X.prior r := by
  have hx := (hp.sup hr).width_nonneg.trans h
  have hmin := hp.inf hr
  refine (eq_of_le_of_rk_ge (sup_le (X.prior_anti hx hmin hp inf_le_left)
    (X.prior_anti hx hmin hr inf_le_right)) ?_).symm
  have a := congrArg Pole.width (inf_add_sup p r)
  simp only [map_add] at a
  have h₁ := (Pole.width_mono le_sup_left).trans h
  have h₂ := (Pole.width_mono le_sup_right).trans h
  have b := rk_sup_add_rk_inf (X.prior p) (X.prior r)
  rw [← X.prior_sup hx hp hr, X.prior_rank hx (hp.sup hr) h, X.prior_rank hx hp h₁,
    X.prior_rank hx hr h₂] at b
  rw [X.prior_rank hx hmin ((Pole.width_mono inf_le_left).trans h₁)]
  linarith

end Deck
end OAI.NumberTheory.Langlands.BlochKato.TP
