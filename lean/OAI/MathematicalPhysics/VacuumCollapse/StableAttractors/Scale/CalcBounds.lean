module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom

/-!
# Power bounds

Arithmetic for `K.Bd`, `K.Lo` etc., Chapter Conv's assessments in powers.
A key principle: any moderate nonnegligible sequence has an exact size
exponent (the negative of its valuation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

public section
noncomputable section

variable {K : Scale} {a b : ℝ} {E F : ℋ (Type*)}

/-!
## Bare norm

Allow bounds on any `Norm` (think “a measurement”, without axioms)
first; this gives inexpensive signatures even for applications in normed
spaces, and some lemmas below thus have asymmetric pairs (e.g. moving
a norm from the object `x` to the estimate can be free in one direction,
require nonnegativity in the other).
-/

section
variable [∀ [Cur], Norm E] {x x' : ℋ E}

theorem Bd.mono (hx : K.Bd a x) (hab : a ≤ b) : K.Bd b x :=
  fun c h => hx c (hab.trans_lt h)

theorem Lo.mono (hx : K.Lo a x) (hba : b ≤ a) : K.Lo b x :=
  fun c h => hx c (h.trans_le hba)

theorem Bd.close (hx : ∀ c, b < c → K.Bd c x) : K.Bd b x := by
  intro c h
  obtain ⟨d, hd, hd'⟩ := exists_between h
  exact hx d hd c hd'

theorem Lo.close (hx : ∀ c, c < b → K.Lo c x) : K.Lo b x := by
  intro c h
  obtain ⟨d, hd, hd'⟩ := exists_between h
  exact hx d hd' c hd

theorem Bd.ev_lt [∀ [Cur], Norm F] {y : ℋ F} (hx : K.Bd a x) (hy : K.Lo b y)
    (hab : a < b) : Ev (‖x‖ < ‖y‖) := by
  obtain ⟨d, hd, hd'⟩ := exists_between hab
  obtain ⟨c, hc, hc'⟩ := exists_between hd
  evt [hx _ hc, hy _ hd'] with hx hy
  exact hx.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt K.one_lt hc').trans_le hy)

theorem Lo.le (hx : K.Lo a x) (hx' : K.Bd b x) : a ≤ b := by
  apply le_of_not_gt
  intro h
  apply Ev.const_iff.mp
  evt [hx'.ev_lt hx h] with h
  exact lt_irrefl _ h

theorem Bd.of_le (h : Ev (‖x‖ ≤ K.val ^ b)) : K.Bd b x :=
  fun _ hc => h.mono fun h => h.trans (Real.rpow_le_rpow_of_exponent_le K.one_lt.le hc.le)

theorem Lo.of_ge (h : Ev (K.val ^ b ≤ ‖x‖)) : K.Lo b x :=
  fun _ hc => h.mono fun h => (Real.rpow_le_rpow_of_exponent_le K.one_lt.le hc.le).trans h

theorem not_bd_iff : ¬ K.Bd b x ↔ ∃ c > b, K.Lo c x := by
  constructor
  · intro h
    obtain ⟨c, h⟩ := not_forall.mp h
    obtain ⟨hc, h⟩ := not_forall.mp h
    exact ⟨c, hc, Lo.of_ge ((Ev.not_iff.mpr h).mono fun h => (lt_of_not_ge h).le)⟩
  · rintro ⟨_, hc, h⟩ h'
    exact hc.not_ge (h.le h')

theorem not_lo_iff : ¬ K.Lo b x ↔ ∃ c < b, K.Bd c x := by
  constructor
  · intro h
    obtain ⟨c, h⟩ := not_forall.mp h
    obtain ⟨hc, h⟩ := not_forall.mp h
    exact ⟨c, hc, Bd.of_le ((Ev.not_iff.mpr h).mono fun h => (lt_of_not_ge h).le)⟩
  · rintro ⟨_, hc, h⟩ h'
    exact hc.not_ge (h'.le h)

theorem bd_or_lo (K : Scale) (b : ℝ) (x : ℋ E) : K.Bd b x ∨ K.Lo b x := by
  by_cases h : K.Bd b x
  · exact .inl h
  obtain ⟨_, hc, h⟩ := not_bd_iff.mp h
  exact .inr (h.mono hc.le)

theorem Mag.bd (hx : K.Mag b x) : K.Bd b x := hx.1

theorem Mag.lo (hx : K.Mag b x) : K.Lo b x := hx.2

theorem Mag.unique (hx : K.Mag a x) (hx' : K.Mag b x) : a = b :=
  le_antisymm (hx.lo.le hx'.bd) (hx'.lo.le hx.bd)

theorem Bd.modt (hx : K.Bd b x) : K.Modt x := ⟨_, hx⟩

theorem Negl.modt (hx : K.Negl x) : K.Modt x := (hx 0).modt

theorem Lo.not_negl (hx : K.Lo b x) : ¬ K.Negl x := by
  obtain ⟨c, hc⟩ := exists_lt b
  exact fun h => hc.not_ge (hx.le (h c))

theorem not_negl_iff : ¬ K.Negl x ↔ ∃ b, K.Lo b x := by
  constructor
  · intro h
    obtain ⟨_, h⟩ := not_forall.mp h
    obtain ⟨_, _, h⟩ := not_bd_iff.mp h
    exact ⟨_, h⟩
  · rintro ⟨_, h⟩
    exact h.not_negl

/-- Existence of valuation (expressed as an exact size exponent `b`, i.e.,
valuation `-b`). -/
theorem Modt.mag (hx : K.Modt x) (hxn : ¬ K.Negl x) : ∃ b, K.Mag b x := by
  obtain ⟨l, hl⟩ := not_negl_iff.mp hxn
  let s := {b | K.Bd b x}
  have hs : s.Nonempty := hx
  have hl : BddBelow s := ⟨l, fun _ hb => hl.le hb⟩
  refine ⟨sInf s, ?_, ?_⟩
  · refine Bd.close fun c hc => ?_
    obtain ⟨d, hd, hd'⟩ := exists_lt_of_csInf_lt hs hc
    exact Bd.mono hd hd'.le
  · by_contra h
    obtain ⟨c, hc, h⟩ := not_lo_iff.mp h
    exact hc.not_ge (csInf_le hl h)

theorem Bd.mono_left [∀ [Cur], Norm F] {y : ℋ F} (hx : K.Bd b x)
    (h : Ev (‖y‖ ≤ ‖x‖)) : K.Bd b y := by
  intro c hc
  evt [hx c hc, h] with hx h
  exact h.trans hx

theorem Lo.mono_left [∀ [Cur], Norm F] {y : ℋ F} (hx : K.Lo b x)
    (h : Ev (‖x‖ ≤ ‖y‖)) : K.Lo b y := by
  intro c hc
  evt [hx c hc, h] with hx h
  exact hx.trans h

theorem Bd.congr (hx : K.Bd b x) (h : Ev (x = x')) : K.Bd b x' :=
  hx.mono_left (h.mono fun h => le_of_eq (congrArg _ h.symm))

theorem Lo.congr (hx : K.Lo b x) (h : Ev (x = x')) : K.Lo b x' :=
  hx.mono_left (h.mono fun h => le_of_eq (congrArg _ h))

theorem Mag.congr (hx : K.Mag b x) (h : Ev (x = x')) : K.Mag b x' :=
  ⟨hx.bd.congr h, hx.lo.congr h⟩

theorem Modt.congr (hx : K.Modt x) (h : Ev (x = x')) : K.Modt x' :=
  hx.elim fun _ hb => (hb.congr h).modt

theorem Negl.congr (hx : K.Negl x) (h : Ev (x = x')) : K.Negl x' :=
  fun b => (hx b).congr h

theorem bd_iff_dom : K.Bd b x ↔ K.g.Dom x (K.val ^ b) := by
  constructor
  · rintro h ε hε
    evt [h _ (lt_add_of_pos_left b hε)] with h
    rwa [abs_of_pos (Real.rpow_pos_of_pos K.pos _), ← Real.rpow_add K.pos]
  · rintro h c hc
    evt [h _ (sub_pos.mpr hc)] with h
    rwa [abs_of_pos (Real.rpow_pos_of_pos K.pos _), ← Real.rpow_add K.pos,
      sub_add_cancel] at h

theorem Bd.dom (hx : K.Bd b x) : K.g.Dom x (K.val ^ b) := bd_iff_dom.mp hx

theorem Bd.of_dom : K.g.Dom x (K.val ^ b) → K.Bd b x := bd_iff_dom.mpr

theorem Lo.dom (hx : K.Lo b x) : K.g.Dom (K.val ^ b) ‖x‖ := by
  intro ε hε
  evt [hx (b - ε) (sub_lt_self _ hε)] with h
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos K.pos _)]
  have h' := mul_le_mul_of_nonneg_left (h.trans (le_abs_self _))
    (Real.rpow_pos_of_pos K.pos ε).le
  rwa [← Real.rpow_add K.pos, add_sub_cancel] at h'

theorem Bd.of_norm (hx : K.Bd b ‖x‖) : K.Bd b x :=
  hx.mono_left (Ev.all (le_abs_self _))

theorem Lo.norm (hx : K.Lo b x) : K.Lo b ‖x‖ :=
  hx.mono_left (Ev.all (le_abs_self _))

theorem of_dom_bd {y : ℋ ℝ} (h : K.g.Dom x y) (hy : K.Bd b y) : K.Bd b x :=
  Bd.of_dom (h.trans hy.dom)

theorem Bd.dom_of_lo {y : ℋ ℝ} (h : K.Bd b x) (hy : K.Lo b y) :
    K.g.Dom x y :=
  (h.dom.trans hy.dom).mono (Ev.all (le_of_eq (abs_abs _)))

theorem Bd.zero_iff : K.Bd 0 x ↔ K.g.Dom x 1 := by
  simpa only [Real.rpow_zero] using (bd_iff_dom (x := x) (K := K) (b := 0))

end

/-! ## Arithmetic -/

section
variable [∀ [Cur], SeminormedAddCommGroup E] {x : ℋ E}

theorem Bd.norm (hx : K.Bd b x) : K.Bd b ‖x‖ :=
  hx.mono_left (Ev.all (le_of_eq (norm_norm _)))

theorem Lo.of_norm (hx : K.Lo b ‖x‖) : K.Lo b x :=
  hx.mono_left (Ev.all (le_of_eq (norm_norm _)))

theorem Mag.norm (hx : K.Mag b x) : K.Mag b ‖x‖ :=
  ⟨hx.bd.norm, hx.lo.norm⟩

theorem Mag.of_norm (hx : K.Mag b ‖x‖) : K.Mag b x :=
  ⟨Bd.of_norm hx.bd, Lo.of_norm hx.lo⟩

theorem Lo.of_dom (h : K.g.Dom (K.val ^ b) ‖x‖) : K.Lo b x := by
  intro c hc
  evt [h _ (sub_pos.mpr hc)] with h
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos K.pos _),
    abs_of_nonneg (norm_nonneg _)] at h
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos K.pos (b - c))
  rwa [← Real.rpow_add K.pos, sub_add_cancel]

theorem lo_iff_dom : K.Lo b x ↔ K.g.Dom (K.val ^ b) ‖x‖ :=
  ⟨Lo.dom, Lo.of_dom⟩

theorem Lo.ne_zero (h : K.Lo b x) : Ev (x ≠ 0) := by
  obtain ⟨c, hc⟩ := exists_lt b
  evt [h c hc] with h
  intro hx
  rw [hx, norm_zero] at h
  exact (Real.rpow_pos_of_pos K.pos _).not_ge h

theorem Bd.zero : K.Bd b (0 : ℋ E) :=
  Bd.of_dom Gauge.Dom.zero

theorem Negl.zero : K.Negl (0 : ℋ E) := fun _ => Bd.zero

theorem Bd.neg (h : K.Bd b x) : K.Bd b (-x) :=
  h.mono_left (Ev.all (le_of_eq (norm_neg _)))

theorem Lo.neg (h : K.Lo b x) : K.Lo b (-x) :=
  h.mono_left (Ev.all (le_of_eq (norm_neg _).symm))

theorem Mag.neg (h : K.Mag b x) : K.Mag b (-x) :=
  ⟨h.bd.neg, h.lo.neg⟩

variable {y : ℋ E}

theorem Bd.add (hx : K.Bd b x) (hy : K.Bd b y) : K.Bd b (x + y) :=
  of_dom (hx.dom.add hy.dom)

theorem Bd.sub (hx : K.Bd b x) (hy : K.Bd b y) : K.Bd b (x - y) :=
  of_dom (hx.dom.sub hy.dom)

theorem Bd.add_max (hx : K.Bd a x) (hy : K.Bd b y) : K.Bd (max a b) (x + y) :=
  (hx.mono (le_max_left ..)).add (hy.mono (le_max_right ..))

theorem Bd.sub_max (hx : K.Bd a x) (hy : K.Bd b y) : K.Bd (max a b) (x - y) :=
  (hx.mono (le_max_left ..)).sub (hy.mono (le_max_right ..))

theorem Bd.sum {ι : Type*} (s : Finset ι) {f : ℋ (ι → E)}
    (h : ∀ i ∈ s, K.Bd b (f i)) :
    K.Bd b (∑ i ∈ s, f i) :=
  Bd.of_dom (Gauge.Dom.sum s fun i hi => (h i hi).dom)

theorem Lo.add (hx : K.Lo b x) (hy : ¬ K.Lo b y) : K.Lo b (x + y) := by
  by_contra h
  obtain ⟨a, ha, h⟩ := not_lo_iff.mp h
  obtain ⟨a', ha', hy⟩ := not_lo_iff.mp hy
  have H := (h.sub_max hy).congr (Ev.all (add_sub_cancel_right x y))
  exact (max_lt ha ha').not_ge (hx.le H)

theorem Mag.add (hx : K.Mag b x) (hy : ¬ K.Lo b y) : K.Mag b (x + y) :=
  ⟨hx.bd.add ((bd_or_lo ..).resolve_right hy), hx.lo.add hy⟩

theorem Modt.norm (hx : K.Modt x) : K.Modt ‖x‖ :=
  hx.elim fun _ h => h.norm.modt

theorem Modt.neg (hx : K.Modt x) : K.Modt (-x) :=
  hx.elim fun _ h => h.neg.modt

theorem Modt.add (hx : K.Modt x) (hy : K.Modt y) : K.Modt (x + y) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact (hx.add_max hy).modt

theorem Modt.sub (hx : K.Modt x) (hy : K.Modt y) : K.Modt (x - y) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact (hx.sub_max hy).modt

theorem Negl.norm (hx : K.Negl x) : K.Negl ‖x‖ :=
  fun b => (hx b).norm

theorem Negl.neg (hx : K.Negl x) : K.Negl (-x) :=
  fun b => (hx b).neg

theorem Negl.add (hx : K.Negl x) (hy : K.Negl y) : K.Negl (x + y) :=
  fun b => (hx b).add (hy b)

theorem Negl.sub (hx : K.Negl x) (hy : K.Negl y) : K.Negl (x - y) :=
  fun b => (hx b).sub (hy b)

theorem Bd.smul [∀ [Cur], SeminormedAddCommGroup F]
    [∀ [Cur], SMulZeroClass E F] [∀ [Cur], IsBoundedSMul E F] {z : ℋ F}
    (hx : K.Bd a x) (hz : K.Bd b z) : K.Bd (a + b) (x • z) :=
  Bd.of_dom <|
    (hx.dom.smul hz.dom).congr_right (Ev.all (Real.rpow_add K.pos _ _).symm)

end

theorem pow_mag (K : Scale) (b : ℝ) : K.Mag b (K.val ^ b) :=
  ⟨Bd.of_dom Gauge.Dom.refl, Lo.of_dom Gauge.Dom.self_norm⟩

theorem val_mag (K : Scale) : K.Mag 1 K.val :=
  (pow_mag K 1).congr (Ev.all (Real.rpow_one _))

theorem const_bd (K : Scale) {M : Type*} [Norm M] (x : M) : K.Bd 0 x :=
  Bd.zero_iff.mpr (Gauge.Dom.const x)

theorem const_mag (K : Scale) {M : Type*} [NormedAddCommGroup M] {x : M}
    (hx : x ≠ 0) : K.Mag 0 x := by
  refine ⟨const_bd K x, Lo.of_dom (Gauge.Dom.of_const (C := ‖x‖⁻¹) ?_)⟩
  evt []
  rw [Real.rpow_zero, norm_one, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

section
variable [∀ [Cur], NonUnitalSeminormedRing E] {x y : ℋ E}

theorem Bd.mul (hx : K.Bd a x) (hy : K.Bd b y) : K.Bd (a + b) (x * y) :=
  Bd.of_dom <|
    (hx.dom.mul hy.dom).congr_right (Ev.all (Real.rpow_add K.pos _ _).symm)

theorem Modt.mul (hx : K.Modt x) (hy : K.Modt y) : K.Modt (x * y) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact (hx.mul hy).modt

theorem Negl.mul_modt (hx : K.Negl x) (hy : K.Modt y) : K.Negl (x * y) := by
  obtain ⟨a, hy⟩ := hy
  intro b
  exact ((hx (b - a)).mul hy).mono (sub_add_cancel ..).le

theorem Modt.mul_negl (hx : K.Modt x) (hy : K.Negl y) : K.Negl (x * y) := by
  obtain ⟨a, hx⟩ := hx
  intro b
  exact (hx.mul (hy (b - a))).mono (add_sub_cancel ..).le

end

theorem Bd.pow [∀ [Cur], SeminormedRing E] [∀ [Cur], NormOneClass E]
    {x : ℋ E} (hx : K.Bd b x) (n : ℕ) : K.Bd (b * n) (x ^ n) :=
  Bd.of_dom <| (hx.dom.pow n).congr_right (Ev.all (Real.rpow_mul_natCast K.pos.le _ _).symm)

section
variable [∀ [Cur], NormedDivisionRing E] {x y : ℋ E}

theorem Lo.mul (hx : K.Lo a x) (hy : K.Lo b y) : K.Lo (a + b) (x * y) :=
  Lo.of_dom <| ((hx.dom.mul hy.dom).congr (Ev.all (Real.rpow_add K.pos _ _).symm)).congr_right
    (Ev.all (norm_mul _ _).symm)

theorem Mag.mul (hx : K.Mag a x) (hy : K.Mag b y) : K.Mag (a + b) (x * y) :=
  ⟨hx.bd.mul hy.bd, hx.lo.mul hy.lo⟩

theorem Lo.pow (hx : K.Lo b x) (n : ℕ) : K.Lo (b * n) (x ^ n) :=
  Lo.of_dom <| ((hx.dom.pow n).congr
    (Ev.all (Real.rpow_mul_natCast K.pos.le _ _).symm)).congr_right
      (Ev.all (norm_pow _ _).symm)

theorem Mag.pow (hx : K.Mag b x) (n : ℕ) : K.Mag (b * n) (x ^ n) :=
  ⟨hx.bd.pow n, hx.lo.pow n⟩

theorem Lo.inv (hx : K.Lo b x) : K.Bd (-b) (x⁻¹) := by
  apply Bd.of_norm
  apply Bd.of_dom
  have h := hx.dom.inv_real (Ev.all (Real.rpow_pos_of_pos K.pos _).ne')
  exact (h.congr (Ev.all (norm_inv _).symm)).congr_right (Ev.all (Real.rpow_neg K.pos.le _).symm)

theorem Bd.inv (hx : K.Bd b x) (hn : Ev (x ≠ 0)) : K.Lo (-b) (x⁻¹) := by
  apply Lo.of_dom
  have h := hx.norm.dom.inv_real (hn.mono fun h => norm_ne_zero_iff.mpr h)
  exact (h.congr (Ev.all (Real.rpow_neg K.pos.le _).symm)).congr_right (Ev.all (norm_inv _).symm)

theorem Mag.inv (hx : K.Mag b x) : K.Mag (-b) (x⁻¹) :=
  ⟨hx.lo.inv, hx.bd.inv hx.lo.ne_zero⟩

theorem Bd.div (hx : K.Bd a x) (hy : K.Lo b y) : K.Bd (a - b) (x / y) := by
  rw [sub_eq_add_neg]
  exact (hx.mul hy.inv).congr (Ev.all (div_eq_mul_inv _ _).symm)

theorem Mag.div (hx : K.Mag a x) (hy : K.Mag b y) : K.Mag (a - b) (x / y) := by
  rw [sub_eq_add_neg]
  exact (hx.mul hy.inv).congr (Ev.all (div_eq_mul_inv _ _).symm)

end

/-- Convert pointwise power bounds to an internal uniform estimate. -/
theorem Bd.uniform {I : ℋ (Type*)} [∀ [Cur], Nonempty I]
    [∀ [Cur], Norm E] {x : ℋ (I → E)} {p : ℋ (I → Prop)}
    (h : ∀ i : ℋ I, Ev (p i) → K.Bd b (x i)) (c : ℝ) (hc : b < c) :
    Ev (∀ i, p i → ‖x i‖ ≤ K.val ^ c) := by
  rw [Ev.forall_dep]
  exact fun i => Ev.imp_iff.mpr fun hi => h i hi c hc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
