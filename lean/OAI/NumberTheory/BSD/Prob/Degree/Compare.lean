module

public import OAI.NumberTheory.BSD.Prob.Degree.Ops
public import OAI.NumberTheory.BSD.Prob.Degree.Tilt
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {L : Type*} [RankLat L] {D E F : Degree L}
  {a b a' b' x y : L} {s t : ℝ}

/-- Strong degree order. -/
structure Below (D E : Degree L) : Prop where
  reg (x : L) : D.reg x ↔ E.reg x
  incr {x y : L} : D.reg x → D.reg y → x ≤ y → D.d y - D.d x ≤ E.d y - E.d x

@[refl] lemma below_refl (D : Degree L) : D.Below D :=
  ⟨fun _ => Iff.rfl, fun _ _ _ => le_rfl⟩

namespace Below
variable (h : D.Below E)
include h

lemma reg_eq : D.reg = E.reg := funext fun x => propext (h.reg x)

lemma mp (hx : D.reg x) : E.reg x := (h.reg x).mp hx

lemma mpr (hx : E.reg x) : D.reg x := (h.reg x).mpr hx

lemma trans (g : E.Below F) : D.Below F :=
  ⟨fun x => (h.reg x).trans (g.reg x), fun hx hy hxy =>
    (h.incr hx hy hxy).trans (g.incr (h.mp hx) (h.mp hy) hxy)⟩

lemma d (hx : D.reg x) : D.d x ≤ E.d x := by
  simpa using h.incr D.reg_bot hx bot_le

lemma d_le : D.d ≤ E.d := by
  intro x
  by_cases hx : D.reg x
  · exact h.d hx
  · rw [D.d_eq_zero hx, E.d_eq_zero ((h.reg x).not.mp hx)]

lemma extd : D.extd ≤ E.extd := by
  intro x
  by_cases hx : D.reg x
  · rw [D.extd_eq hx, E.extd_eq (h.mp hx), WithBot.coe_le_coe]
    exact h.d hx
  · rw [D.extd_not hx]
    exact bot_le

lemma d_sub_le_top (hx : D.reg x) :
    E.d x - D.d x ≤ E.d ⊤ - D.d ⊤ := by
  cash only [h.incr hx D.reg_top le_top]

lemma eq (ht : E.d ⊤ ≤ D.d ⊤) : D = E :=
  Degree.ext _ _ h.reg fun _ hx => by cash only [h.d hx, h.d_sub_le_top hx, ht]

lemma antisymm (g : E.Below D) : D = E := h.eq (g.d E.reg_top)

lemma supermod (hx : D.reg x) (hy : E.reg y) :
    D.d x + E.d y ≤ D.d (x ⊓ y) + E.d (x ⊔ y) := by
  cash only [D.supermod hx (h.mpr hy),
    h.incr (h.mpr hy) (D.reg_sup hx (h.mpr hy)) le_sup_right]

lemma supermod_extd (x y : L) :
    D.extd x + E.extd y ≤ D.extd (x ⊓ y) + E.extd (x ⊔ y) := by
  by_cases hx : D.reg x
  · by_cases hy : E.reg y
    · rw [D.extd_eq hx, E.extd_eq hy, D.extd_eq (D.reg_inf hx (h.mpr hy)),
        E.extd_eq (E.reg_sup (h.mp hx) hy), ← WithBot.coe_add, ← WithBot.coe_add,
        WithBot.coe_le_coe]
      exact h.supermod hx hy
    · simp [E.extd_not hy]
  · simp [D.extd_not hx]

end Below

lemma below_iff_supermod_extd :
    D.Below E ↔ ∀ x y, D.extd x + E.extd y ≤ D.extd (x ⊓ y) + E.extd (x ⊔ y) := by
  refine ⟨Below.supermod_extd, fun h => ?_⟩
  have reg x : D.reg x ↔ E.reg x := by
    constructor
    · intro hx
      by_contra hn
      simpa [E.extd_not hn, D.extd_eq hx] using h x ⊥
    · intro hx
      by_contra hn
      simpa [D.extd_not hn, E.extd_eq hx, ← WithBot.coe_add] using h ⊤ x
  refine ⟨reg, fun {x y} hx hy hxy => ?_⟩
  have e := h y x
  rw [inf_eq_right.mpr hxy, sup_eq_left.mpr hxy, D.extd_eq hy,
    E.extd_eq ((reg x).mp hx), D.extd_eq hx, E.extd_eq ((reg y).mp hy),
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at e
  cash only [e]

/-! ## Operations -/

namespace Below
variable (h : D.Below E)
include h

lemma scale (c : ℝ) : (D.scale c).Below (E.scale c) := by
  refine ⟨h.reg, fun hx hy hxy => ?_⟩
  simp only [d_scale_eq, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (h.incr hx hy hxy) (le_max_right ..)

lemma shift_mono (hst : s ≤ t) : (D.shift s).Below (E.shift t) := by
  refine ⟨h.reg, fun hx hy hxy => ?_⟩
  rw [D.d_shift hx, D.d_shift hy, E.d_shift (h.mp hx), E.d_shift (h.mp hy)]
  cash only [h.incr hx hy hxy, hst, len_mono hxy]

lemma shift (t : ℝ) : (D.shift t).Below (E.shift t) := h.shift_mono le_rfl

lemma tilt_mono {f g : ShaFiniteness.F L} (hfg : f ≤ g) : (D.tilt f).Below (E.tilt g) := by
  refine ⟨h.reg, fun {x y} hx hy hxy => ?_⟩
  rw [D.d_tilt hx, D.d_tilt hy, E.d_tilt (h.mp hx), E.d_tilt (h.mp hy),
    add_sub_add_comm, add_sub_add_comm (E.d y)]
  exact add_le_add (h.incr hx hy hxy) (pair_mono_diff (ind_mono (X := ShaFiniteness.F L) hxy) hfg)

lemma tilt (f : ShaFiniteness.F L) : (D.tilt f).Below (E.tilt f) := h.tilt_mono le_rfl

lemma restrict {L' : Type*} [RankLat L'] {f : L' → L} {rb rt rb' rt' fi fs} :
    (D.restrict f rb rt fi fs).Below (E.restrict f rb' rt' fi fs) := by
  refine ⟨fun x => h.reg _, fun {x y} hx hy hxy => ?_⟩
  change D.reg (f x) at hx
  change D.reg (f y) at hy
  rw [D.d_restrict hx, D.d_restrict hy, E.d_restrict (h.mp hx), E.d_restrict (h.mp hy),
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  exact h.incr hx hy (inf_eq_left.mp (by rw [← fi, inf_eq_left.mpr hxy]))

lemma interval [Fact (a ≤ b)] (ha : D.reg a) (hb : D.reg b) :
    (D.interval ha hb).Below (E.interval (h.mp ha) (h.mp hb)) :=
  h.restrict

end Below

lemma below_shift (D : Degree L) (hst : s ≤ t) : (D.shift s).Below (D.shift t) :=
  D.below_refl.shift_mono hst

lemma below_tilt (D : Degree L) {f g : ShaFiniteness.F L} (hfg : f ≤ g) :
    (D.tilt f).Below (D.tilt g) :=
  D.below_refl.tilt_mono hfg

lemma RegularUSC.tilt (h : D.RegularUSC) (f : ShaFiniteness.F L) : (D.tilt f).RegularUSC :=
  h.addRegular ((continuous_ind (X := ShaFiniteness.F L)).pair continuous_const)

lemma below_shift_iff_shift_neg_below :
    D.Below (E.shift t) ↔ (D.shift (-t)).Below E := by
  constructor
  · intro h
    simpa using h.shift (-t)
  · intro h
    simpa [shift_shift] using h.shift t

lemma shift_below_iff (hr : ∀ x, D.reg x ↔ E.reg x) :
    (D.shift t).Below E ↔
      ∀ x y, D.reg x → D.reg y → x ≤ y →
        t * (len y - len x) ≤ (E.d y - E.d x) - (D.d y - D.d x) := by
  constructor
  · intro h x y hx hy hxy
    have e := h.incr hx hy hxy
    rw [D.d_shift hx, D.d_shift hy] at e
    cash only [e]
  · intro h
    refine ⟨hr, fun hx hy hxy => ?_⟩
    rw [D.d_shift hx, D.d_shift hy]
    cash only [h _ _ hx hy hxy]

lemma below_shift_iff (hr : ∀ x, D.reg x ↔ E.reg x) :
    E.Below (D.shift t) ↔
      ∀ x y, D.reg x → D.reg y → x ≤ y →
        (E.d y - E.d x) - (D.d y - D.d x) ≤ t * (len y - len x) := by
  constructor
  · intro h x y hx hy hxy
    have e := h.incr ((hr x).mp hx) ((hr y).mp hy) hxy
    rw [D.d_shift hx, D.d_shift hy] at e
    cash only [e]
  · intro h
    refine ⟨fun x => (hr x).symm, fun {x y} hx hy hxy => ?_⟩
    have hx := (hr x).mpr hx
    have hy := (hr y).mpr hy
    rw [D.d_shift hx, D.d_shift hy]
    cash only [h _ _ hx hy hxy]

namespace Below
variable (h : D.Below E)
include h

/-! ## Call and prefix comparison -/

lemma callBetween (ha : D.reg a) (hab : a ≤ b) :
    D.callBetween a b ≤ E.callBetween a b :=
  fun s => D.callBetween_le ha hab fun _ hx hxa hxb =>
    (sub_le_sub (h.incr ha hx hxa) le_rfl).trans (E.le_callBetween (h.mp hx) hxa hxb s)

lemma callOn (b : L) : D.callOn b ≤ E.callOn b := h.callBetween D.reg_bot bot_le

lemma call : D.call ≤ E.call := h.callOn _

lemma putBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    E.putBetween a b ≤ D.putBetween a b := by
  intro s
  refine E.putBetween_le (h.mp ha) hab fun _ hx hxa hxb => ?_
  cash only [h.incr (h.mpr hx) hb hxb, D.le_putBetween (h.mpr hx) hxa hxb s]

lemma putOn (hb : D.reg b) : E.putOn b ≤ D.putOn b :=
  h.putBetween D.reg_bot bot_le hb

lemma put : E.put ≤ D.put := h.putOn D.reg_top

lemma uncross (hx : D.OptBetween a b s x) (hy : E.OptBetween a' b' t y)
    (ha : a ≤ a') (hb : b ≤ b') (ht : t ≤ s) :
    D.OptBetween a b s (x ⊓ y) ∧ E.OptBetween a' b' t (x ⊔ y) ∧
      D.d x + E.d y = D.d (x ⊓ y) + E.d (x ⊔ y) ∧ (s-t) * gap x y = 0 := by
  have ri := D.reg_inf hx.reg (h.mpr hy.reg)
  have rs := E.reg_sup (h.mp hx.reg) hy.reg
  have li := le_inf hx.lo (ha.trans hy.lo)
  have ls : a' ≤ x ⊔ y := hy.lo.trans le_sup_right
  have ui : x ⊓ y ≤ b := inf_le_left.trans hx.hi
  have us := sup_le (hx.hi.trans hb) hy.hi
  refine ⟨⟨ri,li,ui,?_⟩, ⟨rs,ls,us,?_⟩, ?_, ?_⟩ <;>
    cash only [h.supermod hx.reg hy.reg, hx.eqBetween, hy.eqBetween, len_val x y,
      D.le_callBetween ri li ui s, E.le_callBetween rs ls us t,
      mul_nonneg (sub_nonneg.mpr ht) (gap_nonneg x y)] unfold [gap]

lemma le (hx : D.OptBetween a b s x) (hy : E.OptBetween a' b' t y)
    (ha : a ≤ a') (hb : b ≤ b') (ht : t < s) :
    x ≤ y :=
  gap_eq_zero.mp ((mul_eq_zero.mp (h.uncross hx hy ha hb ht.le).2.2.2).resolve_left
    (sub_pos.mpr ht).ne')

variable (hD : D.Closed) (hE : E.Closed)

section
include hD hE

lemma strictBetween (ha : D.reg a) (hab : a ≤ b) : D.strictBetween a b ≤ E.strictBetween a b := by
  intro s
  have p := h.uncross (hD.opt_strictBetween ha hab s) (hE.opt_strictBetween (h.mp ha) hab s)
    le_rfl le_rfl le_rfl
  exact p.1.strictBetween_le.trans inf_le_right

lemma strictOn (b : L) : D.strictOn b ≤ E.strictOn b :=
  h.strictBetween hD hE D.reg_bot bot_le

lemma strict : D.strict ≤ E.strict :=
  h.strictBetween hD hE D.reg_bot bot_le

lemma weakBetween (ha : D.reg a) (hab : a ≤ b) : D.weakBetween a b ≤ E.weakBetween a b := by
  intro s
  have p := h.uncross (hD.opt_weakBetween ha hab s) (hE.opt_weakBetween (h.mp ha) hab s)
    le_rfl le_rfl le_rfl
  exact le_sup_left.trans p.2.1.le_weakBetween

lemma weakOn (b : L) : D.weakOn b ≤ E.weakOn b :=
  h.weakBetween hD hE D.reg_bot bot_le

lemma weak : D.weak ≤ E.weak :=
  h.weakBetween hD hE D.reg_bot bot_le

end

/-! ## Spreads and stochastic dominance

These also allow e.g. the diamond comparison between
[x ⊓ y, x] and [y, x ⊔ y], and do not need optimizer attainment.
-/

/-- Spreads (decrease in call as the strike increases)
compare, up to an error from an endpoint overlap. -/
lemma callBetween_spread_le_add (ha : D.reg a) (hab : a ≤ b)
    (ha' : E.reg a') (hab' : a' ≤ b') (hl : a ≤ a') (hu : b ≤ b') (hst : s ≤ t) :
    D.callBetween a b s - D.callBetween a b t ≤
      E.callBetween a' b' s - E.callBetween a' b' t + (t-s) * (len (b ⊓ a') - len a) := by
  rw [sub_le_iff_le_add]
  refine D.callBetween_le ha hab fun x hx hxa hxb => ?_
  rw [sub_add_eq_add_sub _ (E.callBetween _ _ _), sub_add_eq_add_sub _ (E.callBetween _ _ _),
    le_sub_comm]
  refine E.callBetween_le ha' hab' fun y hy hya hyb => ?_
  have rank : len a' + len (x ⊓ y) ≤ len y + len (b ⊓ a') := by
    have slo : x ⊓ y ⊓ a' ≤ b ⊓ a' := inf_le_inf (inf_le_left.trans hxb) le_rfl
    have shi : x ⊓ y ⊔ a' ≤ y := sup_le inf_le_right hya
    cash only [len_mono slo, len_mono shi, len_val (x ⊓ y) a']
  cash only [rank, hst, len_val x y, h.supermod hx hy,
    D.le_callBetween (D.reg_inf hx (h.mpr hy)) (le_inf hxa (hl.trans hya)) (inf_le_left.trans hxb) t,
    E.le_callBetween (E.reg_sup (h.mp hx) hy) (hya.trans le_sup_right) (sup_le (hxb.trans hu) hyb) s]

lemma callBetween_spread_le (ha : D.reg a) (ha' : E.reg a') (hab' : a' ≤ b')
    (hl : b ⊓ a' = a) (hu : b ≤ b') (hst : s ≤ t) :
    D.callBetween a b s - D.callBetween a b t ≤
      E.callBetween a' b' s - E.callBetween a' b' t := by
  subst a
  simpa using h.callBetween_spread_le_add ha inf_le_left ha' hab' inf_le_right hu hst

lemma tail_lawBetween_mono (hD : D.RegularUSC) (hE : E.RegularUSC)
    (ha : D.reg a) (hb : D.reg b) (ha' : E.reg a') (hab' : a' ≤ b') (hb' : E.reg b')
    (hl : b ⊓ a' = a) (hu : b ≤ b') :
    (D.lawBetween a b).tail ≤ (E.lawBetween a' b').tail := by
  subst a
  apply Law.tail_le_iff_call_sub_le.mpr
  intro s t hst
  rw [hD.call_lawBetween ha inf_le_left hb, hE.call_lawBetween ha' hab' hb']
  exact h.callBetween_spread_le ha ha' hab' rfl hu hst

lemma tail_lawOn_mono (hD : D.RegularUSC) (hE : E.RegularUSC)
    (hb : D.reg b) (hb' : E.reg b') (hu : b ≤ b') :
    (D.lawOn b).tail ≤ (E.lawOn b').tail :=
  h.tail_lawBetween_mono hD hE D.reg_bot hb E.reg_bot bot_le hb' (inf_bot_eq _) hu

include hD hE

lemma tail_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).tail ≤ (E.lawBetween a b).tail :=
  h.tail_lawBetween_mono hD.regularUSC hE.regularUSC ha hb (h.mp ha) hab (h.mp hb)
    (inf_eq_right.mpr hab) le_rfl

lemma tail_lawOn (hb : D.reg b) :
    (D.lawOn b).tail ≤ (E.lawOn b).tail :=
  h.tail_lawBetween hD hE D.reg_bot bot_le hb

lemma tail_law :
    D.law.tail ≤ E.law.tail :=
  h.tail_lawBetween hD hE D.reg_bot bot_le D.reg_top

end Below

lemma RegularUSC.tail_lawOn_mono (h : D.RegularUSC)
    (hb : D.reg b) (hb' : D.reg b') (hu : b ≤ b') :
    (D.lawOn b).tail ≤ (D.lawOn b').tail :=
  D.below_refl.tail_lawOn_mono h h hb hb' hu

lemma Closed.tail_lawOn_mono (h : D.Closed)
    (hb : D.reg b) (hb' : D.reg b') (hu : b ≤ b') :
    (D.lawOn b).tail ≤ (D.lawOn b').tail :=
  h.regularUSC.tail_lawOn_mono hb hb' hu

lemma Closed.tail_lawOn_le (h : D.Closed) (hb : D.reg b) :
    (D.lawOn b).tail ≤ D.law.tail :=
  h.tail_lawOn_mono hb D.reg_top le_top

lemma RegularUSC.tail_lawBetween_diamond (h : D.RegularUSC) (hx : D.reg x) (hy : D.reg y) :
    (D.lawBetween (x ⊓ y) x).tail ≤ (D.lawBetween y (x ⊔ y)).tail :=
  D.below_refl.tail_lawBetween_mono h h (D.reg_inf hx hy) hx hy le_sup_right (D.reg_sup hx hy)
    rfl le_sup_left

end OAI.NumberTheory.BSD.Degree
