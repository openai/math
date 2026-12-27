module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Fare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sky

/-!
# Exponential reconstructions

Single-piece performance at the regular rate. Also, to work off one prime,
obtain a reweighted performance on the total page, using alignment, a coarse
grid switch and a periodic fine grid.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Time Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound
open scoped Cut

/-! ## Periodic grids -/

namespace Pattern

variable {α ι : Type} {u : α → ℝ} (h : Pattern u ι) (q : α → Nat.Primes)

def shift j i := (h.align i (q i)).choose j

def power j i := (q i).val ^ h.shift q j i

def stride i := log (q i).val
def offset j i := h.shift q j i * stride q i

def shade j i := exp (-h.offset q j i)

lemma stride_gt i : 0.66 < stride q i := logp (q i)

lemma str_pos i : 0 < stride q i := by linarith [stride_gt q i]

lemma power_eq j i : (h.power q j i : ℝ) = exp (h.offset q j i) := by
  rw [power, Nat.cast_pow, offset, stride, exp_nat_mul,
    exp_log (by exact_mod_cast (q i).property.pos)]

lemma offset_lin j : Lin u (h.offset q j) :=
  (h.wide_lin.const_mul 2) |>.of_le' (fun i => by
    rw [abs_of_nonneg (show 0 ≤ h.offset q j i from mul_nonneg (by positivity) (str_pos q i).le)]
    exact (h.align i (q i)).choose_spec.1 j)

lemma power_bound j : Moderate u (fun i => (h.power q j i : ℝ)) :=
  (h.offset_lin q j).exp.moderate.congr fun i => (h.power_eq q j i).symm

lemma shade_bound j : Moderate u (h.shade q j) :=
  (h.offset_lin q j).neg.exp.moderate

lemma together j k i {x y} (hx : x ∈ ((h.p j).val i).times) (hy : y ∈ ((h.p k).val i).times) :
    |x + h.offset q j i - (y + h.offset q k i)| < stride q i :=
  (h.align i (q i)).choose_spec.2 _ _ _ hx _ hy

def count (i) := ⌈stride q i * exp (h.N i)⌉₊
lemma count_low (i) : stride q i * exp (h.N i) ≤ h.count q i := Nat.le_ceil _
lemma count_pos (i) : (0:ℝ) < h.count q i :=
  lt_of_lt_of_le (mul_pos (str_pos q i) (exp_pos _)) (h.count_low q i)

/-- Fine grid with stride a whole number of bins. -/
def grid (i : α) : Ticks := ⟨0,stride q i / h.count q i,div_pos (str_pos q i) (h.count_pos q i)⟩

lemma count_h (i) : h.count q i * (h.grid q i).h = stride q i := by
  rw [grid]
  change _ * (_ / _) = _
  exact mul_div_cancel₀ _ (h.count_pos q i).ne'

lemma grid_le (i) : (h.grid q i).h ≤ exp (-h.N i) := by
  rw [exp_neg, ← one_div]
  exact (div_le_div_iff₀ (h.count_pos q _) (exp_pos _)).mpr (by rw [one_mul]; exact h.count_low q _)

lemma grid_lb (i) : exp (-(h.N i + 2)) ≤ (h.grid q i).h := by
  rw [exp_neg, ← one_div]
  change 1 / _ ≤ stride q i / h.count q i
  rw [div_le_div_iff₀ (exp_pos _) (h.count_pos q i), one_mul, exp_add, ← mul_assoc]
  have p : 0.66 ≤ stride q i * exp (h.N i) := by nlinarith [stride_gt q i, one_le_exp (h.nn i)]
  exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by nlinarith [add_one_le_exp 2])

lemma grid_small (i) : (h.grid q i).h ≤ 1 :=
  (h.grid_le q _).trans (exp_le_one_iff.mpr (neg_nonpos.mpr (h.nn i)))

lemma grid_loss (i) : (h.grid q i).loss ≤ h.N i + 2 :=
  max_le (neg_le.mp ((le_log_iff_exp_le (h.grid q i).pos).mpr (h.grid_lb q i)))
    (by linarith [h.nn i])

private lemma round_shift (i : α) (k : ℤ) (s : ℝ) :
    (h.grid q i).round (s + (k : ℤ) * stride q i) =
      (h.grid q i).round s + k * stride q i := by
  have l : (k:ℝ) * stride q i = ((k * h.count q i : ℤ) : ℝ) * (h.grid q i).h := by
    push_cast; rw [mul_assoc, h.count_h q]
  rw [l, Ticks.round, Ticks.bin_translation, Ticks.round, Ticks.atBin, Ticks.atBin]
  push_cast
  ring

lemma mesh (i) : log (h.grid q i).h ≤ -h.N i :=
  (log_le_iff_le_exp (Ticks.pos _)).mpr (h.grid_le q i)

lemma grid_allowed : Ticks.Allowed u (h.grid q) :=
  ⟨(Moderate.const ..).of_le' (fun i => by rw [abs_of_pos (Ticks.pos _)]; exact h.grid_small q i),
    (h.hN.moderate.add (.const _ 2)).of_le' (fun i => by
      rw [abs_of_nonneg (show 0 ≤ (h.grid q i).loss from le_max_right ..)]
      exact h.grid_loss q i)⟩

/-- Coarse stripe ending at s (for r=0) or s+1 (for r=1). -/
def coarse (j : ι) (r : ℝ) (i : α) : Ticks :=
  ⟨h.s j i + r,h.wide i + 1,by linarith [h.wide_ge i]⟩

lemma coarse_allowed j r : Ticks.Allowed u (h.coarse j r) := by
  have z i : (h.coarse j r i).loss = 0 :=
    max_eq_right (neg_nonpos.mpr (log_nonneg (show 1 ≤ h.wide i + 1 by linarith [h.wide_ge i])))
  exact ⟨(h.wide_lin.add (.const ..)).moderate, (Moderate.const ..).congr (fun i => (z i).symm)⟩

private lemma coarse_stripe j i {r x} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (h.lo i) (h.roof i)) :
    x ∈ (h.coarse j r i).stripe ↔ x < h.s j i + r := by
  obtain ⟨rx,ry⟩ := hr
  obtain ⟨bx,by'⟩ := hx
  rcases lt_or_ge x (h.s j i+r) with l|l
  · refine iff_of_true (Ticks.stripe_near_left _ ?_ l) l
    change h.s j i + r ≤ x + (h.roof i - h.lo i + 1)
    linarith [h.center j i]
  · refine iff_of_false (Ticks.stripe_near_right _ l ?_) (not_lt_of_ge l)
    change x < h.s j i + r + (h.roof i - h.lo i + 1)
    linarith [h.lower j i]

variable [Fintype ι]

def selector i x :=
  ∑ j, h.shade q j i * (lamp (x ∈ (h.coarse j 1 i).stripe) - lamp (x ∈ (h.coarse j 0 i).stripe))

lemma select {j i x} (hx : x ∈ ((h.p j).val i).times) :
    h.selector q i x = h.shade q j i := by
  have hw := h.window _ _ hx
  obtain ⟨l,r⟩ := h.times _ _ hx
  unfold selector
  simp only [h.coarse_stripe _ _ (Set.left_mem_Icc.mpr zero_le_one) hw,
    h.coarse_stripe _ _ (Set.right_mem_Icc.mpr zero_le_one) hw,add_zero]
  rw [Fintype.sum_eq_single j]
  · rw [lamp, lamp, ite_eq_left (by linarith), ite_eq_right (not_lt_of_ge l), sub_zero, mul_one]
  · intro k ne
    have : x < h.s k i + 1 ↔ x < h.s k i := by
      rcases le_abs.mp (h.gap _ _ i ne) with d|d <;> constructor <;> intro <;> linarith
    rw [this,sub_self,mul_zero]

def switched i x :=
  h.selector q i x * exp (-1 * (h.grid q i).round x)

lemma printed i :
    Printed (h.grid q i) (h.total.val i) (h.switched q i) := by
  intro x hx y hy e
  obtain ⟨j,hj⟩ := h.of_total _ hx
  obtain ⟨k,hk⟩ := h.of_total _ hy
  let g := h.grid q i
  have r : g.round x = g.round y := by unfold Ticks.round; rw [e]
  have eq : j = k := by
    by_contra ne
    have near : |x-y| < 2 := by
      have s : g.h ≤ 1 := h.grid_small q i
      rw [abs_lt]
      constructor
      · linarith [g.lt_round_add y,g.round_le x]
      · linarith [g.lt_round_add x,g.round_le y]
    exact near.not_ge (h.spacing ne _ hj hk)
  subst k
  rw [switched,switched,r,h.select q hj,h.select q hk]

omit [Fintype ι] in
private lemma collide {x y s : ℝ} (pos : 0 < s)
    (a b : ℕ) (n : ℤ) (near : |x + a*s - (y + b*s)| < s) (e : y-x = n*s) :
    a*s = b*s + n*s := by
  have z : |((a-b-n : ℤ) : ℝ)| < 1 := by
    rw [← mul_lt_mul_iff_of_pos_right pos, one_mul, ← abs_of_pos pos, ← abs_mul, abs_of_pos pos]
    push_cast
    rwa [show (a-b-n : ℝ)*s = x+a*s - (y+b*s) by linear_combination e]
  have r : |(a-b-n : ℤ)| < 1 := by exact_mod_cast z
  rw [abs_lt] at r
  have r' : (a : ℝ) = b + n := by exact_mod_cast (show (a : ℤ) = b + n by omega)
  rw [r',add_mul]

lemma wrap i : Wrap (h.total.val i) (q i) (h.switched q i) := by
  intro x hx y hy n e
  obtain ⟨j,hj⟩ := h.of_total _ hx
  obtain ⟨k,hk⟩ := h.of_total _ hy
  have w : h.offset q j i = h.offset q k i + n * stride q i :=
    collide (str_pos q i) _ _ n (h.together q j k i hj hk) e
  rw [switched,switched,h.select q hj,h.select q hk,shade,shade,w]
  change y - x = n * stride q i at e
  rw [show y = x + n * stride q i by linarith, h.round_shift, ← exp_add, ← exp_add]
  congr 1
  ring

def off := h.reserve.mask fun i v => v ≠ fin (q i)

omit [Fintype ι] in
lemma off_fee i : (h.off q).fee i (fin (q i)) = 0 := by classical simp [off]

lemma paid i :
    Paid (h.total.val i) (|h.N i| + (h.grid q i).loss) ((h.off q).bag i)
      (h.switched q i) := by
  classical
  refine ⟨Money.bag_nonneg _ _,_,_, h.envelope_total i, ?_, fun p => ?_⟩
  · rw [Money.bag_apply, off, Money.mask_fee, ite_eq_left (by simp [fin])]
    change _ ≤ h.large i
    rw [abs_of_nonneg (h.nn i)]
    exact mul_le_mul_of_nonneg_left (by linarith [h.grid_loss q i,h.wide_ge i]) (h.tall_nn i)
  · by_cases g : p = q i
    · subst p; exact Or.inl (h.wrap q i)
    rcases le_or_gt (log p.val) (h.wide i) with l|l
    · right
      rw [Money.bag_apply, off, Money.mask_fee, ite_eq_left (by simpa [fin] using g)]
      change _ ≤ h.reserve.fee i (fin p)
      rw [h.reserve_fin i p l]
      exact mul_le_mul_of_nonneg_left (by linarith [h.nn i,h.wide_ge i]) (h.tall_nn i)
    · exact Or.inl (.of_span (h.envelope_total i) l)

end Pattern

namespace Lane

variable {C : Context} {W : WX C} {ι : Type} (m : Lane W) (h : Pattern W.b.u ι)
  {w : W.α → Wrd W.I}

private abbrev edge (j : ι) : Crossing W :=
  ⟨m.y,m.x,m.ne,(h.p j).val,(h.p j).property,h.short j⟩

abbrev Engine j (f : Oar h.N w w [m.e (h.p j)] (m.rate h).val) : Prop :=
  Performs m.y m.x (m.steam (-1)) (m.rate h) (X := (sky W w).slot _) (N := h.N) f

lemma motor (hw : W.Valid w) (j : ι) :
    ∃ f, m.Engine h (w:=w) j f := by
  by_cases hj : j ≠ h.last
  · let e := m.edge h j
    have rate : e.Rate h.purse.cut h.N (fun _ s => s) := by
      refine ⟨_,Poly.const _ 0,fun i => ?_⟩
      exact ⟨_,(Money.cut_val ..).ge,(h.purse_fare hj i).mono (by linarith [h.nn i])⟩
    obtain ⟨f,t⟩ := e.perform m.light hw _ h.nn (m.steam (-1))
      (fun a => Predicts.of_xp (e.killed_atDay w a) h.hN.moderate (-1) rate) (m.steam_nat _)
    exact ⟨_,t.relax (show pay m.x h.purse ≤ m.rate h from le_self_add)⟩
  · rw [not_ne_iff] at hj; subst j
    let e := (m.edge h h.last).rev
    have rate : e.Rate h.tip.cut h.N (fun _ s => s) := by
      refine ⟨_,Poly.const _ 0,fun i => ?_⟩
      exact ⟨_,(Money.cut_val ..).ge,(h.tip_fare i).mono (by linarith [h.nn i])⟩
    have pred a : Predicts e h.tip.cut h.N (m.steam (-1) (e.atDay w a)) := by
      rw [m.steam_flip (e.sunlit_at m.light hw a) (e.watches_at m.light hw a).flip]
      exact Predicts.of_xp (e.killed_atDay w a) h.hN.moderate 1 rate
    obtain ⟨f,t⟩ := e.perform m.light hw _ h.nn (m.steam (-1)) pred
      (fun s b k c => m.steam_nat _ s b.flip k c.flip)
    have eq : e.cut = m.e (h.p h.last) := (m.edge h h.last).rev_cut
    unfold Engine
    rw [← eq]
    exact ⟨_,Performs.flip (t.relax (show pay m.y h.tip ≤ m.rate h from le_add_self))⟩

variable [Fintype ι] (q : W.α → Nat.Primes)

private def latch (j : ι) (Y : Daylit W) : Y ⟶ Y :=
  (stripe Y m.y m.x (h.coarse j 1) - stripe Y m.y m.x (h.coarse j 0)) ≫
    tint Y (h.shade q j)

private def select (Y : Daylit W) := ∑ j, m.latch h q j Y

private lemma select_law {Y : Daylit W} (s : Sunlit Y) (b : Watches Y m.y m.x)
    {d R} (t : Sample Y d R) (i) {Ω} (cv : (s.pane b t i).Covers Ω) :
    (s.pane b t i).Law Ω (t.see i (m.select h q Y)) (fun x y => h.selector q i (x-y)) := by
  classical
  unfold select Pattern.selector
  induction Finset.univ (α := ι) using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty,t.see_zero]
    exact Pane.Law.zero cv
  | insert j _ ne ih =>
    simp only [Finset.sum_insert ne,t.see_add]
    refine Pane.Law.add ?_ ih
    rw [latch,t.see_comp,t.see_sub,s.see_tint (h.shade_bound q j)]
    have ℓ r := (s.stripe_law b (h.coarse_allowed j r) t i).restricts cv
    exact (Pane.Law.const cv _).mul ((ℓ 1).sub (ℓ 0))

private lemma select_nat {Y Z : Daylit W} (s : Sunlit Y) (b : Watches Y m.y m.x)
    (t : Sunlit Z) (c : Watches Z m.y m.x) (f : Y ⟶ Z) :
    m.select h q Y ≫ f = f ≫ m.select h q Z := by
  rw [select,select,Preadditive.sum_comp,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [latch,latch,Category.assoc,tint_natural m.light s.pm t.pm (h.shade_bound q j),
    ← Category.assoc, ← Category.assoc f, Preadditive.sub_comp, Preadditive.comp_sub,
    s.stripe_natural t b c (h.coarse_allowed _ _), s.stripe_natural t b c (h.coarse_allowed _ _)]

private lemma prepend_tint {x y : W.I} {X : Daylit W} {N a} {p : Cut W.T}
    {c : ∀ Y : Daylit W, Y ⟶ Y} {f : PaidOp N X p}
    (light : W.b.Light) (ha : Moderate W.b.u a) (pm : IsPMat W.rays X)
    (hf : Performs x y c p f) :
    Performs (N:=N) x y (fun Y => c Y ≫ tint Y a) p
      (f.prepend ((W.shMist N).map (tint X a))) := by
  intro Y s b k d d' l
  rw [Sat.prepend_app, Category.assoc, hf s b, ← Category.assoc, ← NatTrans.comp_app,
    ← Functor.map_comp, tint_natural light pm s.pm ha, Category.assoc]

private lemma dip_performs {x y : W.I} {N} {p : Cut W.T} {c : ∀ Y : Daylit W, Y ⟶ Y}
    {ps qs} {f : Oar N w w ps p.val} (l : Press ps qs)
    (hf : Performs (N:=N) x y c p (X:=(sky W w).slot ps) f) :
    Performs (N:=N) x y c p (X:=(sky W w).slot qs) (dip l f) := by
  intro Y s b k d d' a
  rw [← cancel_epi (((sea W N w).drop l).app d), dip_app_assoc]
  change _ ≫ ((W.shMist N).map _).app _ ≫ _ = ((W.shMist N).map _).app _ ≫ _
  rw [← NatTrans.comp_app, ← Functor.map_comp, hf s b, Category.assoc, Functor.map_comp,
    NatTrans.comp_app, Category.assoc]

private abbrev switched (Y : Daylit W) :=
  m.steam (-1) Y ≫ m.select h q Y

private lemma switched_piece (hw : W.Valid w) j a :
    let Y := (m.edge h j).atDay w a
    m.switched h q Y ≫ tint Y (fun i => h.power q j i) = m.steam (-1) Y := by
  intro Y
  let e := m.edge h j
  have s := e.sunlit_at m.light hw a
  have b := e.watches_at m.light hw a
  have eq : m.select h q Y = tint Y (h.shade q j) := by
    refine s.ext_see (fun t i => ?_)
    rw [s.see_tint (h.shade_bound q j)]
    exact (m.select_law h q s b t i
      (s.covered e (e.killed_atDay w a) b t i)).eq_const fun _ _ => h.select q
  have inv : (fun i => h.shade q j i * h.power q j i) = (fun _ => (1:ℝ)) := by
    funext i; rw [h.power_eq,Pattern.shade, ← exp_add, neg_add_cancel, exp_zero]
  rw [switched, Category.assoc, eq,
    ← tint_mul m.light s.pm (h.shade_bound q j) (h.power_bound q j),
    inv, tint_one m.light s.pm, Category.comp_id]

private abbrev pageEdge : Crossing W :=
  ⟨m.y,m.x,m.ne,h.total.val,h.total.property,h.short_total⟩

abbrev extra := pay m.x (h.off q)

private lemma switched_exists (hw : W.Valid w) :
    ∃ f : Oar h.N w w [m.e h.total] (m.extra h q).val,
      Performs (N:=h.N) m.y m.x (m.switched h q) (m.extra h q)
        (X:=(sky W w).slot [m.e h.total]) f := by
  let e := m.pageEdge h
  refine e.perform m.light hw (h.off q).cut h.nn (m.switched h q) ?_ ?_
  · intro a
    have k := e.killed_atDay w a
    exact Predicts.switched k (h.grid_allowed q) (h.grid_small q) (h.mesh q) (-1)
      (h.selector q) _
      (fun s b _ _ t i => m.select_law h q s b t i (s.covered e k b t i))
      (fun i => ⟨h.printed q i,_,(Money.cut_val ..).ge,h.paid q i⟩)
  · intro Y Z s b t c g
    rw [switched,switched, Category.assoc, m.select_nat h q s b t c,
      ← Category.assoc, m.steam_nat _ s b t c, Category.assoc]

abbrev weight (w : W.α → Wrd W.I) (j : ι) :
    (sea W h.N w).slot [m.e (h.p j)] ⟶ (sea W h.N w).slot [m.e (h.p j)] :=
  (W.shMist h.N).map (tint _ (fun i => h.power q j i))

/-- Auxiliary exponential on total seam. On each leaf, one recovers ordinary
exponential after precomposing by the tint. -/
lemma engine_off (hw : W.Valid w) :
    ∃ f : Oar h.N w w [m.e h.total] ((m.rate h).val + (m.extra h q).val),
      ∀ j g, m.Engine h (w:=w) j g →
        (dip (m.thinTo (h.le_total j)) f).prepend (m.weight h q w j) =
          g.relax (le_add_of_nonneg_right (m.extra h q).property) := by
  obtain ⟨f,hf⟩ := m.switched_exists h q hw
  have lf : m.extra h q ≤ m.rate h + m.extra h q := le_add_self
  refine ⟨f.relax lf, fun j g hg => ?_⟩
  let e := m.edge h j
  exact Performs.eq e m.light hw
    (prepend_tint m.light (h.power_bound q j) ((e.blankG hw _).pmArch)
      (dip_performs (m.thinTo (h.le_total j)) (hf.relax lf)))
    (Performs.relax hg le_self_add)
    (m.switched_piece h q hw j)

end Lane
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
