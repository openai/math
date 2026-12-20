module
public import OAI.NumberTheory.BSD.RADCOM.C15.Propagation.Reduction
public import OAI.NumberTheory.BSD.RADCOM.C15.AlignAPI
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix.Market
open Sheet OAI.NumberTheory.HeckeWeil.AR LitMult

private lemma descent {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Archimedean G] {step : G} (hs : 0 < step)
    (t : G) (P : G → Prop)
    (base : ∀ x ≤ t, P x) (next : ∀ x, t < x → P (x-step) → P x)
    (x : G) : P x := by
  obtain ⟨n,h⟩ := Archimedean.arch (x-t) hs
  induction n generalizing x with
  | zero =>
    rw [zero_smul, sub_nonpos] at h
    exact base x h
  | succ n ih =>
    rcases le_or_gt x t with h|h'
    · exact base x h
    · apply next x h'
      apply ih
      rw [sub_right_comm, sub_le_iff_le_add, ← succ_nsmul]
      exact h

variable {T : Tower} {W : Coh} {a : ℕ} {M : Mix T W a} (S : Market M)

private def tick : ℚ := δ * S.b
private def step : ℚ := (1+5*δ) * S.tick

private lemma tick_pos : 0 < S.tick := mul_pos δ_pos S.b_pos

private lemma tick_lt : 10*S.tick < S.b := by
  rw [tick, ← mul_assoc]
  exact mul_lt_of_lt_one_left S.b_pos (by norm_num [δ])

private lemma step_pos : 0 < S.step :=
  mul_pos (by have := δ_pos; positivity) S.tick_pos

private lemma step_lt : S.step < S.b := by
  rw [step, tick, ← mul_assoc]
  exact mul_lt_of_lt_one_left S.b_pos (by norm_num [δ])

private def speed : ℝ := 1 - 10*δ

private lemma speed_pos : 0 < speed := by norm_num [speed, δ]

variable {p : Post a} {w r : ℚ}

/-- Spread one tick. -/
private def loop (tw : p.Twin S.r) (hw : S.b < w) : S.Move where
  p := p
  q := S.r
  twins := tw
  e := S.tick
  w := w
  z := S.b
  w' := w - S.step
  z' := S.b/2
  pos := S.tick_pos
  posW' := sub_pos.mpr (S.step_lt.trans hw)
  posZ' := half_pos S.b_pos
  decW := sub_lt_self _ S.step_pos
  decZ := half_lt_self S.b_pos
  room := by
    rw [sub_sub_cancel, sub_half, div_div_eq_mul_div,
      step, mul_comm _ S.tick, div_mul_eq_div_div, div_self S.tick_pos.ne',
      tick, mul_right_comm δ, mul_div_cancel_right₀ _ S.b_pos.ne']
    norm_num [δ]

private lemma pays (tw : p.Twin S.r) (hw : S.b < w) (s : ℝ) :
    (S.loop tw hw).Pays s S.first (s-speed*S.step) 0 := by
  change s + S.first - _ * (S.tick:ℝ) + _ ≤ _
  have e : S.η ≤ returnPrecision*S.b :=
    mul_le_mul_of_nonneg_left (min_le_right ..) returnPrecision_pos.le
  have hb : 0 < (S.b:ℝ) := by exact_mod_cast S.b_pos
  have n : 6*returnPrecision + speed * ((1+5*(δ:ℝ))*δ) ≤ (1-(δ:ℝ))*δ := by
    rw [returnPrecision, show 300 = 100+100+100 from rfl, pow_add, pow_add]
    norm_num [speed, δ]
  unfold first step tick
  push_cast
  linear_combination 2*e + (S.b:ℝ)*n

variable [W.Zonal]

private def wallTest (p : Post a) (w : ℚ) (x : Option KB) (r : ℚ) :=
  M.test p (S.form p w) .X x (r/2)

variable [BackAPI] [Coh.FlagLattice] [PacketAPI]
variable [T.Laws] [M.Laws] [M.Action] [M.Energy] [M.Transfer]
variable [AlignAPI]

private lemma guard :
    ∃ x : Option KB,
      ¬ S.seed ≤ (M.test S.r (S.form S.r S.b) .X x (2*S.tick)).ker := by
  by_contra! bad
  have h := le_inf (bad none) (bad (some 0))
  have l := S.tick_pos
  rw [M.test_inf_ker (S.ok S.r S.b_pos) (by positivity) (by positivity)
    (by norm_num; linarith [S.tick_lt]) (by simp)] at h
  exact S.launch (bot_unique h)

variable [M.Restores] [Arithmetic] [WallGeometry]

private lemma slow (tw : p.Twin S.r) {x}
    (guard : ¬ S.seed ≤ (M.test S.r (S.form S.r S.b) .X x (2*S.tick)).ker)
    (hr : 0 ≤ r) :
    ∀ w : ℚ, r < w → ∀ s,
      S.H p w s ⊓ (S.wallTest p w x r).ker ≠ ⊥ →
      speed*((w:ℝ)-r-S.b) ≤ s := by
  refine descent S.step_pos (r + S.b) _ ?_ ?_
  · intro w h lt s ne
    have small : (w:ℝ) ≤ r + (S.b:ℝ) := by exact_mod_cast h
    refine (mul_nonpos_of_nonneg_of_nonpos speed_pos.le (by linarith)).trans ?_
    by_contra! bad
    rw [S.dead p (hr.trans_lt lt) bad.le, bot_inf_eq] at ne
    exact ne rfl
  · intro w h ih lt s ne
    have hw := (le_add_of_nonneg_left hr).trans_lt h
    have less : r < w - S.step := by linarith [S.step_lt]
    have survives :
        S.H p (w-S.step) (s-speed*S.step) ⊓ (S.wallTest p (w-S.step) x r).ker ≠ ⊥ := by
      intro eq
      have ok : Coord.X.deg * (r/2) < w-S.step := by norm_num; linarith
      have al := (S.loop tw hw).align_pencil (S.pays tw hw s)
        (x := x) (by positivity) ok eq
      change M.Stripe S.c p S.r w S.b _ _ S.tick at al
      apply guard
      exact Align.force al ne inf_le_right (S.ok p (hr.trans_lt lt)) (S.ok S.r S.b_pos)
        S.tick_pos (by positivity) (by norm_num; linarith [S.tick_lt]) S.tick_lt
    have k := ih less _ survives
    rw [Rat.cast_sub] at k
    linear_combination k

omit [AlignAPI] [M.Restores] [WallGeometry] [Arithmetic] in
private lemma intersects {s} (hw : 0 < w) (lt : r < w)
    (big : (w:ℝ)-len (S.H p w s) < r) (x) :
    S.H p w s ⊓ (S.wallTest p w x r).ker ≠ ⊥ := by
  let f := S.wallTest p w x r
  have t : f :ₒ (W.H (S.aob p w)) ⟶ M.H p.fr (S.form p w - Coord.X.width p.z (r/2)) :=
    M.short_on ..
  intro h
  have d : Disjoint (S.H p w s) f.ker := disjoint_iff.mpr h
  have l : S.H p w s ⊔ f.ker ≤ f.src.full :=
    sup_le (t.src ▸ (S.regular p hw s).le) f.ker_le_full
  have l₁ := len_mono l
  rw [Cut.len_sup d, Ob.len_full, ← f.len_add_ker] at l₁
  have ok := (S.ok p hw).sub_coord (d := .X) (r := r/2) (by norm_num; linarith)
  have l₂ := f.len_le_tgt
  rw [t.tgt, Mix.H, W.rk_H, M.packets.rank_post ok] at l₂
  norm_num at l₂
  linarith

private lemma spread (tw : p.Twin S.r) (hw : 0 < w) (far : S.b ≤ δ*w)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    len (S.H p w (s*w)) ≤ (s+12*(δ:ℝ))*w := by
  by_contra! big
  obtain ⟨r,lo,hi⟩ := exists_rat_btwn (sub_lt_sub_left big (w:ℝ))
  have rank := len_mono (S.regular p hw (s*w)).le
  rw [Ob.len_full, W.rk_H, S.rank p hw] at rank
  have hr : 0 ≤ r := by exact_mod_cast (sub_nonneg.mpr rank).trans lo.le
  have hδ : 0 < (δ:ℝ) := by exact_mod_cast δ_pos
  have lt : r < w := by exact_mod_cast hi.trans_le (sub_le_self _ (by positivity))
  obtain ⟨x,guard⟩ := S.guard
  have slow := S.slow tw guard hr w lt _ (S.intersects hw lt lo x)
  have low : (s+11*(δ:ℝ))*w < (w:ℝ)-r-S.b := by
    have far' : (S.b:ℝ) ≤ (δ:ℝ)*w := by exact_mod_cast far
    linarith
  have n : 10*(δ:ℝ) ≤ speed*11*δ := by norm_num [speed,δ]
  have ineq : s ≤ speed*(s+11*(δ:ℝ)) := by
    unfold speed at *
    linear_combination n + 10*(δ:ℝ)*hs'
  apply not_lt_of_ge slow
  have sp := speed_pos
  linear_combination speed*low + (w:ℝ)*ineq

private def budget (w : ℚ) := S.R * (w:ℝ)^2

private def excess (S : Market M) (p : Post a) (w : ℚ) (x : ℝ) :=
  S.prize p w (x*w) - (x^2/2 + 13*(δ:ℝ)*x) * S.budget w

variable (tw : p.Twin S.r) (hw : 0 < w) (far : S.b ≤ δ*w)
include tw hw far

private lemma hop {x y : ℝ} (xy : x ≤ y)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (close : y-x ≤ 2*(δ:ℝ)) :
    excess S p w y ≤ excess S p w x := by
  have c := S.spread tw hw far y0 y1
  have h := S.prize_diff p hw (x*w) (y*w)
  have := S.pos
  have := sub_nonneg.mpr xy
  unfold excess budget
  linear_combination h + S.R*(y-x)*(w:ℝ)*c + S.R*(w:ℝ)^2*(y-x)/2*close

private lemma drops {x : ℝ} (x0 : 0 ≤ x) :
    ∀ y, x ≤ y → y ≤ 1 → excess S p w y ≤ excess S p w x := by
  have hδ : 0 < (δ:ℝ) := by exact_mod_cast δ_pos
  refine descent hδ (x+δ) _ ?_ ?_
  · exact fun y le xy y1 => S.hop tw hw far xy (x0.trans xy) y1 (by linarith)
  · intro y lt ih xy y1
    refine le_trans ?_ (ih (by linarith) (by linarith))
    exact S.hop tw hw far (by linarith) (x0.trans xy) y1 (by linarith)

public lemma offer_rank : β/2*w ≤ len (S.offer p w) := by
  by_contra! bad
  have bp := β_pos
  have b1 : β ≤ 1 := by norm_num [β]
  have l := S.drops tw hw far (x := 0) le_rfl (β/2) (by positivity) (by linarith)
  have u := S.drops tw hw far bp.le 1 b1 le_rfl
  unfold excess budget at l u
  rw [zero_mul, S.prize_zero p hw] at l
  rw [one_mul] at u
  have m := S.prize_diff p hw (β/2*w) (β*w)
  have n : 13*(δ:ℝ) ≤ β^2/8 + 13*(δ:ℝ)*(β/2) := by norm_num [β,δ]
  have := S.pos
  unfold offer at bad
  apply lt_irrefl (0:ℝ)
  linear_combination l + u + m + S.R*β/2*(w:ℝ)*bad + S.prize_end p hw + S.R*(w:ℝ)^2*n

public lemma offer_admissible : M.Admissible S.v S.R S.c p w (S.offer p w) :=
  S.admissible p hw (S.offer_rank tw hw far)

public lemma offer_ne_bot : S.offer p w ≠ ⊥ :=
  mt Cut.len_eq_zero.mpr
    ((show 0 < β/2*(w:ℝ) by have := β_pos; positivity).trans_le
      (S.offer_rank tw hw far)).ne'

end OAI.NumberTheory.BSD.RADCOM.Mix.Market
