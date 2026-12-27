module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Drum

/-! Finite swap, diagram step with the two probes of `Drum.lean`. Use all-positive diagonal signs;
block identity (printed in cloud × probe order):

    V V .     V V .       . . .
    . U U  =  U U .   +  -U . U
    . . Y     Y . .      -Y . Y

First and third columns long probe, second column short with M-wire.
For stacks, group first and third blocks together.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

namespace Swap

variable {A I : Type} {R : Rack I} {s : Finset Base}
variable {lam : ℝ} (P : Price Base lam) (M : Type) [Fintype M]
variable (p q : Base)
variable (hs : s.Nonempty) (hr : R.On s)

abbrev Tri (I : Type) := (I ⊕ I) ⊕ I

def tri : Rack (Tri I) :=
  Rack.tagged hs (Rack.tagged_on hs hr hr) hr

theorem on_tri : (tri hs hr).On s :=
  Rack.tagged_on _ _ _

variable (V U Y : Matrix A I ℂ)

-- place on cloud tag
def v := cat (cat V (0 : Matrix A I ℂ)) (0 : Matrix A I ℂ)
def u := cat (0 : Matrix A (I ⊕ I) ℂ) U
def y := cat (cat (0 : Matrix A I ℂ) Y) (0 : Matrix A I ℂ)

variable [Fintype A]

abbrev cost := Drum.cost (A:=A ⊕ A) (B:=A) P M p q (tri hs hr)

-- scores
def vc : Tri I → ℝ :=
  Sum.elim (Sum.elim (fun _ => 0) (fun _ => 2)) (fun _ => 1)
def vp : (A ⊕ A) ⊕ A × M → ℝ :=
  Sum.elim (Sum.elim (fun _ => 0) (fun _ => -2)) (fun _ => -1)

theorem cut :
    cost P M p q hs hr (pile (v V) (y Y)) (u U) ≤
      cost P M p q hs hr (pile (v V) (u U + y Y)) (v V + u U) := by
  let T := (Drum.drum M p q (A ⊕ A) A).prod (tri hs hr)
  have hp : T.Reads (fun z => vp M z.1) := by
    apply Rack.Reads.of_local q
    intro i j e
    simp only [T,Rack.same_prod] at e
    replace e := e.1
    obtain ⟨a|a,_⟩ := i <;> obtain ⟨b|b,_⟩ := j
    · simp at e; simp [e]
    · simp at e
    · simp at e
    · rfl
  have hc : T.Reads (fun z => vc z.2) := by
    obtain ⟨r,h⟩ := hs
    apply Rack.Reads.of_local r
    intro i j e
    simp only [T,Rack.same_prod] at e
    replace e := e.2
    obtain ⟨_,(_|_)|_⟩ := i <;> obtain ⟨_,(_|_)|_⟩ := j <;>
      first | rfl | simp [tri,h] at e
  unfold cost Drum.cost Rack.scene
  apply P.face_plot (hp.add hc)
  all_goals rintro ⟨(_|_)|_,(_|_)|_⟩ <;> norm_num [v,y,u,vc,vp]

variable {P}

theorem diag [Nonempty M] (h : P.Sharp) :
    cost P M p q hs hr (pile (v V) (y Y)) (u U) =
      lseTwo (P.width (insert q (insert p s)))
        (lseTwo (P.width (insert q s)) (P (R.tensor V q)) (P (R.tensor Y q)))
        (P (R.tensor U p) + ↑(dist p q * Real.log (Nat.card M))) := by
  have e : pile (v V) (y Y) = cat (pile (cat V 0) (cat 0 Y)) 0 := by
    ext (_|_) (_|_) <;> rfl
  rw [cost,e,u,tri,Drum.stack _ _ _ h, Drum.stack_long]

variable {V U Y} [Fintype I] {δ : ℝ} (hb : Branch P s δ)

omit [Fintype A] in
theorem pull_v : Pull R V (tri hs hr) (v V) :=
  .left (.left .refl)
omit [Fintype A] in
theorem pull_y : Pull R Y (tri hs hr) (y Y) :=
  .left (.right .refl)
omit [Fintype A] in
theorem pull_u : Pull R U (tri hs hr) (u U) :=
  .right .refl

include hb

theorem rhs2 (g : Gets R Y U) :
    cost P M p q hs hr (pile (-(u U + y Y)) (u U + y Y)) 0 ≤
      P (R.tensor U q) + ↑(δ + lam) := by
  rw [cost,Drum.solo,WithBot.coe_add,← add_assoc]
  exact (Drum.sign_twice ..).trans (add_le_add
    (hb hr (on_tri hs hr) (pull_u hs hr)
      ((Pull.ofGets g).trans (pull_y hs hr)) q) le_rfl)

variable [Nonempty M]

theorem rhs1 (g : Gets R U V) (hδ : 0 ≤ δ) (Y : Matrix A I ℂ) :
    cost P M p q hs hr (pile (v V + u U + y Y) 0) (v V + u U) ≤
      lseTwo (P.slope (insert p s)) (P (R.tensor V p)) (P (R.tensor Y p)) +
        ↑(dist p q * Real.log (Nat.card (A ⊕ M))) + ↑(δ + lam) := by
  rw [cost,Drum.pad,add_right_comm (lseTwo ..)]
  refine (Drum.travel ..).trans (add_le_add ?_ le_rfl)
  conv => lhs; arg 7; rw [← add_zero (v V + u U)]
  rw [← lseTwo_add]
  refine (Drum.add P M p p (Finset.mem_insert_self p s) (Finset.mem_insert_self ..)
    ((on_tri hs hr).mono (Finset.subset_insert ..)) ..).trans
      (lseTwo_mono le_rfl ?_ ?_)
  · rw [WithBot.coe_add,← add_assoc]
    exact (Drum.echo ..).trans (add_le_add
      (hb hr (on_tri hs hr) (pull_v hs hr)
        ((Pull.ofGets g).trans (pull_u hs hr)) p) le_rfl)
  · rw [Drum.solo]
    exact ((pull_y hs hr).le P p).trans
      (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr (add_nonneg hδ P.pos.le)))

include hs hr in
/-- The block inequality. -/
theorem block (h : P.Sharp) (hδ : 0 ≤ δ)
    (f : Gets R U V) (g : Gets R Y U) :
    lseTwo (P.width (insert q (insert p s)))
        (lseTwo (P.width (insert q s)) (P (R.tensor V q)) (P (R.tensor Y q)))
        (P (R.tensor U p) + ↑(dist p q * Real.log (Nat.card M))) ≤
      lseTwo (P.slope (insert q (insert p s)))
        (lseTwo (P.slope (insert p s)) (P (R.tensor V p)) (P (R.tensor Y p)) +
          ↑(dist p q * Real.log (Nat.card (A ⊕ M))))
        (P (R.tensor U q)) + ↑(δ + lam) := by
  rw [← diag M p q hs hr V U Y h]
  apply (cut ..).trans
  have e : pile (v V) (u U + y Y) =
      pile (v V + u U + y Y) 0 + pile (-(u U + y Y)) (u U + y Y) := by
    rw [add_assoc]
    ext (_|_) j <;> simp
    ring
  rw [← add_zero (v V + u U),e,← lseTwo_add]
  exact (Drum.add P M p q (s:=insert q (insert p s)) (by simp) (by simp)
    ((on_tri hs hr).mono ((Finset.subset_insert ..).trans (Finset.subset_insert ..)))
    ..).trans (lseTwo_mono le_rfl (rhs1 M p q hs hr hb f hδ Y)
      (rhs2 M p q hs hr hb g))

end Swap

/-- Real LSE. -/
def pool (s a b : ℝ) :=
  s * Real.log (Real.exp (a/s) + Real.exp (b/s))

theorem pool_exp {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    Real.exp (pool s a b / s) = Real.exp (a/s) + Real.exp (b/s) := by
  rw [pool,mul_div_cancel_left₀ _ hs.ne',Real.exp_log (by positivity)]

theorem pool_coe {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    lseTwo s a b = ↑(pool s a b) := by
  rw [le_antisymm_iff, ← credit_le hs, ← credit_le hs,credit_lseTwo hs]
  simp only [credit_coe,pool_exp hs,le_refl,true_and]

theorem pool_tendsto {ι : Type} {l : Filter ι} {f g : ι → ℝ} {a b : ℝ}
    (s) (ha : Tendsto f l (𝓝 a)) (hb : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => pool s (f i) (g i)) l (𝓝 (pool s a b)) :=
  (((ha.div_const s).rexp.add (hb.div_const s).rexp).log (by positivity)).const_mul _

namespace Swap

variable {lam y ρ s t : ℝ} {w : Finset Base} {P : Price Base lam}
variable (h : P.Sharp) (hw : coord 0 y ∈ w) (hρ : 0 ≤ ρ) (hn : Long.Thin ρ w)

include h hw hρ hn

theorem width_probe (hs : 0 < s) :
    P.width (insert (coord s y) w) ≤ s + (2*ρ + lam/2) := by
  apply ((width_price h).insert_le hw _).trans
  rw [dist_comm,coord_distX,sub_zero,abs_of_pos hs]
  linarith [(width_price h).vertical hρ hn]

theorem slope_probe (hs : 0 < s) :
    P.slope (insert (coord s y) w) ≤ s + (2*ρ + lam) := by
  unfold Price.slope
  apply max_le <;> linarith [width_probe h hw hρ hn hs]

theorem slope_both (hs : 0 < s) (ht : s ≤ t) :
    P.slope (insert (coord t y) (insert (coord s y) w)) ≤
      tariff lam t + (2*ρ + lam) := by
  have e := (width_price h).insert_le (Finset.mem_insert_self (coord s y) w) (coord t y)
  rw [dist_comm,coord_distX,abs_of_nonneg (sub_nonneg.mpr ht)] at e
  unfold Price.slope tariff
  apply max_le <;> linarith [width_probe h hw hρ hn hs, P.pos]

omit hρ hn in
theorem width_lower (ht : 0 < t) :
    tariff lam t ≤ P.width (insert (coord t y) w) := by
  simpa [tariff,coord_distX,abs_of_pos ht] using
    (width_price h).lower (Finset.mem_insert_self (coord t y) w) (Finset.mem_insert_of_mem hw)

omit h hw hρ hn in
private theorem cut_slacks {s t s' t' d : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd : 0 ≤ d) (hs' : s' ≤ s+d) (ht' : t' ≤ t+d)
    (a b c m : WithBot ℝ) :
    lseTwo t' (lseTwo s' a b + m) c ≤
      (lseTwo t (lseTwo s a b + m) c + d) + d := by
  apply (lseTwo_slack ht hd ht' ..).trans
  refine add_le_add ?_ le_rfl
  rw [← lseTwo_add t]
  refine lseTwo_mono le_rfl ?_ (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr hd))
  rw [add_right_comm (lseTwo s ..)]
  exact add_le_add (lseTwo_slack hs hd hs' ..) le_rfl

variable {A I : Type} [Fintype A] [Fintype I]
variable {R : Rack I} (hr : R.On w)
variable (hb : Branch P w (2*ρ + lam)) (hs : 0 < s)
variable (M : Type) [Fintype M] [Nonempty M]
variable {V U Y : Matrix A I ℂ} (f : Gets R U V) (g : Gets R Y U)

include hr hb hs f g

theorem tariff_block (ht : s ≤ t) :
    lseTwo (tariff lam t)
        (lseTwo (tariff lam t) (P (R.tensor V (coord t y))) (P (R.tensor Y (coord t y))))
        (P (R.tensor U (coord s y)) + ↑((t-s) * Real.log (Nat.card M))) ≤
      lseTwo (tariff lam t)
        (lseTwo s (P (R.tensor V (coord s y))) (P (R.tensor Y (coord s y))) +
          ↑((t-s) * Real.log (Nat.card (A ⊕ M))))
        (P (R.tensor U (coord t y))) + ↑(6*ρ + 4*lam) := by
  have hp := P.pos
  have hd : 0 ≤ 2*ρ + lam := by positivity
  have a := block M (coord s y) (coord t y) ⟨_,hw⟩ hr hb h hd f g
  rw [dist_comm,coord_distX,abs_of_nonneg (sub_nonneg.mpr ht)] at a
  have tp := hs.trans_le ht
  refine (lseTwo_mono (width_lower h (Finset.mem_insert_of_mem hw) tp)
    (lseTwo_mono (width_lower h hw tp) le_rfl le_rfl) le_rfl).trans (a.trans ?_)
  rw [show 6*ρ + 4*lam = ((2*ρ + lam)+(2*ρ + lam))+(2*ρ+lam+lam) by ring]
  conv_rhs =>
    rw [WithBot.coe_add,← add_assoc,WithBot.coe_add (2*ρ+lam) (2*ρ+lam),← add_assoc]
  exact add_le_add (cut_slacks hs (by unfold tariff; positivity)
    hd (slope_probe h hw hρ hn hs) (slope_both h hw hρ hn hs ht) ..) le_rfl

omit h hw hρ hn hr hb hs f g in
private theorem from_short {a n k : ℝ} {z : WithBot ℝ}
    (ha : 0 < a) (hn : 0 < n) (hz : z = ↑(k + tariff lam s * Real.log a)) :
    Expansion (tariff lam) (fun t => z + ↑((t-s)*Real.log n))
      n (n * (k - tariff lam s * Real.log (n/a))) := by
  refine Expansion.of_price (tariff_top _) hn.le tendsto_const_nhds ?_
  filter_upwards with t
  rw [hz,fee_of_pos _ hn,Real.log_div hn.ne' ha.ne',
    ← WithBot.coe_add,← WithBot.coe_add]
  congr 1
  unfold tariff
  ring

variable [Nonempty A]

/-- Finite swap inequality after sending out the long probe.
Ratio M/d may be chosen arbitrarily on a fine grid when d is large. -/
theorem bound (hv : Full V) (hu : Full U) (hy : Full Y) :
    let r : ℝ := Nat.card M / (Nat.card A : ℝ)
    let short := fun X => P.probe true y R X s
    let long := fun X => P.long true R X
    long V + long Y + r * (short U - tariff lam s * Real.log r) ≤
      (1+r) * (pool s (short V) (short Y) - tariff lam s * Real.log (1+r)) +
        long U + (1+r+1)*(6*ρ + 4*lam) := by
  intro r short long
  let a : ℝ := Nat.card A
  let n : ℝ := Nat.card M
  have ap : 0 < a := by unfold a; exact_mod_cast Nat.card_pos
  have np : 0 < n := by unfold n; exact_mod_cast Nat.card_pos
  have probe (X) (hx : Full X) :
      Expansion (tariff lam) (fun t => P (R.tensor X (coord t y))) a (a * long X) :=
    h.expansion true y R hx
  have lhs := ((probe V hv).stack (probe Y hy)).stack
    (from_short ap np (stamp P y s R hu))
  have pair : lseTwo s (P (R.tensor V (coord s y))) (P (R.tensor Y (coord s y))) =
      ↑(pool s (short V) (short Y) + tariff lam s * Real.log a) := by
    rw [stamp _ _ _ _ hv,stamp _ _ _ _ hy,WithBot.coe_add,WithBot.coe_add,
      lseTwo_add,pool_coe hs,WithBot.coe_add]
  have rhs := (from_short ap (add_pos ap np) pair).stack (probe U hu)
  rw [add_right_comm a a n] at lhs
  have bound := lhs.slack rhs (δ:=6*ρ + 4*lam) (by
    filter_upwards [eventually_ge_atTop s] with t ht
    simpa only [Nat.card_sum, Nat.cast_add] using tariff_block h hw hρ hn hr hb hs M f g ht)
  have ar : a*r = n := mul_div_cancel₀ _ ap.ne'
  have ar' : a*(1+r) = a+n := by rw [mul_add,ar,mul_one]
  rw [← mul_le_mul_iff_right₀ ap,mul_add,mul_add,← mul_assoc a r,ar,
    mul_add a (_ + long U),mul_add a _ (long U),← mul_assoc a (1+r),ar',
    ← mul_assoc a (1+r+1),mul_add a (1+r),ar',mul_one]
  rw [add_div,div_self ap.ne'] at bound
  exact bound

end Swap
end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
