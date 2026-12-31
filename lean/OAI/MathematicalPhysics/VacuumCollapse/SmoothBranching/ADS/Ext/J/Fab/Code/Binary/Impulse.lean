module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Binary.Rails

/-!
# Inverse of the binary presentation

We prove injectivity by an elementary maximum principle, then
construct the inverse impulse responses. The significant chain is
sufficient for the part of the inverse needed in detection.

This follows the conditioning argument in ADS ("Phase relations").

We then schedule the checks in the required format. The last result
gives the `BinaryTheory` contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Binary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped DPrice
open Det ZoomCalc

open scoped ZoomCalc.Tablet

/-! ## Detection -/

private theorem maximum [Zoom] {A R : Type} [Reps A R] [Tabular A]
    (i : A) {f : A → K} (h : Lifts f) : ∃ m, ∀ j, f j ≤ f m := by
  have : Nonempty A := ⟨i⟩
  obtain ⟨r,_,_,e,g⟩ := exists_tab_rank h
  let n : Zed := ⟨_,int_tabCard (A:=A)⟩
  have t : n - 1 ∈ Set.range r := by
    rw [e]
    exact ⟨sub_nonneg.mpr (show 1 ≤ tabCard A from one_le_tabCard), sub_one_lt _⟩
  obtain ⟨m,hm⟩ := t
  refine ⟨m, fun j => g j m ?_⟩
  rw [hm,le_sub_iff_add_le]
  have : r j ∈ Set.range r := ⟨_,rfl⟩
  rw [e] at this
  exact step this.2

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

namespace Plan

variable (p : Plan t)

/-- No residual passenger on a rail. Use a strictly decreasing
positive weight to test this on our hyperfinite table. -/
private theorem still {f : p.Cell → K} (hf : Lifts f) (h : f p.start = 0)
    (s : ∀ i, i ≠ p.start → f (p.prev i) = f i) (i) : f i = 0 := by
  have l : Lifts (fun m : p.Cell => (p.count.val - m.val.val) * |f m|) :=
    ((LiftsOn.const _).sub (Zed.lifts_val_iff.mpr (.val .id))).mul hf.abs
  obtain ⟨m,b⟩ := maximum i l
  have z : f m = 0 := by
    by_cases e : m = p.start
    · rwa [e]
    by_contra g
    have k := b (p.prev m)
    rw [s _ e, p.prev_val e] at k
    exact (sub_lt_sub_left (sub_one_lt m.val.val) _).not_ge
      (le_of_mul_le_mul_right k (abs_pos.mpr g))

  by_contra e
  have k := b i
  rw [z,abs_zero,mul_zero] at k
  exact (mul_pos (sub_pos.mpr (Zed.val_lt.mpr i.property.2)) (abs_pos.mpr e)).not_ge k

theorem detect (f : p.Node → K) (hf : Lifts f) (h : ∀ u, p.read f u = 0) (u) : f u = 0 := by
  have rail_aux (b : Bool)
      (hb : b ≠ false → ∀ i, f (p.rail i false) = 0) :
      ∀ i, f (p.rail i b) = 0 := by
    refine p.still (feed hf (p.rail_lifts .id (.const b))) ((p.read_root ..).symm.trans (h _)) ?_
    intro i hi
    have r := h (p.rail i b)
    rw [read_rail _ _ hi] at r
    split at r
    · rw [sub_zero] at r
      exact (sub_eq_zero.mp r).symm
    · rw [hb (by assumption),sub_zero] at r
      exact (sub_eq_zero.mp r).symm
  have rail (b) := rail_aux b (fun _ => rail_aux false (fun g => (g rfl).elim))
  cases u using p.cases with
  | rail i b => exact rail b i
  | mate a =>
    have r := h (p.mate a)
    rwa [read_mate,rail,smul_zero,sub_zero] at r
  | tap x j =>
    obtain ⟨m,g⟩ := maximum j (feed hf (p.tap_lifts (.const x) .id)).abs
    have r := h (p.tap x m)
    rw [read_tap, rail, smul_zero, sub_zero, smul_eq_mul, sub_eq_zero] at r
    have k : |2 * f (p.tap x m)| ≤ |f (p.tap x m)| := by
      rw [r]
      split
      · exact g _
      · rw [abs_zero]; exact abs_nonneg _
    rw [abs_mul,abs_of_pos (by norm_num : (0:K)<2)] at k
    exact abs_nonpos_iff.mp ((g j).trans (by linarith only [k]))

/-! ## Unscaled impulses -/

abbrev site (u : p.Node) := p.cell u.1

def bitSite : p.Node → p.Level :=
  p.route (fun _ _ => p.top) (fun _ j => j) (fun _ => p.top)

open Classical in
def strike (g u : p.Node) : K := if u = g then 1 else 0

theorem one (g) : p.strike g g = 1 := ite_eq_left rfl
theorem miss {g u} (h : u ≠ g) : p.strike g u = 0 := ite_eq_right h

theorem strike_price (g u) : Price 0 (p.strike g u) := by
  unfold strike
  split
  · exact .one
  · exact .zero

theorem miss_rail {g i} (h : i ≠ p.site g) (b) : p.strike g (p.rail i b) = 0 :=
  p.miss (fun e => h (congrArg p.site e))

theorem miss_tap {g j} (h : j ≠ p.bitSite g) (x) : p.strike g (p.tap x j) = 0 :=
  p.miss (fun e => h (congrArg p.bitSite e))

def gain (g b) := p.strike g (p.rail (p.site g) b)

def shear (g : p.Node) (i : p.Cell) (b : Bool) :=
  if i < p.site g then (0:K) else
    p.gain g b + if b = false then 0 else (i.val.val - (p.site g).val.val) * p.gain g false

def weight (j l : p.Level) := two j.val / two l.val / 2

def burst (g : p.Node) (x : t.Ex) (j : p.Level) :=
  let l := p.bitSite g
  if l < j then 0 else p.strike g (p.tap x l) * p.weight j l

/-- Impulse response. Rail data propagate with a shear.
A tap impulse adds a dyadically decreasing burst along its string. -/
def kick (g : p.Node) : p.Node → K :=
  p.route (p.shear g)
    (fun x j => p.burst g x j + p.frac x j * p.shear g (p.seat x) false)
    (fun a => p.strike g (p.mate a) + (p.tag a : K) * p.shear g (p.cell a) true)

theorem shear_zero {g i} (h : i < p.site g) (b) : p.shear g i b = 0 :=
  ite_eq_left h

theorem shear_front {g i} (h : i ≤ p.site g) (b) :
    p.shear g i b = p.strike g (p.rail i b) := by
  rcases h.eq_or_lt with rfl|l
  · rw [shear, ite_eq_right (lt_irrefl _), sub_self, zero_mul, ite_self,add_zero,gain]
  · rw [p.shear_zero l,p.miss_rail l.ne]

theorem shear_step (g : p.Node) {i} (h : i ≠ p.start) (b) :
    p.shear g i b - p.shear g (p.prev i) b - (if b = false then 0 else p.shear g (p.prev i) false) =
      p.strike g (p.rail i b) := by
  rcases le_or_gt i (p.site g) with l|r
  · have k : p.prev i < p.site g := by
      apply lt_of_lt_of_le _ l
      change (p.prev i).val < i.val
      rw [p.prev_val h]; exact sub_one_lt _
    rw [p.shear_front l,p.shear_zero k,p.shear_zero k,ite_self,sub_zero,sub_zero]

  · have k : p.site g ≤ p.prev i := by
      change (p.site g).val ≤ _
      rw [p.prev_val h]
      exact le_sub_iff_add_le.mpr (step r)
    rw [p.miss_rail r.ne']
    simp only [shear,r.not_gt,k.not_gt,↓reduceIte,add_zero,add_sub_add_left_eq_sub]
    split
    · rw [sub_self,sub_self]
    · rw [p.prev_val h,Zed.val_sub,Zed.val_one,
        sub_right_comm _ 1, sub_mul _ 1, one_mul, sub_sub_cancel,sub_self]

theorem burst_step (g x j) :
    2 * p.burst g x j - (if p.more j then p.burst g x (p.next j) else 0) =
      p.strike g (p.tap x j) := by
  rcases le_or_gt (p.bitSite g) j with l|r
  · have k : (if p.more j then p.burst g x (p.next j) else 0) = 0 := by
      split
      · rename_i m
        have v : j.val < (p.next j).val := by rw [p.next_val m]; exact lt_add_one _
        exact ite_eq_left (l.trans_lt v)
      · rfl
    rw [k,sub_zero]
    dsimp only [burst]
    rcases l.eq_or_lt with e|v
    · subst j
      rw [ite_eq_right (lt_irrefl _),mul_left_comm,weight,
        div_self (p.level_ok _).pos.ne',mul_one_div_cancel (by norm_num : (2:K) ≠ 0), mul_one]
    · rw [ite_eq_left v,mul_zero,p.miss_tap v.ne']

  · have l : j.val+1 ≤ (p.bitSite g).val := step r
    have m : p.more j := l.trans_lt (p.bitSite g).property.2
    have k : p.next j ≤ p.bitSite g := (p.next_val m).trans_le l
    rw [p.miss_tap r.ne, ite_eq_left m]
    dsimp only [burst]
    rw [ite_eq_right r.not_gt, ite_eq_right k.not_gt,mul_left_comm]
    simp only [weight,p.next_val m,(p.level_ok j).double]
    rw [← mul_div_assoc 2,← mul_div_assoc 2,mul_comm 2,sub_self]

theorem hit (g u) : p.read (p.kick g) u = p.strike g u := by
  cases u using p.cases with
  | rail i b =>
    by_cases h : i = p.start
    · rw [h,read_root]
      exact p.shear_front (p.site g).property.1 b
    · rw [read_rail _ _ h]
      exact p.shear_step g h b
  | tap x j =>
    rw [p.residual _ _ (p.burst g x) (fun _ => add_sub_cancel_right ..)]
    exact p.burst_step g x j
  | mate a =>
    rw [read_mate]
    exact add_sub_cancel_right ..

/-! ### Liftability -/

theorem site_lifts : Lifts p.site := feed p.cell_lifts (.fst .id)

theorem bitSite_lifts : Lifts p.bitSite :=
  p.visit_one (.const _) (.snd .id) (.const _)

section

variable {A R : Type} [Reps A R] {g : A → p.Node}

theorem strike_lifts {u : A → p.Node} (hg : Lifts g) (hu : Lifts u) :
    Lifts (fun a => p.strike (g a) (u a)) := by
  classical
  exact (hu.eq hg).if_then_else (.const _) (.const _)

theorem gain_lifts {b : A → Bool} (hg : Lifts g) (hb : Lifts b) :
    Lifts (fun a => p.gain (g a) (b a)) :=
  p.strike_lifts hg (p.rail_lifts (feed p.site_lifts hg) hb)

theorem shear_lifts {i : A → p.Cell} {b : A → Bool}
    (hg : Lifts g) (hi : Lifts i) (hb : Lifts b) :
    Lifts (fun a => p.shear (g a) (i a) (b a)) := by
  have l := (feed p.site_lifts hg).val
  exact (Zed.lifts_lt hi.val l).if_then_else (.const _)
    ((p.gain_lifts hg hb).add ((hb.eq (.const _)).if_then_else (.const _)
      (((Zed.lifts_val_iff.mpr hi.val).sub (Zed.lifts_val_iff.mpr l)).mul
        (p.gain_lifts hg (.const _)))))

theorem burst_lifts {x : A → t.Ex} {j : A → p.Level}
    (hg : Lifts g) (hx : Lifts x) (hj : Lifts j) :
    Lifts (fun a => p.burst (g a) (x a) (j a)) := by
  have l := feed p.bitSite_lifts hg
  refine (Zed.lifts_lt l.val hj.val).if_then_else (.const _)
    ((p.strike_lifts hg (p.tap_lifts hx l)).mul (.div ?_ (.const _) (by intros;norm_num)))
  exact (two_lifts hj.val (fun _ => p.level_ok _)).div
    (two_lifts l.val (fun _ => p.level_ok _)) (fun _ _ => (p.level_ok _).pos.ne')
end

theorem kick_lifts : Lifts (Function.uncurry p.kick) := by
  apply p.visit <;> dsimp only [Function.uncurry]
  · exact p.shear_lifts (.fst .id) (.fst (.snd .id)) (.snd (.snd .id))
  · have hx : Lifts (fun y : p.Node × (t.Ex × p.Level) => y.2.1) := .fst (.snd .id)
    exact (p.burst_lifts (.fst .id) hx (.snd (.snd .id))).add
      ((p.frac_lifts hx (.snd (.snd .id))).mul (p.shear_lifts (.fst .id)
        (feed p.lifts hx) (.const _)))
  · exact (p.strike_lifts (.fst .id) (.pair (.snd .id) (.const _))).add
      ((feed (p.tag_lifts.standard (Nat.cast : ℕ → K)) (.snd .id)).mul
        (p.shear_lifts (.fst .id) (feed p.cell_lifts (.snd .id)) (.const _)))

/-! ### Estimates -/

theorem gain_price (g b) : Price 0 (p.gain g b) := p.strike_price ..

theorem shear_price (g i b) : Price (-s.belt) (p.shear g i b) := by
  unfold shear
  split
  · exact .zero
  · refine Price.add (by dprice s.weight_pos [p.gain_price g b]) ?_
    split
    · exact .zero
    · simpa only [add_zero] using
        ((p.cell_price i).sub (p.cell_price _)).mul (p.gain_price g false)

theorem weight_price {j l} (h : j ≤ l) : Price 0 (p.weight j l) := by
  have r : Price 0 (two j.val / two l.val) :=
    Price.one.of_le (div_nonneg (p.level_ok j).pos.le (p.level_ok l).pos.le)
      ((div_le_one (p.level_ok l).pos).mpr ((p.level_ok l).mono h))
  unfold weight
  dprice [r]

theorem burst_price (g x j) : Price 0 (p.burst g x j) := by
  dsimp only [burst]
  split
  · exact .zero
  · rename_i k
    simpa only [add_zero] using (p.strike_price g _).mul (p.weight_price (le_of_not_gt k))

theorem kick_tap (g x j) :
    p.kick g (p.tap x j) = p.burst g x j + p.frac x j * p.shear g (p.seat x) false := rfl

theorem kick_price (g u) : Price (-s.belt) (p.kick g u) := by
  cases u using p.cases with
  | rail i b => exact p.shear_price ..
  | tap x j =>
    rw [kick_tap]
    dprice s.weight_pos [p.burst_price g x j,(p.frac_limited x j).price,p.shear_price g (p.seat x) false]
  | mate a =>
    change Price _ (p.strike g _ + (p.tag a : K) * p.shear g _ _)
    dprice s.weight_pos [p.strike_price g (p.mate a),p.shear_price g (p.cell a) true]

theorem burst_top (g x) :
    p.burst g x p.top = p.strike g (p.tap x (p.bitSite g)) * p.weight p.top (p.bitSite g) :=
  ite_eq_right (show p.top ≤ p.bitSite g from (p.bitSite g).property.1).not_gt

theorem uniform (x j) :
    p.kick (p.key x j) (p.active x none) = p.weight p.top (p.rowLevel j) := by
  change p.kick _ (p.tap x p.top) = _
  rw [kick_tap, burst_top]
  have e : p.shear (p.key x j) (p.seat x) false = 0 := by
    rw [p.shear_front (show p.seat x ≤ p.site (p.key x j) from le_rfl)]
    exact p.miss (by intro e; cases e)
  rw [e,mul_zero,add_zero]
  change p.strike (p.key x j) (p.key x j) * p.weight p.top (p.rowLevel j) = _
  rw [p.one,one_mul]

theorem remote (g x) (e : ∀ j, g ≠ p.key x j) :
    Price (s.fy 0.02) (p.kick g (p.active x none)) := by
  change Price _ (p.kick g (p.tap x p.top))
  rw [kick_tap,burst_top]
  have f : Price (s.fy 0.4) (p.frac x p.top) := p.frac_price x none
  refine Price.add ?_ (by dprice s.weight_pos [f,p.shear_price g (p.seat x) false])
  by_cases h : (p.bitSite g).val < p.B
  · let j : p.Bin := ⟨_,(p.bitSite g).property.1,h⟩
    change Price _ (p.strike g (p.key x j) * _)
    rw [p.miss (e j).symm,zero_mul]
    exact .zero
  · have l := p.b_price.low.of_abs_le
      ((abs_of_pos p.b_ok.pos).trans_le (((p.level_ok (p.bitSite g)).mono
        (le_of_not_gt h)).trans (le_abs_self _)))
    unfold weight
    rw [show p.top.val = 0 from rfl,two_zero]
    dprice s.weight_pos [l,p.strike_price g (p.tap x (p.bitSite g))]

end Plan

/-! ## The required address format

We already have the pairs (`Post`), the generators (`Node`),
the port rows, their solutions, and significant addresses.
We now **label** them to match the interface. The significant
addresses must go to specific locations, so we use a little
lemma for splitting off an initial set.
-/

section
omit [Request] [Design] [Forecast]
variable {A R B S : Type} [Reps A R] [Reps B S] [Tabular A] [Tabular B]

theorem split_off [Nonempty S] {f : A → B} (i : Function.Injective f) (h : Lifts f) :
    ∃ (C : Tablet) (e : A ⊕ C ≃ B), Lifts e ∧ ∀ a, e (.inl a) = f a := by
  let T := {b | b ∉ Set.range f}
  have : Tabular T :=
    .subtype (LiftsOn.ex_tab (P := fun z : B × A => f z.2 = z.1)
      ((feed h (.snd .id)).eq (.fst .id))).not
  let g : A ⊕ T → B := Sum.elim f Subtype.val
  have bi : Function.Bijective g := by
    constructor
    · rintro (a|b) (c|d) e
      · exact congrArg _ (i e)
      · exact (d.property ⟨a,e⟩).elim
      · exact (b.property ⟨c,e.symm⟩).elim
      · exact congrArg _ (Subtype.ext e)
    · intro b
      by_cases t : b ∈ Set.range f
      · obtain ⟨a,rfl⟩ := t
        exact ⟨.inl a,rfl⟩
      · exact ⟨.inr ⟨b,t⟩,rfl⟩
  exact ⟨Tablet.of T, Equiv.ofBijective _ bi, lifts_sum_elim h (.val .id),fun _ => rfl⟩

theorem lift_symm (b : B) (e : A ≃ B) (h : Lifts e) : Lifts e.symm := by
  have : Nonempty A := ⟨e.symm b⟩
  obtain ⟨g,l,k⟩ := LiftsOn.skolem_tab (P := fun z : B × A => e z.2 = z.1)
    (U := Set.univ) ((feed h (.snd .id)).eq (.fst .id))
  exact l.congr fun b hb => e.injective ((k b hb (e.surjective b)).trans (e.apply_symm_apply b).symm)

theorem split_two [Nonempty S] {f : Bool ⊕ A → B} (i : Function.Injective f) (h : Lifts f) :
    ∃ (C : Tablet) (e : (A ⊕ C) ⊕ Bool ≃ B), Lifts e ∧
      (∀ a, e (.inl (.inl a)) = f (.inr a)) ∧ ∀ b, e (.inr b) = f (.inl b) := by
  obtain ⟨C,e,l,r⟩ := split_off i h
  let d := (Equiv.sumComm _ _).trans (Equiv.sumAssoc Bool A C).symm
  have ld : Lifts d :=
    .sum_cases (.sum_cases (.inl (.inr .id)) (.inr .id)) (.inl (.inl .id))
  exact ⟨C,d.trans e, feed l ld,fun a => r _,fun b => r _⟩
end

namespace Plan
variable (p : Plan t)

abbrev rack (rest idle : Tablet) : Rack t :=
  ⟨Tablet.of p.Bin,rest,idle⟩

structure Chart where
  rest : Tablet
  idle : Tablet
  post : (p.rack rest idle).Pair ≃ p.Post
  gate : (p.rack rest idle).Gen ≃ p.Node
  post_lifts : Lifts post
  gate_lifts : Lifts gate
  lit (x k) : post (.inl (x,k)) = .inr (x,p.socket k)
  key (x j) : gate (.inl (.inl (x,j))) = p.key x j
  root (b) : gate (.inr b) = p.root b

theorem chart : Nonempty p.Chart := by
  let f : t.Ex × p.Socket → p.Post := fun y => .inr (y.1,p.socket y.2)
  have lf : Lifts f := .inr (.pair (.fst .id) (feed p.socket_lifts (.snd .id)))
  have fi : Function.Injective f := by
    intro x y e
    have h := Prod.mk.inj (Sum.inr.inj e)
    exact Prod.ext h.1 (p.socket_inj h.2)
  obtain ⟨rest,post,lp,r⟩ := split_off fi lf
  let g : Bool ⊕ t.Ex × p.Bin → p.Node := Sum.elim p.root (fun y => p.key y.1 y.2)
  have lg : Lifts g := lifts_sum_elim (p.rail_lifts (.const _) .id)
    (p.tap_lifts (.fst .id) (feed p.rows_lift (.snd .id)))
  have gi : Function.Injective g := by
    rintro (a|x) (b|y) e
    · cases e; rfl
    · cases e
    · cases e
    · have h := Prod.mk.inj (Sum.inr.inj (Prod.mk.inj e).1)
      exact congrArg _ (Prod.ext h.1 (p.rows_inj h.2))
  obtain ⟨idle,gate,k,l,m⟩ := split_two gi lg
  exact ⟨⟨rest,idle,post,gate,lp,k,fun x j => r (x,j),fun x j => l (x,j),m⟩⟩

/-! ## Relabeling -/

namespace Chart
variable {p} (c : p.Chart)

abbrev rack := p.rack c.rest c.idle

def node : c.rack.Port ≃ p.Node := c.post.prodCongr (.refl Bool)

theorem node_lifts : Lifts c.node := .pair (feed c.post_lifts (.fst .id)) (.snd .id)

theorem node_symm : Lifts c.node.symm := lift_symm (p.root false) _ c.node_lifts

theorem primary (x k) : c.node (c.rack.primary x k) = p.active x k :=
  Prod.ext (c.lit x k) rfl

def locate : c.rack.Spot → p.Cell :=
  Sum.elim (fun a => p.cell (c.post a)) (fun i => p.site (c.gate (.inl i)))

theorem locate_lifts : Lifts c.locate :=
  lifts_sum_elim (feed p.cell_lifts c.post_lifts)
    (feed p.site_lifts (feed c.gate_lifts (.inl .id)))

def factor : c.rack.Gen → K := Sum.elim (fun _ => 4) (fun _ => 1)

theorem factor_lifts : Lifts c.factor := lifts_sum_elim (.const _) (.const _)

theorem cost (j) : ExactPrice 0 (c.factor j) := by
  cases j
  · change ExactPrice 0 (4:K); dprice []
  · exact .one

theorem nz (j) : c.factor j ≠ 0 := (c.cost j).low.ne_zero

def manifest : Manifest c.rack where
  line i a := (p.row (c.gate (.inl i)) a).move c.node.symm
  link := p.link
  pos i := p.point (c.locate i).val
  bucket i := (c.locate i).val
  charge u := p.charge (c.node u)
  root b := c.node.symm (p.root b)
  pulse j u := (c.factor j)⁻¹ * p.kick (c.gate j) (c.node u)

end Chart

/-! ## Sparsity -/

abbrev Label := Bool ⊕ p.Level

def label : p.Post → p.Label
  | .inl (_,b) => .inl b
  | .inr (_,j) => .inr j

theorem label_lifts : Lifts p.label := .sum_cases (.inl (.snd .id)) (.inr (.snd .id))

theorem seat_inj : Function.Injective p.seat := by
  intro x y e
  by_contra h
  exact (p.far h).ne_zero (by rw [e,sub_self])

theorem unique {a b} (l : p.cell a = p.cell b) (k : p.label a = p.label b) : a = b := by
  rcases a with ⟨i,c⟩ | ⟨x,j⟩ <;> rcases b with ⟨i',c'⟩ | ⟨y,j'⟩
  · exact congrArg _ (Prod.ext l (Sum.inl.inj k))
  · cases k
  · cases k
  · exact congrArg _ (Prod.ext (p.seat_inj l) (Sum.inr.inj k))

abbrev Stamps := p.Label ⊕ p.Label × Bool

theorem stamps_price : Price 0 (tabCard p.Stamps) := by
  rw [tabCard_sum,tabCard_prod,tabCard_sum,card_seg p.L_pos.le,tabCard_fintype]
  dprice [p.ok.price]

namespace Chart
variable {p} (c : p.Chart)

def stamp : c.rack.Spot → p.Stamps
  | .inl a => .inl (p.label (c.post a))
  | .inr i => let g := c.gate (.inl i); .inr (p.label g.1, g.2)

theorem stamp_lifts : Lifts c.stamp :=
  let g : Lifts (fun i => c.gate (.inl i)) := feed c.gate_lifts (.inl .id)
  .sum_cases (.inl (feed p.label_lifts c.post_lifts))
    (.inr (.pair (feed p.label_lifts g.fst) g.snd))

theorem unique {i j} (h : c.locate i = c.locate j) (k : c.stamp i = c.stamp j) : i = j := by
  cases i <;> cases j
  · exact congrArg _ (c.post.injective (p.unique h (Sum.inl.inj k)))
  · cases k
  · cases k
  · have g := Prod.mk.inj (Sum.inr.inj k)
    exact congrArg _ (Sum.inl.inj (c.gate.injective (Prod.ext (p.unique h g.1) g.2)))

theorem spots_price : Price (-s.volume) (tabCard c.rack.Spot) := by
  refine Price.of_le ?_ tabCard_nonneg
    (tabCard_le_of_inj (c.locate_lifts.pair c.stamp_lifts)
      (fun _ _ e => c.unique (Prod.mk.inj e).1 (Prod.mk.inj e).2))
  rw [tabCard_prod, card_seg p.count_pos.le]
  dprice s.weight_pos [p.count_price,p.stamps_price]

/-! ## Reading after transport -/

theorem read {A : Type} [AddCommGroup A] (f : c.rack.Port → A) (i) :
    c.manifest.read f i = p.read (fun u => f (c.node.symm u)) (c.gate (.inl i)) := by
  refine Finset.sum_congr rfl (fun a _ => ?_)
  change ((p.row (c.gate (.inl i)) a).move _).act _ = _
  cases p.row (c.gate (.inl i)) a <;> rfl

theorem solve (f : c.rack.Port → K) (j) :
    c.manifest.solve f j =
      c.factor j * p.read (fun u => f (c.node.symm u)) (c.gate j) := by
  cases j
  · rw [Manifest.solve,c.read]; rfl
  · rw [c.root,p.read_root]
    exact (one_mul _).symm

theorem cancel (i) : c.manifest.read c.manifest.charge i = 0 := by
  have e : (fun u => c.manifest.charge (c.node.symm u)) = p.charge := by
    funext u
    exact congrArg p.charge (c.node.apply_symm_apply u)
  rw [c.read,e]
  exact p.cancel _ (fun b h => by cases c.gate.injective (h.trans (c.root b).symm))

theorem detect (f : c.rack.Port → K) (hf : Lifts f) (h : c.manifest.solve f = 0) : f = 0 := by
  funext u
  obtain ⟨v,rfl⟩ := c.node.symm.surjective u
  refine p.detect _ (feed hf c.node_symm) (fun z => ?_) v
  obtain ⟨j,rfl⟩ := c.gate.surjective z
  exact (mul_eq_zero.mp ((c.solve f j).symm.trans (congrFun h j))).resolve_left (c.nz j)

theorem pulse (j u) : c.manifest.pulse j u =
    (c.factor j)⁻¹ * p.kick (c.gate j) (c.node u) := rfl

theorem impulse (j k) : c.manifest.solve (c.manifest.pulse j) k =
    c.factor k * ((c.factor j)⁻¹ * p.strike (c.gate j) (c.gate k)) := by
  rw [c.solve, ← p.hit]
  refine congrArg _ ?_
  rw [Plan.read, Plan.read, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  match p.row (c.gate k) i with
  | none => rw [act_none,act_none,mul_zero]
  | some (σ,a) =>
    simp only [Tag.act,pulse,Equiv.apply_symm_apply,zsmul_eq_mul]
    exact mul_left_comm ..

theorem pulse_lifts : Lifts (Function.uncurry c.manifest.pulse) :=
  ((feed c.factor_lifts (.fst .id)).inv (fun _ _ => c.nz _)).mul
    (feed p.kick_lifts (.pair (feed c.gate_lifts (.fst .id)) (feed c.node_lifts (.snd .id))))

theorem pulse_price (j u) : Price (-s.volume) (c.manifest.pulse j u) := by
  rw [pulse]
  dprice s.weight_pos [c.cost j,p.kick_price (c.gate j) (c.node u)]

theorem uniform (x j) :
    c.manifest.pulse (.inl (c.rack.row x j)) (c.rack.primary x none) =
      4⁻¹ * p.weight p.top (p.rowLevel j) := by
  rw [pulse,c.primary,c.key,p.uniform]
  rfl

theorem remote (x j) (h : ∀ k, j ≠ .inl (c.rack.row x k)) :
    Price (s.fy 0.02) (c.manifest.pulse j (c.rack.primary x none)) := by
  rw [pulse,c.primary]
  dprice s.weight_pos [c.cost j,p.remote (c.gate j) x (fun k e =>
    h k (c.gate.injective (e.trans (c.key x k).symm)))]

/-! ## Finishing the interface -/

theorem pos (i) : c.manifest.pos i = p.point (c.locate i).val := rfl

theorem primary_pos (x k) :
    c.manifest.pos (.inl (c.rack.lit x k)) = p.point (p.seat x).val := by
  change p.point (p.cell (c.post _)).val = _
  rw [c.lit]
  rfl

theorem focus (x) : c.manifest.pos (c.rack.focus x) = p.point (p.seat x).val := c.primary_pos ..

theorem line_lifts : Lifts c.manifest.line := by
  have m : Lifts (Tag.move c.node.symm) :=
    opt (.opt_some (.pair (.fst .id) (feed c.node_symm (.snd .id))))
  exact .pi (fun i => feed m ((feed p.row_lifts (feed c.gate_lifts (.inl .id))).apply i))

theorem chain (x k i) :
    c.manifest.line (c.rack.row x k) i =
      (c.manifest.link k i).move (c.rack.primary x) := by
  change (p.row (c.gate _) i).move _ = (p.link k i).move _
  rw [c.key, p.chain]
  match p.link k i with
  | none => rfl
  | some (σ,a) =>
    change some (σ,c.node.symm (p.active x a)) = _
    rw [← c.primary,c.node.symm_apply_apply]
    rfl

theorem adjacent {k i σ u} (h : c.manifest.line k i = some (σ,u)) :
    Shadows (c.manifest.pos (.inl u.1) - c.manifest.pos (.inr k)) 0 := by
  suffices p.row (c.gate (.inl k)) i = some (σ,c.node u) from p.adjacent _ _ this
  change (p.row (c.gate (.inl k)) i).move _ = _ at h
  revert h
  match p.row (c.gate (.inl k)) i with
  | none => rintro ⟨⟩
  | some (a,v) =>
    rintro ⟨⟩
    rw [c.node.apply_symm_apply]
    rfl

theorem charge_primary (x k) :
    c.manifest.charge (c.rack.primary x k) = p.charge (p.active x k) :=
  congrArg p.charge (c.primary ..)

theorem coord (u) :
    c.manifest.lab u = lab s (p.charge (c.node u)) := frame s _

theorem buddy (x) :
    (c.manifest.lab (c.rack.pod x,true)).site (c.manifest.pos (c.rack.focus x)) =
      (0,(t.tag x.1).val * h.q) := by
  rw [coord,c.focus]
  change (lab s (p.charge (c.post _,true))).site _ = _
  rw [c.lit]
  exact p.mate_site _

theorem area : Low (s.fy 100) c.manifest.area := by
  have e (b) : c.manifest.lab (c.manifest.root b) = lab s (p.charge (p.root b)) := by
    rw [c.coord, show c.node (c.manifest.root b) = _ from c.node.apply_symm_apply _]
  rw [Manifest.area,e,e]
  exact p.area

theorem valid : c.manifest.Valid where
  pair_card := c.spots_price.of_le tabCard_nonneg (tabCard_le_of_inj (.inl .id) Sum.inl_injective)
  check_card := c.spots_price.of_le tabCard_nonneg (tabCard_le_of_inj (.inr .id) Sum.inr_injective)
  cheap := by
    change Price _ (tabCard p.Bin)
    rw [card_seg p.b_pos.le]
    exact p.b_ok.price
  stamps :=
    ⟨Tablet.of p.Stamps,c.stamp,p.stamps_price,c.stamp_lifts,
      fun _ _ e => c.unique (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2⟩
  pos_lifts := (LiftsOn.const _).add ((Zed.lifts_val_iff.mpr c.locate_lifts.val).mul (.const _))
  bucket_lifts := c.locate_lifts.val
  location i := p.location _
  venue x := by rw [c.focus]; exact p.venue _
  far e := by rw [c.focus,c.focus]; exact p.far e
  close _ _ := p.close ..
  lit _ _ := by rw [c.focus,c.primary_pos]
  row _ _ := by
    rw [c.focus]
    change p.point (p.site (c.gate _)).val = _
    rw [c.key]
    rfl
  line_lifts := c.line_lifts
  link_lifts := p.link_lifts
  chain := c.chain
  adjacent := c.adjacent
  charge_lifts := feed p.charge_lifts c.node_lifts
  area := c.area
  mesh _ := p.on_mesh _
  cancel := c.cancel
  probe _ := by rw [c.charge_primary,p.tone]
  buddy := c.buddy
  weak u := by rw [c.coord]; exact p.weak _
  tiny _ _ := by rw [c.coord,c.primary]; exact p.tiny ..
  copy e := by
    rw [c.charge_primary,c.charge_primary]
    exact p.tone_eq (c.rack.twin_layer p.ht e).2 _

  detect := c.detect
  pulse_lifts := c.pulse_lifts
  pulse_price := c.pulse_price
  on j := by rw [c.impulse,p.one,mul_one,mul_inv_cancel₀ (c.nz j)]
  off e := by rw [c.impulse,p.miss (c.gate.injective.ne e.symm),mul_zero,mul_zero]
  uniform := ⟨_,c.uniform⟩
  near _ k := by
    rw [c.uniform]
    have h : p.top ≤ p.rowLevel k := k.property.1
    dprice [p.weight_price h]
  remote := c.remote

end Chart
end Plan

omit [Zoom] in
theorem provides : BinaryTheory where
  schedule s d hs := by
    obtain ⟨q,⟨c⟩⟩ := choose_clock hs d
    refine ⟨q,c.hh,fun _ ht => ?_⟩
    obtain ⟨p⟩ := c.plan ht
    obtain ⟨m⟩ := p.chart
    exact ⟨_,_,m.valid⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Fab.Code.Binary.provides

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Binary
