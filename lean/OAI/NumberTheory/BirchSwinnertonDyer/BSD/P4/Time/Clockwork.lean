module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Control
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Pane.Resolve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Rounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Static
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open CategoryTheory BSD.Bound BSD.P3.Vol
open Real Filter Topology

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I : Type*} {X : I → C} {u : I → ℝ}

private theorem wt_prod {F G : ∀ i, End (X i)}
    (hf : Weight u (fun _ => 0) F) (hg : Weight u (fun _ => 0) G) :
    Weight u (fun _ => 0) (fun i => F i * G i : ∀ i, End (X i)) :=
  (hf.mul hg).of_le (by simp)

private theorem wt_xor {F G : ∀ i, End (X i)}
    (hf : Weight u (fun _ => 0) F) (hg : Weight u (fun _ => 0) G) :
    Weight u (fun _ => 0) (fun i => Pane.xorOp (F i) (G i)) :=
  (wt_prod hf (ScaledWeight.id.sub hg)).add (wt_prod (ScaledWeight.id.sub hf) hg)

private theorem wt_difference {F G F' G' : ∀ i, End (X i)} {w}
    (hf : Weight u (fun _ => 0) F) (hg : Weight u (fun _ => 0) G')
    (hf' : Weight u w (fun i => F i - F' i : ∀ i, End (X i)))
    (hg' : Weight u w (fun i => G i - G' i : ∀ i, End (X i))) :
    Weight u w (fun i => F i * G i - F' i * G' i : ∀ i, End (X i)) := by
  refine (((hf.mul hg').of_le (w' := w) (by simp)).add
    ((hf'.mul hg).of_le (by simp))).congr fun i => ?_
  change F i * (G i - G' i) + (F i - F' i) * G' i = F i * G i - F' i * G' i
  rw [mul_sub,sub_mul,sub_add_sub_cancel]

variable [Linear ℝ C] [CostLinear ℝ C]

namespace Dial

variable {d : ∀ i, Dial (X i)}

theorem Weighed.estimates (h : Weighed u d)
    {B} (hd : ∀ i, (d i).Around (B i)) :
    Estimates u d B :=
  h.estimatesImpl hd

theorem Weighed.runs (h : Weighed u d) (i) (hd : (d i).Bounded) : (d i).Runs := by
  obtain ⟨_,hd⟩ := hd
  exact ((h.reindex (fun _ : Unit => i)).estimates (fun _ => hd)).runs ()

theorem Weighed.tick_error (h : Weighed u d) (hd : ∀ i, (d i).Bounded)
    (g : I → Ticks) :
    Weight u (fun i => log (g i).h) (fun i => (d i).tick - (d i).snap (g i)) := by
  choose B hd using hd
  exact (h.estimates hd).tick_error g

omit [CostLinear ℝ C] in
theorem Estimates.xps {B} (h : Estimates u d B) (b : Poly u B)
    (r : ℝ) (g : I → Ticks) (gh : ∀ i, (g i).h ≤ 1) :
    Weight u (fun _ => 0) (fun i => (d i).xps (g i) r) :=
  ((h.xp b r).sub ((h.xp_error b r g gh).of_le
    (fun i => log_nonpos (g i).pos.le (gh i)))).congr (fun _ => sub_sub_cancel ..)

end Dial

namespace Pane.Controlled

variable {p : ∀ i, Pane (X i)} {g : I → Ticks}

theorem estimates (h : Controlled u p) : Estimates u p :=
  h.estimatesImpl

theorem resolves (h : Controlled u p) (i) : (p i).Resolves :=
  h.estimates.resolves i

theorem has (h : Controlled u p) (i) (g) : (p i).HasStripe g :=
  (h.resolves i).has g

theorem stripe (h : Controlled u p) (hg : Ticks.Allowed u g) :
    Weight u (fun _ => 0) (fun i => (p i).stripe (g i)) :=
  h.estimates.stripe hg

theorem carry (h : Controlled u p) (hg : Ticks.Allowed u g) :
    Weight u (fun _ => 0) (fun i => (p i).carry (g i)) :=
  wt_xor (h.x.weight _) (wt_xor (h.y.weight _) (h.stripe hg))

/-- Error rank allowance for the concrete approximants. -/
theorem light_error (h : Controlled u p) :
    ∃ P : Growth, ∀ i g r, CostGrowth ((p i).stripe g - (p i).light g r)
      (shade P (u i) g r) := by
  obtain ⟨P,k⟩ := h.faint
  refine ⟨P,fun i g r => ?_⟩
  rw [(h.has i g).error]
  exact (k i g r).post _

theorem snap (h : Controlled u p) (hx : ∀ i, (p i).x.Bounded) (hy : ∀ i, (p i).y.Bounded)
    (hg : Ticks.Allowed u g) :
    Weight u (fun i => log (g i).h)
      (fun i => (p i).x.tick - (p i).y.tick - (p i).snap (g i)) := by
  have k := (h.carry hg).smul (a := fun i => (g i).h) (b := fun i => log (g i).h)
    (fun i => by rw [exp_log (g i).pos,Real.norm_of_nonneg (g i).pos.le])
  refine (((h.x.tick_error hx g).sub (h.y.tick_error hy (fun i => (g i).atZero))).add
    (k.of_le (by simp))).congr (fun i => ?_)
  unfold Pane.snap
  abel

private lemma exp_err (g : Ticks) (gh : g.h ≤ 1) (r : ℝ) :
    ‖exp (-(r*g.h)) - 1‖ ≤ exp (log g.h + (|r| + |r|)) := by
  have e : |-(r*g.h)| = |r| * g.h := by rw [abs_neg,abs_mul,abs_of_pos g.pos]
  have l : -(r*g.h) ≤ |r| :=
    le_trans (le_abs_self _) (e.le.trans (mul_le_of_le_one_right (abs_nonneg r) gh))
  rw [Real.norm_eq_abs,← exp_zero]
  refine (Dial.Weighed.abs_exp_sub_le _ _ _ l (abs_nonneg _)).trans ?_
  rw [sub_zero,e,←mul_assoc,exp_add,exp_log g.pos, exp_add,
    mul_comm g.h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [add_one_le_exp |r|]) (exp_pos _).le) g.pos.le

/-- Exponential approximation, with log mesh error. -/
theorem xps (h : Controlled u p)
    {A B} (ha : Poly u A) (hx : ∀ i, (p i).x.Around (A i))
    (hb : Poly u B) (hy : ∀ i, (p i).y.Around (B i))
    (r : ℝ) (hg : Ticks.Allowed u g) (gh : ∀ i, (g i).h ≤ 1) :
    Weight u (fun i => log (g i).h)
      (fun i => (p i).x.xp r * (p i).y.xp (-r) - (p i).xps (g i) r) := by
  have x := h.x.estimates hx
  have y := h.y.estimates hy
  let g₀ i := (g i).atZero
  have m := y.xps hb (-r) g₀ gh
  have w := wt_difference (x.xp ha r) m (x.xp_error ha r g gh)
    (y.xp_error hb (-r) g₀ gh)
  refine (w.sub
    (((wt_prod (wt_prod (x.xps ha r g gh) m) (h.carry hg)).smul
      (a := fun i => exp (-(r*(g i).h)) - 1) (b := fun i => log (g i).h + (|r| + |r|))
      (fun i => exp_err _ (gh i) _)).of_le_add (Poly.const u (|r| + |r|)) (by simp))).congr
      (fun _ => (sub_add_eq_sub_sub ..).symm)

/-- `Bit.Controlled` for these clocks. -/
theorem bits (h : Controlled u p) (hg : Ticks.Allowed u g) :
    Weight (fun q : I × ℕ => |u q.1| + ell q.2) (fun _ => 0)
      (fun q => ((p q.1).bits (g q.1)).bit q.2) := by
  have v : Poly (fun q : I × ℕ => |u q.1| + ell q.2) (fun q => u q.1) := by growth_bound
  exact ((h.reindex Prod.fst).mono v).stripe
    (((hg.reindex Prod.fst).mono v).dyadic (n := fun q => q.2+1)
      (by push_cast; growth_bound))

theorem tendsto_snap (h : Controlled u p)
    (i) (hx : (p i).x.Bounded) (hy : (p i).y.Bounded)
    (g : Ticks) :
    Tendsto (fun n => (p i).snap (g.dyadic n)) atTop
      (𝓝 ((p i).x.tick - (p i).y.tick)) := by
  let v (n : ℕ) := |u i| + ell n
  have w := ((h.reindex (fun _ : ℕ => i)).mono (Poly.const v _)).snap
    (fun _ => hx) (fun _ => hy)
    ((Ticks.Allowed.const v g).dyadic (n := fun n => n) (by unfold v; growth_bound))
  have r := Weight.absorb (u := fun _ => u i) (d := fun n : ℕ => n) w
    (by positivity : (0:ℝ) < log 2 / 2)
  have lim : Tendsto (fun n : ℕ => log g.h + -((log 2 / 2)*n)) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))
  have z : Tendsto (fun n => (p i).x.tick - (p i).y.tick - (p i).snap (g.dyadic n)) atTop (𝓝 0) :=
    tends_weight r (lim.congr (fun n => by rw [Ticks.log_dyadic,Nat.abs_cast]; ring))
  simpa only [sub_sub_cancel,sub_zero] using z.const_sub ((p i).x.tick - (p i).y.tick)

theorem time_eq (h : Controlled u p)
    (i) (hx : (p i).x.Bounded) (hy : (p i).y.Bounded)
    (g : Ticks)
    (cv : (p i).Covers fun x y => x-y ∈ Set.Ico g.o (g.o+g.h)) :
    (p i).x.tick - (p i).y.tick = g.o • 1 + g.h • ((p i).bits g).time := by
  have b : Bit.Controlled u (fun i => (p i).bits g) := h.bits (g := fun _ => g) (.const ..)
  refine tendsto_nhds_unique (h.tendsto_snap i hx hy g) ?_
  refine (((b.tendsto_pref i).const_smul g.h).const_add (g.o • 1)).congr ?_
  intro n
  exact ((bit_law (h.has i) cv g).aff (fun _ _ k => k) n).unique
    (((h.has i (g.dyadic n)).snap hx hy).restricts cv)

end Pane.Controlled
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
