module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Control
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Rounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankDecay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Resolving stripes

Pass from the finite tile tests to true relative stripe projections
by cost and rank convergence.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Pane
open CategoryTheory BSD.P3.Vol BSD.Bound
open Real Filter Topology

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

section Detection

variable [Linear ℝ C] {Y : C} {p : Pane Y} {g : Ticks}

private lemma lit_pen (g : Ticks) (r x y : ℝ) :
    lamp ((g.two r).cell x y ∈ (g.two r).lit) =
    lamp (x-y ∈ g.stripe) * (1 - lamp ((g.two r).cell x y ∉ (g.two r).bright)) := by
  by_cases h : (g.two r).cell x y ∈ (g.two r).bright
  · rw [propext (g.two_lit r h),lamp_neg (not_not.mpr h),sub_zero,mul_one]
  · rw [lamp_pos h,sub_self,mul_zero]
    exact lamp_neg (fun k => h ((g.two r).lit_subset k))

omit [CostCat C] in
private lemma delta (p : Pane Y) (g : Ticks) (r s) :
    p.light g r - p.light g s =
      p.light g r * p.dark g s - p.light g s * p.dark g r := by
  have f := Law.light p.covers g
  have d := Law.dark p.covers g
  refine ((f r).sub (f s)).eq (((f r).mul (d s)).sub ((f s).mul (d r))) (fun x y _ => ?_)
  rw [lit_pen g r,lit_pen g s]
  ring

private lemma resolve_law {z : End Y} {r : ℕ → ℝ}
    (light_lim : Tendsto (fun n => p.light g (r n)) atTop (𝓝 z))
    (dark_lim : Tendsto (fun n => p.dark g (r n)) atTop (𝓝 0))
    [CostLinear ℝ C] :
    p.Law (fun _ _ => True) z (fun x y => lamp (x-y ∈ g.stripe)) := by
  have scalar (U V : Zone) (c : ℝ) (h : ∀ x ∈ U, ∀ y ∈ V, lamp (x-y ∈ g.stripe) = c) :
      z * p.rect U V = c • p.rect U V := by
    have d : Tendsto (fun n => 1 - p.dark g (r n)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds (x := (1 : End Y)) |>.sub dark_lim
    rw [←one_mul (p.rect U V),←smul_mul_assoc,one_mul]
    refine tendsto_nhds_unique_of_eventuallyEq (light_lim.mul_const _)
      ((d.const_smul c).mul_const _) (Eventually.of_forall fun n => ?_)
    have hz := (Law.light p.covers g (r n)).sub
      (((Law.one p.covers).sub (.dark p.covers g (r n))).smul c)
    have e := hz.scalar (U := U) (V := V) (c := 0) (fun x y _ m k => by
      rw [lit_pen,h x m y k,sub_self])
    rw [zero_smul,sub_mul,sub_eq_zero] at e
    exact e
  refine ⟨p.covers, ?_⟩
  intro Z a b eq
  let br (t : ℝ) := p.cells (g.two t) (g.two t).bright
  have bright_eq (t) : br t ≫ a = br t ≫ b := by
    classical
    unfold br cells
    erw [Preadditive.sum_comp,Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j hj => ?_
    apply eq
    obtain ⟨_,hj⟩ := Finset.mem_filter.mp hj
    let c := lamp (j ∈ (g.two t).lit)
    have h : ∀ x ∈ (g.two t).zone j.1, ∀ y ∈ (g.two t).zone j.2,
        lamp (x-y ∈ g.stripe) = c := by
      intro x m y k
      have e : (g.two t).cell x y = j := ((g.two t).cell_iff ..).mpr ⟨m,k⟩
      rw [←propext (g.two_lit t (e ▸ hj)),e]
    exact ⟨c,scalar _ _ c h,fun x y _ m k => h x m y k⟩
  have bright_lim : Tendsto (fun n => br (r n)) atTop (𝓝 (𝟙 Y)) := by
    have := tendsto_const_nhds (x := (1 : End Y)) |>.sub dark_lim
    simp only [sub_zero,dark,cells_compl,sub_sub_self] at this
    exact this
  rw [← Category.id_comp a,← Category.id_comp b]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_cost_comp bright_lim tendsto_const_nhds)
    (tendsto_cost_comp bright_lim tendsto_const_nhds)
    (Eventually.of_forall fun _ => bright_eq _)

private lemma converge (h : p.HasStripe g)
    (d : Tendsto (p.dark g) atTop (𝓝 0)) :
    Tendsto (p.light g) atTop (𝓝 (p.stripe g)) := by
  have t := (d.const_mul (p.stripe g)).const_sub (p.stripe g)
  simpa only [←h.error,sub_sub_self,mul_zero,sub_zero] using t

end Detection

namespace Controlled
variable {I : Type*} {X : I → C} {u : I → ℝ} {p : ∀ i, Pane (X i)}

open Classical in
private lemma wt_cells (h : Controlled u p)
    {g : I → Ticks} (hg : Moderate u (fun i => (g i).h))
    {r} (hr : Poly u r)
    (s : ∀ i, Set ((g i).two (r i)).Cell) :
    Weight u (fun _ => 0) (fun i => (p i).cells ((g i).two (r i)) (s i)) := by
  let a i := (g i).two (r i)
  let m i := Finset.univ.filter (· ∈ s i)
  change Weight u (fun _ => 0) (fun i => ∑ c ∈ m i, ((p i).cell (a i) c : X i ⟶ X i))
  refine ScaledWeight.finset_sum _ ?_ ?_
  · have c : Moderate u (fun i => (a i).count) := by
      refine (show Moderate u (fun i => (exp |r i| * 20000 * max (g i).h 1+1)*2)
        from by growth_bound).of_le' (fun i => ?_)
      rw [Nat.abs_cast]
      exact Ticks.two_count ..
    refine (c.mul c).of_le' (fun i => ?_)
    rw [Nat.abs_cast,←Nat.cast_mul, Nat.cast_le]
    refine (Finset.card_le_univ (m i)).trans ?_
    simp [a,Tile.Cell,Tile.Mark]
  · let ρ (q : Σ i, m i) : I := q.1
    exact (((h.x.reindex ρ).weight (fun q => (a q.1).zone q.2.val.1)).mul
      ((h.y.reindex ρ).weight (fun q => (a q.1).zone q.2.val.2))).of_le
        (fun _ => (zero_add _).le)

private def radius (a s : ℝ) : ℝ := 8 * (a + |s| + 1)

private lemma shade_radius (P : Growth) (v) (g) (s) :
    shade P v g (radius (P (|v|+ell g.loss)) s) ≤ exp (- (|s|+1)) := by
  rw [shade,radius, exp_le_exp]
  linarith [le_abs_self (8 * (P (|v|+ell g.loss)+|s|+1))]

private lemma dark_tends (h : Controlled u p) (i : I) (g : Ticks) :
    Tendsto ((p i).dark g) atTop (𝓝 0) := by
  obtain ⟨P,k⟩ := h.faint
  let a := P (|u i|+ell g.loss)
  let d (s : ℝ) := (p i).dark g (radius a s)
  let v (s : ℝ) := |u i|+|s|
  have w : Weight v (fun _ => 0) d :=
    wt_cells ((h.reindex (fun _ : ℝ => i)).mono (v := v) (.const ..))
      (g := fun _ => g) (.const ..) (r := radius a) (by unfold radius v; growth_bound) _
  have w' : Weight (fun _ => u i) (fun s => -s) d := by
    refine ScaledWeight.unpad_rank (a := fun s => s)
      (w.of_le_add (p := fun s => s) (by unfold v; growth_bound) (by simp)) ?_
    intro s
    rw [scale_zero,one_mul]
    obtain ⟨r,l⟩ := h.finite i (d s)
    exact l.toCostShrink.mono ((l.least (k i _ _)).trans
      ((shade_radius ..).trans (exp_le_exp.mpr (by linarith))))
  have z : Tendsto d atTop (𝓝 0) :=
    tends_weight w' tendsto_neg_atTop_atBot
  have t : Tendsto (fun r => r/8 - a - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      (tendsto_id.atTop_div_const (by norm_num)))
  refine (z.comp t).congr' ?_
  filter_upwards [t.eventually (eventually_ge_atTop 0)] with r hr
  dsimp only [Function.comp_def,d,radius]
  rw [abs_of_nonneg hr]
  congr 1; ring

variable [Linear ℝ C] [CostLinear ℝ C]

private lemma limit (h : Controlled u p)
    {g : I → Ticks} (hg : Ticks.Allowed u g) :
    (∀ i, (p i).HasStripe (g i)) ∧
    Weight u (fun _ => 0) (fun i => (p i).stripe (g i)) := by
  choose rk kr using h.finite
  obtain ⟨P,k⟩ := h.faint
  let a (i) := P (|u i|+ell (g i).loss)
  let F (i) (n : ℕ) := (p i).light (g i) (radius (a i) n)
  let v (q : I × ℕ) := |u q.1| + q.2
  have hv : Poly v (fun q => u q.1) := by unfold v; growth_bound
  have ha : Poly u a := ((Poly.refl u).abs.add hg.loss.ell).growth P
  have w : Weight v (fun _ => 0) (fun q => F q.1 q.2) :=
    wt_cells ((h.reindex Prod.fst).mono hv)
      (g := fun q => g q.1) ((hg.mesh.comp Prod.fst).mono hv)
      (r := fun q => radius (a q.1) q.2)
      (by unfold radius v; growth_bound) _
  have dr (i) (n : ℕ) :
      CostGrowth ((p i).dark (g i) (radius (a i) n)) (exp (-(n+1))) := by
    exact (k i _ _).mono (by simpa using shade_radius P (u i) (g i) n)
  have low (i) (n) : rk i (F i (n+1)-F i n) ≤ exp (-scale 0 * n) := by
    apply (kr i _).least
    unfold F
    rw [delta,sub_eq_add_neg,scale_zero,neg_one_mul]
    refine (((dr i n).post _).add ((dr i (n+1)).post _).neg).mono ?_
    push_cast
    calc
      _ ≤ exp (-(n+1)) * 2 := by rw [mul_two]; gcongr; linarith
      _ ≤ exp (-(n+1)) * exp 1 := by gcongr; linarith [add_one_le_exp 1]
      _ = _ := by rw [←exp_add]; congr 1; ring
  obtain ⟨z,wt,t,_⟩ := ScaledWeight.exists_limit_rank (F := F) (v := u)
    (T := fun _ => 0) (w := fun _ => 0) rk kr w low
  have l (i) : (p i).Law (fun _ _ => True) (z i) (fun x y => lamp (x-y ∈ (g i).stripe)) := by
    refine resolve_law (r := fun n => radius (a i) n) (t i)
      ((dark_tends h i (g i)).comp ?_)
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have : 0 ≤ a i := P.nonneg _
    unfold radius
    rw [Nat.abs_cast]
    linarith [(n.cast_nonneg (α := ℝ))]
  have has (i) : (p i).HasStripe (g i) := ⟨_,l i⟩
  exact ⟨has,wt.congr fun i => (l i).unique (has i).law⟩

theorem estimatesImpl (h : Controlled u p) : Estimates u p where
  resolves i := by
    have has (g) : (p i).HasStripe g := (limit h (.const u g)).1 i
    exact ⟨has,fun g => converge (has g) (dark_tends h i g)⟩
  stripe hg := (limit h hg).2

end Controlled
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Pane
