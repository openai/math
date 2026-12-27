module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Control
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Static
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Cost estimates for absolute dials

Uniform estimate for staircase laws: reduce to values in [0,1),
then write as a binary series. Hence estimates and convergence
for absolute roundings.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open CategoryTheory BSD.Bound BSD.P3.Vol
open Real Filter Topology

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {I : Type*}

theorem tends_weight {Y Z : C} {u : ℝ} {w : I → ℝ} {F : I → (Y ⟶ Z)} {l : Filter I}
    (h : Weight (fun _ => u) w F)
    (hw : Tendsto w l atBot) : Tendsto F l (𝓝 0) := by
  obtain ⟨P,h⟩ := weight_iff.mp h
  refine tendsto_zero_iff_ocost.mpr fun t => ENNReal.tendsto_nhds_zero.mpr fun e he => ?_
  have k := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  rw [ENNReal.ofReal_zero] at k
  obtain ⟨r,hr,b⟩ := ((eventually_ge_atTop 1).and (k.eventually (gt_mem_nhds he))).exists
  filter_upwards [hw.eventually (eventually_le_atBot (t - P (|u|+r)))] with i hi
  exact (ocost_mono _ (le_sub_iff_add_le.mp hi)).trans ((h i r hr).trans b.le)

lemma Ticks.std_shrinks : Tendsto (fun n => (Ticks.std n).h) atTop (𝓝 0) := by
  simp only [std_h,Bit.mesh]
  exact (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop

lemma Ticks.std_round (x : ℝ) :
    Tendsto (fun n => (Ticks.std n).round x) atTop (𝓝 x) := by
  have h : Tendsto (fun n => x - (Ticks.std n).h) atTop (𝓝 x) := by
    simpa using Ticks.std_shrinks.const_sub x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr ((std n).lt_round_add x).le)
    (fun _ => round_le ..)

variable [Linear ℝ C] [CostLinear ℝ C]

namespace Pane

private lemma law_time {Y : C} {p : Pane Y} {Ω} {b : Bit Y} {f} {z : End Y}
    (bl : p.BitLaw Ω b Ticks.unit f)
    (bd : ∀ x y, Ω x y → f x y ∈ Set.Ico (0:ℝ) 1)
    (lim : Tendsto b.pref atTop (𝓝 b.time))
    (law : p.Law Ω z f) : z = b.time := by
  apply law.detects.ends
  rintro U V ⟨c,e,w⟩
  rw [e]
  refine tendsto_nhds_unique_of_eventuallyEq
    ((Ticks.std_round c).smul_const (p.rect U V))
    (lim.mul_const (p.rect U V)) (Eventually.of_forall fun n => ?_)
  have h := bl.aff (by simpa [Ticks.unit,Ticks.clock]) n
  have eq := h.scalar (U := U) (V := V) (c := (Ticks.std n).round c) (by
    intro x y k m r
    simp only [w x y k m r]
    rfl)
  simpa [Ticks.unit,Ticks.clock] using eq.symm

end Pane

namespace Dial.Weighed

variable {X : I → C} {u : I → ℝ} {d : ∀ i, Dial (X i)}
variable {Ω : I → ℝ → ℝ → Prop}

abbrev Law (d : ∀ i, Dial (X i)) (Ω : I → ℝ → ℝ → Prop)
    (z : ∀ i, End (X i)) (f : I → ℝ → ℝ) : Prop :=
  ∀ i, (d i).diag.Law (Ω i) (z i) (fun x _ => f i x)

private theorem sup_unit (h : Weighed u d)
    {z : ∀ i, End (X i)} {f} (law : Law d Ω z f)
    (hf : ∀ i, Stair (f i))
    (bd : ∀ i x y, Ω i x y → f i x ∈ Set.Ico (0:ℝ) 1) :
    Weight u (fun _ => 0) z := by
  let U (i) (j) : Zone := ⟨_,(hf i).set (· ∈ (Ticks.std (j+1)).stripe)⟩
  let b (i) : Bit (X i) := ⟨fun j => (d i).p (U i j), fun _ => (d i).idem _,
    fun _ _ => (d i).commute ..⟩
  have ctl : Bit.Controlled u b :=
    ((h.reindex (Prod.fst (β := ℕ))).weight (fun q => U q.1 q.2)).mono <|
      (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  refine ctl.time.congr fun i => (Pane.law_time (b := b i) ?_
    (bd i) (ctl.tendsto_pref i) (law i)).symm
  exact fun j => Pane.Law.x (law i).covers (U i j)

theorem sup_w (h : Weighed u d)
    {z : ∀ i, End (X i)} {f} (law : Law d Ω z f)
    (hf : ∀ i, Stair (f i))
    {w : I → ℝ} (bd : ∀ i x y, Ω i x y → |f i x| ≤ exp (w i)) :
    Weight u w z := by
  let c i := exp (w i + 2)
  have cp (i) : 0 < c i := exp_pos _
  have wt : Weight u (fun _ => 0)
      (fun i => ((c i)⁻¹ • z i + (1/2:ℝ) • 1 : End (X i))) := by
    refine sup_unit h
      (fun i => ((law i).smul _).add (Pane.Law.const (law i).covers _))
      (fun i => (hf i).then (fun x => (c i)⁻¹ * x + 1/2)) ?_
    intro i x y k
    have a : |(c i)⁻¹ * f i x| < 1/2 := by
      rw [← div_eq_inv_mul, abs_div, abs_of_pos (cp i),div_lt_iff₀ (cp i)]
      refine lt_of_le_of_lt (bd i x y k) ?_
      rw [show c i = _ from exp_add _ _]
      linarith [show exp (w i) * 2 < exp (w i) * exp 2 from
        mul_lt_mul_of_pos_left (by linarith [add_one_le_exp 2]) (exp_pos _)]
    rw [abs_lt] at a
    constructor <;> linarith
  have k : Weight u (fun _ => 0) (fun i => ((c i)⁻¹ • z i : End (X i))) := by
    apply (wt.sub (ScaledWeight.id.smul_moderate (a := fun _ => (1/2:ℝ)) (.const ..))).congr
    intro
    exact add_sub_cancel_right ..
  refine ScaledWeight.of_le_add
    ((k.smul (a := c) (b := fun i => w i + 2)
      (fun i => by rw [Real.norm_of_nonneg (cp i).le])).congr (G := z)
      (fun i => smul_inv_smul₀ (cp i).ne' _))
    (Poly.const u 2) (by simp)

variable {B : I → ℝ}

private abbrev point (f : ℝ → ℝ) {Y : C} (d : Dial Y) (g : Ticks) : End Y :=
  d.eval (g.stair_round.then f)

private abbrev lip (f : ℝ → ℝ) (allowed : Ticks → Prop) (B p : ℝ) : Prop :=
  ∀ g, allowed g → ∀ g', allowed g' → ∀ x, |x| ≤ B →
    |f (g.round x) - f (g'.round x)| ≤ exp p * max g.h g'.h

private theorem approx (h : Weighed u d)
    (hd : ∀ i, (d i).Around (B i))
    {f : ℝ → ℝ} {allowed : Ticks → Prop} {p} (hp : Poly u p)
    (hl : ∀ i, lip f allowed (B i) (p i))
    {g g' : I → Ticks}
    (hg : ∀ i, allowed (g i)) (hg' : ∀ i, allowed (g' i)) :
    Weight u (fun i => log (max (g i).h (g' i).h))
      (fun i => point f (d i) (g i) - point f (d i) (g' i) : ∀ i, End (X i)) := by
  have law (i) (g : Ticks) :=
    Pane.Law.eval_x (Supports.diag (hd i)) ⟨_,hd i⟩ (g.stair_round.then f)
  refine (sup_w h (f := fun i x => f ((g i).round x) - f ((g' i).round x)) (w := fun i => log (max (g i).h (g' i).h) + p i)
    (fun i => (law i (g i)).sub (law i (g' i)))
    (fun i => ((g i).stair_round.then f).join ((g' i).stair_round.then f) (· - ·)) ?_
    ).of_le_add hp (fun _ => le_rfl)
  intro i x y k
  rw [exp_add, exp_log (lt_max_of_lt_left (g i).pos), mul_comm]
  exact hl i _ (hg i) _ (hg' i) _ k.2

private theorem conv (h : Weighed u d)
    (i : I) {B : ℝ} (hd : (d i).Around B)
    {f : ℝ → ℝ} {allowed : Ticks → Prop} {p : ℝ}
    (hl : lip f allowed B p)
    (hs : ∀ n, allowed (Ticks.std n)) :
    Tendsto (fun n => point f (d i) (Ticks.std n)) atTop
      (𝓝 (limUnder atTop (fun n => point f (d i) (Ticks.std n)))) := by
  have w := approx (h.reindex (fun _ : ℕ × ℕ => i)) (fun _ => hd)
    (.const ..) (fun _ => hl)
    (g := fun q => Ticks.std q.1) (g' := fun q => Ticks.std q.2)
    (fun _ => hs _) (fun _ => hs _)
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero_swapped,tendsto_comap_iff]
  apply tends_weight w
  rw [←prod_atTop_atTop_eq]
  refine tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
  · have l := Ticks.std_shrinks
    simpa [Function.comp_def] using (l.comp (tendsto_fst (g := (atTop : Filter ℕ)))).max
      (l.comp tendsto_snd)
  · exact Eventually.of_forall fun _ => lt_max_of_lt_left (Ticks.pos _)

private abbrev full (f : ℝ → ℝ) {Y : C} (d : Dial Y) : End Y :=
  limUnder atTop (fun n => point f d (Ticks.std n))

private theorem error (h : Weighed u d)
    (hd : ∀ i, (d i).Around (B i))
    {f : ℝ → ℝ} {allowed : Ticks → Prop} {p} (hp : Poly u p)
    (hl : ∀ i, lip f allowed (B i) (p i))
    (hs : ∀ n, allowed (Ticks.std n))
    (g : I → Ticks) (hg : ∀ i, allowed (g i)) :
    Weight u (fun i => log (g i).h) (fun i => (full f (d i) - point f (d i) (g i) : End (X i))) := by
  choose k hk using fun i => eventually_atTop.mp
    (Ticks.std_shrinks.eventually (ge_mem_nhds (g i).pos))
  refine ScaledWeight.limit (l := fun _ => atTop)
    (G := fun i n => (point f (d i) (Ticks.std (n+k i)) - point f (d i) (g i) : End (X i))) ?_ ?_
  · refine (approx (h.reindex (fun q : Σ _ : I, ℕ => q.1)) (fun q => hd q.1)
      (hp.comp Sigma.fst) (fun q => hl q.1)
      (g := fun q => Ticks.std (q.2 + k q.1)) (g' := fun q => g q.1)
      (fun _ => hs _) (fun q => hg q.1)).of_le (fun q => ?_)
    rw [max_eq_right (hk q.1 (q.2 + k q.1) (by simp))]
  intro i
  exact ((conv h i (hd i) (hl i) hs).comp (tendsto_add_atTop_nat (k i))).sub_const (_ : End (X i))

private theorem main (h : Weighed u d)
    (hd : ∀ i, (d i).Around (B i))
    {f : ℝ → ℝ} {allowed : Ticks → Prop} {p} (hp : Poly u p)
    (hl : ∀ i, lip f allowed (B i) (p i))
    (hs : ∀ n, allowed (Ticks.std n))
    {q} (hq : Poly u q)
    (bd : ∀ i y, |y| ≤ B i + 1 → |f y| ≤ exp (q i)) :
    Weight u (fun _ => 0) (fun i => full f (d i)) := by
  let g := Ticks.std 0
  have m : g.h = 1 := by rw [Ticks.std_h, Bit.mesh_zero]
  have e := error h hd hp hl hs (fun _ => g) (fun _ => hs 0)
  simp only [m,log_one] at e
  have v : Weight u q (fun i => point f (d i) g) := by
    refine sup_w h
      (fun i => Pane.Law.eval_x (Supports.diag (hd i)) ⟨_,hd i⟩ (g.stair_round.then f))
      (fun _ => g.stair_round.then f) ?_
    intro i x y k
    refine bd i _ ?_
    rw [abs_le]
    constructor <;>
      linarith [g.round_le x,g.lt_round_add x,abs_le.mp k.2]
  exact (e.add (v.of_le_add hq (by simp))).congr (fun _ => sub_add_cancel ..)

private lemma round_diff (g g' : Ticks) (x : ℝ) :
    |g.round x - g'.round x| ≤ max g.h g'.h := by
  rw [abs_le]
  constructor <;> linarith [g.round_le x,g'.round_le x,g.lt_round_add x,g'.lt_round_add x,
    le_max_left g.h g'.h,le_max_right g.h g'.h]

private lemma lip_id (b) : lip (fun x => x) (fun _ => True) b 0 := by
  intro g _ g' _ x _
  simpa using round_diff g g' x

lemma exp_sub_le (v v' : ℝ) :
    exp v - exp v' ≤ exp v * |v-v'| := by
  calc
    _ = exp v - exp v * exp (v'-v) := by rw [← exp_add,add_sub_cancel]
    _ = exp v * (1 - exp (v'-v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp (v'-v),le_abs_self (v-v')]) (exp_pos _).le

lemma abs_exp_sub_le (v v' a : ℝ) (h : v ≤ a) (h' : v' ≤ a) :
    |exp v - exp v'| ≤ exp a * |v-v'| := by
  rw [abs_sub_le_iff]
  exact ⟨(exp_sub_le v v').trans (by gcongr),
    (exp_sub_le v' v).trans (by rw [abs_sub_comm]; gcongr)⟩

private lemma lip_xp (r b : ℝ) :
    lip (fun x => exp (r*x)) (fun g => g.h ≤ 1) b (|r| * (b+1) + |r|) := by
  intro g hg g' hg' x hx
  have pick (g : Ticks) (h : g.h ≤ 1) : r * g.round x ≤ |r| * (b+1) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le] at hx ⊢
    constructor <;> linarith [g.round_le x,g.lt_round_add x]
  refine (abs_exp_sub_le _ _ _ (pick g hg) (pick g' hg')).trans ?_
  rw [exp_add,←mul_sub,abs_mul,mul_assoc]
  gcongr
  · linarith [add_one_le_exp |r|]
  · exact round_diff g g' x

private lemma std_one (n : ℕ) : (Ticks.std n).h ≤ 1 :=
  Ticks.unit.dyadic_le n

private lemma xp_poly (b : Poly u B) (r : ℝ) :
    Poly u (fun i => |r| * (B i+1) + |r|) :=
  ((Poly.const ..).mul (b.add (.const ..))).add (.const ..)

theorem estimatesImpl (h : Weighed u d) (hd : ∀ i, (d i).Around (B i)) :
    Estimates u d B where
  runs i :=
    ⟨⟨_,hd i⟩,
      conv h (f := fun x => x) i (hd i) (lip_id _) (fun _ => trivial),
      fun r => conv h (f := fun x => exp (r*x)) i (hd i) (lip_xp r _) std_one⟩
  tick_error g :=
    error h (f := fun x => x) hd (.const ..) (fun _ => lip_id _) (fun _ => trivial) g (fun _ => trivial)
  tick b :=
    main h (f := fun x => x) hd (.const ..) (fun _ => lip_id _) (fun _ => trivial) b.ell
      (fun i y k => k.trans (by rw [exp_ell]; linarith [le_abs_self (B i)]))
  xp_error b r :=
    error h (f := fun x => exp (r*x)) hd (xp_poly b r) (fun _ => lip_xp r _) std_one
  xp b r :=
    main h (f := fun x => exp (r*x)) hd (xp_poly b r) (fun _ => lip_xp r _) std_one
      ((Poly.const u |r|).mul (b.add (.const u 1))) (by
        intro i y k
        rw [abs_of_pos (exp_pos _),exp_le_exp]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        gcongr)

end Dial.Weighed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
