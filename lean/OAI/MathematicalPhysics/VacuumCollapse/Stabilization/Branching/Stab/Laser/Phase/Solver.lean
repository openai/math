module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Tiling
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase

/-!
# Torus estimates via the phase correction

Assuming the periodic version `CanAmend` of the repair theorem:

* From `Isolate.arena`, obtain a model with low growth
  (`Theory.long`). We work with negative exponential weights,
  use the parametrix to recover a bound on the weighted L² cost,
  finally estimating homogeneous solutions at arbitrary final time.
* From `halo_arena`, obtain the local approximate inverse
  required in `Theory.local_parametrix`.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open Filter Set MeasureTheory Branching.WJ SmoothBranching.WJ SmoothBranching.Ultra SmoothBranching.Gauge

sb_fix_matrix

variable {ι : Type} [Fintype ι]

namespace Solver

/-! ## Smooth solutions -/

abbrev Seed (ι : Type) := Ground.Phase (ι → ℝ)

def Ready (d : Seed ι) : Prop :=
  Micro.TPer d.1 ∧ Micro.TPer d.2 ∧ ContDiff ℝ high d.1 ∧ ContDiff ℝ high d.2

def jet (d : Seed ι) (y : V 3) : Jet1 (ι → ℝ) :=
  (d.1 y, Fin.cons (d.2 y) (grad d.1 y))

structure Sol (a b : ℝ) (P : Coeff ι) (d : Seed ι) (f u : Field ι) : Prop where
  per : Periodic u
  cd6 : ∀ x, x 0 ∈ Icc a b → ContDiffAt ℝ 6 u x
  init : ∀ x, x 0 = a → j1 u x = jet d (sp x)
  eqn : ∀ x, x 0 ∈ Icc a b → wc P u x = f x

section

variable {a b : ℝ} {P : Coeff ι} {d : Seed ι} {u f : Field ι}

lemma Sol.cd (h : Sol a b P d f u) (x) (hx : x 0 ∈ Icc a b) :
    ContDiffAt ℝ 2 u x :=
  (h.cd6 x hx).of_le (by decide)

lemma Sol.player (h : Sol a b P 0 f u) : Player a b u where
  per := h.per
  cd := h.cd6
  init x hx := by
    rw [h.init x hx]
    refine Prod.ext rfl (funext fun i => ?_)
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp only [jet, Fin.cons_succ]; exact pd_zero

lemma Sol.restrict (h : Sol a b P d f u) {t} (l : t ≤ b) : Sol a t P d f u where
  per := h.per
  init := h.init
  cd6 x hx := h.cd6 x ⟨hx.1,hx.2.trans l⟩
  eqn x hx := h.eqn x ⟨hx.1,hx.2.trans l⟩

lemma Sol.plays (h : Sol a b P d f u) : Plays .torus a b u :=
  ⟨fun x hx => h.cd x hx.1, fun _ => h.per⟩

lemma solve [Micro.TorAPI] [Micro.PhaseAPI] (lt : a < b) (per : Periodic P)
    (good : ∀ x, x 0 ∈ Icc a b → ContDiffAt ℝ high P x ∧ GoodA (P x).a)
    (hd : Ready d) (cf : ContDiff ℝ ∞ f) (pf : Periodic f) :
    ∃ u, Sol a b P d f u := by
  have nice : Micro.NiceLC 100000 (Icc a b) (Ground.curry P) := by
    refine ⟨fun t ht y => ?_, fun t _ => per t, fun t ht y => (good (tx t y) ht).2⟩
    rw [Ground.uncurry_curry]
    exact (good (tx t y) ht).1
  have cf' : (Ground.curry f).Class 100000 (Icc a b) := by
    intro t ht y
    rw [Ground.uncurry_curry]
    exact cf.contDiffAt.of_le (by decide)
  obtain ⟨u,hu,e,pu,cu⟩ := nice.solve_cd lt (by decide) (left_mem_Icc.mpr lt.le)
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 cf' (fun t _ => pf t)
  have c : ∀ x, x 0 ∈ Icc a b → ContDiffAt ℝ 6 u.uncurry x := by
    intro x hx
    rw [← tx_sp x]
    exact (cu _ hx _).of_le (by decide)
  refine ⟨_, ?_, c, ?_, ?_⟩
  · intro t
    simpa only [Ground.uncurry_tx] using pu t trivial
  · intro x hx
    have dv := (c x (by rw [hx]; exact left_mem_Icc.mpr lt.le)).differentiableAt (by decide)
    rw [← e, ← hx]
    refine Prod.ext rfl (funext fun i => ?_)
    refine (Ground.uncurry_derivSlice_eq dv i).symm.trans ?_
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [Ground.derivSlice_succ]
      simp only [jet, Fin.cons_succ]; rfl
  · intro x hx
    have q := hu.eqn _ hx (sp x)
    unfold wc
    rw [← Ground.uncurry_j2]
    simp only [Ground.curry_apply, tx_sp] at q; exact q

end

structure Venue (a b : Hy ℝ) (P : Hy (Coeff ι)) : Prop where
  base : ∀ x : Hy (V 4), Ev (x 0 ∈ Icc a b) → Substrate P x
  lt : Ev (a < b)
  per : Ev (Periodic P)

def dull (P : Coeff ι) := Residual.replace P 0

end Solver

open Solver

variable {s : Scale} {a b ε r : Hy ℝ} {P : Hy (Coeff ι)} {g : Hy (Glass ι)}
  {T : Hy (Set (V 4))} {d : Hy (Seed ι)} {f u : Hy (Field ι)}

lemma Arena.venue (h : Arena s a b P g T) : Venue a b P :=
  ⟨h.base,h.lt,h.per⟩

namespace Solver.Venue

variable (h : Venue a b P)
include h

lemma hall : Hall .torus a b P where
  le := h.lt.mono le_of_lt
  per := h.per.mono fun q _ => q
  base x hx := h.base x (hx.mono fun i => i.1)

lemma toned : Venue a b (dull P) where
  lt := h.lt
  per := filter_all _ => (¡h.per).comp (fun l => (l.1,l.2.1,0))
  base x hx := by
    obtain ⟨c,a,g,b⟩ := h.base x hx
    exact ⟨filter_all _ => (¡c).fst.prodMk ((¡c).snd.fst.prodMk contDiffAt_const),a,g,b⟩

lemma solution [Micro.TorAPI] [Micro.PhaseAPI] (hd : Ev (Ready d))
    (cf : Ev (ContDiff ℝ ∞ f)) (pf : Ev (Periodic f)) :
    ∃ u : Hy (Field ι), Ev (Sol a b P d f u) := by
  have good : Ev (∀ x, x 0 ∈ Icc a b → ContDiffAt ℝ high P x ∧ GoodA (P x).a) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    exact (h.base x hx).cd.and (h.base x hx).sound.good
  exact ev_exists.mp (filter_all _ => solve ¡h.lt ¡h.per ¡good ¡hd ¡cf ¡pf)

lemma homogeneous [Micro.TorAPI] [Micro.PhaseAPI] (hd : Ev (Ready d)) :
    ∃ u : Hy (Field ι), Ev (Sol a b P d 0 u) :=
  h.solution hd (.of_forall contDiff_const) (.of_forall (Periodic.const _))

lemma dull_bound [Gate.StressAPI] (sw : Swift s ε)
    (sol : Ev (Sol a b (dull P) d f u))
    (pay : Pay ε (box a b) f r)
    (init : Slice .torus ε a (j1 u) r) :
    Slice .torus ε b (j1 u) r ∧ Tiny ε (box a b) (j1 u) r ∧
      Pay ε (box a b) (principalOp P u) r := by
  have err : Pay ε (box a b) (Residual.op (dull P) 0 u) r := by
    apply GBound.lcongr pay
    filter_upwards [sol] with i hu
    filter_upwards [Zone.torus.ae] with x hx
    rw [op_zero, weight, weight, hu.eqn x (interior_subset hx).1]
  have ch : charge .torus a b (dull P) u 1 := by
    intro x _ _
    change (‖(0 : Matrix ι ι ℝ)‖ ≲ 1); ugrow []
  obtain ⟨slice, tiny⟩ := h.toned.hall.rapid (sol.mono Sol.plays) Shore.torus
    (sw.neg.mono le_of_lt)
    sw.fast (by ugrow [sw.fast]) ch Lag.null err init
  exact ⟨slice,tiny,principal_pay (P := dull P) (fun x hx => (h.toned.hall.base x hx).b)
    ch tiny.pay (by ugrow []) (by ugrow []) err (Lag.null _ tiny.pay.val)⟩

end Solver.Venue

/-! ## Applying the phase correction -/

section
variable {a : ℝ} {T : Set (V 4)} {u v : Field ι}

lemma TorTrial.dv (h : TorTrial a T u) {x} (hx : x ∈ T) :
    DifferentiableAt ℝ u x := (h.cd x hx).differentiableAt (by decide)

lemma TorTrial.add (h : TorTrial a T u) (j : TorTrial a T v) : TorTrial a T (u + v) where
  per t y k := congrArg₂ (· + ·) (h.per t y k) (j.per t y k)
  cd x hx := (h.cd x hx).add (j.cd x hx)
  init x hx e := by
    rw [j1_add (h.dv hx) (j.dv hx), h.init x hx e, j.init x hx e, add_zero]

lemma TorTrial.trial {b : ℝ} (h : TorTrial a (box a b) u) :
    Trial .torus a b (box a b) u :=
  ⟨⟨h.cd,fun _ => h.per⟩,h.init,fun _ t n => (n t).elim⟩
end

namespace Arena

lemma lit (h : Arena s a b P g T) (x : Hy (V 4)) (hx : Ev (x ∈ T)) : Lit s P g x := by
  have t : Ev (x 0 ∈ Icc a b) := filter_all _ => ((¡h.sub) ¡hx).1
  exact ⟨h.base x t,h.geo x t,h.power x (t.and hx)⟩

lemma gap_tiny (h : Arena s a b P g T) (j : Tiny ε T (j1 u) 1) :
    Tiny ε T (gap P s.K g 0 u) 1 := by
  apply Tiny.of_point
  majorize [j.point,Major.restrict_mem (h.closed.mono IsClosed.measurableSet)] with x A j hx
  simp only [gap,Pi.zero_apply,sub_zero]
  ugrow [(h.lit x hx).power.potential,j,val_jet u x,
    Core.mv_est ((P x).c - g.spike s.K x) (u x)]

end Arena

section

variable [Micro.TorAPI] [Micro.PhaseAPI] [Gate.StressAPI] (cap : CanAmend)
include cap

namespace Arena

lemma parametrix (h : Arena s a b P g T) (sw : Swift s ε)
    (hf : Ev (Residual.Force (box a b) f)) (pay : Pay ε (box a b) f 1) :
    ∃ w : Hy (Field ι), Ev (TorTrial a T w) ∧
      Pay ε T (j1 w) s.K ∧ Tiny ε T (wc P w - f) 1 := by
  have tile := hf.mono Residual.Force.tile
  obtain ⟨u,sol⟩ := h.venue.toned.solution (d := 0)
    (.of_forall ⟨.zero,.zero,contDiff_const,contDiff_const⟩) tile.right.left tile.left
  have play := sol.mono Sol.player
  have init : Slice .torus ε a (j1 u) 1 :=
    Slice.zero (play.mono fun p _ _ => p.init _ rfl)
  have pay' : Pay ε (box a b) (f ∘ rep center) 1 := by
    apply GBound.lcongr pay
    filter_upwards [tile.right.right] with i he
    filter_upwards [Zone.torus.ae] with x hx
    rw [weight,weight,he (interior_subset hx)]
  obtain ⟨-,ju,wave⟩ := h.venue.dull_bound sw sol pay' init
  obtain ⟨v,tv,jv,err⟩ := cap h sw play ju.pay wave
  have j := ju.subset h.sub
  have tu : Ev (TorTrial a T u) := by
    filter_upwards [sol,h.sub] with i hu sub
    exact ⟨hu.per,fun x hx => hu.cd x (sub hx).1,fun x _ => hu.player.init x⟩
  refine ⟨u+v,filter_all _ => (¡tu).add ¡tv,?_,?_⟩
  · apply (GBound.ladd (j.pay.trans (t := s.K) (by ugrow [s.K_sub])) jv).lcongr
    filter_upwards [tu,tv,h.closed] with i tu tv c
    filter_upwards [ae_restrict_mem c.measurableSet] with x hx
    simp only [weight,j1_add (tu.dv hx) (tv.dv hx),smul_add]
  · apply (GBound.lsub err (h.gap_tiny j)).lcongr
    filter_upwards [tu,tv,h.closed,h.sub,tile.right.right,sol] with i tu tv c sub e hu
    filter_upwards [ae_restrict_mem c.measurableSet] with x hx
    simp only [weight, ← smul_sub, ← amend_id, Pi.sub_apply,
      wc_add P (tu.cd x hx) (tv.cd x hx), ← e (sub hx), ← hu.eqn x (sub hx).1]
    rfl

/-! ## Homogeneous solutions -/

lemma route (h : Arena s a b P g (box a b)) (sw : Swift s ε) :
    Route s .torus a b P (box a b) 0 ε where
  toHall := h.venue.hall
  shore _ _ := Shore.torus
  closed := h.closed
  size x hx := (h.lit x hx.left).size
  rate := by
    have z : Ev (max ε 0 = 0) := filter_all _ => max_eq_right (¡sw.neg).le
    ugrow [z]
  law := .of_forall Law.null
  bounded _ _ := Lag.null
  fast _ _ := Lag.null
  solves f hf pay := by
    obtain ⟨w,t,j,e⟩ := h.parametrix cap sw hf pay
    exact ⟨w,t.mono TorTrial.trial,j,by simpa only [op_zero]⟩

lemma final_slice (h : Arena s a b P g (box a b)) (sw : Swift s ε)
    (hd : Ev (Ready d)) (hu : Ev (Sol a b P d 0 u))
    (init : Slice .torus ε a (j1 u) r) :
    Slice .torus ε b (j1 u) (s.K ^ 5 * r) := by
  obtain ⟨v,hv⟩ := h.venue.toned.homogeneous hd
  have iv : Slice .torus ε a (j1 v) r := by
    apply GBound.lcongr init
    filter_upwards [hu,hv] with i hu hv
    filter_upwards with y
    simp only [weight, hu.init (tx a y) rfl, hv.init (tx a y) rfl]
  have pay : Pay (E := ι → ℝ) ε (box a b) 0 r := by
    apply Pay.of_point
    majorize [] with x A
    simp only [Pi.zero_apply,norm_zero]; exact .zero
  obtain ⟨slice,tiny,-⟩ := h.venue.dull_bound sw hv pay iv
  have diff : Ev (Trial .torus a b (box a b) (u - v)) := by
    filter_upwards [hu,hv] with i hu hv
    refine ⟨hu.plays.sub hv.plays,fun x hx e => ?_,fun _ t n => (n t).elim⟩
    rw [j1_sub (hu.plays.diff hx) (hv.plays.diff hx),hu.init x e,hv.init x e,sub_self]
  have err : Pay ε (box a b) (Residual.op P 0 (u-v)) (s.K ^ 2 * r) := by
    apply Pay.of_point
    majorize [Zone.torus.on a b,tiny.pay.val.point] with x A hx j
    apply transfer_norm (g := (P x).c *ᵥ v x)
    · ugrow [j,(h.lit x hx).size,Core.mv_est (P x).c (v x)]
    · filter_upwards [hu,hv,hx] with i hu hv hx
      rw [op_zero,wc_sub P (hu.cd x hx.1) (hv.cd x hx.1),hu.eqn x hx.1,
        wc_replace P 0 v x,← dull,hv.eqn x hx.1,Pi.zero_apply,Pi.zero_apply,sub_zero]
      abel
  obtain ⟨-,ds⟩ := (h.route cap sw).estimate diff err
  replace ds := ds.trans (C := s.K ^ 5 * r) (by ugrow [])
  apply (GBound.ladd ds (slice.trans (by ugrow [s.K_sub]))).lcongr
  filter_upwards [hu,hv,h.lt] with i hu hv lt
  filter_upwards [Zone.torus.cell_ae] with y hy
  have hy' : tx b y ∈ box a b := tx_slab.mpr ⟨⟨lt.le,le_rfl⟩,interior_subset hy⟩
  simp only [weight, j1_sub (hu.plays.diff hy') (hv.plays.diff hy'), ← smul_add,
    sub_add_cancel]

end Arena

end

/-! ## Polynomial loss after removing weights -/

lemma H_huge (s : Scale) : Huge 0 (H s) :=
  s.huge.rpow (.const _) (.of_forall (by norm_num))

lemma exp_poly {x : Hy ℝ} (hx : x ≲ Real.log s.K) :
    Real.exp x ≲[s.poly] 1 := by
  obtain ⟨C,-,h⟩ := hx
  refine s.poly.bound_one.mpr (s.huge.poly_ok_iff.mpr ⟨C,.const _,?_⟩)
  filter_upwards [h,s.log_pos,s.K_pos] with i h l k
  rw [abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos k, Real.exp_le_exp,
    mul_comm]
  rw [abs_of_pos l] at h
  exact (le_abs_self x).trans h

lemma swift_nat {n : Hy ℕ} (big : Near atTop n) (le : Ev ((n : ℝ) ≤ H s)) :
    Swift s (-(n : ℝ)) := by
  have b := near_atTop.mp (big.map (tendsto_natCast_atTop_atTop (R := ℝ)))
  constructor
  · ugrow [b 1]
  · rintro ⟨C,-,h⟩
    obtain ⟨i,q,l⟩ := (h.and (b (C+1))).exists
    simp at q
    linarith
  · ugrow [le,b 0]

def toll (K a b r n : ℝ) :=
  K^5 * Real.exp (n * (b-a)) * r

lemma discharge {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Hy (Gauge E)} {u : Hy E} (v : EvValid p)
    (len : b-a ≲ Real.log s.K)
    (h : ∀ n : Hy ℝ, Swift s (-n) → u ≲g[p] toll s.K a b r n) :
    u ≲g[s.poly,p] r := by
  by_contra bad
  have std (n : ℕ) : Ev ((n:ℝ) ≤ H s ∧ ¬ p u (s.K * |toll s.K a b r n|)) := by
    apply (((H_huge s).const_lt n).mono le_of_lt).and
    refine ev_not.mpr fun g => bad ⟨_,g,?_⟩
    unfold toll
    ugrow [exp_poly (s := s) (x := (n:ℝ) * (b - a)) (by ugrow [len]), s.K_poly]
  obtain ⟨n,big,fail⟩ := overspill _ std
  obtain ⟨r',g,l⟩ := h _ (swift_nat big fail.left)
  obtain ⟨C,-,l⟩ := Budget.bound_base.mp l
  apply (ev_not.mp fail.right)
  filter_upwards [v,g,l,s.huge.const_lt C] with i v g l k
  exact v.mono g ((le_abs_self r').trans (l.trans (by gcongr)))

abbrev sliceQ (ι : Type) [Fintype ι] :=
  L2 (E := Jet1 (ι → ℝ)) (Micro.tvol (n := 3))

lemma remove_weight (len : b-a ≲ Real.log s.K)
    (hi : (fun y => j1 u (tx a y)) ≲g[sliceQ ι] r)
    (h : ∀ ε q : Hy ℝ, Swift s ε →
      Slice .torus ε a (j1 u) q → Slice .torus ε b (j1 u) (s.K ^ 5 * q)) :
    (fun y => j1 u (tx b y)) ≲g[s.poly,sliceQ ι] r := by
  refine discharge evL₂ len fun n sw => ?_
  have ha : Slice .torus (-n) a (j1 u) (Real.exp (-n*a)*r) :=
    hi.lscale_ae (.refl _) (.of_forall (.of_forall (fun _ => by rw [weight_norm]; simp)))
  have hb := h _ _ sw ha
  refine (GBound.lscale_ae hb (.refl (Real.exp (n*b))) ?_).trans ?_
  · exact .of_forall (.of_forall fun _ => by
      rw [weight_norm, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
      simp)
  · unfold toll
    simp only [mul_add, mul_neg, sub_eq_add_neg, neg_mul, Real.exp_add]
    ugrow []

lemma Arena.restrict (h : Arena s a b P g (box a b)) {t : Hy ℝ}
    (lo : Ev (a < t)) (hi : Ev (t ≤ b)) :
    Arena s a t P g (box a t) := by
  have sub : Ev (Icc a t ⊆ Icc a b) := filter_all _ => Icc_subset_Icc_right ¡hi
  exact
    { base := fun x hx => h.base x (filter_all _ => (¡sub) ¡hx)
      geo := fun x hx => h.geo x (filter_all _ => (¡sub) ¡hx)
      power := fun x hx => h.power x (filter_all _ =>
        ⟨(¡sub) (¡hx).1,(¡sub) (¡hx).2.1,(¡hx).2.2⟩)
      lt := lo
      per := h.per
      repeats := h.repeats
      closed := filter_all _ => Zone.torus.compact.isClosed
      sub := .of_forall id }

section

variable [Micro.TorAPI] [Micro.PhaseAPI] [Gate.StressAPI] (cap : CanAmend)
include cap

lemma Arena.low (h : Arena s a b P g (box a b)) (len : b-a ≲ Real.log s.K) :
    Low s P a b where
  per := h.per
  good := h.base
  solves u₀ u₁ hd := by
    obtain ⟨u,hu⟩ := h.venue.homogeneous (d := (u₀,u₁)) hd
    refine ⟨u,?_,fun t r ht init => ?_⟩
    · filter_upwards [hu] with i hu
      refine ⟨hu.per,fun y => ?_,fun x hx => ⟨hu.cd x hx,hu.eqn x hx⟩⟩
      have e := hu.init (tx a y) rfl
      rw [sp_tx] at e
      exact ⟨congrArg Prod.fst e, congrFun (congrArg Prod.snd e) 0⟩
    · have lo := ht.mono (fun h => h.1)
      have hi := ht.mono (fun h => h.2)
      by_cases e : Ev (a = t)
      · exact (init.mono (Budget.base_le _)).congr (e.mono fun e => by rw [e])
      have lt : Ev (a < t) := filter_all _ => lt_of_le_of_ne ¡lo ¡(ev_not.mpr e)
      have span : Ev (0 ≤ t-a ∧ t-a ≤ b-a) := filter_all _ =>
        ⟨sub_nonneg.mpr ¡lo, sub_le_sub_right ¡hi _⟩
      exact remove_weight (by ugrow [span,len]) init fun _ _ sw =>
        (h.restrict lt hi).final_slice cap sw hd
          (d := (u₀,u₁)) (filter_all _ => (¡hu).restrict ¡hi)

public theorem model_long {Q : Hy (Coeff ι)} {ρ : Hy (V 4 → ℝ)} {S : Hy (Set (V 4))}
    (h : Isolate s P Q g a b ρ S) :
    ∃ M : Hy (Coeff ι), Low s M a b ∧ Ev (Fits P Q g a b ρ S M) := by
  obtain ⟨M,z,arena,fits⟩ := h.arena
  exact ⟨M,arena.low cap h.length,fits⟩

end

/-! ## The local estimate -/

lemma swiftly (s : Scale) (pos : Ev (0 < b)) (tiny : b ≺ 1) :
    ∃ ε : Hy ℝ, Swift s ε ∧ Ev (-1 ≤ ε*b) := by
  have hh : 1 ≺ H s := by ugrow [(H_huge s).one_strict]
  have hp := (H_huge s).pos
  refine ⟨-min (H s) b⁻¹, ⟨?_,?_,?_⟩,?_⟩
  · exact filter_all _ => neg_neg_of_pos (lt_min ¡hp (inv_pos.mpr ¡pos))
  · by_cases e : Ev (H s ≤ b⁻¹)
    · have eq : Ev (min (H s) b⁻¹ = H s) := filter_all _ => min_eq_left ¡e
      ugrow [eq,hh]
    · have eq : Ev (min (H s) b⁻¹ = b⁻¹) :=
        filter_all _ => min_eq_right (le_of_not_ge ¡(ev_not.mpr e))
      ugrow [eq,pos,tiny]
  · have l : Ev (0 < min (H s) b⁻¹ ∧ min (H s) b⁻¹ ≤ H s) :=
      filter_all _ => ⟨lt_min ¡hp (inv_pos.mpr ¡pos),min_le_left ..⟩
    ugrow [l]
  · filter_upwards [pos] with i p
    rw [neg_mul,neg_le_neg_iff,← le_div_iff₀ p,one_div]
    exact min_le_right ..

lemma unpay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop} [GRel R .base] {u : Hy (V 4 → E)}
    (neg : Ev (ε < 0)) (len : Ev (-1 ≤ ε*b))
    (sub : Ev (T ⊆ box 0 b)) (closed : Ev (IsClosed T))
    (h : GBound R (L2 (volume.restrict T)) (weight ε u) B) :
    GBound R (L2 (volume.restrict T)) u B := by
  rw [show @B = (fun [i : UIdx] => 1 * B) from funext fun _ => (one_mul _).symm]
  apply h.lscale_ae (.const (Real.exp 1))
  filter_upwards [sub,closed,len,neg] with i sub c l n
  filter_upwards [ae_restrict_mem c.measurableSet] with x hx
  rw [weight_norm, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
  have := mul_le_mul_of_nonpos_left (sub hx).1.2 n.le
  linarith

lemma Arena.short [Micro.TorAPI] [Micro.PhaseAPI] [Gate.StressAPI] (cap : CanAmend)
    (h : Arena s 0 b P g T) (tiny : b ≺ 1)
    (hf : Ev (Residual.Force (box 0 b) f)) (cf : f ≲g[L2 volume] 1) :
    ∃ u : Hy (Field ι), Ev (TorTrial 0 T u) ∧
      (u ≲g[s.poly,L2 (volume.restrict T)] 1) ∧
      (wc P u - f ≺₀g[L2 (volume.restrict T)] 1) := by
  obtain ⟨ε,sw,len⟩ := swiftly s h.lt tiny
  have pay : Pay ε (box 0 b) f 1 := by
    apply cf.lrestrict.lle_ae
    filter_upwards [sw.neg] with i n
    filter_upwards [Zone.torus.ae] with x hx
    rw [weight_norm]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    exact mul_nonpos_of_nonpos_of_nonneg n.le (interior_subset hx).1.1
  obtain ⟨u,t,j,e⟩ := h.parametrix cap sw hf pay
  refine ⟨u,t,?_,unpay sw.neg len h.sub h.closed e⟩
  exact ((unpay sw.neg len h.sub h.closed j.val).mono (Budget.base_le _)).trans s.K_poly.1

open SmoothBranching.Stab.Laser.ParaTest

namespace Visit

lemma closure_sub {p : V 4} {a b r : ℝ} :
    closure (region p a b r) ⊆ slab (Metric.closedBall (sp p) r) a b :=
  closure_minimal (fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,Metric.ball_subset_closedBall h.2⟩)
    (compact_slab (isCompact_closedBall ..)).isClosed

lemma near {p : V 4} (h : Small p a b r) (x : Hy (V 4))
    (hx : Ev (x ∈ closure (region p a b r))) : Near (𝓝 p) x := by
  have j : Ev (a ≤ x 0 ∧ x 0 ≤ b ∧ dist (sp x) (sp p) ≤ r) :=
    hx.mono fun hx => by obtain ⟨⟨l,u⟩,d⟩ := closure_sub hx; exact ⟨l,u,d⟩
  have ht : Near (𝓝 (p 0)) (x 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h.start.tendsto h.stop.tendsto
      j.left j.right.left
  have hy : Near (𝓝 (sp p)) (sp x) := near_nhds_iff.mpr (by
    have : Ev (0 ≤ dist (sp x) (sp p)) := .of_forall dist_nonneg
    ugrow [j.right.right,h.radius,this])
  simpa only [txCLE_apply,tx_sp] using (ht.prodMk hy).map (txCLE 3).continuous.continuousAt

def inside (v : V 4) (D : Set (V 4)) := (· + v) ⁻¹' closure D

lemma closed (v : V 4) (D : Set (V 4)) : IsClosed (inside v D) :=
  isClosed_closure.preimage (continuous_id.add continuous_const)

lemma sub {p : V 4} (h : Small p a b r) :
    Ev (inside (tx a (sp p - center)) (region p a b r) ⊆ box 0 (b-a)) := by
  have small : Ev (r ≤ 1/2) := by ugrow [h.radius]
  filter_upwards [small] with i sm
  intro x hx
  obtain ⟨⟨l,u⟩,d⟩ := closure_sub hx
  change a ≤ x 0 + a at l
  change x 0 + a ≤ b at u
  refine ⟨⟨by linarith,by linarith⟩,mem_cell.mpr (le_trans ?_ sm)⟩
  rw [Metric.mem_closedBall,dist_eq_norm,sp_add,sp_tx,
    show sp x + (sp p - center) - sp p = sp x - center by abel] at d
  exact d

lemma shift_force {v : V 4} {D T : Set (V 4)} (o : IsOpen D)
    (sub : inside v D ⊆ T) {f : Field ι} (supp : tsupport f ⊆ D)
    (k : HasCompactSupport f) (c : ContDiff ℝ ∞ f) :
    Residual.Force T (fun x => f (x + v)) := by
  have map : Continuous (· + v) := continuous_id.add continuous_const
  refine ⟨k.comp_homeomorph (Homeomorph.addRight v),
    c.comp (contDiff_id.add contDiff_const),?_⟩
  have l : tsupport (fun x => f (x + v)) ⊆ (· + v) ⁻¹' tsupport f :=
    closure_minimal (fun _ h => subset_closure h) ((isClosed_tsupport f).preimage map)
  exact (l.trans (preimage_mono supp)).trans ((o.preimage map).subset_interior_iff.mpr
    (fun _ h => sub (subset_closure h)))

lemma back {v : V 4} {D : Set (V 4)} {x} (hx : x ∈ closure D) :
    x + -v ∈ inside v D := by
  change _ + _ ∈ closure D
  simpa

lemma pull {E : Type} [NormedAddCommGroup E] {v : Hy (V 4)} {D : Hy (Set (V 4))}
    {R : Hy ℝ → Hy ℝ → Prop} {f g : Hy (V 4 → E)}
    (h : GBound R (L2 (volume.restrict (inside v D))) f r)
    (eq : Ev (∀ x ∈ closure D, f (x + -v) = g x)) :
    GBound R (L2 (volume.restrict D)) g r := by
  have j := h.lmp (filter_all _ => (measurePreserving_add_right volume (-v)).restrict_preimage
    (closed v D).measurableSet)
  refine GBound.lsubset (u := closure D) ?_ (.of_forall (fun h => subset_closure h))
  have b : Ev (closure D ⊆ (· + -v) ⁻¹' (inside v D)) := .of_forall (fun h => back h)
  apply (j.lsubset b).lcongr
  filter_upwards [eq] with i eq
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with x hx using eq x hx

lemma approx {v : Hy (V 4)} (time : Ev (v 0 = a))
    {D : Hy (Set (V 4))} {M : Hy (Coeff ι)}
    (model : Ev (EqOn M (fun x => P (x + v)) (inside v D)))
    (trial : Ev (TorTrial 0 (inside v D) u))
    (poly : u ≲g[s.poly,L2 (volume.restrict (inside v D))] 1)
    (err : wc M u - (fun x => f (x + v)) ≺₀g[L2 (volume.restrict (inside v D))] 1) :
    Approx s P (fun _ => 1) D a f (fun x => u (x + -v)) where
  cd := filter_all _ => fun x hx => (Copies.shift x (-v) u).cd ((¡trial).cd _ (back hx))
  init := by
    filter_upwards [time,trial] with i t tr
    intro x hx e
    exact (Copies.shift x (-v) u).jet.trans (tr.init _ (back hx) (by simp [t,e]))
  poly := pull poly (.of_forall (fun _ _ => rfl))
  err := by
    apply pull err
    filter_upwards [model] with i m
    intro x hx
    rw [one_smul, Pi.sub_apply, wc, wc, (Copies.shift x (-v) u).jet2, m (back hx)]
    simp

end Visit

public theorem local_of_amend [Micro.TorAPI] [Micro.PhaseAPI] [Gate.StressAPI]
    (cap : CanAmend) {p : V 4}
    (lit : ∀ x : Hy (V 4), Near (𝓝 p) x → Lit s P g x) :
    Parametrix s p P := by
  refine ⟨fun _ => 1,fun _ _ => (filter_all _ => continuousAt_const),
    fun _ _ => ⟨.refl _,.refl _⟩,?_⟩
  intro a b r h f test
  have tiny : b-a ≺ 1 := by
    have j : |b-a| ≺ 1 := by
      simpa [Real.dist_eq] using near_nhds_iff.mp (h.stop.sub h.start)
    ugrow [j]
  let v : Hy (V 4) := tx a (sp p - center)
  obtain ⟨M,z,arena,model⟩ := halo_arena v lit (h.lt.mono sub_pos.mpr)
    (filter_all _ => Visit.closed ..) (Visit.sub h) (fun x hx => Visit.near h _ hx)
  have force : Ev (Residual.Force (box 0 (b-a)) (fun x => f (x+v))) := by
    filter_upwards [test.smooth,test.compact,test.supp,Visit.sub h] with i c k s sub
    exact Visit.shift_force (isOpen_txProd isOpen_Ioo Metric.isOpen_ball) sub s k c
  have bound : f ≲g[L2 volume] 1 := by simpa only [one_smul] using test.bound
  obtain ⟨u,trial,poly,err⟩ := arena.short cap tiny force
    (bound.lmp (.of_forall (measurePreserving_add_right volume v)))
  exact ⟨_,Visit.approx (.of_forall rfl) model trial poly err⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase
