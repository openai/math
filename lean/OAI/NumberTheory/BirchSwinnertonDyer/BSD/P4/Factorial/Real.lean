module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeRestrict


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial

open Probe Probe.RAb _root_.CategoryTheory CategoryTheory P3.Vol Filter Topology Real
open scoped ENNReal

variable {P : Probe}

/-- Constructing a sheaf map by prescribing values locally. -/
theorem solve {A B : P.RAb} (R : ∀ {U}, A U → B U → Prop)
    (res : ∀ {U V} (a : V ⟶ U) {x y}, R x y → R (A.res a x) (B.res a y))
    (zero : ∀ {U}, R (0 : A U) 0)
    (add : ∀ {U} {x x' : A U} {y y' z : B U}, R x y → R x' y' → R (x+x') z → y+y' = z)
    (loc : ∀ {U} (x : A U), cost (fun a => ∃ y, R (A.res a x) y) ≤ 0) :
    ∃ f : A ⟶ B, (∀ {U} {x : A U} {y}, R x y → f x = y) ∧
      ∀ {U} (x : A U), Loc (fun a => R (A.res a x) (B.res a (f x))) := by
  have l {U} (x : A U) : Loc (fun a => ∃ y, R (A.res a x) y) := by
    constructor
    · intro V a ha
      rw [A.res_silent a ha]
      exact ⟨_,zero⟩
    · intro V a
      refine bot_unique ((cost_mono ?_).trans (loc (A.res a x)))
      rintro W b ⟨y,h⟩ T c
      exact ⟨_,by simpa using res c h⟩
  have uniq {U} {x : A U} {y y'} (h : R x y) (h' : R x y') : y = y' := by
    simpa using add h zero (by simpa using h')
  choose f hf using fun {U} (x : A U) => B.sheaf.glue (fun a => R (A.res a x))
    (fun {_} a y h {_} b => by simpa using res b h) (fun _ _ _ => uniq) (l x)
  have s {U} (x : A U) : Loc (fun a => R (A.res a x) (B.res a (f x))) := by
    apply (l x).mono
    rintro V a ⟨y,h⟩
    rwa [hf x a y h]
  refine ⟨⟨f,?_,?_⟩,?_,s⟩
  · intro U V a x
    apply B.sheaf.sep
    exact (((s x).res a).and (s (A.res a x))).mono fun b h =>
      uniq (by simpa using h.1) h.2
  · intro U x x'
    apply B.sheaf.sep
    apply (((s x).and (s x')).and (s (x+x'))).mono
    rintro V a ⟨⟨h,h'⟩,g⟩
    simpa using (add h h' (by simpa using g)).symm
  · intro U x y h; simpa using hf x (𝟙 U) y (by simpa)

namespace Dyadic

variable {L : P.RAb} (X Y : Ban ℝ P) (i : L ⟶ X.obj) (f : L ⟶ Y.obj)

/-- Input lattice rounded at radius one. -/
def Near : Prop :=
  ∀ {U} (x : X.obj U), Loc (fun a => ∃ z, X.ball 1 (i z - X.obj.res a x))

/-- `2⁻ⁿ • f`. -/
def term (n : ℕ) : L ⟶ Y.obj := f ≫ Y.scalar (2 ^ n)⁻¹

/-- Radius estimates offered for `2⁻⁽ⁿ⁺¹⁾ • f`. -/
def Offer (d : ℝ) (c : ℝ≥0∞) : Prop :=
  ∃ (r : ℕ → ℝ) (e : ℕ → ℝ≥0∞),
    (∀ n, 0 ≤ r n) ∧ Summable r ∧ (∑' n, r n) < d ∧ (∑' n, e n) ≤ c ∧
    ∀ n, h ((X.ball 4).preimage i) ((Y.ball (r n)).preimage (term Y f (n+1))) ≤ e n

variable {U V : P.C}

private def Pass (x : X.obj U) (y : Y.obj U) : Prop :=
  ∃ z : ℕ → L U, (∀ n, X.ball 1 (i (z n) - (2^n:ℕ) • x)) ∧
    Y.gauge.HasLim (fun n => term Y f n (z n)) y

variable {X Y i f}

private theorem Pass.res {x : X.obj U} {y : Y.obj U} (hy : Pass X Y i f x y) (a : V ⟶ U) :
    Pass X Y i f (X.obj.res a x) (Y.obj.res a y) := by
  obtain ⟨z,hz,l⟩ := hy
  exact ⟨fun n => L.res a (z n), fun n => by simpa using (X.ball 1).res a (hz n),
    by simpa using l.res a⟩

private theorem multiply (n k : ℕ) (z : L U) :
    term Y f (n+k) ((2^k:ℕ) • z) = term Y f n z := by
  have e := congrArg (Y.scalar) (show (2 ^ (n+k) : ℝ)⁻¹ * (2^k:ℕ) = (2 ^ n:ℝ)⁻¹ by
    push_cast; rw [pow_add]; field_simp)
  rw [Scalars.mul, Scalars.natCast] at e
  simp [term, ← e]

private theorem pass_exact (z : L U) : Pass X Y i f (i z) (f z) := by
  refine ⟨fun n => (2^n:ℕ) • z, by simp, ?_⟩
  have h (n) : term Y f n ((2^n:ℕ) • z) = f z := by
    simpa [term] using multiply (Y := Y) (f := f) 0 n z
  simpa only [h] using Y.gauge.hasLim_const (f z)

private theorem Offer.sequence [P.Saturated] {d c} (o : Offer X Y i f d c)
    (z : ℕ → L U) (hz : ∀ n, X.ball 4 (i (z n))) :
    cost (fun a => ∃ r : ℕ → ℝ,
      (∀ n, 0 ≤ r n) ∧ Summable r ∧ (∑' n, r n) < d ∧
      ∀ n, Y.ball (r n) (term Y f (n+1) (L.res a (z n)))) ≤ c := by
  obtain ⟨r,e,pos,hr,hd,hc,h⟩ := o
  refine (cost_mono ?_).trans ((cost_all_nat (fun n {_} a =>
    Y.ball (r n) (term Y f (n+1) (L.res a (z n)))) e ?_ ?_).trans hc)
  · exact fun _ h => ⟨r,pos,hr,hd,h⟩
  · intro n V W a b g
    simpa using (Y.ball _).res b g
  · intro n V a
    simp only [Pre.res_comp]
    change ((Y.ball _).preimage (term Y f (n+1))).cost (L.res a (z n)) ≤ _
    exact (cost_le_h _ (((X.ball 4).preimage i).res a (hz n))).trans (h n)

/-- Arbitrarily low cost. -/
def Free (X Y : Ban ℝ P) (i : L ⟶ X.obj) (f : L ⟶ Y.obj) : Prop :=
  ∀ b : ℝ≥0∞, (∀ d c, Offer X Y i f d c → b ≤ c) → b ≤ 0

private theorem zero_of_lim [P.Saturated] (free : Free X Y i f)
    {y : Y.obj U} (z : ℕ → L U) (hz : ∀ n, X.ball 4 (i (z n)))
    (l : Y.gauge.HasLim (fun n => term Y f n (z n)) y) : y = 0 := by
  rw [← Part.bot_apply, Part.mem_iff_cost]
  intro V a
  refine bot_unique (free _ (fun d c o => (cost_mono ?_).trans
    (o.sequence (fun n => L.res a (z (n+1))) (fun n => by
      simpa using (X.ball 4).res a (hz (n+1))))))
  rintro W b ⟨r,_,hr,_,g⟩
  rw [Part.bot_apply]
  apply Y.gauge.eq_zero
  intro t ht
  obtain ⟨n,h,h'⟩ := (((tendsto_add_atTop_nat 1).eventually
    (((l.res a).res b) _ (half_pos ht))).and
    (hr.tendsto_atTop_zero.eventually (ge_mem_nhds (half_pos ht)))).exists
  simp only [PreAb.Hom.natural] at h
  simpa using Y.gauge.add_mem (half_pos ht).le (half_pos ht).le h
    (Y.gauge.mono_mem h' (g n))

private theorem add [P.Saturated] (free : Free X Y i f)
    {x x' : X.obj U} {y y' y'' : Y.obj U}
    (h : Pass X Y i f x y) (h' : Pass X Y i f x' y') (h'' : Pass X Y i f (x+x') y'') :
    y+y' = y'' := by
  obtain ⟨z,g,l⟩ := h
  obtain ⟨z',g',l'⟩ := h'
  obtain ⟨z'',g'',l''⟩ := h''
  apply sub_eq_zero.mp
  refine zero_of_lim free (fun n => z n + z' n - z'' n) ?_ ?_
  · intro n
    have H := X.gauge.sub_mem (add_nonneg zero_le_one zero_le_one) zero_le_one
      (X.gauge.add_mem zero_le_one zero_le_one (g n) (g' n)) (g'' n)
    simpa [sub_add_sub_comm,smul_add] using X.gauge.mono_mem
      (show (1:ℝ)+1+1 ≤ 4 by norm_num) H
  · simpa [sub_eq_add_neg] using (l.add l').add l''.neg

private theorem diff_four {x : X.obj U} (z : ℕ → L U)
    (g : ∀ n, X.ball 1 (i (z n) - (2^n:ℕ) • x))
    (n : ℕ) : X.ball 4 (i (z (n+1) - (2:ℕ) • z n)) := by
  have H := X.gauge.sub_mem zero_le_one (add_nonneg zero_le_one zero_le_one) (g (n+1))
    (X.gauge.add_mem zero_le_one zero_le_one (g n) (g n))
  simpa [sub_add_sub_comm,pow_succ',mul_smul,two_smul] using X.gauge.mono_mem
    (show (1:ℝ)+(1+1) ≤ 4 by norm_num) H

variable [P.Saturated]

private theorem Offer.pass {d c} (o : Offer X Y i f d c) {x : X.obj U} (z : ℕ → L U)
    (g : ∀ n, X.ball 1 (i (z n) - (2^n:ℕ) • x)) :
    cost (fun a => ∃ y, Pass X Y i f (X.obj.res a x) y ∧
      Y.ball d (y - term Y f 0 (L.res a (z 0)))) ≤ c := by
  refine (cost_mono ?_).trans (o.sequence _ (diff_four z g))
  rintro V a ⟨r,pos,s,hs,h⟩
  have diff (n) : Y.ball (r n)
      (term Y f (n+1) (L.res a (z (n+1))) - term Y f n (L.res a (z n))) := by
    rw [← multiply n 1,pow_one,← PreAb.Hom.app_sub,← PreAb.res_nsmul,← PreAb.res_sub]
    exact h n
  obtain ⟨y,hy⟩ := Y.gauge.complete (fun n => term Y f n (L.res a (z n))) r pos s diff
  refine ⟨y, ⟨fun n => L.res a (z n),?_, Balls.hasLim_of_bounds hy⟩,hy 0 d (by simpa using hs)⟩
  intro n
  simpa using (X.ball 1).res a (g n)

private theorem Near.round (hn : Near X i) (x : X.obj U) :
    Loc (fun a => ∀ n : ℕ, ∃ z, X.ball 1 (i z - (2^n:ℕ) • (X.obj.res a x))) := by
  apply LocChoice.all
  intro n
  simpa using hn ((2^n:ℕ) • x)

theorem extend (hn : Near X i) (free : Free X Y i f) :
    ∃ g : X ⟶ Y, i ≫ g.hom = f ∧
      ∀ t c, Offer X Y i f (exp t) c → ocost g t ≤ c := by
  have low {U} (x : X.obj U) :
      cost (fun a => ∃ y, Pass X Y i f (X.obj.res a x) y) ≤ 0 := by
    apply free
    intro d c o
    rw [← zero_add c,← (hn.round x).cost_zero]
    apply cost_bind
    intro V a h
    choose z hz using h
    exact (cost_mono (by rintro _ b ⟨y,p,_⟩; exact ⟨y, by simpa using p⟩)).trans (o.pass z hz)
  obtain ⟨g,hg,_⟩ := solve (Pass X Y i f) (fun a _ _ h => h.res a)
    (by intros; simpa using pass_exact (X := X) (Y := Y) (i := i) (f := f) 0)
    (add free) low
  refine ⟨Ban.homOf g, RAb.hom_ext _ _ (fun z => hg (pass_exact z)), ?_⟩
  intro t c o
  rw [Ban.ocost_preimage]
  apply h_le
  intro U x hx
  apply Part.cost_le_loc
  apply (hn.round x).mono
  intro V a h
  choose z hz using h
  refine (cost_mono ?_).trans (o.pass (x := X.obj.res a x)
    (fun n => if n = 0 then 0 else z n) ?_)
  · rintro W b ⟨y,p,h⟩
    change Y.ball _ (g _)
    simpa [← hg p] using h
  · rintro (_|n)
    · simpa using (X.ball 1).res a hx
    · simpa using hz (n+1)

end Dyadic

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial.Dyadic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

private theorem dyadic_total (v : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (exp (-(v + log 2 + 2*ell n))) ≤ ENNReal.ofReal (exp (-v)) := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro k
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (b := exp (-v) - exp (-v) / (1 + k)) ?_ (sub_le_self _ (by positivity))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    refine (add_le_add ih le_rfl).trans ?_
    rw [neg_add, neg_add, exp_add, exp_add, exp_neg (log 2), exp_log (by norm_num),
      exp_neg (2*_),two_mul,exp_add,exp_ell,abs_of_nonneg (Nat.cast_nonneg k)]
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

private theorem dyadic_poly (p : Growth) :
    ∃ q : Growth, ∀ (v : ℝ) (n : ℕ),
      p (v + log 2 + 2*ell n) ≤ q v + log (3/2)*n := by
  have c : 0 < log (3/2) := log_pos (by norm_num)
  obtain ⟨N, h⟩ := eventually_atTop.mp
    ((((Poly.const _ 3).mul (Poly.refl _)).add (Poly.const _ (log 2))).growth p
      |>.eventually_lt_mul (tendsto_natCast_atTop_atTop (R := ℝ)) c)
  refine ⟨p.comp ((2+1)*Growth.id + Growth.const (log 2 + 2*ell N)), fun v n => ?_⟩
  rcases lt_or_ge n N with l|l
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have e : ell n ≤ ell N := ell_le_iff.mpr (by simpa using (show (n:ℝ) ≤ N by exact_mod_cast l.le))
    simp
    apply p.mono
    linarith [le_max_right 0 v,le_max_left 0 v,le_abs_self (log 2+2*ell N)]
  rcases le_total v (ell n) with g|g
  · refine le_add_of_nonneg_of_le (Growth.nonneg _ _) ?_
    exact (p.mono (by linarith)).trans ((le_abs_self _).trans (h n l).le)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    simp
    apply p.mono
    linarith [le_max_right 0 v,ell_nonneg N,le_abs_self (log 2+2*ell N)]

abbrev tiny (v : ℝ) := ENNReal.ofReal (exp (-v))

theorem tiny_limit : Tendsto tiny atTop (𝓝 0) := by
  simpa using ENNReal.tendsto_ofReal (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

/-- Uniform extension from the estimate on lattice radius four. -/
theorem real_extend (P : Probe) [P.Saturated] (p : Growth) :
    ∃ q : Growth, ∀ {L : P.RAb} (X Y : Ban ℝ P) (i : L ⟶ X.obj) (f : L ⟶ Y.obj)
      (u : ℝ), Near X i →
      (∀ v ≥ u, h ((X.ball 4).preimage i) ((Y.ball (exp (p v))).preimage f) ≤ tiny v) →
      ∃ g : X ⟶ Y, i ≫ g.hom = f ∧ ∀ v ≥ u, ocost g (q v) ≤ tiny v := by
  obtain ⟨q0,hq⟩ := dyadic_poly p
  let q := q0 + Growth.const (log 4)
  refine ⟨q, ?_⟩
  intro L X Y i f u hn hf
  have offers (v : ℝ) (hv : u ≤ v) : Offer X Y i f (exp (q v)) (tiny v) := by
    have S := (hasSum_geometric_of_lt_one
      (by norm_num : 0 ≤ (3:ℝ) / 4) (by norm_num)).mul_left (exp (q0 v) / 2)
    refine ⟨_,_,fun n => ?_, S.summable,?_,dyadic_total v,fun n => ?_⟩
    · positivity
    · rw [S.tsum_eq]
      simp [q,exp_add, abs_of_pos (log_pos (by norm_num : (1:ℝ)<4)),
        exp_log (by norm_num : (0:ℝ)<4)]
      linarith [exp_pos (q0 v)]
    · refine (h_anti_right _ ?_).trans (hf (v + log 2 + 2 * ell n) (by
        linarith [log_pos (by norm_num : (1:ℝ) < 2), ell_nonneg n]))
      intro U x hx
      rw [Part.preimage_apply, term, comp_apply]
      rw [Part.preimage_apply] at hx
      refine Y.gauge.mono_mem ?_ (Y.gauge.scalar_mem _ hx)
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hq v n)) (by positivity)).trans ?_
      rw [exp_add, mul_comm (log _) (n:ℝ), exp_nat_mul, exp_log (by norm_num)]
      rw [show (3:ℝ)/4 = (3/2)/2 by norm_num, div_pow ((3:ℝ)/2), pow_succ]
      exact le_of_eq (by ring)
  have free : Free X Y i f :=
    fun b hb => ge_of_tendsto tiny_limit ((eventually_ge_atTop u).mono fun v hv => hb _ _ (offers v hv))
  obtain ⟨g,hg,h⟩ := extend hn free
  exact ⟨_,hg,fun v hv => h _ _ (offers v hv)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial
