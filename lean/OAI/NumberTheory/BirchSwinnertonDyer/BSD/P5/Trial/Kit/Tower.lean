module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit.Scaffold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error

/-!
# Cost of exacting the trials

First a polynomial estimate for all stages, just by costing the
recursive algorithm without any rank savings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
open _root_.CategoryTheory CategoryTheory Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {C : Type*} [Category* C] [Preadditive C] [Price C]

namespace Kit.Ladder
variable {K : Kit C} {N : ℝ → K.Test} {β : ℝ} (L : K.Ladder N β)

structure Table (L : K.Ladder N β) (P : Growth) : Prop where
  terminal (x : K.Match β) (t) (le : x.d.v ≤ t) :
    Quote (L.k.terminal x) (P t) t
  trial (x : K.Match β) {i} (h : i < L.depth x.d) (t) (le : x.d.v ≤ t) :
    Quote (L.A x i) (P t) t
  rate (d : Dial) (t) (le : d.v ≤ t) : L.rate * d.reward ≤ P t

lemma table : ∃ P, Table L P := by
  obtain ⟨S,hS⟩ := L.k.ordinary
  obtain ⟨T,hT⟩ := L.k.R.poly
  let x := Growth.id
  let y := Growth.const 100 * (x*x)
  let H := S.comp (x+x)
  let G := y * T.comp (y+x)
  let R := Growth.const L.rate * (x*x)
  refine ⟨H+G+R,?_,?_,?_⟩
  · intro m t le
    refine ⟨(H+G+R).nonneg _,price_mono (hS m t (m.d.size.trans le))
      ((show _ ≤ H t from ?_).trans ?_) le_rfl⟩
    · simp [H,x,max_eq_right (m.d.pos.le.trans le),abs_of_pos m.d.pos]
      exact S.mono (add_le_add le le_rfl)
    · exact (le_add_of_nonneg_right (G.nonneg _)).trans (le_add_of_nonneg_right (R.nonneg _))
  · intro m i hi t le
    have vp := m.d.pos
    have tp := vp.le.trans le
    have nn : 0 ≤ ratio i * m.d.v := mul_nonneg (by linarith [ratio_two i]) vp.le
    have r : ratio i * m.d.v ≤ 100*(t*t) := by
      rw [← mul_assoc]
      have : ratio i ≤ 100*t := by linarith [L.time m.d i hi.le,L.bonus m.d]
      gcongr
    refine (L.pay m i t).mono (le_trans (b := G t) ?_ ?_) le_rfl
    · simp [G,y,x,max_eq_right tp]
      refine mul_le_mul ((div_le_self nn m.d.den_one).trans r)
        ((hT _ _).trans (T.mono ?_)) (L.k.R.nonneg _ _) (by positivity)
      rw [abs_of_nonneg nn,abs_of_nonneg tp]
      exact add_le_add r le_rfl
    · exact (le_add_of_nonneg_left (H.nonneg _)).trans (le_add_of_nonneg_right (R.nonneg _))
  · intro d t le
    refine le_trans (b := R t) ?_ (le_add_of_nonneg_left ((H+G).nonneg _))
    have nn := zero_le_one.trans L.high
    simp [R,x,max_eq_right (d.pos.le.trans le),abs_of_nonneg nn]
    rw [← sq]
    exact mul_le_mul_of_nonneg_left (d.upper.trans (pow_le_pow_left₀ d.pos.le le _)) nn

lemma tall : ∃ P : Growth, ∀ (x : K.Match β) i t, x.d.v ≤ t → Quote (L.F x i) (P t) t := by
  obtain ⟨P,T⟩ := L.table
  have bound (x : K.Match β) (t : ℝ) (le : x.d.v ≤ t) :
      ∀ i, Quote (L.F x i) (L.stretch x.d i * P t) (t - 4 * (L.depth x.d - i : ℕ)) := by
    have large (i) : P t ≤ L.stretch x.d i * P t :=
      le_mul_of_one_le_left (P.nonneg _) (L.slow x.d i)
    refine recurse (L.depth x.d) _ (fun i h ih => ?_) (fun i h => ?_)
    · rw [L.F_step x h,L.step x.d h,mul_assoc]
      have rate := (T.rate x.d t le).trans (large (i+1))
      have r := one_le_mul_of_one_le_of_one_le L.high x.d.enough
      have eq : t - 4 * (L.depth x.d - i : ℕ) + 4 = t - 4 * (L.depth x.d - (i+1) : ℕ) := by
        rw [show L.depth x.d - i = (L.depth x.d - (i+1)) + 1 by omega,Nat.cast_add]
        push_cast; ring
      refine Quote.mend ((T.trial x h t le).mono (large _) (by rw [eq]; simp))
        ?_ (L.ap _ _) (L.bp _ _) ((L.la _ h).trans rate) ((L.lb _ _).trans rate) (r.trans rate)
      rwa [eq]
    · rw [L.F_end x h]
      exact (T.terminal x t le).mono (large _) (by simp)
  refine ⟨Growth.id * P.comp (Growth.const 5 * Growth.id),fun x i t le => ?_⟩
  have nn := x.d.pos.le.trans le
  have len : ((L.depth x.d - i : ℕ) : ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.sub_le ..)).trans ((L.length _).trans le)
  simp [max_eq_right nn]
  exact (bound x (5*t) (by linarith) i).mono
    (mul_le_mul_of_nonneg_right
      ((L.upper x.d i).trans ((L.bonus x.d).trans le)) (P.nonneg _))
    (by linarith)

def shadow (x : K.Match β) (i) := L.b x.d (i+1) ^ 2 • L.A x i

lemma tint {x : K.Match β} {i t a b}
    (p : Quote (L.A x i) a t) (le : L.rate * x.d.reward ≤ b) :
    Quote (L.shadow x i) (a+b+b) t := by
  rw [shadow,sq,mul_smul]
  exact (p.nsmul (L.bp _ _) ((L.lb _ _).trans le)).nsmul (L.bp _ _) ((L.lb _ _).trans le)

def diff (x : K.Match β) (i) := L.F x i - L.shadow x i

lemma diff_ordinary (i : ℕ) :
    Ordinary (fun j : {x : K.Match β // i < L.depth x.d} => j.val.d.v)
      (fun j => L.diff j.val i) := by
  obtain ⟨P,T⟩ := L.table
  obtain ⟨Q,hQ⟩ := L.tall
  refine ⟨Q + (P+P+P) + Growth.const 1,?_⟩
  rintro ⟨x,h⟩ t ht
  have le : x.d.v ≤ |x.d.v| + t := by rw [abs_of_pos x.d.pos]; linarith
  have sh := L.tint (T.trial x h _ le) (T.rate _ _ le)
  change price (L.diff x i) _ _
  rw [diff,sub_eq_add_neg]
  exact (((hQ x i _ le).add sh.neg).mono (by simp) (by
    rw [abs_of_pos x.d.pos]; linarith [x.d.size])).price

/-- Rate bound at stage i, precision M v. -/
def Climbs (i : ℕ) (M : ℝ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∃ bar, ∀ x : K.Match β, bar ≤ x.d.r →
    Quote (L.F x i) (c*x.d.reward) (M*x.d.v)

lemma ray_trial (i : ℕ) (M) (m : 1 ≤ M) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Quote (L.A x i) (c*x.d.reward) (M*x.d.v) := by
  obtain ⟨a,nn,h⟩ := L.k.R.slope M
  refine ⟨a * ratio i ^ 2,by positivity, fun x => ?_⟩
  have ge : x.d.v ≤ ratio i * x.d.v :=
    le_mul_of_one_le_left x.d.pos.le (by linarith [ratio_two i])
  refine (L.pay x i (M*(ratio i * x.d.v))).mono ?_ (by nlinarith)
  exact (mul_le_mul_of_nonneg_left (h _ (x.d.size.trans ge))
    (div_nonneg (x.d.pos.le.trans ge) x.d.den_pos.le)).trans
      (by unfold Dial.reward; exact le_of_eq (by ring))

lemma down (i : ℕ) (M) (m : 1 ≤ M) (next : L.Climbs (i+1) (M+4)) :
    L.Climbs i M := by
  obtain ⟨a,ha,bar,ih⟩ := next
  obtain ⟨b,nn,r⟩ := L.ray_trial i (M+4) (by linarith)
  let c := L.rate + a + b
  refine ⟨8*c,by unfold c; linarith [L.high], max bar (L.minDial i),fun x ge => ?_⟩
  obtain ⟨ok,hi⟩ := max_le_iff.mp ge
  have h := L.in_range x.d i hi
  have nr := zero_le_one.trans x.d.enough
  have lo : L.rate*x.d.reward ≤ c*x.d.reward :=
    mul_le_mul_of_nonneg_right (by unfold c; linarith) nr
  have le : M*x.d.v + 4 ≤ (M+4)*x.d.v := by linarith [x.d.size]
  rw [L.F_step x h,mul_assoc]
  refine Quote.mend ((r x).mono ?_ le) ((ih x ok).mono ?_ le)
    (L.ap _ _) (L.bp _ _) ((L.la _ h).trans lo) ((L.lb _ _).trans lo)
    ((one_le_mul_of_one_le_of_one_le L.high x.d.enough).trans lo)
  all_goals exact mul_le_mul_of_nonneg_right (by unfold c; linarith [L.high]) nr

lemma top (law : K.Laws) (guard : K.Clears N) (i : ℕ) (M) (m : 1 ≤ M)
    (gap : M+30 ≤ ratio i) : L.Climbs i M := by
  have above : 1 ≤ M+1 := by linarith
  obtain ⟨V,clean⟩ := guard.clean (I := {x : K.Match β // i < L.depth x.d})
    (fun j => j.val.d.size) (fun j => j.val.s)
    (fun j => j.val.ok.2) (L.diff_ordinary i) above
  obtain ⟨a,ha,r⟩ := L.ray_trial i (M+1) above
  refine ⟨a+L.rate+L.rate+1,by linarith [L.high],max V (L.minDial i),fun x ge => ?_⟩
  obtain ⟨hi,incl⟩ := max_le_iff.mp ge
  have h := L.in_range x.d i incl
  have p : Quote (L.diff x i) 0 ((M+1)*x.d.v) := by
    refine clean ⟨x,h⟩ (hi.trans x.d.rv) ?_
    change K.Error _ (L.diff x i) _ _ _
    rw [diff,L.F_step x h]
    exact ((L.test x i).error (L.repro x law _)).mono ((Quote.double _).trans
      (exp_le_exp.mpr (by nlinarith [x.d.size])))
  rw [show L.F x i = L.diff x i + L.shadow x i by rw [diff,sub_add_cancel]]
  exact (p.add (L.tint (r x) le_rfl)).mono (by linarith [x.d.enough]) (by linarith [x.d.size])

lemma climbs (law : K.Laws) (guard : K.Clears N) (M) (m : 1 ≤ M) :
    L.Climbs 0 M := by
  have go : ∀ i : ℕ, L.Climbs i (M + 4*i) := by
    refine recurse ⌈M⌉₊ _ (fun i _ next => ?_) (fun i hi => ?_)
    · refine L.down _ _ (by linarith) ?_
      rwa [show M + 4*i + 4 = M + 4*((i+1 : ℕ) : ℝ) by push_cast; ring]
    · have le := (Nat.le_ceil M).trans (Nat.cast_le.mpr (not_lt.mp hi))
      exact L.top law guard _ _ (by linarith) (by linarith [ratio_ge i])
  simpa using go 0

lemma tariff (law : K.Laws) (guard : K.Clears N) :
    ∃ T : Tariff, ∀ x, T.For x.d x.d.reward (L.F x 0) := by
  choose c hc bar r using fun M => L.climbs law guard (max M 1) (le_max_right ..)
  obtain ⟨P,h⟩ := L.tall
  refine ⟨⟨P,c,fun m => zero_le_one.trans (hc m),bar⟩,fun x =>
    ⟨x.d.enough, fun _ ge => h x 0 _ (x.d.earns.trans ge), fun M m ok => ?_⟩⟩
  simpa only [max_eq_left m] using r M x ok

end Kit.Ladder

namespace Kit
variable {K : Kit C}

theorem centered (law : K.Laws) {N} (guard : K.Clears N) {β : ℝ}
    (stocks : ∀ δ, 0 < δ → Nonempty (K.Stock N β δ)) :
    K.Centered β := by
  intro ε pos
  let δ := min ε (1/2) / 3
  have span : 3 * δ = min ε (1/2) := by unfold δ; ring
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨stock⟩ := stocks δ dp
  let L : K.Ladder N β := ⟨δ,dp,span.le.trans (min_le_right ..),stock⟩
  obtain ⟨T,h⟩ := L.tariff law guard
  refine ⟨L.c,L.big,T,fun d => ⟨_, L.bp d 0, (L.weight d 0).trans ?_, fun s ok =>
    ⟨_,L.repro ⟨d,s,ok⟩ law 0,h ⟨d,s,ok⟩⟩⟩⟩
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le d.one (span.le.trans (min_le_left ..)))
    (mul_nonneg L.nn d.pos.le)

theorem encore (law : K.Laws) (sep : K.Separates) {N} (guard : K.Clears N)
    (div : PriceDivisible C) (crop : K.CheapCrop)
    (feeds : K.Feeds) (trial : K.Yields .fast) {β} (hβ : 0 ≤ β) (seed : K.Reach β id) :
    ∃ b, 2 ≤ b ∧ K.AllWidths b ∧ K.Encore b := by
  obtain ⟨b,hb,le,stocks⟩ := make_stocks law trial seed guard
  have one : 1 ≤ b := by linarith
  have widths := (centered law guard stocks).all law one crop feeds
  exact ⟨b,hb,widths,widths.encore div one law sep
    (Always.mono (seed.always law hβ) le) crop⟩

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
