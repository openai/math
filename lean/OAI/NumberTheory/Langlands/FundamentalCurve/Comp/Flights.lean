module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Station
public import OAI.NumberTheory.Langlands.Place.Weight
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.LogProductFormula
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-!
# High-site experiments

Given a finite site P over F, choose two auxiliary primes and
arbitrarily many sequences of varying high sites with tight height
vs. contacts with P and infinity at those primes. Simultaneously
harvest disjoint grid contacts with total duration ≥ the scale for each site,
outside any fixed set of bad primes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Langlands
open _root_.NumberField Langlands.ArithmeticIntersections.Toric
variable {F : LField}
open Filter

/-- Scale of an experiment. -/
def rise (n : ℕ) : ℝ := n + 1
lemma rise_pos (n) : 0 < rise n := by unfold rise; positivity

/-- Auxiliary pair of good primes with P and infinity separated. -/
structure Fork (F : LField) (ok : FinPlace F → Prop) (P : Station) where
  over : P.Over F
  p : Nat.Primes
  q : Nat.Primes
  ne : p ≠ q
  spec (v : FinPlace F) :
    v.p = p ∨ v.p = q → ok v ∧ Site.dist v P.s .infinity = 1

variable {ok : FinPlace F → Prop} {P : Station}

structure Fork.High (f : Fork F ok P) (Q : ℕ → Station) : Prop where
  over (n) : (Q n).Over F
  height : ∃ C, ∀ n, (Q n).height ≤ rise n + C
  left (v : FinPlace F) (h : v.p = f.p) (n) : rise n ≤ Site.contact v (Q n).s P.s
  right (v : FinPlace F) (h : v.p = f.q) (n) : rise n ≤ Site.contact v (Q n).s .infinity

variable {ι : Type}

def Harvest (ok : FinPlace F → Prop) (T : ι → Station) (Q : Station) (H : ℝ) :=
  ∃ D : ι → Finset (FinPlace F),
    (Pairwise fun i j => Disjoint (D i) (D j)) ∧
    (∀ i, ∀ v ∈ D i, ok v ∧ Site.dist v (T i).s .infinity = 1 ∧
      0 < Site.contact v Q.s (T i).s) ∧
    (∀ i, H ≤ ∑ v ∈ D i, v.toPlace.weight * Site.contact v Q.s (T i).s)

private lemma pay (x : F) (hx : x ≠ 0) (ha : ∀ v : InfinitePlace F, 1 ≤ v x)
    (q : Nat.Primes) {H : ℝ} (hp : 0 < H)
    (hq : ∀ v : FinPlace F, v.p = q → Real.exp H ≤ v.toPlace.abv x) :
    ∃ D : Finset (FinPlace F), (∀ v ∈ D, v.toPlace.abv x < 1) ∧
      H ≤ ∑ v ∈ D, v.toPlace.weight * -Real.log (v.toPlace.abv x) := by
  classical
  have hf : Set.Finite {v : FinPlace F | v.toPlace.abv x ≠ 1} :=
    eventually_cofinite.mp (Place.eventually_iff_finite.mp (Place.eventually_abv_eq_one hx))
  let s := hf.toFinset
  have eq := Place.sum_weight_log_split hx s (fun v hv => by simpa [s] using hv)
  let d := s.filter fun v => v.toPlace.abv x < 1
  refine ⟨d,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  let c (v : FinPlace F) := v.toPlace.weight * Real.log (v.toPlace.abv x)
  have low : H ≤ ∑ v ∈ s \ d, c v := by
    calc
      H = ∑ v ∈ FinPlace.placesOver F q, v.toPlace.weight * H := by
        rw [← Finset.sum_mul,FinPlace.sum_weight_placesOver,one_mul]
      _ ≤ ∑ v ∈ FinPlace.placesOver F q, c v :=
        Finset.sum_le_sum fun v h => mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le ((v.toPlace.abv.pos_iff).mpr hx)).mpr
            (hq v (by simpa [FinPlace.mem_placesOver] using h))) v.toPlace.weight_pos.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro v h
        have hv : 1 < v.toPlace.abv x :=
          (Real.one_lt_exp_iff.mpr hp).trans_le (hq _ (by simpa [FinPlace.mem_placesOver] using h))
        simp [d,s,hv.ne',not_lt.mpr hv.le]) (by
        intro v h _
        refine mul_nonneg v.toPlace.weight_pos.le (Real.log_nonneg (not_lt.mp ?_))
        exact fun k => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,k⟩))
  have nn : 0 ≤ ∑ v : InfinitePlace F, v.toPlace.weight * Real.log (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg v.toPlace.weight_pos.le (Real.log_nonneg (ha v))
  simp only [mul_neg,Finset.sum_neg_distrib]
  rw [← Finset.sum_sdiff (show d ⊆ s from Finset.filter_subset ..)] at eq
  dsimp only [c] at low
  linarith only [eq,low,nn]

private def Clean (ok : FinPlace F → Prop) (P : Station) (T : ι → Station) (v : FinPlace F) :=
  ok v ∧ Site.dist v P.s .infinity = 1 ∧
  (∀ i, Site.dist v (T i).s .infinity = 1) ∧
  (∀ i j, i ≠ j → Site.dist v (T i).s (T j).s = 1)

private lemma eventually_dist {P Q : Site} (hp : P.Over F) (hq : Q.Over F) (hne : P ≠ Q) :
    ∀ᶠ v : FinPlace F in cofinite, Site.dist v P Q = 1 :=
  Place.eventually_iff_finite.mp <| Place.eventually_abv_eq_one
    (show (Site.det' F P Q : F) ≠ 0 by simpa [hp.det'_eq_zero hq])

variable {T : ι → Station}

private lemma eventually_clean [Finite ι] (good : ∀ᶠ v in cofinite, ok v)
    (hp : P.Over F) (ht : ∀ i, (T i).Over F) (ti : Function.Injective T) :
    ∀ᶠ v in cofinite, Clean ok P T v :=
  good.and ((eventually_dist hp Site.over_infinity P.finite).and
    ((eventually_all.mpr fun i => eventually_dist (ht i) Site.over_infinity (T i).finite).and
      (eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h =>
        eventually_dist (ht i) (ht j) (fun e => h (ti (Station.ext e))))))

private lemma harvest {Q : Station} (hq : Q.Over F) (ht : ∀ i, (T i).Over F)
    {H} (h : 0 < H)
    (ha : ∀ i (v : InfinitePlace F), 1 ≤ v (Q.x F - (T i).x F))
    (q : Nat.Primes)
    (hm : ∀ i (v : FinPlace F), v.p = q → Real.exp H ≤ v.toPlace.abv (Q.x F - (T i).x F))
    (bad : ∀ i (v : FinPlace F), v.toPlace.abv (Q.x F - (T i).x F) < 1 → Clean ok P T v) :
    Harvest ok T Q H := by
  have ne i : Q.x F - (T i).x F ≠ 0 := by
    intro eq
    apply not_le_of_gt (zero_lt_one (α:=ℝ))
    simpa [eq] using ha i (Classical.arbitrary _)
  choose D hD pays using fun i => pay _ (ne i) (ha i) q h (hm i)
  have neq i : Q.s ≠ (T i).s := fun eq => ne i (by rw [Station.ext eq,sub_self])
  refine ⟨D, ?_, fun i v k => ?_,fun i => ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr (fun {v} k l => ?_)
    have sep := Station.dist_sub v (T i) (T j)
    rw [(bad i v (hD _ _ k)).2.2.2 i j hij] at sep
    apply not_lt_of_ge sep
    rw [show (T i).x F - (T j).x F = - (Q.x F - (T i).x F) + (Q.x F - (T j).x F) by abel]
    refine (v.isNonarchimedean _ _).trans_lt (max_lt ?_ (hD _ _ l))
    rw [AbsoluteValue.map_neg]; exact hD _ _ k
  · have hv := bad i v (hD i v k)
    exact ⟨hv.1,hv.2.2.1 i,(hq.contact_pos v (ht i) (neq i)).mpr
      ((Station.dist_sub ..).trans_lt (hD i v k))⟩
  · refine (pays i).trans (Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left ?_ v.toPlace.weight_pos.le)
    exact neg_le_neg (Real.log_le_log (hq.dist_pos v (ht i) (neq i)) (Station.dist_sub ..))

private lemma reach {Q S : Site} (hq : Q.Over F) (hs : S.Over F) (hne : Q ≠ S)
    {v : FinPlace F} {H : ℝ} (h : Site.dist v Q S ≤ (Real.exp H)⁻¹) :
    H ≤ Site.contact v Q S := by
  have g := Real.log_le_log (hq.dist_pos v hs hne) h
  rw [Real.log_inv, Real.log_exp] at g
  unfold Site.contact
  linarith


private lemma bounded_abv (x : F) : ∃ L, ∀ v : Place F, v.abv x ≤ L := by
  by_cases h : x = 0
  · exact ⟨0,by simp [h]⟩
  have s := eventually_cofinite.mp (Place.eventually_abv_eq_one h)
  obtain ⟨L,k⟩ := (s.image (fun v => v.abv x)).bddAbove
  refine ⟨max L 1,fun v => ?_⟩
  by_cases hx : v.abv x = 1
  · exact hx.le.trans (le_max_right ..)
  exact (k ⟨v,hx,rfl⟩).trans (le_max_left ..)

variable [Finite ι]

private lemma bounded_all (W : Option ι → F) (P : Station) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ w i, Place.abv w (W i - P.x F) ≤ L := by
  choose m hm using fun i => bounded_abv (W i - P.x F)
  obtain ⟨i,k⟩ := Finite.exists_max m
  exact ⟨max (m i) 1,le_max_right .., fun w j => ((hm j w).trans (k j)).trans (le_max_left ..)⟩

private lemma climb (f : Fork F ok P) (ht : ∀ i, (T i).Over F)
    {S : Finset Nat.Primes} (hp : f.p ∉ S)
    (bad : ∀ v : FinPlace F, v.p ∉ S → Clean ok P T v) :
    ∃ L, ∀ M : ℝ, L ≤ M → ∃ Q : ℕ → Station, f.High Q ∧
      (∀ n, Harvest ok T (Q n) (rise n)) ∧
      (∀ n, ((Q n).rad : ℝ) - P.rad ∈ Set.Ico M (f.p.val * M)) := by
  let W : Option ι → F := fun i => Option.elim i 0 (fun i => (T i).x F)
  obtain ⟨L,l,hL⟩ := bounded_all W P
  refine ⟨L+1,fun M hm => ?_⟩
  have m1 : 1 ≤ M := by linarith
  obtain ⟨C,hc,s⟩ := rational_scale F f.ne hp m1
  have e1 n : 1 ≤ Real.exp (rise n) := Real.one_le_exp (rise_pos _).le
  choose d hd dmax dd sm big avoid using fun n => s _ (e1 n)
  have dp n : 0 < d n := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (m1.trans (hd n))
  let Q n := P.perturb (d n) (dp n)
  have o n : (Q n).Over F := Station.over_perturb f.over _ _
  have shift (n) (w : Place F) (i : Option ι) :
      w.abv (d n) ≤ w.abv ((Q n).x F - W i) + L :=
    (Station.abv_sub_perturb f.over w (d n) (dp n)).symm.le.trans
      ((w.abv.sub_le _ _ _).trans (by gcongr; exact hL ..))
  have lower n i (v : FinPlace F) (hv : v.p = f.q) :
      Real.exp (rise n) ≤ v.toPlace.abv ((Q n).x F - W i) := by
    have h1 := mul_le_mul_of_nonneg_right hm (Real.exp_pos (rise n)).le
    have h2 := mul_le_mul_of_nonneg_left (e1 n) (show 0 ≤ L by linarith)
    linarith only [h1,h2,shift n v.toPlace i,big n v hv]
  refine ⟨Q,⟨o,?_,?_,?_⟩,?_,?_⟩
  · let A := (1 + P.rad + f.p.val * M) * P.rad.den
    have ap : 0 < A := by
      have pr := P.rad_nonneg
      unfold A
      positivity
    refine ⟨Real.log (A*C),fun n => ?_⟩
    refine (P.perturb_height_le _ _ (dmax n).le).trans ?_
    change Real.log (A * _) ≤ _
    calc
      _ ≤ Real.log (A * (C * Real.exp (rise n))) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (dd n) ap.le)
      _ = _ := by rw [←mul_assoc,Real.log_mul (by positivity) (by positivity),Real.log_exp,add_comm]
  · intro v hv n
    apply reach (o n) f.over
    · intro eq
      have e := congrArg Station.rad (Station.ext eq)
      rw [show (Q n).rad = _ from P.perturb_rad _ _] at e
      exact (dp n).ne (by linarith only [e])
    · exact (Station.dist_sub ..).trans
        ((Station.abv_sub_perturb f.over _ _ _).le.trans (sm n v hv))
  · intro v hv n
    apply reach (o n) Site.over_infinity (Q n).finite
    have h := lower n none v hv
    simp [W] at h
    rw [←one_div,le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left h (Site.dist_nonneg ..)).trans (Station.dist_infinity ..)
  · intro n
    refine harvest (P:=P) (o n) ht (rise_pos n) ?_ _ (fun i => lower n (some i)) ?_
    · intro i v
      have g := shift n v.toPlace (some i)
      change v (d n) ≤ v ((Q n).x F - (T i).x F) + L at g
      rw [InfinitePlace.map_ratCast] at g
      change |(d n : ℝ)| ≤ _ at g
      linarith only [g,le_abs_self (d n : ℝ),hd n,hm]
    · intro i v hv
      apply bad
      intro eq
      have g := shift n v.toPlace (some i)
      change _ ≤ v.toPlace.abv ((Q n).x F - (T i).x F) + L at g
      linarith only [g,hm,hv,avoid n v eq]
  · intro n
    dsimp only [Q]
    rw [Station.perturb_rad,Rat.cast_add,add_sub_cancel_left]
    exact ⟨hd n,dmax n⟩

theorem flights (good : ∀ᶠ v in cofinite, ok v)
    (hp : P.Over F) (ht : ∀ i, (T i).Over F) (ti : Function.Injective T) :
    ∃ (f : Fork F ok P) (Q : ℕ → ℕ → Station),
      (∀ i, f.High (Q i)) ∧
      (∀ i n, Harvest ok T (Q i n) (rise n)) ∧
      ∀ n, Function.Injective (fun i => Q i n) := by
  classical
  have sf := (eventually_cofinite.mp (eventually_clean good hp ht ti)).image FinPlace.p
  let S := sf.toFinset
  obtain ⟨p,ph⟩ := sf.exists_notMem
  obtain ⟨q,qh⟩ := (sf.insert p).exists_notMem
  rw [Set.mem_insert_iff] at qh
  obtain ⟨ne,qh⟩ := not_or.mp qh
  have clean v (h : FinPlace.p v ∉ S) : Clean ok P T v :=
    Classical.byContradiction fun k => h (sf.mem_toFinset.mpr ⟨v,k,rfl⟩)
  let f : Fork F ok P := ⟨hp,p,q,Ne.symm ne,fun v h => by
    have c : Clean ok P T v := by
      apply clean
      rcases h with h|h
      · simpa [h,S] using ph
      · simpa [h,S] using qh
    exact ⟨c.1,c.2.1⟩⟩
  obtain ⟨L,k⟩ := climb f ht (S:=S) (by simpa [f,S] using ph) clean
  let M (i : ℕ) := (p.val:ℝ)^i * max L 1
  have p1 : 1 < (p.val:ℝ) := by exact_mod_cast p.2.one_lt
  have l0 : 0 ≤ max L 1 := zero_le_one.trans (le_max_right ..)
  have low i : L ≤ M i :=
    (le_max_left ..).trans (le_mul_of_one_le_left l0 (one_le_pow₀ p1.le))
  choose Q a b c using fun i => k (M i) (low i)
  refine ⟨f,Q,a,b,fun n => ?_⟩
  have mono : StrictMono (fun i => ((Q i n).rad : ℝ) - P.rad) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have e : M (i+1) = p.val * M i := by unfold M; rw [pow_succ',mul_assoc]
    exact (c i n).2.trans_le (e.ge.trans (c (i+1) n).1)
  intro i j h
  exact mono.injective (congrArg (fun x : Station => (x.rad:ℝ) - P.rad) h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
