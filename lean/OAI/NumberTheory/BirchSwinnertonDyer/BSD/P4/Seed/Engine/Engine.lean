module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Tidy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Family.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalFull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Loss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Limit

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red

/-!
# Concrete engine for integral descent
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P4.Seed.Engine

open _root_.CategoryTheory CategoryTheory P3.Vol Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter
open scoped Topology

variable {P : Probe} [P.Saturated] (W : Lat P) (X : Raw W.A)

abbrev rat := Raw.baseChange W.toΛ
abbrev Q := (rat W).obj X
def onEnd {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (Z : C) : End Z →+* End (F.obj Z) where
  toAddMonoidHom := F.mapAddHom
  map_one' := F.map_id _
  map_mul' _ _ := F.map_comp _ _

def j : End X →+* End (Q W X) := onEnd (rat W) X

variable (hw : W.dim = 1)


lemma j_inj : Function.Injective (j W X) :=
  by
    let F := rat W ⋙ W.eval
    have eq : F = W.evalA := W.eval_baseChange
    have : F.Faithful := by rw [eq]; infer_instance
    exact fun _ _ h => F.map_injective (congrArg (W.eval.map ·) h)

lemma mem_iff (x : End (Q W X)) :
    x ∈ (j W X).range ↔ (W.eval.map x).Integral := by
  let F := rat W ⋙ W.eval
  have eq : F = W.evalA := W.eval_baseChange
  have range : ∀ p : F.obj X ⟶ F.obj X, (∃ y, F.map y = p) ↔ p.IsTame ∧ p.Integral := by
    rw [eq]
    exact W.evalA_range_iff
  have g := range (W.eval.map x)
  constructor
  · rintro ⟨y,rfl⟩
    exact (g.mp ⟨y, rfl⟩).2
  · intro h
    obtain ⟨y,e⟩ := g.mpr
      ⟨W.isTame_eval _, h⟩
    exact ⟨y, W.eval.map_injective e⟩

lemma smul_eval (q : ℚ) (x : End (Q W X)) :
    W.eval.map (q • x : End (Q W X)) = q • W.eval.map x :=
  map_rat_smul W.eval.mapAddHom q x

private lemma bound {Y : Lat P} {f : Y ⟶ Y} (hf : f.Integral) (n : ℕ) (hn : 0 < n) :
    ((n:ℚ)⁻¹ • f).denom.toReal ≤ Real.log n * f.rank := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [mul_comm]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg f.rank_nonneg (Real.log_nonneg hn')) ?_
  simpa only [hf.denom_eq_zero, zero_add] using f.denom_inv_smul_le n hn

def plastic (hw : W.dim = 1) : Plastic (j W X) where
  r x := (W.logRank hw).raw x
  add x y := (W.logRank hw).raw_add_le x y
  mul_left x y := (W.logRank hw).raw_comp_le_right y x
  mul_right x y := (W.logRank hw).raw_comp_le_left y x
  nonneg x := (W.logRank hw).raw_nonneg x
  faithful h := ((W.logRank hw).raw_eq_zero_iff _).mp
    (le_antisymm h ((W.logRank hw).raw_nonneg _))
  D x := (W.eval.map x).denom.toReal
  dadd x y := by
    have e : W.eval.map (x+y : End _) = W.eval.map x + W.eval.map y := W.eval.map_add
    rw [e, ← ENNReal.toReal_add (Lat.Hom.denom_ne_top _) (Lat.Hom.denom_ne_top _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨Lat.Hom.denom_ne_top _, Lat.Hom.denom_ne_top _⟩) (Lat.denom_add ..)
  dz z x := by
    have e : W.eval.map (z • x : End _) = z • W.eval.map x :=
      map_zsmul W.eval.mapAddHom z x
    rw [e]
    exact ENNReal.toReal_mono (Lat.Hom.denom_ne_top _) (Lat.denom_zsmul ..)
  integral x := by
    rw [mem_iff, Lat.Hom.integral_iff_denom, ← ENNReal.toReal_zero,
      ENNReal.toReal_le_toReal (Lat.Hom.denom_ne_top _) ENNReal.zero_ne_top,
      nonpos_iff_eq_zero]
  bound {n} hn {x} hx := by
    have e : (W.logRank hw).raw x = (W.eval.map x).rank := Lat.rankOf_matrix ..
    rw [e, smul_eval]
    exact bound ((mem_iff W X x).mp hx) n hn

variable {I : Type}

abbrev com (S : Subring W.Λ) : Subring W.A := S.comap W.toΛ

lemma tidy_iff {X : I → Raw W.A} (S : I → Subring W.Λ) {b : Budget I}
    (x : ∀ i, End (X i)) :
    W.plot.Tidy b S (fun i => j W (X i) (x i)) ↔
      W.plotA.Tidy b (fun i => com W (S i)) x :=
  ⟨fun h => ⟨⟨h.tgt,h.src,h.good.tame⟩,h.over⟩,
   fun h => ⟨⟨h.tgt,h.src,h.good.tame⟩,h.over⟩⟩

lemma clean {X : I → Raw W.A} {S : I → Subring W.Λ} {b : Budget I}
    (hx : W.plotA.Clean b (fun i => com W (S i)) X) :
    W.plot.Clean b S (fun i => Q W (X i)) :=
  ((tidy_iff W S (fun i => (1 : End (X i)))).mpr hx).congr fun i => map_one (j W (X i))

section

variable {R : Type*} [Ring R] (L : Plot R) (u : I → ℝ)
    (S : I → Subring R) {Y : I → Raw R}

abbrev Seq (x : ∀ i, ℕ → End (Y i)) : Prop :=
  L.Tidy (.basic (rampFn u)) (fun t => S t.1) (fun t => x t.1 t.2)

lemma poly_ramp : Poly (rampFn u) (fun t => u t.1) := by
  apply (Poly.refl _).of_le
  intro t
  apply le_trans _ (le_abs_self _)
  unfold rampFn ramp
  linarith [Nat.cast_nonneg (α := ℝ) t.2]

variable {L u S}

lemma fromSeq {x : ∀ i, End (Y i)} (hx : Seq L u S (fun i _ => x i)) :
    L.Tidy (.basic u) S x :=
  hx.reindex (fun i => (i,0)) (.of_same_scale
    (((Poly.const u 1).add (Poly.refl _).abs).add (Poly.const u ((0:ℕ):ℝ))) rfl)

lemma constSeq {x : ∀ i, End (Y i)} (hx : L.Tidy (.basic u) S x) :
    Seq L u S (fun i _ => x i) :=
  hx.reindex Prod.fst (.of_same_scale (poly_ramp u) rfl)

private lemma shorter {x : ∀ i, ℕ → End (Y i)} (hx : Seq L u S x)
    {J : Type} (r : J → I × ℕ) {z : ∀ j, End (Y (r j).1)}
    (h : ∀ j, ∃ k ≤ (r j).2, z j = x (r j).1 k) :
    L.Tidy ((.basic (rampFn u) : Budget _).comp r) (fun j => S (r j).1) z := by
  choose k hk e using h
  refine (hx.reindex (c := (Budget.basic (rampFn u)).comp r) (fun j => ((r j).1,k j)) (.of_same_scale ?_ rfl)).congr
    fun j => (e j).symm
  apply (Poly.refl _).of_le
  exact fun j => (abs_of_nonneg (ramp_nn u (r j).1 (k j))).le.trans
    ((ramp_mono u _ (hk j)).trans (le_abs_self _))

lemma word (hy : L.Clean (.basic u) S Y) {x y z : ∀ i, ℕ → End (Y i)}
    {k : I → ℕ → ℕ} (hx : Seq L u S x) (hy' : Seq L u S y) (hk : NP u k)
    (hz : ∀ i n, Cost (gens (x i) (y i) n) (z i n) (k i n)) :
    Seq L u S z := by
  have h1 : Seq L u S (fun i _ => (1 : End (Y i))) := constSeq hy
  refine Plot.Tidy.word h1 (fun t => hz t.1 t.2) hk ?_
  intro J r g hg
  apply Plot.Tidy.cases (fun j => g j = -1)
  · exact ((h1.pull r).neg.pull Subtype.val).congr fun j => j.2.symm
  · apply Plot.Tidy.cases (fun j => ∃ k ≤ (r j.1).2, g j.1 = x (r j.1).1 k)
    · exact shorter hx (r ∘ Subtype.val ∘ Subtype.val) fun j => j.2
    · exact shorter hy' (r ∘ Subtype.val ∘ Subtype.val) fun j =>
        Or.resolve_left (Or.resolve_left (hg _) j.1.2) j.2

lemma complete {r : Rank R} (hc : Complete L r) (hs : ∀ i, r.Closed ↑(S i))
    {x : ∀ i, ℕ → End (Y i)} (hx : Seq L u S x)
    (h : ∀ i n, r.raw (x i (n+1) - x i n) ≤ Real.exp (-(n:ℝ))) :
    ∃ y : ∀ i, End (Y i), Seq L u S (fun i _ => y i) ∧
      ∀ i, Tendsto (fun n => r.raw (y i - x i n)) atTop (𝓝 0) := by
  have le : (Budget.basic (rampFn u)).Le (Budget.basic u).bump :=
    .of_same_scale
      (((Poly.const _ 1).add (Poly.refl _)).of_le (fun t =>
        le_of_eq (congrArg abs (add_assoc 1 |u t.1| (t.2:ℝ))))) rfl
  obtain ⟨y,hg,ht⟩ := hc.raw (X := Y) (Y := Y) (b := .basic u)
      (fun t => x t.1 t.2) (hx.mono le).good (by
        intro i n
        change _ ≤ Real.exp (-scale 0 * _)
        rw [scale_zero, neg_one_mul]
        exact h i n)
  refine ⟨y, constSeq ⟨hg, fun i => (ht i).over (hs i) (fun n => hx.over (i,n))⟩, ?_⟩
  intro i
  exact Tendsto.congr (fun n => r.raw_sub_comm (x i n) (y i)) (ht i)

end

lemma part_j (q : ℚ) (x : End X) :
    (plastic W X hw).D (q • j W X x) = (q • W.evalA.map x).denom.toReal := by
  rw [← W.eval_baseChange]
  exact congrArg (fun f => (Lat.Hom.denom f).toReal) (smul_eval W X q (j W X x))

lemma rank_j (x : End X) :
    (W.logRank hw).raw (j W X x) = (W.logRankA hw).raw x :=
  W.logRank_toΛ hw x.matrix

abbrev half (v : ℝ) : ℚ := (((2:ℕ)^deep v : ℕ) : ℚ)⁻¹

lemma loss (hw' : W.IsControlled)
    {u : I → ℝ} {X : I → Raw W.A} {S : I → Subring W.Λ}
    (hx : W.plotA.Clean (.basic u) (fun i => com W (S i)) X)
    {x : ∀ i, ℕ → End (Q W (X i))} (ht : Seq W.plot u S x)
    (hint : ∀ i n, x i n ∈ (j W (X i)).range) :
    ∀ᶠ n in atTop, ∀ i, (W.logRank hw).raw (x i n) ≤
      (plastic W (X i) hw).D (half (ramp u i n) • x i n) +
        3 * Real.exp (-ramp u i n) := by
  choose y eq using hint
  have yseq : Seq W.plotA u (fun i => com W (S i)) y :=
    (tidy_iff W _ _).mp (ht.congr fun t => (eq t.1 t.2).symm)
  have xseq : Seq W.plotA u (fun i => com W (S i)) (fun i _ => (1 : End (X i))) :=
    constSeq hx
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨v,hv⟩ := eventually_atTop.mp (W.eventually_plotA_loss hw hw'
    (f := fun t : I × ℕ => (y t.1 t.2 : X t.1 ⟶ X t.1))
    xseq.good xseq.good yseq.good hc zero_lt_one)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop v)]
    with n hn i
  rw [← eq, part_j, rank_j]
  refine (hv _ (hn.trans (n_le_ramp u i n)) (i,n)
    (abs_of_nonneg (ramp_nn u i n)).le _ (pow_pos (by decide : 0 < 2) _) ?_).1
  rw [one_mul, Nat.cast_pow, Real.log_pow, mul_comm]
  norm_num
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hc.le

private lemma continuity {Y : Lat P} {f : ℕ → (Y ⟶ Y)}
    {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (hf : Lat.Tame v f) (C : ℝ)
    (h : ∀ᶠ n in atTop, (f n).rank ≤ C * Real.exp (-v n)) :
    Tendsto (fun n => (f n).denom.toReal) atTop (𝓝 0) := by
  simpa only [ENNReal.toReal_zero] using!
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hf.denom.denom_limit hv h)

lemma den {u : I → ℝ} {X : I → Raw W.A} {S : I → Subring W.Λ}
    {x : ∀ i, ℕ → End (Q W (X i))} (ht : Seq W.plot u S x)
    (i : I) (C : ℝ) (h : ∀ᶠ n in atTop,
      (W.logRank hw).raw (x i n) ≤ C * Real.exp (-ramp u i n)) :
    Tendsto (fun n => (plastic W (X i) hw).D (x i n)) atTop (𝓝 0) := by
  refine continuity (f := fun n => W.eval.map (x i n)) (ramp_top u i)
    (Lat.tame_evalRaw (ht.pull (Prod.mk i)).good) C ?_
  exact h.mono fun n hn =>
    (Lat.rankOf_matrix W.act hw W.act_injective (x i n)).ge.trans hn

open SharedCat

variable (C : Type*) [Category* C] [Abelian C] [LengthInf C]
    {Y : I → Raw W.A} {u : I → ℝ}

structure Stage (Y : I → Raw W.A) (u : I → ℝ) where
  hd : W.dim = 1
  controlled : W.IsControlled
  complete : Complete W.plot (W.logRank hd)
  S : I → Subring W.Λ
  closed : ∀ i, (W.logRank hd).Closed ↑(S i)
  scalars : ∀ i q, algebraMap ℚ W.Λ q ∈ S i
  clean : W.plotA.Clean (.basic u) (fun i => com W (S i)) Y
  flag : ∀ i, Flag (End (Y i))
  Z : I → Nat.Primes → ℕ → C
  read : ∀ i p m, Reading (j W (Y i)) (Z i p m)
  formula : ∀ i, (plastic W (Y i) hd).Formula (read i)

variable {W C} (s : Stage W C Y u) (d : ℕ+)

def flagQ (i : I) : Flag (End (Q W (Y i))) :=
  ⟨j W (Y i) (s.flag i).k, j W (Y i) (s.flag i).u⟩

def lab (i : I) : Lab (End (Q W (Y i))) :=
  (plastic W (Y i) s.hd).lab d (s.read i) (s.formula i) (flagQ s i)

def family : Family (lab s d) u where
  d := d
  base _ := rfl
  Good := Seq W.plot u s.S
  reindex {x a} hx ha := hx.reindex (c := .basic (rampFn u)) (fun t : I × ℕ => (t.1, a t.1 t.2))
    (.of_same_scale ha.ramp_comp rfl)
  nsmul hx ha := hx.nsmul (Moderate.scaled ha _)
  word := word (clean W s.clean)
  complete := complete s.complete s.closed
  den_small hx i C h _ hD := by
    cases Set.mem_singleton_iff.mp hD
    exact den W s.hd hx i C h
  loss {x} hx hi := by
    filter_upwards [loss W s.hd s.controlled s.clean hx hi] with n hn i
    let m := deep (ramp u i n)
    obtain ⟨a,eq⟩ := hi i n
    have e := (s.read i atTwo m).rho d a |>.trans (s.formula i atTwo m a)
    rw [eq] at e
    exact (hn i).trans_eq (congrArg (· + _) e.symm)

end BSD.P4.Seed.Engine
end

/-!
# Running integral descent

All statements here take place in the integral category, so callers
don't have to manage denominator bookkeeping.
-/

@[expose] public noncomputable section
namespace BSD.P4.Seed.Engine.Stage

open _root_.CategoryTheory CategoryTheory P3.Vol Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat

variable {P : Probe} [P.Saturated] {W : Lat P} {I : Type}
    {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    {Y : I → Raw W.A} {u : I → ℝ} (s : Stage W C Y u)

abbrev T (i : I) := com W (s.S i)

structure Solution where
  x : ∀ i, End (Y i)
  tidy : W.plotA.Tidy (.basic u) s.T x
  flag : ∀ i, (s.flag i).Holds (x i) 1
  exact : ∀ i p m, Projects (s.read i p m).V ((s.read i p m).see (x i))


structure Local (B : Set Nat.Primes) where
  x : ∀ i, ℕ → End (Y i)
  tidy : Seq W.plotA u s.T x
  flag : ∀ i n, (s.flag i).Holds (x i n) 1
  exact : ∀ i n, ∀ p ∈ B, ∀ m ≤ n,
    Projects (s.read i p m).V ((s.read i p m).see (x i n))

/-- Trial at scale `ramp` in the integral ring. -/
structure Try (d : ℕ+) where
  x : ∀ i, ℕ → End (Y i)
  tidy : Seq W.plotA u s.T x
  pow : I → ℕ → ℕ
  poly : NP u pow
  flag : ∀ i n, (s.flag i).Holds (x i n) ((d.val ^ pow i n) • 1)
  error : ∀ i n p m, Ask (ramp u i n) p m →
    let R := s.read i p m
    (erk (R.see (x i n) ≫ R.V.proj)).toReal ≤ Real.exp (-ramp u i n) ∧
    (erk (R.V.arrow ≫ R.see (x i n - (d.val ^ pow i n) • 1))).toReal ≤
      Real.exp (-ramp u i n)

private lemma smul_pow {X : I → Raw W.Λ} {S : I → Subring W.Λ}
    (hs : ∀ i q, algebraMap ℚ W.Λ q ∈ S i)
    {x : ∀ i, End (X i)} (hx : W.plot.Tidy (.basic u) S x)
    {a : I → ℕ} (ha : Poly u (fun i => a i)) (q : ℚ) :
    W.plot.Tidy (.basic u) S (fun i => q ^ a i • x i) := by
  let c := algebraMap ℚ W.Λ
  have ht : W.plot.Tame (.basic u) (fun i => c (q ^ a i)) := by
    refine (W.plot.prod (b := .basic u) (fun (i : I) (_ : Fin (a i)) => c q)
      ha (W.plot_tame_const _ _)).congr fun i => ?_
    rw [map_pow, List.ofFn_const, List.prod_replicate]
  constructor
  · refine Plot.Good.test hx.tgt hx.src (fun r v w => ?_)
    exact ((ht.comp r).mul (hx.good.entry_reindex r .rfl v w)).congr
      fun _ => (Algebra.smul_def _ _).symm
  · intro i v w
    change (q ^ a i) • (x i).matrix v w ∈ S i
    rw [Algebra.smul_def]
    exact mul_mem (hs ..) (hx.over ..)

private lemma flag_map {i : I} {x y : End (Y i)} (h : (s.flag i).Holds x y) :
    (flagQ s i).Holds (j W (Y i) x) (j W (Y i) y) := by
  rcases h with ⟨h,h'⟩
  constructor
  · change j W _ (s.flag i).k * _ = j W _ (s.flag i).k * _
    rw [← map_mul, ← map_mul, h]
  · change _ * j W _ (s.flag i).u = _
    rw [← map_mul, h', map_zero]

private lemma flag_one {i : I} (x : End (Y i)) :
    (flagQ s i).Holds (j W (Y i) x) 1 ↔ (s.flag i).Holds x 1 := by
  rw [← (j W (Y i)).map_one]
  refine ⟨fun h => ⟨j_inj W _ ?_, j_inj W _ ?_⟩, flag_map s⟩
  · rw [map_mul, map_mul]; exact h.head
  · rw [map_mul, map_zero]; exact h.tail

private lemma seq {x : ∀ i, ℕ → End (Y i)} (h : Seq W.plotA u s.T x) :
    Seq W.plot u s.S (fun i n => j W (Y i) (x i n)) :=
  (tidy_iff W _ _).mpr h

private lemma localize (d : ℕ+) {B : Set Nat.Primes} (l : s.Local B) :
    (family s d).Ready B :=
  ⟨(fun i n => j W (Y i) (l.x i n)), seq s l.tidy, fun _ _ => ⟨_,rfl⟩, fun i n => (flag_one s _).mpr (l.flag i n),
    fun i n p hp m hm => ((s.read i p m).pass_iff ..).mpr (l.exact i n p hp m hm)⟩

private lemma flag_div {R : Type*} [Ring R] [Algebra ℚ R]
    (f : Flag R) {x : R} {d : ℕ} (hd : 0 < d) (a : ℕ)
    (h : f.Holds x (d^a • 1)) : f.Holds ((d:ℚ)⁻¹ ^ a • x) 1 := by
  constructor
  · rw [mul_smul_comm, h.head, ← mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ,
      Nat.cast_pow, inv_pow, inv_smul_smul₀ (by positivity)]
  · rw [smul_mul_assoc, h.tail, smul_zero]

theorem run (d : ℕ+) (t : s.Try d)
    (empty : s.Local ∅) (recover : ∀ p ∈ bad d, Nonempty (s.Local {p})) :
    Nonempty s.Solution := by
  let x i n := (d.val:ℚ)⁻¹ ^ t.pow i n • j W (Y i) (t.x i n)
  have hx : Seq W.plot u s.S x := smul_pow (fun _ => s.scalars _) (seq s t.tidy) t.poly _
  have e i n : (chart (j W (Y i)) d).dil (t.pow i n) (x i n) = j W (Y i) (t.x i n) := by
    unfold x
    rw [Chart.dil_nat, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, inv_pow]
    have : ((d.val:ℚ) ^ t.pow i n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr d.2.ne')
    exact smul_inv_smul₀ this _
  let trial (i : I) : Trial (lab s d i) (ramp u i) :=
    { x := x i
      b := t.pow i
      clears n := ⟨_, (e i n).symm⟩
      flag n := by
        have h := flag_map s (t.flag i n)
        rw [map_nsmul, map_one] at h
        exact flag_div _ d.2 _ h
      pass {n p m} h := by
        obtain ⟨l,r⟩ := t.error i n p m h
        exact (s.read i p m).pass_scaled d _ (e i n) l r }
  obtain ⟨y,hy,o⟩ := (family s d).descend_local trial t.poly hx
    (localize s d empty) (fun p hp => localize s d (recover p hp).some)
  choose z eq using (fun i => (show y i ∈ (j W (Y i)).range from (o i).1))
  refine ⟨⟨z, (tidy_iff W _ _).mp ?_, fun i => (flag_one s _).mp ?_,
    fun i p m => ((s.read i p m).pass_iff d _).mp ?_⟩⟩
  · have ht : W.plot.Tidy (.basic u) s.S y := fromSeq hy
    exact ht.congr fun i => (eq i).symm
  · rw [eq]
    exact (o i).2.1
  · rw [eq]
    exact (o i).2.2 p m

end BSD.P4.Seed.Engine.Stage

end
end OAI.NumberTheory.BirchSwinnertonDyer
