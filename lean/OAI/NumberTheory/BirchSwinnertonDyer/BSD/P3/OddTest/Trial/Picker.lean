module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Prefix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Firm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc

/-!
# Three choices of arcs, and the dyadic estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open Raw Recovery P4 _root_.CategoryTheory CategoryTheory

variable {C : Context}


namespace Trial

open SharedCat CategoryTheory Limits Common Real
open scoped ENNReal

variable (T : Trial C) (v : Place ℚ)

/-! ## Finite-place propagation (trivial action) -/

private lemma turn {a b : T.Arc} (h : a ≤ b) :
    (Route.refl (T.atlas.L T.half v)).turn b.val.face a.val.root b.val.root =
      fun _ => 𝟙 _ := by
  funext x
  rw [rational.laur_turn T.half v (h.1 a.val.root_mem) b.val.root_mem]
  ext y
  change (muRep ℚ 2).ρ (x b.val.root * (x a.val.root)⁻¹) y = y
  apply muRep.ext
  rw [muRep.val_ρ]
  rcases sq_eq_one_iff.mp (muRep.pow_val y) with e|e <;> simp [e]

open Wide

lemma half_map {a b : T.Arc} (h : a ≤ b) :
    T.moveL T.half v h = onL v (T.D.shift T.D a.val b.val T.half.ab) := by
  refine ((T.atlas.L T.half v).system_map rfl T.D (T.chart a v) (T.chart b v) _).trans ?_
  rw [turn T v h, Sheet.act_const, CategoryTheory.Functor.map_id, Category.comp_id]
  exact move_app ..

variable {U : Actual C} {ε : ℝ}

lemma propagate (e : T.E) (q : T.S) {x : T.Pencil T.half (T.fin q) U}
    (cheap : T.Cheap e.u ε) (deep : e.Deep T.D) (pos : 0 ≤ ε)
    (reg : At _ 0 (T.diff T.half (T.fin q) x e))
    {s : ℝ} (hs : 0 ≤ s) (b : At _ (-s) (x e.lf)) :
    At _ (-(ε * (s+1))) (x e.rt) := by
  apply (T.root_reflect _ _ deep _).mp
  rw [← sub_add_cancel (_ ≫ _) (x e.lf ≫ T.moveL T.half _ e.le_lf)]
  refine (reg.weaken (neg_nonpos.mpr (by positivity))).add ?_
  rw [T.half_map]
  refine b.map ?_
  apply (Pass.fits ⟨le_rfl,e.le_lf,T.vx_valid _,e.a.valid⟩ _ _).allows
  rw [Toll.edge, Stars.Aster.shiftFee_move e.move, neg_neg]
  exact neg_le_neg (cheap q s hs)


/-! ## Three families -/

open Filter

abbrev count := T.J.card

/-- Picks the three sets of arcs; `Round` includes the amplifiers. -/
structure Picks (t : T.Starter) (ε : ℝ) extends T.Round where
  firm : T.Firm list
  shrink : T.I → T.E
  inside : ∀ i, shrink i ∈ list
  root : ∀ i, (shrink i).rt = i
  deep : ∀ i, (shrink i).Deep T.D
  cheap : ∀ i, T.Cheap (shrink i).u ε
  small : ∑ i, elen (T.Obstruction t (shrink i)) < ENNReal.ofReal (ε * T.D.volume)

lemma amplifier (i : T.I) : ∃ e : T.E, e.rt = i ∧ e.Good ∧ T.Fast e := by
  obtain ⟨j,w,hw,h,r⟩ := T.roll i
  obtain ⟨e,rt,_,g,d,_,shift⟩ := r (3-w.lo) _ (Road.cap_self _)
  refine ⟨e,rt,g,d,?_⟩
  rw [shift,lo_shift hw h,add_sub_cancel]
  linarith [add_one_le_exp 3]

variable (t : T.Starter)

lemma picks (pos : 0 < ε) : Nonempty (T.Picks t ε) := by
  classical
  obtain ⟨s,good,firm⟩ := T.firm
  choose f rt fg fast using T.amplifier
  let δ := ε * T.D.volume / (T.count+1)
  have cost := mul_pos pos T.D.volume_pos
  have ok : 0 < δ := by unfold δ; positivity
  have one (i : T.I) : ∃ e : T.E, e.rt = i ∧ e.Good ∧ e.Deep T.D ∧ T.Cheap e.u ε ∧
      elen (T.Obstruction t e) ≤ ENNReal.ofReal δ := by
    obtain ⟨j,w,hw,h,r⟩ := T.roll i
    obtain ⟨x,a,b⟩ := ((T.vanishing t hw ok).and (T.eventually_cheap hw h pos)).exists
    obtain ⟨e,root,_,g,d,c,u⟩ := r x _ (height_fee hw x)
    exact ⟨e,root,g,d,u.symm ▸ b,a e c u⟩
  choose g root gg deep cheap small using one
  refine ⟨⟨⟨s ∪ Finset.univ.image f ∪ Finset.univ.image g, ?_,
    fun i => ⟨_,?_,rt i,fast i⟩⟩,?_,g,?_,root,deep,cheap,?_⟩⟩
  · intro e he
    simp only [Finset.mem_union, Finset.mem_image] at he
    rcases he with (h|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
    · exact good e h
    · exact fg i
    · exact gg i
  · simp
  · exact fun _ _ x h => firm _ _ x (fun e he => h e (by simp [he]))
  · simp
  · refine (Finset.sum_le_sum fun i _ => small i).trans_lt ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff cost]
    calc
      _ < (T.count + 1) * δ := mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) ok
      _ = _ := mul_div_cancel₀ _ (by positivity)

/-! ## Iteration -/

private lemma shrink_iterate (pos : 0 < ε) (low : ε < 1/4)
    (P : ℝ → Prop) (step : ∀ x, 0 ≤ x → P x → P (ε * (x+1)))
    {s} (hs : 0 ≤ s) (start : P s) :
    ∃ r, r ≤ 2*ε ∧ P r := by
  let a := ε / (1-ε)
  have p : 0 < 1-ε := by linarith
  have lt : a < 2*ε := (div_lt_iff₀ p).mpr (by nlinarith)
  let y (n : ℕ) := a + ε^n * (s-a)
  have loop (n) : 0 ≤ y n ∧ P (y n) := by
    induction n with
    | zero => simp [y,hs,start]
    | succ n ih =>
      have z := div_mul_cancel₀ ε p.ne'
      change a * _ = _ at z
      have : y (n+1) = ε * (y n + 1) := by
        unfold y; rw [pow_succ]; linear_combination z
      rw [this]
      exact ⟨mul_nonneg pos.le (add_nonneg ih.1 zero_le_one), step _ ih.1 ih.2⟩
  have l := ((tendsto_pow_atTop_nhds_zero_of_lt_one pos.le
    (by linarith)).mul_const (s-a)).const_add a
  rw [zero_mul,add_zero] at l
  obtain ⟨n,h⟩ := (l.eventually (ge_mem_nhds lt)).exists
  exact ⟨_,h,(loop n).2⟩

namespace Picks

variable {T t} (R : T.Picks t ε)


lemma tighten (pos : 0 < ε) (low : ε < 1/4)
    (y : T.Note T.half U)
    (reg : ∀ i, T.Bound (R.shrink i).a 0 (T.diffG T.half y (R.shrink i)))
    (i : T.I) :
    T.Bound (T.pt i) (2*ε) (y i) := by
  intro q
  apply T.exhaust _ _ _ (T.writeN T.half (T.fin q) y)
  intro V p s hs start
  let x : T.Pencil T.half (T.fin q) V := fun j => p ≫ T.writeN T.half (T.fin q) y j
  let P (d) := ∀ j, At _ (-d) (x j)
  have step : ∀ d, 0 ≤ d → P d → P (ε * (d+1)) := by
    intro d hd b j
    rw [← R.root j]
    apply T.propagate _ q (R.cheap j) (R.deep j) pos.le _ hd (b _)
    have h := (reg j q).pre p
    rwa [neg_zero,diff_loc,diff_pre] at h
  obtain ⟨d,le,b⟩ := shrink_iterate pos low P step hs start
  exact (b i).weaken (neg_le_neg le)

/-! ## The successive tests -/

end Picks

abbrev Last (ε : ℝ) := ⨁ fun i => T.Tab (T.pt i) (2*ε)

lemma detects_cut {x : T.Pencil T.half arch U} (d : T.Detects T.half arch x)
    {V : Actual C} (p : V ⟶ U) [Mono p] :
    T.Detects T.half arch (fun i => p ≫ x i) := by
  intro Z f g eq
  exact (cancel_mono p).mp (d _ _ (fun i => by simpa only [Category.assoc] using eq i))

lemma terminal_le (y : T.Note T.half U)
    (d : T.Detects T.half arch (T.writeN T.half arch y))
    (n : T.Near T.half arch (T.writeN T.half arch y))
    (b : ∀ i, T.Bound (T.pt i) (2*ε) (y i)) :
    elen U ≤ elen (T.Last ε) := by
  choose test k using fun i => T.test_tab _ _ _ (b i)
  have mono : Mono (biproduct.lift test) := by
    apply Preadditive.mono_of_cancel_zero
    intro V f h
    have zero : (fun i => f ≫ y i) = 0 := by
      apply T.unique T.half
      intro w hw i
      rcases T.cases_place w hw with rfl|⟨q,rfl⟩
      · rw [writeN,Category.assoc]
        exact (n i).pre _
      · rw [T.level_zero (T.fin_ne q), ← neg_zero]
        exact k i f (lift_zero h i) q
    apply d
    intro i
    rw [zero_comp, writeN, ← Category.assoc,
      show f ≫ y i = 0 from congrFun zero i, zero_comp]
  exact elen_le_of_mono (biproduct.lift test)


namespace Picks
variable {T t} (R : T.Picks t ε)

abbrev Second := ⨁ fun i => T.Obstruction t (R.shrink i)

lemma filled_le (pos : 0 < ε) (low : ε < 1/4)
    (x : T.Pencil T.half arch U) (hx : (T.baseCase t).Voyage R.toRound x)
    (d : T.Detects T.half arch x) (fill : T.Filled T.half arch x) :
    elen U ≤ elen R.Second + elen (T.Last ε) := by
  have hb := ((T.baseCase t).voyage_iff R.toRound x).mp hx
  choose j trace using fun i => hb.2 ⟨_,R.inside i⟩
  choose test k using fun i => T.test t (R.shrink i)
  let map : U ⟶ R.Second := biproduct.lift fun i => j i ≫ test i
  let p := kernel.ι map
  rw [add_comm]
  refine (elen_le_of_exact (ShortComplex.exact_kernel map)).trans (add_le_add ?_ le_rfl)
  obtain ⟨y₀,rfl⟩ := fill
  let y : T.Note T.half (kernel map) := fun i => p ≫ y₀ i
  have eq : T.writeN T.half arch y = fun i => p ≫ T.writeN T.half arch y₀ i :=
    funext fun i => Category.assoc ..
  refine T.terminal_le y (eq.symm ▸ T.detects_cut d p) (eq.symm ▸ (hx.pre p).near)
    (R.tighten pos low y ?_)
  intro i
  have same : T.diffG T.half y (R.shrink i) =
      (p ≫ j i) ≫ (T.baseCase t).admit (R.shrink i) := by
    rw [← cancel_mono (T.loc T.half _ arch), diff_loc, eq, ← diff_pre,
      ← trace i,Category.assoc,Category.assoc]
  rw [same]
  apply k
  rw [Category.assoc]
  exact lift_zero (kernel.condition map) i


lemma dyadic (pos : 0 < ε) (low : ε < 1/4) (ok : T.Success) :
    (T.baseCase t).size R.toRound ≤ T.coins T.half + (elen R.Second + elen (T.Last ε)) := by
  apply Measure.size_le
  intro U x hx d
  have a : plen (T.ArchGroup T.half) = _ := ok.arch
  have fin : FinLen (T.ArchGroup T.half) := by
    rw [FinLen,a]
    exact ENNReal.ofReal_ne_top
  have recs : ∀ e, T.Reconciled x e := R.firm _ _ x (by
    intro e he
    obtain ⟨z,-,h⟩ := hx.edge e he
    exact ⟨z,h⟩)
  obtain ⟨H,s,len,fill⟩ := T.metered fin x recs
  refine (elen_le_of_exact (ShortComplex.exact_kernel s)).trans ?_
  rw [add_comm]
  exact add_le_add (len.trans a).le (R.filled_le pos low _ (hx.pre _) (T.detects_cut d _) fill)

end Picks

/-- Surcharge including *all* prefix tests. We keep the volume factor
(before normalizing), even though it's one at this base sheet. -/
def overhead := T.D.volume + T.count * (T.reserve * 2 / C.R.b)

lemma estimate (pos : 0 < ε) (low : ε < 1/4) (ok : T.Success) :
    ∃ R : T.Round, (T.baseCase t).size R <
      T.coins T.half + ENNReal.ofReal (ε * T.overhead) := by
  obtain ⟨R⟩ := T.picks t pos
  refine ⟨_,(R.dyadic pos low ok).trans_lt
    ((ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mpr ?_)⟩
  have bill : elen (T.Last ε) =
      ENNReal.ofReal (T.count * (T.reserve * (2*ε) / C.R.b)) := by
    rw [Last,elen_biproduct]
    simp only [T.price_vertex _ _ (by positivity : 0 ≤ 2 * ε),
      Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (T.count : ℝ)), ENNReal.ofReal_natCast]
  rw [bill,Picks.Second,elen_biproduct]
  refine ((ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mpr R.small).trans_eq ?_
  have := T.reserve_nonneg
  have := C.R.b_pos
  rw [← ENNReal.ofReal_add (mul_nonneg pos.le T.D.volume_pos.le) (by positivity)]
  unfold overhead; congr 1; ring

open Topology

theorem winning (ok : T.Success) : T.Winning := by
  intro t δ hδ
  have lim : Tendsto (fun ε => ε * T.overhead) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).mul_const T.overhead
  obtain ⟨ε,cost,range⟩ := ((lim.eventually (ge_mem_nhds hδ)).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/4))).exists
  obtain ⟨R,h⟩ := T.estimate t range.1 range.2 ok
  exact ⟨R,h.trans_le (add_le_add le_rfl (ENNReal.ofReal_le_ofReal cost))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial
