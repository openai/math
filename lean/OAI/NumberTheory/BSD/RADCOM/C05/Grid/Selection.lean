module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Pass
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Extract
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Std
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Joint

/-!
# Selection in an ultraproduct

Interface (`GridSelection.Success`) for selecting successful grid samples
across pair counts. We can select each count entirely independently
(apart from fixed numerical bounds and repertoire of score tests);
this file combines the results into a **common** ultraproduct extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.GridSelection

open Filter Sheet

variable [UPTheory]
variable {T : Tower} {C : Sheet} [C.Length]

variable [C.Reg] [C.Linear KB] [C.Tensor]

/-- Successful trial at a number `n` of pairs and a test `S`. -/
structure Success (k : Kinds) (p : Pairs) (Y : PadGrid T C)
    (n : ℕ) (S : ScoreTest) (ε B : ℝ) (U : Ultrafilter ℕ)
    (W : ℕ → PadGrid T C) (g : HMat ℕ) : Prop where
  free : FreeUl U
  passes {a} : a ⊆ p.pad →
    Grid.Passes U (fun i => (W i).grid a) (k.coord (p.axes n ∪ a)) true g
  split (i) : (W i).Split (k.coord (p.axes n)) true p.pad Y
  good {a} : a ⊆ p.pad →
    (Grid.passed U (fun i => (W i).grid a) g).Good (k.coord (p.axes n ∪ a)) (p.form n) 1
  score : ε ≤ S.eval ((Grid.passed U (fun i => (W i).grid ∅) g).freeze
    (k.coord (p.axes n \ p.axes 2)).std 0) 1
  deficit (A) : (k.coord (p.axes n)).Valid false A →
    (Grid.passed U (fun i => (W i).grid ∅) g).deficit (k.coord (p.axes n)) 1
      (k.coord (p.axes n \ p.axes 1)).std A ≤ B

end OAI.NumberTheory.BSD.RADCOM.C05.GridSelection

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid.Passes

open Sheet Filter Topology

variable {T : Tower} {C : Sheet} {k : Kinds}
  {U V : Ultrafilter ℕ} {W : ℕ → Grid T C} {s : Shape k}
  {g : HMat ℕ}

variable [UPTheory] [T.Laws] [C.Length] [C.Ab] [C.Linear KB]

theorem good_pre [VolumeTheory] [FreeUl U]
    (p : Passes U W s true g) {t : ℕ → ℕ} (h : Tendsto t V U) {P : HMat ℕ}
    (good : (passed U W g).Good s P 1) :
    (passed V (W ∘ t) g).Good s P 1 where
  toIsGrid := (p.pre h).isGrid.rat
  full hf orth _ ha := (p.vol_pre h hf ha.real).trans (good.full hf orth ha)
  cofinal hm c _ ha hc ε pos := by
    obtain ⟨B, hb, cap, on, high⟩ := good.cofinal hm c ha hc ε pos
    refine ⟨B, hb, cap, on, ?_⟩
    rw [ratio, p.vol_pre h s.face_empty hb.real]
    exact high

end OAI.NumberTheory.BSD.RADCOM.C05.Grid.Passes

namespace OAI.NumberTheory.BSD.RADCOM.C05.GridSelection

open Filter Sheet

variable [UPTheory]
variable {T : Tower} {C : Sheet} [C.Length]

variable [C.Ab] [C.Linear KB] [C.Tensor]
  {k : Kinds} {p : Pairs} {pool : Set ℕ} {Y : PadGrid T C}
  {n : ℕ} {S : ScoreTest} {ε B : ℝ}


omit [UPTheory] in
theorem coord_diff (k : Kinds) {a b : Finset ℕ} (h : a ⊆ b) :
    k.coord (b \ a) + k.coord a = k.coord b := by
  rw [add_comm, ← k.coord_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

namespace Success

variable {U V : Ultrafilter ℕ} {W : ℕ → PadGrid T C} {g : HMat ℕ}
  (a : Success k p Y n S ε B U W g)
include a

theorem ground :
    Grid.Passes U (fun i => (W i).grid ∅) (k.coord (p.axes n)) true g := by
  simpa only [Finset.union_empty] using a.passes (Finset.empty_subset _)

theorem pre [T.Laws] [HMat.RegionTheory] [Grid.VolumeTheory]
    (hn : 2 ≤ n) (v : S.Balanced (k.coord (p.axes 2)))
    {t : ℕ → ℕ} (h : Tendsto t V U) :
    Success k p Y n S ε B V (W ∘ t) g where
  free := let := a.free; FreeUl.of_tendsto h
  passes ha := (a.passes ha).pre h
  split _ := a.split _
  good ha := let := a.free; (a.passes ha).good_pre h (a.good ha)
  deficit A ha := by
    let := a.free
    let s := k.coord (p.axes n \ p.axes 1)
    have hf : (k.coord (p.axes n)).IsFace s.std :=
      s.point_std.face.mono_fits (k.fits_coord Finset.sdiff_subset)
    change (Grid.passed V ((fun i => (W i).grid ∅) ∘ t) g).deficit _ _ _ _ ≤ B
    rw [Grid.deficit, a.ground.vol_pre h hf ha.real]
    exact a.deficit A ha
  score := by
    classical
    have sub := p.axes_mono hn
    let s := k.coord (p.axes n \ p.axes 2)
    have hf : (S.test.freeze s.std).Valid (k.coord (p.axes n)).Node := by
      rw [← coord_diff k sub]
      exact v.valid.freeze (fun _ hg =>
        (k.apart_coord Finset.disjoint_sdiff).symm.node_right s.point_std hg)
    have va := v.width.real.mono (k.fits_coord sub)
    have sc := a.score
    change ε ≤ S.eval ((Grid.passed V ((fun i => (W i).grid ∅) ∘ t) g).freeze s.std 0) 1
    rw [ScoreTest.eval, ResTest.len_freeze, zero_add] at sc ⊢
    rwa [a.ground.len_pre h hf va]

variable [C.Rectangle] [C.ProductLength]

private theorem split_ul (hp : p.Valid k pool) (y : Y.Tail k true p.pad) :
    (PadGrid.ul U W).Split (k.coord (p.axes n)) true p.pad (Y.map (UP.diag U C)) := by
  have d := hp.disjoint_axes_pad n
  change (PadGrid.ul U W).Split _ _ _ (PadGrid.ul U (fun _ => Y))
  refine PadGrid.Split.ul (k.apart_coord d) ?_ ?_ (.of_forall fun _ => y.split) (.of_forall a.split)
  · intro _ ha
    rw [← k.coord_union (d.mono_right ha)]
    exact (a.passes ha).fits
  intro _ _
  exact ⟨fun _ _ => UP.Fits.const .., fun _ => UP.FitsArr.const ..⟩

theorem padded (hp : p.Valid k pool) (y : Y.Tail k true p.pad) :
    ((PadGrid.ul U W).shift (-g)).Good (k.coord (p.axes n)) (p.form n)
      p.pad (Y.map (UP.diag U C)) 1 where
  toSplit := ((a.split_ul hp y).shift a.ground.valid.neg).rat
  good ha := by
    rw [← k.coord_union ((hp.disjoint_axes_pad n).mono_right ha)]
    exact a.good ha

end Success

variable [T.Laws] [HMat.RegionTheory] [Grid.VolumeTheory] [C.Rectangle] [C.ProductLength]

/-- Countwise successful trials yield grid output on a single extension. -/
theorem extract (hp : p.Valid k pool) (y : Y.Tail k true p.pad)
    {tests : Finset ScoreTest} (v : ∀ S ∈ tests, S.Balanced (k.coord (p.axes 2)))
    (pos : 0 < ε) (bound : ScoreTest → ℝ)
    (trials : ∀ n, 2 ≤ n → ∃ S ∈ tests, ∃ U W g, Success k p Y n S ε (bound S) U W g) :
    ∃ V : Ultrafilter ℕ, FreeUl V ∧ GridOutput k p (Y.map (UP.diag V C)) := by
  have often : ∃ᶠ n in atTop, ∃ S ∈ tests,
      2 ≤ n ∧ ∃ U W g, Success k p Y n S ε (bound S) U W g := by
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨S, vS, h⟩ := trials n hn
    exact ⟨S, vS, hn, h⟩
  obtain ⟨S, vS, freq⟩ := (frequently_exists_finite tests.finite_toSet).mp often
  choose n ge hn U W g ok using frequently_atTop.mp freq
  obtain ⟨V, free, lift⟩ := exists_joint_ultrafilter U
  refine ⟨V, FreeUl.of_nat free, S, v S vS, ε, pos, bound S, fun N => ?_⟩
  obtain ⟨t, ht⟩ := lift N
  have a := (ok N).pre (hn N) (v S vS) (t := t) (V := V)
    (by rw [← ht]; exact le_rfl)
  exact ⟨n N, ge N, _, a.padded hp y, a.score, a.deficit⟩

end OAI.NumberTheory.BSD.RADCOM.C05.GridSelection
