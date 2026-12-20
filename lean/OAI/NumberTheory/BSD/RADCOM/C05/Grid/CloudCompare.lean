module
public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Deficit
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Std
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Pass
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Input
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.PositiveScore
public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.API

/-!
# Comparison on the cloud

Given diagram runs as in the extraction input, take clouds
(the probability spaces of ultrafilters). This file constructs
grid samples at every point of each cloud, proving the comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Filter Topology MeasureTheory Gauss

variable {T : Tower} {C : Sheet}
variable {k : Kinds} {s : Shape k} {A : HMat ℕ}

variable {F : Face} {τ : ResTest}

theorem ResTest.Valid.kernelLaw [C.Length] [C.Tensor] [C.Rectangle] [C.ProductLength]
    {D : GridDom} (v : τ.Valid D.Node) (a : D.Valid A) :
    Grid.KernelLaw D (fun W : Grid T C => τ.len W A) where
  nonneg _ := τ.len_nonneg ..
  iso _ _ i := v.len_iso i a
  sum z w h iso := by
    have s := Grid.stack_stacked StackShape.canon z
    exact (v.len_iso ⟨s.desc w h, fun h => iso h⟩ a).symm.trans (v.len_stacked a s)
  lex _ _ _ f g h := v.len_le_add (f.resHom a) (g.resHom a)
    (fun _ hf => (h hf a).1) (fun _ hf => (h hf a).2)
  tensorLeft w := v.len_tensorLeft w a

theorem Shape.IsFace.pleasant_cap [HMat.RegionTheory] (hf : s.IsFace F) :
    Pleasant (s.cap F) := by
  obtain ⟨K, pos, le⟩ := hf.cap_growth
  apply Pleasant.of_continuous hf.continuous_cap K (s.dim-F.card) pos.le; intro B
  rw [dist_zero_right, Real.norm_of_nonneg (hf.cap_nonneg B), dist_zero_right]
  exact (le B).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _) pos.le)

theorem Shape.IsFace.pleasant_shift [HMat.RegionTheory] (hf : s.IsFace F) (A) :
    Pleasant (fun B => s.cap F (A+B)) :=
  hf.pleasant_cap.comp (by fun_prop)

variable {l : Ultrafilter ℕ} {a : Finset ℕ}

instance Cloud.free_u {D : ℕ → Deck} (K : Cloud l D) (x : K.Ω) [FreeUl l] :
    FreeUl (K.u x) :=
  FreeUl.of_tendsto (K.index_tendsto x)

namespace GridRun

variable [C.Length] [C.Linear KB] {R : GridRun T C}
  {K : Cloud l R.D} {g : K.Ω → HMat ℕ}

def draw (R : GridRun T C) (K : Cloud l R.D) (i : ℕ) : PadGrid T C :=
  R.W (K.index i) (K.draw i)

theorem Lane.step (h : R.Lane s a) (u : Filter ℕ) : R.Step s a u where
  regular i x := (h.regular i x).restrict (s.dom_le_all true)
  cuts i x := (h.cuts i x).restrict (s.dom_le_all true)
  tendsto hf ha := by simpa only [h.rk _ _ hf.face ha, sub_self, abs_zero, Deck.avg_const]
    using (tendsto_const_nhds (x := (0 : ℝ)))

variable [HMat.RegionTheory]

theorem Lane.passes (h : R.Lane s a) (lift : GridLaw.Lift K R.g g)
    (x : K.Ω) (v : s.Valid true (g x)) :
    Grid.PassesAll (K.u x) (fun i => (R.draw K i).grid a) s true (g x) where
  valid := v
  regular _ := h.regular ..
  cuts _ := h.cuts ..
  rk hf ha := by
    simp only [draw, h.rk _ _ hf ha]
    exact (hf.continuous_cap.tendsto _).comp (tendsto_const_nhds.add (lift.tendsto x))


namespace Step

variable (h : R.Step s a l) (lift : GridLaw.Lift K R.g g)
include h lift

theorem passes (x : K.Ω) (v : s.Valid true (g x)) :
    Grid.Passes (K.u x) (fun i => (R.draw K i).grid a) s true (g x) where
  valid := v
  regular _ := h.regular ..
  cuts _ := h.cuts ..
  rk {F A} hf ha := by
    obtain ⟨ge, zero⟩ := K.infinitesimal _ (h.tendsto hf ha)
    have e := ge.tends x
    rw [zero] at e
    simpa only [draw, zero_add, sub_add_cancel, Function.comp_def] using
      e.add ((hf.face.continuous_cap.tendsto _).comp ((tendsto_const_nhds (x := A)).add (lift.tendsto x)))

theorem good_rk (hf : s.Node F) (ha : s.Valid true A) :
    K.Good (fun i x => (((R.W i x).grid a).X F A).rk) := by
  simpa only [sub_add_cancel] using (K.infinitesimal _ (h.tendsto hf ha)).1.add
    (lift.good_comp (hf.face.pleasant_shift A))

theorem good_len (v : τ.Valid s.Node) (ha : s.Valid true A) :
    K.Good (fun i x => τ.len ((R.W i x).grid a) A) := by
  let := Fintype.ofFinite τ.α
  apply (Cloud.Good.sum Finset.univ (fun j _ => h.good_rk lift (v.src j) ha)).mono
  exact .of_forall fun _ _ => by rw [abs_of_nonneg (τ.len_nonneg ..)]; exact τ.len_bound ..

end Step


variable [C.Ab] [UPTheory] [FreeUl l]

def sample (R : GridRun T C) (K : Cloud l R.D) (g : K.Ω → HMat ℕ)
    (a : Finset ℕ) (x : K.Ω) : GridSample T where
  C := UP (K.u x) (fun _ => C)
  grid := Grid.passed (K.u x) (fun i => (R.draw K i).grid a) (g x)

theorem Step.transfer_len (h : R.Step s a l) (lift : GridLaw.Lift K R.g g)
    (vg : ∀ x, s.Valid true (g x))
    (v : τ.Valid s.Node) (ha : s.Valid true A) :
    Integrable (fun x => τ.len (R.sample K g a x).grid (A + g x)) K.μ ∧
    Tendsto (fun i => (R.D i).avg fun x => τ.len ((R.W i x).grid a) A) l
      (𝓝 (avg K.μ fun x => τ.len (R.sample K g a x).grid (A + g x))) :=
  ((h.good_len lift v ha).transfer (fun x => (h.passes lift x (vg x)).len_shift v ha)).2

end GridRun

/-- Comparison with a lane of all-face grids. -/
structure AllCompare {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Shape k) (μ : Measure X) (ν : Measure Y) (g : X → HMat ℕ) (h : Y → HMat ℕ)
    (L : X → GridSample T) (R : Y → GridSample T) : Prop extends GridCompare s μ ν g h L R where
  lane (x) : (L x).grid.IsAllGrid s true 1

/-- A pair of clouds for given diagram runs. -/
structure GridClouds (k : Kinds) (p : Pairs) (n : ℕ) (β : ℝ) (M : ℕ → ℝ)
    (l : Ultrafilter ℕ) (R S : GridRun T C) where
  K : Cloud l R.D
  J : Cloud l S.D
  g : K.Ω → HMat ℕ
  h : J.Ω → HMat ℕ
  lift_left : GridLaw.Lift K R.g g
  lift_right : GridLaw.Lift J S.g h
  law : GridLaw.Law k p n β M K.μ J.μ g h

namespace GridClouds

variable [C.Length] [C.Tensor] [C.Linear KB] {p : Pairs} {n : ℕ} {β : ℝ} {M : ℕ → ℝ}
  {R S : GridRun T C} {Y : PadGrid T C}
  (cl : GridClouds k p n β M l R S) (runs : GridRuns k p Y n β M l R S)

theorem nonempty [GridLaw.CloudService] (runs : GridRuns k p Y n β M l R S) :
    Nonempty (GridClouds k p n β M l R S) :=
  let ⟨_,_,_,_,l,r,z⟩ := GridLaw.CloudService.exists_cloud runs.moment
  ⟨⟨_,_,_,_,l,r,z⟩⟩

omit [C.Length] [C.Tensor] [C.Linear KB] in
theorem valid_left (x) : (k.coord (p.axes n ∪ a)).Valid true (cl.g x) :=
  (cl.law.lane.valid x).coord.mono (k.fits_coord Finset.subset_union_left)

omit [C.Length] [C.Tensor] [C.Linear KB] in
theorem valid_right (x) : (k.coord (p.axes n ∪ a)).Valid true (cl.h x) :=
  (cl.law.step.valid x).coord.mono (k.fits_coord Finset.subset_union_left)

variable [HMat.RegionTheory]
include runs

theorem passes_left (ha : a ⊆ p.pad) (x) :
    Grid.PassesAll (cl.K.u x) (fun i => (R.draw cl.K i).grid a)
      (k.coord (p.axes n ∪ a)) true (cl.g x) :=
  (runs.lane ha).passes cl.lift_left x (cl.valid_left x)

theorem passes_right (ha : a ⊆ p.pad) (x) :
    Grid.Passes (cl.J.u x) (fun i => (S.draw cl.J i).grid a)
      (k.coord (p.axes n ∪ a)) true (cl.h x) :=
  (runs.step ha).passes cl.lift_right x (cl.valid_right x)

variable [Grid.SectionsTheory] [T.Laws] [C.Ab] [C.Rectangle] [C.ProductLength]
  [UPTheory] [FreeUl l]

abbrev left (a : Finset ℕ) := R.sample cl.K cl.g a
abbrev right (a : Finset ℕ) := S.sample cl.J cl.h a

theorem compare (ha : a ⊆ p.pad) :
    AllCompare (k.coord (p.axes n ∪ a)) cl.K.μ cl.J.μ cl.g cl.h (cl.left a) (cl.right a) where
  lane x := (cl.passes_left runs ha x).isAllGrid
  left x := (cl.passes_left runs ha x).passes.isGrid
  right x := (cl.passes_right runs ha x).isGrid
  full x _ hf := (cl.passes_left runs ha x).isAllGrid.full hf
  int_left v b := ((runs.lane ha).step l |>.transfer_len cl.lift_left cl.valid_left v b).1
  int_right v b := ((runs.step ha).transfer_len cl.lift_right cl.valid_right v b).1
  le v b :=
    le_of_tendsto_of_tendsto'
      ((runs.lane ha).step l |>.transfer_len cl.lift_left cl.valid_left v b).2
      ((runs.step ha).transfer_len cl.lift_right cl.valid_right v b).2
      (fun i => runs.compare ha i _ (v.kernelLaw b))

theorem base :
    AllCompare (k.coord (p.axes n)) cl.K.μ cl.J.μ cl.g cl.h (cl.left ∅) (cl.right ∅) := by
  simpa only [Finset.union_empty] using cl.compare runs (Finset.empty_subset _)

end GridClouds

namespace GridCompare

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {g : X → HMat ℕ} {h : Y → HMat ℕ}
  {L : X → GridSample T} {R : Y → GridSample T}
  [T.Laws]

private theorem dct {u : ℕ → Y → ℝ} {v b : Y → ℝ}
    (hu : ∀ n, Integrable (u n) ν) (hb : Integrable b ν)
    (bound : ∀ n, ∀ᵐ y ∂ν, ‖u n y‖ ≤ b y)
    (lim : ∀ᵐ y ∂ν, Tendsto (fun n => u n y) atTop (𝓝 (v y))) :
    Integrable v ν ∧ Tendsto (fun n => avg ν (u n)) atTop (𝓝 (avg ν v)) := by
  have m n := (hu n).aestronglyMeasurable
  have hv : Integrable v ν := ⟨aestronglyMeasurable_of_tendsto_ae _ m lim,
    hasFiniteIntegral_of_dominated_convergence hb.hasFiniteIntegral bound lim⟩
  refine ⟨hv, ?_⟩
  simp only [avg_eq (hu _), avg_eq hv]
  exact tendsto_integral_of_dominated_convergence _ m hb bound lim


theorem dct_vol (q : Grid.VolumeTests s F) (mom : HasMom ν h)
    (v : ∀ y, s.Valid true (A + h y)) (w : ∀ y, (R y).grid.IsGrid s true 1)
    (i : ∀ {τ : ResTest}, τ.Valid s.Node →
      Integrable (fun y => τ.len (R y).grid (A + h y)) ν) :
    Integrable (fun y => (R y).grid.vol s F (A + h y)) ν ∧
    Tendsto (fun n => avg ν fun y => (q.test n).len (R y).grid (A + h y)) atTop
      (𝓝 (avg ν fun y => (R y).grid.vol s F (A + h y))) := by
  refine dct (fun n => i (q.valid n))
    (mom.integrable_comp (g := fun B => 1 * (q.M * (1 + ‖A+B‖)^q.d)) (by fun_prop))
    ?_ (.of_forall fun y => q.tendsto (w y) (v y))
  intro n
  exact .of_forall fun y => by
    rw [Real.norm_of_nonneg (ResTest.len_nonneg ..)]
    exact q.bound (w y) (v y) n

variable [Grid.VolumeTheory] [HMat.RegionTheory]

theorem deficit_bound (z : GridCompare s μ ν g h L R)
    (mg : HasMom μ g) (mh : HasMom ν h)
    (vg : ∀ x, s.Valid true (g x)) (vh : ∀ y, s.Valid true (h y))
    (hf : s.IsFace F) (ha : s.Valid true A) :
    Integrable (fun y => (R y).grid.deficit s 1 F (A + h y)) ν ∧
    avg ν (fun y => (R y).grid.deficit s 1 F (A + h y)) ≤
      avg ν (fun y => s.cap F (A + h y)) - avg μ (fun x => s.cap F (A + g x)) := by
  obtain ⟨q⟩ := Grid.VolumeTheory.exists_tests hf
  have l := dct_vol q mg (fun x => ha.add (vg x)) z.left (fun v => z.int_left v ha)
  have r := dct_vol q mh (fun y => ha.add (vh y)) z.right (fun v => z.int_right v ha)
  simp only [Grid.deficit, div_one]
  refine ⟨(mh.integrable_comp (hf.pleasant_shift A)).sub r.1, ?_⟩
  rw [avg_sub]
  apply sub_le_sub_left
  simpa only [z.full _ hf (ha.add (vg _)), one_mul] using
    le_of_tendsto_of_tendsto' l.2 r.2 (fun n => z.le (q.valid n) ha)

variable [Grid.SectionsTheory] [GridLaw.DeficitService]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {p : Pairs} {pool : Set ℕ} {n : ℕ} {β : ℝ} {M : ℕ → ℝ} {e : Finset ℕ}
  (z : GridCompare (k.coord e) μ ν g h L R)
  (hp : p.Valid k pool) (law : GridLaw.Law k p n β M μ ν g h)
  (he : p.axes n ⊆ e)
include z hp law he

theorem consequences (hf : (k.coord e).IsFace F) :
    GridLaw.Consequences k p n e F.cost β ν (fun y => (R y).grid.deficit (k.coord e) 1 F) := by
  have bound {A} := z.deficit_bound (F := F) (A := A) law.lane.hasMom law.step.hasMom
    (fun x => (law.lane.valid x).coord.mono (k.fits_coord he))
    (fun y => (law.step.valid y).coord.mono (k.fits_coord he))
  exact GridLaw.DeficitService.result law hp he {
    cost := hf.valid_cost.real.coord
    psd := hf.cost_nonneg
    nonneg := fun y _ a => (z.right y).deficit_nonneg hf a.coord
    mono := fun y _ _ a b le => (z.right y).deficit_mono hf a.coord b.coord (.of_le le)
    integrable := fun a => (bound hf a.coord).1
    bound := fun a => (bound hf a.coord).2 }

theorem full_ae : ∀ᵐ y ∂ν, ∀ F, (k.coord e).IsFace F → F.Ortho (p.form n) →
    (R y).grid.Full (k.coord e) false 1 F := by
  apply (ae_ball_iff (k.coord e).countable_face).mpr
  intro F hf
  rw [ae_all_iff]
  intro orth
  filter_upwards [(z.consequences hp law he hf).orth orth] with y hy A a
  symm; simpa [Grid.deficit, sub_eq_zero] using hy A a.real.coord

theorem good_ae : ∀ᵐ y ∂ν, (R y).grid.Good (k.coord e) (p.form n) 1 := by
  have high := (z.consequences hp law he (k.coord e).face_empty).cofinal Face.cost_empty
  filter_upwards [z.full_ae hp law he, high] with y full high
  refine ⟨(z.right y).rat, fun f => full _ f, fun _ c A ha hpos ε hε => ?_⟩
  obtain ⟨t, _, h⟩ := high c A ha.real.coord (ha.cap_empty_pos.mp hpos) ε hε
  simp only [Grid.deficit, div_one, Nat.cast_smul_eq_nsmul] at h
  let u := k.coord (k.part c e)
  let B := A + t • u.I
  have hc : 0 < (k.coord e).cap ∅ B := hpos.trans_le <|
    (k.coord e).face_empty.cap_mono (le_add_of_nonneg_right (nsmul_nonneg u.nonneg t))
  refine ⟨B, ha.add (((u.valid_self false).mono (k.fits_coord (k.part_subset c e))).nsmul t),
    hc, ?_, ?_⟩
  · simp only [B, HMat.onSet_add, add_eq_left]
    apply HMat.ext_apply
    intro i j
    apply not_ne_iff.mp
    intro hne
    obtain ⟨hi, _, ne⟩ := (HMat.onSet_ne_zero_iff (k ⁻¹' {!c}) _ i j).mp hne
    have hit := ((u.valid_self false).nsmul t).coord.on.1 ne
    have eq : c = !c := (Kinds.mem_part.mp hit).2.symm.trans hi
    simp at eq
  · change (k.coord e).cap ∅ B - _ ≤ ε * (k.coord e).cap ∅ B at h
    rw [Grid.ratio, one_mul, le_div_iff₀ hc, sub_mul, one_mul]
    exact sub_le_comm.mp h

theorem pair_cost (hn : 0 < n) :
    ∃ cost : Y → ℝ, Integrable cost ν ∧ avg ν cost ≤ β ∧
      ∀ᵐ y ∂ν, 0 ≤ cost y ∧ ∀ A, (k.coord e).Valid false A →
        (R y).grid.deficit (k.coord e) 1 (k.coord (e \ p.axes 1)).std A ≤ cost y := by
  let u := k.coord (e \ p.axes 1)
  have hf := u.point_std.face.mono_fits (k.fits_coord Finset.sdiff_subset)
  have axes : p.axes 1 = {p.axis false 0, p.axis true 0} := by
    simp [Pairs.axes, Pairs.axisSet]
  obtain ⟨cost, i, b, ae⟩ := (z.consequences hp law he hf).pair hn
    (by rw [← axes]; exact u.cost_std)
  refine ⟨cost, i, b, ?_⟩
  filter_upwards [ae] with y hy
  exact ⟨((z.right y).deficit_nonneg hf .zero).trans
    (hy 0 Shape.Valid.zero.coord), fun A va => hy A va.real.coord⟩

end GridCompare
end OAI.NumberTheory.BSD.RADCOM.C05
