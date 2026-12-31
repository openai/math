module

public import OAI.Analysis.Langlands.Age.Stencil
public import OAI.NumberTheory.Langlands.TimeGroup.LogTail
public import OAI.NumberTheory.Langlands.LieInstance
import OAI.Analysis.Langlands.Age.Tuned.TunedLie
import OAI.Analysis.Langlands.Age.Bumps
import OAI.NumberTheory.Langlands.LieAlg.LieExp

/-!
# A Lie insertion neighborhood for stencils
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Multiplicative
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {H : Type} [Group H] [TopologicalSpace H]
  {A : Type}

/-- Insert a small step between two arbitrary factors. -/
def InsertAt : Near H := fun r z y =>
  ∃ u v x : TimeGroup H, z = u*v ∧ y = u*x*v ∧ x ∈ expBox r

theorem InsertAt.pitch {r} {z y : TimeGroup H} (h : InsertAt r z y) :
    |y.1.toAdd - z.1.toAdd| ≤ r := by
  obtain ⟨u,v,x,rfl,rfl,hx⟩ := h
  simpa using hx.1

theorem insert_right {r} {x : TimeGroup H} (hx : x ∈ expBox r) (z) :
    InsertAt r z (z*x) := ⟨z,1,x,by simp,by simp,hx⟩


variable [IsCompactLie H]

theorem expBox_local {r} (hr : 0 < r) : expBox r ∈ 𝓝 (1 : TimeGroup H) := by
  have t : Tendsto (fun z : TimeGroup H => |z.1.toAdd|) (𝓝 1) (𝓝 0) := by
    simpa [ContinuousAt] using (show Continuous fun z : TimeGroup H => |z.1.toAdd| by fun_prop).continuousAt
      (x := 1)
  have l := LieAlg.tendsto_log (G := H)
  have u : Tendsto (fun z : TimeGroup H => z.2) (𝓝 1) (𝓝 1) := continuous_snd.continuousAt
  filter_upwards [t.eventually (ge_mem_nhds hr),
    u.eventually LieAlg.eventually_exp_log,
    (l.comp u).norm.eventually
      (ge_mem_nhds (by simpa using hr : ‖(0 : LieAlg H)‖ < r))] with z a b c
  exact ⟨a,_,c,b⟩

theorem insert_flows : Near.Flows (InsertAt (H := H)) where
  pitch := InsertAt.pitch
  localize z _ hr := by
    have t : Tendsto (fun y => z⁻¹ * y) (𝓝 z) (𝓝 1) := by
      simpa using tendsto_id (x := 𝓝 z) |>.const_mul z⁻¹
    filter_upwards [t.eventually (expBox_local hr)] with y hy
    simpa using insert_right hy z
  path P := by
    let Q : Multiplicative ℝ →ₜ* H := ⟨(MonoidHom.snd _ _).comp P.toMonoidHom, P.continuous.snd⟩
    obtain ⟨X,hX⟩ := LieAlg.exists_exp_smul Q
    let C := max 1 (max ‖X‖ |speed P|)
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun t x s z => ?_⟩
    have hx : P (ofAdd t) ∈ expBox (C * |t|) := by
      refine ⟨?_, _, ?_, (hX t).symm⟩
      · rw [pitch_path,abs_mul]
        exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (abs_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs,mul_comm]
        exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (abs_nonneg _)
    cases s
    · exact ⟨x,x⁻¹*z,_,by simp,by simp [shift,mul_assoc],hx⟩
    · exact ⟨z*x,x⁻¹,_,by simp,by simp [shift,mul_assoc],hx⟩

variable {G : Type} [Group G] [TopologicalSpace G] (p : G →ₜ* H)
  (tag : TimeGroup G → A)

def tagged : Near G := fun r z y =>
  InsertAt r (TimeGroup.map p z) (TimeGroup.map p y) ∧ tag z = tag y

theorem tagged_flows [IsTopologicalGroup G] [TopologicalSpace A] [DiscreteTopology A]
    (ct : Continuous tag) : (tagged p tag).Flows where
  pitch h := h.1.pitch
  localize z _ hr := by
    filter_upwards [(TimeGroup.map p).continuous.continuousAt.eventually
      (insert_flows.localize _ _ hr),
      ct.continuousAt.eventually (show ∀ᶠ x in 𝓝 (tag z), x = tag z from by simp [nhds_discrete])] with y a b
    exact ⟨a,b.symm⟩
  path P := by
    obtain ⟨C,hc,h⟩ := insert_flows.path ((TimeGroup.map p).comp P)
    refine ⟨C,hc,fun t x s z => ⟨?_,?_⟩⟩
    · specialize h t (TimeGroup.map p x) s (TimeGroup.map p z)
      cases s <;> simpa [shift] using h
    · have cs : Continuous fun t : ℝ => tag (shift P t x s z) := by
        cases s <;> simp only [shift, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
      have t := isPreconnected_univ.constant cs.continuousOn (mem_univ 0) (mem_univ t)
      cases s <;> simpa [shift] using t


variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {near : Near G} {m : ℝ}

theorem Camera.Clear.stencil {ι : Type} [Fintype ι]
    {C : Camera (TimeGroup G)} {φ : TimeGroup G → ι → ℝ}
    {M R L B : ℝ} (h : C.Clear φ (fieldOfView G m) M R)
    (l : 0 < L) (b : 0 ≤ B)
    (high : Fintype.card ι * 100 * M * R * L ≤ B)
    (lip : ∀ {r z y}, near r z y → ∀ i, |φ z i - φ y i| ≤ L*r) :
    Stencil near m C.snap B where
  cost := b
  preimage _ := h.measurable (Set.Finite.measurableSet (Set.toFinite _))
  layer r hr := by
    obtain ⟨s,ms,bs,e⟩ := h.layers (L*r) (by positivity)
    rw [← mul_assoc] at bs
    exact ⟨s,ms,bs.trans (mul_le_mul_of_nonneg_right high hr.le),
      fun z hz y n => e z hz y (lip n)⟩

theorem Stencil.pair [Countable A] {D : Type} [Countable D]
    {a : TimeGroup G → A} {d : TimeGroup G → D} {B E : ℝ}
    (h : Stencil near m a B) (g : Stencil near m d E) :
    Stencil near m (fun z => (a z,d z)) (B+E) where
  cost := add_nonneg h.cost g.cost
  preimage s := by
    let : MeasurableSpace A := ⊤
    let : MeasurableSpace D := ⊤
    have ma : Measurable a := fun _ _ => h.preimage _
    have md : Measurable d := fun _ _ => g.preimage _
    exact ma.prodMk md s.to_countable.measurableSet
  layer r hr := by
    obtain ⟨s,ms,bs,es⟩ := h.layer r hr
    obtain ⟨t,mt',bt,et⟩ := g.layer r hr
    rw [add_mul]
    refine ⟨s ∪ t, ms.union mt', (measureReal_union_le ..).trans (add_le_add bs bt),
      fun z hz y n => ?_⟩
    exact Prod.ext (es z (mt (@subset_union_left _ s t z) hz) y n)
      (et z (mt (@subset_union_right _ s t z) hz) y n)

omit [IsCompactLie H] in
theorem tagged_stencil [TopologicalSpace A] [DiscreteTopology A]
    (ct : Continuous tag) :
    Stencil (tagged p tag) m tag 0 where
  cost := le_rfl
  preimage _ := ((isOpen_discrete _).preimage ct).measurableSet
  layer _ _ := ⟨∅, MeasurableSet.empty, by simp, fun _ _ _ h => h.2⟩


variable [MeasurableSpace H] [BorelSpace H]

theorem tile_local (x : TimeGroup H) {s} (hs : s ∈ 𝓝 x) :
    ∃ t ∈ 𝓝 x, Tile t ∧ t ⊆ s := by
  obtain ⟨u,hu,v,hv,e⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨a,b,_,hx,hb⟩ := exists_Icc_mem_subset_of_mem_nhds
    (show ofAdd ⁻¹' u ∈ 𝓝 x.1.toAdd from
      (show Continuous (ofAdd : ℝ → _) by fun_prop).continuousAt hu)
  obtain ⟨j,hj,hp,h0⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := v)).isClosed_compl (isClosed_singleton (x := x.2))
    (disjoint_singleton_right.mpr (not_not.mpr (mem_interior_iff_mem_nhds.mpr hv)))
  obtain ⟨l,hl,ap⟩ := exists_tuned_approx j.continuous (by norm_num : (0:ℝ)<1/4)
  let m := |a|+|b|+1
  have m1 : 1 ≤ m := by dsimp [m]; linarith [abs_nonneg a,abs_nonneg b]
  let φ (z : TimeGroup H) (_ : Unit) := l z.2
  have bf (z i) : |φ z i| ≤ 2*m := by
    obtain ⟨lb,ub⟩ := abs_lt.mp (ap z.2)
    unfold φ
    rw [abs_le]
    constructor <;> linarith [(h0 z.2).1,(h0 z.2).2]
  obtain ⟨C,hC⟩ := Camera.exists_clear
    (show Measurable φ from Measurable.of_eval (fun _ =>
      hl.continuous.measurable.comp measurable_snd))
    (by linarith : 1 ≤ 2*m) (μ := fieldOfView H m)
    (by rw [Measure.real,view_mass,ENNReal.toReal_ofReal (by linarith)])
    (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨L,n,hL⟩ := hl.exp_bound_real
  have mn : 0 ≤ m := by linarith
  have st := hC.stencil (near := InsertAt) (L := L+1) (by positivity)
    (by positivity) le_rfl (by
      rintro r _ _ ⟨w,z,y,rfl,rfl,_,X,hX,ex⟩ i
      simpa [φ,←ex, abs_sub_comm (l (w.2*z.2)), Real.dist_eq] using
        (hL w.2 z.2 X).trans (mul_le_mul (show L ≤ L+1 by linarith)
          hX (norm_nonneg _) (by positivity)))
  let s := C.snap '' {z | 1/2 < l z.2}
  refine ⟨_, ?_, st.tile insert_flows
    (a := a) (by dsimp [m]; linarith [neg_le_abs a,abs_nonneg b])
    (b := b) (by dsimp [m]; linarith [le_abs_self b,abs_nonneg a]) s, ?_⟩
  · have lx : 1/2 < l x.2 := by
      linarith [(abs_lt.mp (ap x.2)).1,show j x.2 = 1 from hp rfl]
    rw [← mem_interior_iff_mem_nhds,interior_Icc] at hx
    have ct : Continuous fun z : TimeGroup H => z.1.toAdd := by fun_prop
    filter_upwards [ct.continuousAt.eventually (isOpen_Ioo.mem_nhds hx),
      (hl.continuous.comp continuous_snd).continuousAt.eventually (lt_mem_nhds lx)]
      with z hz hz'
    exact ⟨Ioo_subset_Ioc_self hz, z,hz',rfl⟩
  · rintro z ⟨hz,y,(hy : 1/2 < l y.2),eq⟩
    refine e ⟨hb (Ioc_subset_Icc_self hz), ?_⟩
    have d : l y.2 - l z.2 ≤ 1 / 4 := (abs_le.mp (hC.fine eq (bf y) (bf z) ())).2
    by_contra h
    linarith [(abs_lt.mp (ap z.2)).2, show j z.2 = 0 from hj (fun q => h (interior_subset q))]

open TopologicalSpace MeasurableSpace

theorem tile_rich : TileRich H := by
  obtain ⟨b,c,-,h⟩ := exists_countable_basis (TimeGroup H)
  let I := { q : b × b // ∃ t, Tile t ∧ q.1.val ⊆ t ∧ t ⊆ q.2.val }
  choose f tile lo hi using (fun q : I => q.property)
  have sandwich (x : TimeGroup H) {s} (hs : s ∈ 𝓝 x) :
      ∃ i, x ∈ f i ∧ f i ⊆ s := by
    obtain ⟨u,p,xu,us⟩ := h.mem_nhds_iff.mp hs
    obtain ⟨t,ht,T,tu⟩ := tile_local x ((h.isOpen p).mem_nhds xu)
    obtain ⟨v,q,xv,vt⟩ := h.mem_nhds_iff.mp ht
    exact ⟨⟨(⟨v,q⟩,⟨u,p⟩),t,T,vt,tu⟩,lo _ xv,(hi _).trans us⟩
  have := c.to_subtype
  have : Nonempty I := (sandwich 1 univ_mem).nonempty
  obtain ⟨i,si⟩ := exists_surjective_nat I
  refine ⟨f ∘ i,fun _ => tile _,le_antisymm (generateFrom_le ?_) ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (tile _).measurableSet
  · refine le_trans (le_of_eq BorelSpace.measurable_eq) (generateFrom_le fun s hs => ?_)
    have e : s = ⋃ j : {j // f j ⊆ s}, f j.val := by
      refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun j => j.property)
      obtain ⟨j,xj,js⟩ := sandwich x ((show IsOpen s from hs).mem_nhds hx)
      exact mem_iUnion.mpr ⟨⟨j,js⟩,xj⟩
    rw [e]
    refine MeasurableSet.iUnion fun j => GenerateMeasurable.basic _ ?_
    obtain ⟨n,hn⟩ := si j.val
    exact ⟨n,congrArg f hn⟩

end OAI.Analysis.Langlands.Age
