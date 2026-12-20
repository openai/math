module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Quadrature
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Pasting
import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Empty
import OAI.NumberTheory.BSD.RADCOM.C07.A.FracCone
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Basic

/-!
# Exact quadrature

Equality within the lower relation. Closed under joins and all meets.
Also yields distributivity relative to the vertical slab.

Spectator cuts are exact for the constant family. Every cone using
the distinguished pair is exact for the sliced cone family, because:

1. For the single pair, by length (given single-pair law and the result
   for the empty pair set).
2. For the general cone, by freezing spectator rectangles; hence
   expressing it by lattice operations from the above examples.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Stage.Zoom
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory

variable {Λ L : Type*} [RankLat L] {S : Stage Λ L} (q : S.Zoom)

public structure Exact (x : L) (F : ℝ → L) : Prop extends q.Lower x F where
  eq : q.value x = q.score F

variable {q} {x y : L} {F G : ℝ → L}

theorem Lower.int (hx : q.Lower x F) :
    IntervalIntegrable (fun t => wt (F t)) volume 0 1 :=
  (wt_anti.comp_monotone hx.mono).intervalIntegrable

theorem Lower.sup (hx : q.Lower x F) (hy : q.Lower y G) :
    q.Lower (x ⊔ y) (fun t => F t ⊔ G t) where
  spec t := (hx.spec t).sup (hy.spec t)
  mono := hx.mono.sup hy.mono
  probe _ _ hp := sup_le
    ((hx.probe hp).trans (sup_le_sup le_rfl le_sup_left))
    ((hy.probe hp).trans (sup_le_sup le_rfl le_sup_right))


variable [Infinite Λ]

public theorem Probe.split {t : ℝ} {r} (hp : q.Probe t r) :
    Splitter q.Spec (S.rect {q.i} r) :=
  S.split_rect q.sub hp.valid hp.height

theorem Lower.inf (hx : q.Lower x F) (hy : q.Lower y G) :
    q.Lower (x ⊓ y) (fun t => F t ⊓ G t) where
  spec t := (hx.spec t).inf (hy.spec t)
  mono := hx.mono.inf hy.mono
  probe t _ hp := by
    rw [hp.split.inf (hx.spec t) (hy.spec t)]
    exact inf_le_inf (hx.probe hp) (hy.probe hp)

theorem Lower.iInf {ι : Type*} {f : ι → L} {H : ι → ℝ → L}
    (h : ∀ j, q.Lower (f j) (H j)) :
    q.Lower (⨅ j, f j) (fun t => ⨅ j, H j t) where
  spec t := S.spec_iInf q.sub fun j => (h j).spec t
  mono _ _ le := iInf_mono fun j => (h j).mono le
  probe t _ hp := hp.split.le_iInf fun j =>
    ⟨(h j).spec t, iInf_le_of_le j ((h j).probe hp)⟩

namespace Exact
section
variable (hx : q.Exact x F) (hy : q.Exact y G)
include hx hy

theorem lattice_aux :
    q.Exact (x ⊓ y) (fun t => F t ⊓ G t) ∧
    q.Exact (x ⊔ y) (fun t => F t ⊔ G t) ∧
    (x ⊓ q.D) ⊔ (y ⊓ q.D) = (x ⊔ y) ⊓ q.D := by
  have hi := hx.toLower.inf hy.toLower
  have hs := hx.toLower.sup hy.toLower
  have eq : q.score (fun t => F t ⊓ G t) + q.score (fun t => F t ⊔ G t) =
      q.value x + q.value y := by
    rw [hx.eq, hy.eq]
    unfold score
    rw [← mul_add, ← mul_add, ← intervalIntegral.integral_add hi.int hs.int,
      ← intervalIntegral.integral_add hx.int hy.int]
    simp_rw [wt_val]
  have w := wt_val (x ⊓ q.D) (y ⊓ q.D)
  rw [inf_inf_inf_comm, inf_idem] at w
  have le : (x ⊓ q.D) ⊔ (y ⊓ q.D) ≤ (x ⊔ y) ⊓ q.D :=
    sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
  have bi := hi.bound
  have bs := hs.bound
  have bw := wt_anti le
  refine ⟨⟨hi,?_⟩,⟨hs,?_⟩,eq_of_wt le ?_⟩ <;>
    unfold value at * <;> linarith only [eq,w,bi,bs,bw]

public theorem inf : q.Exact (x ⊓ y) (fun t => F t ⊓ G t) := (hx.lattice_aux hy).1
public theorem sup : q.Exact (x ⊔ y) (fun t => F t ⊔ G t) := (hx.lattice_aux hy).2.1

public theorem project : (x ⊓ q.D) ⊔ (y ⊓ q.D) = (x ⊔ y) ⊓ q.D :=
  (hx.lattice_aux hy).2.2

end
end Exact

public theorem constant (q : S.Zoom) (hx : q.Spec x) :
    q.Exact x (fun _ => x) where
  spec _ := hx
  mono := monotone_const
  probe _ _ _ := le_sup_right
  eq := by
    rw [score, intervalIntegral.integral_const, sub_zero, one_smul]
    have h : wt (x ⊔ q.D) = wt x * (q.d / q.a) := S.wt_y q.mem hx q.g q.d_mem
    rw [factor, short, sub_div, div_self q.ap.ne', value]
    linarith only [h, wt_val x q.D]

open Filter Topology

theorem Exact.iInf {ι : Type*} {f : ι → L} {H : ι → ℝ → L}
    (h : ∀ j, q.Exact (f j) (H j)) :
    q.Exact (⨅ j, f j) (fun t => ⨅ j, H j t) := by
  classical
  have lim : Tendsto (fun s : Finset ι => s.inf f) atTop (𝓝 (⨅ j, f j)) := by
    refine tendsto_atTop_isGLB (fun _ _ => Finset.inf_mono) ⟨?_,?_⟩
    · rintro _ ⟨s,rfl⟩
      exact Finset.le_inf fun j _ => iInf_le _ j
    · exact fun _ hx => le_iInf fun j =>
        (hx (mem_range_self {j})).trans (Finset.inf_le (Finset.mem_singleton_self j))
  have cont : Continuous q.value := by unfold value; fun_prop
  have l := Lower.iInf fun j => (h j).toLower
  refine ⟨l, le_antisymm ?_ l.bound⟩
  apply le_of_tendsto ((cont.tendsto _).comp lim)
  apply Eventually.of_forall
  intro s
  have hs : q.Exact (s.inf f) (fun t => s.inf (fun j => H j t)) := by
    induction s using Finset.induction_on with
    | empty => exact q.constant (S.spec_top q.sub)
    | insert j _ _ ih =>
      simp only [Finset.inf_insert]
      exact (h j).inf ih
  rw [Function.comp_apply, hs.eq]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on zero_le_one hs.int l.int
      (fun _ _ => wt_anti (Finset.le_inf fun j _ => iInf_le _ j)))
    q.factor_pos.le


/-! ### Single and multiple cones -/

variable (q) {P : Price}

@[expose] public def toll (t : ℝ) (v : ℝ) := t * q.K v

/-- For exactness relative to nonzero slab, use small surplus. -/
@[expose] public def Small (P : Price) : Prop :=
  q.d ≠ 0 → ∀ v ∈ S.B.cell.closed, P.surplus v ≤ S.H q.i v.1 / 4

omit [Infinite Λ] in
public theorem toll_cont (t) : Continuous (q.toll t) :=
  continuous_const.mul q.K_cont

omit [Infinite Λ] in
public theorem D_zero (hd : q.d = 0) : q.D = ⊤ := by
  rw [D, hd, (S.law.vert q.mem).zero, S.hi]

omit [Infinite Λ] in
public theorem factor_zero (hd : q.d = 0) : q.factor = 1 := by
  rw [factor, short, hd, sub_zero, div_self q.ap.ne']

omit [Infinite Λ] in
public theorem K_zero (hd : q.d = 0) : q.K = S.H q.i := by
  rw [K, short, hd, sub_zero]
  rfl

theorem lower_single (P : Price) :
    q.Lower (S.cone {q.i} P) (fun t => S.cone ∅ (P.sub (q.toll t))) where
  spec _ := S.spec_cone (Finset.empty_subset _) q.sub (by simp)
  mono t t' h := S.cone_anti (fun v _ => by
    rw [Price.surplus_sub, Price.surplus_sub]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h (q.K_pos _).le))
  probe t r hp := by
    apply hp.split.le_cone S
    intro w hw pay
    refine ⟨S.law.invariant_rect q.sub (Finset.empty_subset _) (by simp) hw,
      S.le_rect_rect hp.valid hw (by simp) ?_⟩
    rw [Finset.union_empty]
    intro u hu ur _ br bw
    refine S.cone_le hu ?_
    intro x hx
    have k := pay x (Cell.closed_mono (Box.le_cell.mpr bw) hx)
    -- Cost on empty pair set is zero.
    change w.cost ∅ _ ≤ (P.sub _).surplus _ at k
    rw [Price.surplus_sub, Grant.cost_empty, sub_nonneg] at k
    change u.cost {q.i} _ ≤ _
    rw [ur.cost]
    exact (hp.cost _ (Band.cc_mono br.1 hx.1)).trans k

omit [Infinite Λ] in
theorem value_single (hp : P.Valid S.B.band) (hs : q.Small P) :
    q.value (S.cone {q.i} P) =
      q.factor * (S.m * S.B.cell.integral (P.frac q.short q.c)) := by
  have reg := S.law.regular q.mem
  have law := S.law.single q.mem
  rw [value, cone, Net.cone_singleton _ _ _ hp]
  by_cases hd : q.d = 0
  · rw [q.D_zero hd, inf_top_eq, wt_top, sub_zero, q.factor_zero hd, one_mul,
      short, hd, sub_zero, S.wt_eq]
    have rank := law.rank (D := S.B.cell) le_rfl hp
    rw [reg.nested_cone.amount_cell reg.grid le_rfl] at rank
    exact rank
  have small (v) (hv : v ∈ S.B.cell.closed) : P.q v ≤ S.H q.i v.1 / 4 :=
    max_le (hs hd v hv) (div_nonneg (S.law.cap_pos q.mem _).le (by norm_num))
  have rank := reg.vert_short law (D := S.B.cell) le_rfl hp q.g q.d0 q.d4 small
  rw [(reg.nested_cone.inf reg.nested_slab).amount_cell reg.grid le_rfl,
    reg.nested_slab.amount_cell reg.grid le_rfl] at rank
  have slab : (S.n.frame S.p q.i).slab .vert q.g q.d S.B = q.D := by
    change S.box S.B ⊔ q.D = _
    rw [S.box_root, bot_sup_eq]
  simp only [slab] at rank
  rw [S.wt_eq, S.wt_eq, mul_left_comm, ← mul_assoc]
  exact rank

theorem score_single (hp : P.Valid S.B.band) :
    q.score (fun t => S.cone ∅ (P.sub (q.toll t))) =
      q.factor * (S.m * S.B.cell.integral (P.frac q.short q.c)) := by
  let H := fun _ : ℕ => q.K
  let e := Event.cone ⟨{q.i},P⟩
  have he : e.Valid S.B {q.i} := Event.valid_cone.mpr ⟨Finset.Subset.rfl,hp⟩
  have : IsFiniteMeasure (volume.restrict S.B.cell.half) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Cell.measure_half_lt_top ..⟩
  have single : e.frac H = P.frac q.short q.c :=
    funext fun _ => Event.frac_singleton rfl (q.K_pos _)
  rw [score, Cell.integral, ← single,
    ← he.integral_frac_slice (fun _ _ => q.K_cont.measurable) _ q.i,
    ← integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
  refine congrArg (_ * ·) (setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_)
  change wt _ = S.m * S.B.cell.integral ((e.slice q.i (q.toll t)).frac H)
  have hv : (e.slice q.i (q.toll t)).Valid S.B ∅ := by
    simpa using he.slice q.i (q.toll_cont t)
  rw [show (e.slice q.i (q.toll t)).frac H = (e.slice q.i (q.toll t)).frac S.H from
      funext fun _ => hv.frac_congr (by simp),
    ← S.events_empty.wt_event hv]
  simp [e, Test.slice, event, cone]

theorem single (hp : P.Valid S.B.band) (hs : q.Small P) :
    q.Exact (S.cone {q.i} P) (fun t => S.cone ∅ (P.sub (q.toll t))) :=
  ⟨q.lower_single P, by rw [q.value_single hp hs, q.score_single hp]⟩


theorem sub_comm (P : Price) (a b : ℝ → ℝ) :
    (P.sub a).sub b = (P.sub b).sub a := by
  refine Price.ext ?_ rfl
  funext t
  simp only [Price.level_sub]
  exact sub_right_comm _ _ _

/-- Exactness for any cone using the pair. -/
public theorem exact_cone {s : Finset ℕ} (hs : s ⊆ S.p.s) (hi : q.i ∉ s)
    (hp : P.Valid S.B.band) (small : q.Small P) :
    q.Exact (S.cone (insert q.i s) P) (fun t => S.cone s (P.sub (q.toll t))) := by
  have hd : Disjoint s {q.i} := by simpa
  have expand := S.cone_union hs (Finset.empty_subset _) (by simp)
  rw [Finset.union_empty] at expand
  rw [show insert q.i s = s ∪ {q.i} by simp, S.cone_union hs q.sub hd P]
  simp_rw [expand]
  refine Exact.iInf ?_
  rintro ⟨r,hr⟩
  apply Exact.sup (q.constant (S.spec_block hs q.sub hd hr))
  simp_rw [sub_comm P (b := r.cost s)]
  refine q.single (hp.sub (r.continuous_cost s)) (fun hd v hv => ?_)
  rw [Price.surplus_sub]
  exact (sub_le_self _ (hr.cost_nonneg _)).trans (small hd v hv)

end OAI.NumberTheory.BSD.RADCOM.Cones.Stage.Zoom
