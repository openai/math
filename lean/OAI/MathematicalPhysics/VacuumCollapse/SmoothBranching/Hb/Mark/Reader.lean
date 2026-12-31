module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Reader calculus for marking: bundles, privacy, compact footprints

* The condition a passed reader at the observation point is in fact
  capturing a specified direction persists through convergence, given
  uniform tail control (`Bundle`).
* In particular: privacy of phase germ under changes of the metric that
  agree along this half ray and bridge; for a converging family of
  preparations. Only needs metric germs along these rays, even though
  the preparations and readers can use bigger regions!
* Compactness and locality tools for fixed readers.
* Half-ray tools for marking: propagation in periodic footprints, joining
  the compact core to tails near bridges, reading at late seams.

Consequences of the slot API.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set _root_.Matrix
open scoped Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix
variable {c : Cell} {p : ℝ} {g : Met} {s : End} {z : V 4} {b : Reader}
variable {ι : Type} {l : Filter ι} {C : ι → Cell} {G : ι → Met}

lemma reader_time (hb : b.Pass c p g s z) : (b.address c p g s z).x.1 = z 0 :=
  congrFun hb.event 0

lemma reader_within {U} (hb : b.Pass c p g s z) (hu : b.within c p g s U) :
    (b.address c p g s z).within c p g s U :=
  hu _ hb.near.le

lemma within_event {a : Address} {U} (hu : a.within c p g s U) :
    a.event c p g s ∈ U :=
  hu.mem _ right_mem_uIcc

lemma within_reader {U} (hb : b.Pass c p g s z) (hu : b.within c p g s U) : z ∈ U := by
  rw [← hb.event]
  exact within_event (reader_within hb hu)

lemma reader_mono {U U'} (hu : b.within c p g s U) (he : U ⊆ U') :
    b.within c p g s U' :=
  fun _ hd => Through.mono (hu _ hd) he

lemma side_tendsto {u : ι → BP} {u₀} (h : Tendsto u l (𝓝 u₀)) (s) :
    Tendsto (fun i => side s (u i)) l (𝓝 (side s u₀)) := by
  cases s
  · exact h.fst_nhds.snd_nhds
  · exact h.snd_nhds

section
variable {a : Address} {t : ι → ℝ} {y : ι → Bichar.Phase} [CellAPI]

lemma decode_lim (hc : c.Valid p g) (ha : a.Good c p g s)
    (tc : TendsBox 1 l C c) (tt : Tendsto t l (𝓝 a.x.1))
    (ty : Tendsto (fun i => pRay (G i) (t i) (y i) (a.i * p)) l (𝓝 (a.start c s))) :
    Tendsto (fun i => ((C i).decode p (G i) s a.i (t i) (y i)).x) l (𝓝 a.x) := by
  have h := hc.facts.good ha
  have tu := ((tc.convergence hc).coords h.start).tendsto_apply ty
  apply (tt.prodMk_nhds (tu.fst_nhds.fst_nhds.prodMk_nhds (side_tendsto tu s))).trans_eq
  have hd := congrArg Address.x h.decode
  unfold Cell.decode at hd
  rw [h.seam] at hd
  exact congrArg nhds hd

lemma reader_captures [TailAPI]
    (hc : c.Pinned p g) (hb : b.Pass c p g s z)
    (tc : TendsBox 1 l C c)
    (hy : Bundle p s l G t y (c.dir 0))
    (tt : Tendsto t l (𝓝 (z 0)))
    (tl : ∀ᶠ i in l, Lives (G i) (t i) (y i) (b.i * p))
    (ty : Tendsto (fun i => pRay (G i) (t i) (y i) (b.i * p)) l
      (𝓝 (pRay g (z 0) ((b.address c p g s z).direction c p g s) (b.i * p))))
    {Z : ι → V 4}
    (hi : ∀ᶠ i in l, (C i).Pinned p (G i) ∧ b.Pass (C i) p (G i) s (Z i) ∧
      rad (y i).2 = 1 ∧ tx (t i) (y i).1 = Z i) :
    ∀ᶠ i in l, (b.address (C i) p (G i) s (Z i)).direction (C i) p (G i) s = y i := by
  let a := b.address c p g s z
  have ha : a.Stays c p g s := hb.visible.valid.stays
  have tya : Tendsto (fun i => pRay (G i) (t i) (y i) (a.i * p)) l (𝓝 (a.start c s)) := by
    rw [← (hc.valid.facts.good ha.good).seam, show a.x.1 = z 0 from reader_time hb]; exact ty
  rw [← reader_time hb] at tt
  have near := (decode_lim hc.valid ha.good tc tt tya).eventually
    (Metric.isOpen_ball.mem_nhds hb.near)
  have h := hc.of_bundle ha (hi.mono (fun _ => And.left)) tc hy tl tya
  filter_upwards [hi, h, near] with i h₁ h₂ hn
  have hd := h₂.2.1.trans (normed_eq h₁.2.2.1)
  let a' := (C i).decode p (G i) s a.i (t i) (y i)
  have he : a'.event (C i) p (G i) s = Z i := by
    rw [Address.event, show a'.direction .. = y i from hd]
    exact h₁.2.2.2
  rw [← h₁.2.1.invert rfl (le_of_lt hn) he]
  exact hd

end

/-! ## Privacy -/

lemma half_cofinal (s : End) (hp : 0 < p) (t) :
    ∀ᶠ (j : ℤ) in s.towards, 0 ≤ signed s (j * p - t) := by
  filter_upwards [s.tendsto_signed.eventually (eventually_ge_atTop (signed s t / p))] with j hj
  rw [show signed s (j * p - t) = signed s j * p - signed s t by
    cases s <;> simp [signed, sub_eq_add_neg, add_comm]]
  exact sub_nonneg.mpr ((div_le_iff₀ hp).mp hj)

lemma half_congr {a : Address} {g' : Met} {t}
    (h : a.half c p g s {z | g =ᶠ[𝓝 z] g'}) (ht : 0 ≤ signed s (t - a.x.1)) :
    Lives g' a.x.1 (a.direction c p g s) t ∧
      pRay g' a.x.1 (a.direction c p g s) t = pRay g a.x.1 (a.direction c p g s) t := by
  have h' := (h t ht).congr (g' := g') (fun _ he => EventuallyEq.symm he)
  exact ⟨h'.1.lives, congrArg normed h'.2⟩

lemma half_bundle [TailAPI] {a : Address}
    (hc : c.Pinned p g) (ha : a.Stays c p g s)
    (hi : ∀ᶠ i in l, a.half c p g s {z | g =ᶠ[𝓝 z] G i}) :
    Bundle p s l G (fun _ => a.x.1) (fun _ => a.direction c p g s) (c.dir 0) := by
  intro U hU
  obtain ⟨n, hn⟩ := End.eventually_towards.mp
    ((half_cofinal s hc.valid.pos a.x.1).and ((hc.tail.stays ha).samples.eventually hU))
  refine ⟨signed s n, hi.mono fun i h j hj => ?_⟩
  have hh := half_congr h (hn j hj).1
  exact ⟨hh.1, hh.2.symm ▸ (hn j hj).2⟩

lemma phase_private [CellAPI] {c' : Cell} {g'}
    (hc : c.Valid p g) (hc' : c'.Valid p g') (hb : b.Pass c p g s z)
    (hb' : b.Pass c' p g' s z)
    (hm : c.Privacy p g c' g')
    (hd : (b.address c p g s z).direction c p g s =
      (b.address c' p g' s z).direction c' p g' s)
    (hh : (b.address c p g s z).half c p g s {z | g =ᶠ[𝓝 z] g'}) :
    b.phase c p g s 0 =ᶠ[𝓝 z] b.phase c' p g' s 0 := by
  have match' := hm.agreement ⟨hb.visible.valid, hb'.visible.valid,
    (reader_time hb).trans (reader_time hb').symm, hd⟩ hh
  have h := match'.reads.mp ((hc.facts.reader hb).reads 0)
  simp only [add_zero] at h
  have he := (hc'.facts.visible hb'.visible).equal h ((hc'.facts.reader hb').reads 0)
  rwa [hb'.event] at he

/-- Privacy when the readers, metrics, cells satisfy their general conditions.
For agreement it is enough to preserve the metric near each point of
two rays: bridge and addressed half ray. -/
lemma reader_privacy [CellAPI] [TailAPI] [TransferAPI]
    (hc : c.Pinned p g) (hb : b.Pass c p g s z)
    (hs : 0 ≤ signed s (b.i * p - z 0))
    (ht : TendsBox 1 l C c)
    (hi : ∀ᶠ i in l, (C i).Pinned p (G i) ∧ b.Pass (C i) p (G i) s z ∧
      c.dir 0 = (C i).dir 0 ∧ c.win.z = (C i).win.z ∧ c.face = (C i).face ∧
      Through g {z | g =ᶠ[𝓝 z] G i} 0 (c.dir 0) p ∧
      (b.address c p g s z).half c p g s {z | g =ᶠ[𝓝 z] G i}) :
    ∀ᶠ i in l, b.phase c p g s 0 =ᶠ[𝓝 z] b.phase (C i) p (G i) s 0 := by
  have ha := hb.visible.valid
  have hh := hi.mono fun _ h => h.2.2.2.2.2.2
  rw [← reader_time hb] at hs
  have seg := hh.mono fun _ h => half_congr h hs
  have hd := reader_captures hc hb ht (half_bundle hc ha.stays hh)
    (by rw [reader_time hb]; exact tendsto_const_nhds)
    (seg.mono fun _ h => h.1)
    (by rw [← reader_time hb]; exact tendsto_const_nhds.congr' (seg.mono fun _ h => h.2.symm))
    (Z := fun _ => z)
    (hi.mono fun _ h => ⟨h.1, h.2.1, (hc.valid.facts.good ha.good).unit, hb.event⟩)
  filter_upwards [hi, hd] with i h hdir
  obtain ⟨hc', hb', he, hz, hf, hthrough, hhalf⟩ := h
  exact phase_private hc.valid hc'.valid hb hb'
    (hc.privacy hc' he hz hf hthrough) hdir.symm hhalf

/-! ## Locality on a footprint -/

structure ReaderCompare (b : Reader) (c : Cell) (p : ℝ) (g : Met) (s : End) (z : V 4)
    (U : Set (V 4)) (c' : Cell) (g' : Met) (z' : V 4) : Prop where
  pass : b.Pass c' p g' s z'
  within : b.within c' p g' s U
  address : b.address c p g s z = b.address c' p g' s z'
  phase (D) : b.phase c p g s D =ᶠ[𝓝 z] b.phase c' p g' s D
  direction : (b.address c p g s z).direction c p g s =
    (b.address c' p g' s z').direction c' p g' s
  screen : (b.address c p g s z).screen c p g s =
    (b.address c' p g' s z').screen c' p g' s

lemma reader_compare [CellAPI] (hc : c.Valid p g) (hb : b.Pass c p g s z) {U}
    (hu : b.within c p g s U) {c' g' z'} (hc' : c = c') (hz' : z = z')
    (hg : ∀ y ∈ U, g =ᶠ[𝓝 y] g') :
    ReaderCompare b c p g s z U c' g' z' := by
  subst c'
  subst z'
  have hu' := reader_mono hu (U' := {y | g =ᶠ[𝓝 y] g'}) (fun y => hg y)
  obtain ⟨hp, _, ha⟩ := (hc.facts.reader hb).local_eq hu'
  obtain ⟨_, hd, _, hs, _⟩ := (hc.facts.good hb.visible.valid.good).local_eq (reader_within hb hu')
  refine ⟨hp, ?_, ha.eq_of_nhds.symm, ?_, ?_, ?_⟩
  · exact fun x hx => (Through.congr (hu x hx) (fun y hy => (hg y hy).symm)).1
  · intro D
    filter_upwards [ha] with y hy
    rw [Reader.phase, Reader.phase, hy]
  · rw [ha.eq_of_nhds, hd]
  · rw [ha.eq_of_nhds, hs]

lemma base_cont {X : Type} [TopologicalSpace X] {A : Set X}
    {e : X → Bichar.Phase} {t : X → ℝ} {r : ℝ}
    (he : ContinuousOn e A) (ht : ContinuousOn t A)
    (h : ∀ x ∈ A, Lives g r (e x) (t x)) :
    ContinuousOn (fun x => tx (t x) (ray g r (e x) (t x)).1) A :=
  ht.tx ((Bichar.good g).continuousOn_flowMap.comp
    (continuousOn_const.prodMk (he.prodMk ht)) (fun _ => h _)).fst

lemma through_fit {X : Type} [TopologicalSpace X] {A : Set X} (hc : IsCompact A)
    {e : X → Bichar.Phase} {t : X → ℝ} {r : ℝ} {U : Set (V 4)}
    (he : ContinuousOn e A) (ht : ContinuousOn t A)
    (h : ∀ x ∈ A, Through g U r (e x) (t x)) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∈ A, Through g K r (e x) (t x) := by
  let B := A ×ˢ Icc (0:ℝ) 1
  let τ (y : X × ℝ) := (1 - y.2) • r + y.2 • t y.1
  have ct : ContinuousOn τ B :=
    ((continuousOn_const.sub continuousOn_snd).smul continuousOn_const).add
      (continuousOn_snd.smul (ht.comp continuousOn_fst (fun _ hy => hy.1)))
  have hm y (hy : y ∈ B) : τ y ∈ uIcc r (t y.1) := by
    rw [← segment_eq_uIcc, segment_eq_image]
    exact ⟨_, hy.2, rfl⟩
  have cf := base_cont (he.comp continuousOn_fst (fun _ (hy : _ ∈ B) => hy.1)) ct
    (fun y hy => (h y.1 hy.1).lives.sub (hm y hy))
  refine ⟨_, (hc.prod isCompact_Icc).image_of_continuousOn cf, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (h y.1 hy.1).mem _ (hm y hy)
  · intro x hx
    refine ⟨(h x hx).lives, ?_⟩
    rw [← segment_eq_uIcc, segment_eq_image]
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨(x, θ), ⟨hx, hθ⟩, rfl⟩

lemma reader_fit [CellAPI] (hc : c.Valid p g) (hb : b.Pass c p g s z)
    {U} (hu : b.within c p g s U) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ b.within c p g s K := by
  have he : ContinuousOn (fun x => c.dir (s.embed x.2)) (Metric.closedBall b.center b.r) := by
    intro x hx
    have hd := hc.facts.cd_dir (u := s.embed x.2) (by
      rw [End.norm_embed]; exact ((hb.valid x hx).good.bound.trans hc.chart.larger).le)
    exact (ContinuousAt.comp (f := fun y : ℝ × Wing => s.embed y.2) hd.continuousAt
      (s.embed.continuous.comp continuous_snd).continuousAt).continuousWithinAt
  exact through_fit (isCompact_closedBall _ _) (g := g) (U := U) (r := b.i*p) he continuousOn_fst hu

/-! ## Half rays joining bridges

Here are some tools for propagating `Through` in periodic sets.
Work in echo-invariant footprints. Given the segments from the observation
to the seam and the period segments on the box, we have the whole half ray.
This is true for either wing. Also we can generate with compact data,
using convergence to the bridge in the tail.
-/

def Repeats (p : ℝ) (U : Set (V 4)) :=
  ∀ z, z ∈ U ↔ z + tx p 0 ∈ U

variable {U : Set (V 4)}

lemma repeats_univ : Repeats p univ := fun _ => Iff.rfl

lemma period_zsmul {α : Type*} {f : V 4 → α}
    (hf : Function.Periodic f (tx p 0)) (j : ℤ) :
    Function.Periodic f (tx (j*p) 0) := by
  have e : tx (j*p) 0 = (j : ℤ) • (tx p 0 : V 4) := by
    simpa only [smul_zero, Int.cast_smul_eq_zsmul] using tx_smul p (0 : V 3) j
  rw [e]; exact hf.zsmul j

lemma Repeats.zsmul (h : Repeats p U) (j : ℤ) : Repeats (j*p) U := by
  have e : Function.Periodic (· ∈ U) (tx p 0) := fun z => propext (h z).symm
  exact fun z => (period_zsmul e j z).symm.to_iff

lemma loop_through {e}
    (hp : 0 < p) (hg : Function.Periodic g (tx p 0)) (hu : Repeats p U)
    (h : Through g U 0 e p) (he : pRay g 0 e p = e) (t) :
    Through g U 0 e t := by
  have per : Function.Periodic (Through g U 0 e) p := by
    intro r
    rw [← h.p_iff, he]
    have e' := through_shift (g := g) (s := 0) (e := e) (t := r) p hu
    rw [show shift p g = g from funext hg, zero_add] at e'
    exact propext e'.symm
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico hp t 0).exists
  rw [zero_add] at hm
  rw [← per.zsmul m t]
  exact h.sub (by rw [uIcc_of_le hp.le]; exact ⟨hm.1, hm.2.le⟩)

lemma step_through {e}
    (hg : Function.Periodic g (tx p 0)) (hu : Repeats p U)
    (j : ℤ) :
    Through g U 0 e p ↔ Through g U (j*p) e (((j+1:ℤ):ℝ)*p) := by
  have h := through_shift (g := g) (s := 0) (e := e) (t := p) _ (hu.zsmul j)
  rw [show shift _ g = g from funext (period_zsmul hg j), zero_add, add_comm p] at h
  rw [Int.cast_add, Int.cast_one, add_mul, one_mul]
  exact h

lemma later_induct {P : ℤ → Prop} {k : ℤ} (h : P k)
    (hs : ∀ j, s.later k j → s.later k (j+1) → (P j ↔ P (j+1))) :
    ∀ j, s.later k j → P j := by
  intro j hj
  obtain ⟨n, rfl⟩ := hj.exists_reach
  clear hj
  induction n with
  | zero => rwa [End.reach_zero]
  | succ n ih =>
    have ha := s.later_reach k n
    have hb := s.later_reach k (n+1)
    cases s
    · have e : End.stable.reach k (n+1) = End.stable.reach k n + 1 := by
        simp only [End.reach]; omega
      rw [e] at hb ⊢
      exact (hs _ ha hb).mp ih
    · have e : End.unstable.reach k n = End.unstable.reach k (n+1) + 1 := by
        simp only [End.reach]; omega
      rw [e] at ha ih
      exact (hs _ hb ha).mpr ih

lemma half_between (s : End) {a b c}
    (h : 0 ≤ signed s (b - a)) (h' : 0 ≤ signed s (c - b)) :
    b ∈ uIcc a c := by
  rw [mem_uIcc]
  cases s
  · exact .inl ⟨sub_nonneg.mp h, sub_nonneg.mp h'⟩
  · simp only [signed, neg_sub, sub_nonneg] at h h'
    exact .inr ⟨h', h⟩

lemma journey {y r} {k : ℤ}
    (hp : 0 < p) (hg : Function.Periodic g (tx p 0)) (hu : Repeats p U)
    (he : Through g U r y (k*p))
    (hl : ∀ j, s.later k j → Lives g r y (j*p))
    (hs : ∀ j, s.later k j → s.later k (j+1) →
      Through g U 0 (pRay g r y (j*p)) p) :
    ∀ t, 0 ≤ signed s (t - r) → Through g U r y t := by
  have seams : ∀ j, s.later k j → Through g U r y (j*p) := by
    refine later_induct he ?_
    intro j hj hj'
    have h := (step_through hg hu j).mp (hs _ hj hj')
    constructor
    · intro h₁; exact h₁.p_iff.mp h
    · intro h₂
      have h' := h.p_rev
      rw [(hl j hj).p_comp (hl _ hj')] at h'
      exact h₂.p_iff.mp h'
  intro t ht
  obtain ⟨j, hj, hjt⟩ := ((s.eventually_later k).and (half_cofinal s hp t)).exists
  exact (seams j hj).sub (half_between s ht hjt)

lemma through_dir {f : Setting} {m} (hw : f.Works m p) (hp : f.pass g)
    {u} (hu : ‖u‖ ≤ f.win.outer) :
    Through g (interior f.keep) 0 ((f.cell g).dir u) p :=
  through_normed.mpr (hw.protects hp _ (((hw.valid hp).chart.ray hu).1))

lemma through_zero {f : Setting} {m} (hw : f.Works m p) (hp : f.pass g) :
    Through g (interior f.keep) 0 ((f.cell g).dir 0) p := by
  have h := (hw.valid hp).chart
  exact through_dir hw hp (by rw [norm_zero]; exact (h.pos.trans h.larger).le)

lemma through_inside [CellAPI] {f : Setting} {m} (hw : f.Works m p) (hp : f.pass g)
    {e} (hi : (f.cell g).inside e) :
    Through g (interior f.keep) 0 e p := by
  have hc := hw.valid hp
  have h := through_dir hw hp ((hi.2.2.trans hc.chart.larger).le)
  rw [hc.facts.dir_coords hi] at h
  exact through_normed.mp h

lemma slot_through [TailAPI] {a : Address}
    (hc : c.Pinned p g) (ha : a.Stays c p g s) (hu : Repeats p U)
    (h : a.within c p g s U)
    (hi : ∀ e, c.inside e → Through g U 0 e p) :
    a.half c p g s U := by
  have ht := (hc.tail.stays ha).remains
  exact journey hc.valid.pos hc.per hu (Through.p_rev h) (fun j hj => (ht j hj).1)
    fun j hj _ => hi _ (ht j hj).2

lemma slot_lives [TailAPI] {a : Address}
    (hc : c.Pinned p g) (ha : a.Stays c p g s) {t}
    (ht : 0 ≤ signed s (t - a.x.1)) :
    Lives g a.x.1 (a.direction c p g s) t := by
  obtain ⟨j, hj, htj⟩ := ((s.eventually_later a.i).and (half_cofinal s hc.valid.pos t)).exists
  exact ((hc.tail.stays ha).remains j hj).1.sub (half_between s ht htj)

/-! ### Reducing periodic footprints to compact data -/

lemma through_one_fit {r t e} (h : Through g U r e t) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ Through g K r e t := by
  obtain ⟨K, hK, hU, hf⟩ := through_fit (isCompact_singleton (x := ()))
    continuousOn_const continuousOn_const (fun _ _ => h)
  exact ⟨K, hK, hU, hf () rfl⟩

lemma loop_fit {e}
    (hp : 0 < p) (hg : Function.Periodic g (tx p 0))
    (h : Through g U 0 e p) (he : pRay g 0 e p = e) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ W, Repeats p W → K ⊆ W →
      ∀ t, Through g W 0 e t := by
  obtain ⟨K, hK, hu, hf⟩ := through_one_fit h
  exact ⟨K, hK, hu, fun _ hw hk => loop_through hp hg hw (hf.mono hk) he⟩

lemma towards_succ (s : End) : Tendsto (· + 1) s.towards s.towards := by
  cases s
  · exact tendsto_atTop_add_const_right _ _ tendsto_id
  · exact tendsto_atBot_add_const_right _ _ tendsto_id

lemma half_fit {e r y}
    (hp : 0 < p) (hg : Function.Periodic g (tx p 0)) (hu : Repeats p U)
    (he : Through g U 0 e p)
    (h : ∀ t, 0 ≤ signed s (t - r) → Through g U r y t)
    (ht : Tendsto (fun j : ℤ => pRay g r y (j*p)) s.towards (𝓝 e)) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ W, Repeats p W → K ⊆ W →
      ∀ t, 0 ≤ signed s (t - r) → Through g W r y t := by
  have hj := (half_cofinal s hp r).mono fun _ hle => h _ hle
  obtain ⟨k, hk⟩ := End.eventually_towards.mp (hj.and ((towards_succ s).eventually hj))
  let seq (n : ℕ) := pRay g r y ((s.reach k n) * p)
  have lim : Tendsto seq atTop (𝓝 e) := ht.comp (s.map_reach k).le
  have segments : ∀ a ∈ insert e (range seq), Through g U 0 a p := by
    rintro _ (rfl|⟨n, rfl⟩)
    · exact he
    obtain ⟨h₁, h₂⟩ := hk _ (s.later_reach k n)
    exact (step_through hg hu _).mpr (h₁.p_iff.mpr h₂)
  obtain ⟨K, hK, hKu, hKs⟩ := through_fit lim.isCompact_insert_range
    continuousOn_id continuousOn_const segments
  obtain ⟨L, hL, hLu, hLs⟩ := through_one_fit (hk k le_rfl).1
  refine ⟨K ∪ L, hK.union hL, union_subset hKu hLu, ?_⟩
  intro W hw hsub
  obtain ⟨hKW, hLW⟩ := union_subset_iff.mp hsub
  refine journey hp hg hw (hLs.mono hLW) (fun j hj => (hk j hj).1.lives) ?_
  intro j hkj _
  obtain ⟨n, rfl⟩ := hkj.exists_reach
  exact (hKs _ (Or.inr ⟨n, rfl⟩)).mono hKW

lemma bundle_journey {r y e}
    (hp : 0 < p) (hu : Repeats p U)
    (hg : ∀ᶠ i in l, Function.Periodic (G i) (tx p 0))
    (he : ∀ᶠ x in l ×ˢ 𝓝 e, Through (G x.1) U 0 x.2 p)
    (hb : Bundle p s l G r y e)
    (h : ∀ᶠ (k : ℤ) in s.towards, ∀ᶠ i in l, Through (G i) U (r i) (y i) (k*p)) :
    ∀ᶠ i in l, ∀ t, 0 ≤ signed s (t - r i) → Through (G i) U (r i) (y i) t := by
  obtain ⟨A, hA, B, hB, hseg⟩ := mem_prod_iff.mp he
  obtain ⟨b, hb⟩ := hb B hB
  obtain ⟨k, hk, hbk⟩ := (h.and (s.tendsto_signed.eventually (eventually_ge_atTop b))).exists
  filter_upwards [hA, hg, hk, hb] with i hi hgi hki hbi
  exact journey hp hgi hu hki (fun j hj => (hbi j (le_trans hbk hj)).1)
    fun j hj _ => hseg (show (_, _) ∈ A ×ˢ B from ⟨hi, (hbi j (le_trans hbk hj)).2⟩)

/-! ### Re-reading at late seams -/

lemma late_reader [CellAPI] [TailAPI]
    {a : Address} {y} {ε : ℝ}
    (hc : c.Pinned p g) (ha : a.Visible c p g s)
    (hz : a.event c p g s = z) (hy : a.direction c p g s = y)
    (hu : IsOpen U) (h : ∀ t, 0 ≤ signed s (t - z 0) → Through g U (z 0) y t)
    (he : 0 < ε) :
    ∀ᶠ j in s.towards, ∃ b : Reader, b.i = j ∧ b.Pass c p g s z ∧ b.within c p g s U ∧
      (b.address c p g s z).direction c p g s = y ∧ ‖(b.address c p g s z).x.2‖ < ε := by
  have ht := hc.tail.stays ha.valid.stays
  have ht₀ : a.x.1 = z 0 := congrFun hz 0
  filter_upwards [s.eventually_later a.i,
    ht.zero.eventually (Metric.ball_mem_nhds _ he),
    half_cofinal s hc.valid.pos (z 0)] with j hj he' hh
  have sf := (hc.tail.peeled ha.valid).shift hj
  let a' := a.shift c p g s j
  have hth : Through g U a'.x.1 (a'.direction c p g s) (a'.i*p) := by
    change Through g U a.x.1 ((a.shift c p g s j).direction c p g s) (j*p)
    rw [sf.direction, hy, ht₀]
    exact h _ hh
  have hwi : a'.within c p g s (interior U) := by
    have hrev := hth.p_rev
    rw [hu.interior_eq]
    rw [(hc.valid.facts.good sf.valid.good).seam] at hrev
    exact hrev
  have ex := (hc.valid.facts.visible (sf.visible.mpr ha)).exists_reader hwi
  rw [sf.event, hz] at ex
  obtain ⟨b, hb, w, e⟩ := ex
  refine ⟨b, congrArg Address.i e, hb, w, ?_, ?_⟩
  · rw [e, sf.direction, hy]
  · rw [e]; exact mem_ball_zero_iff.mp he'

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark
