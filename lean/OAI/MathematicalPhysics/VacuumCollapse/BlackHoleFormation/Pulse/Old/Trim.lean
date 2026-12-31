module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Local
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.FaceOptic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Patch

/-!
# Stability tools for trimming the slabs

We need neighborhoods and germs, not extension operators for
rectangles: compact sets hugging the reference domains, moved
faces with agreed level functions, and transverse roots with
controlled convergence through neighborhoods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Upper fluctuations of compact sets
-/

section
variable {X : Type*} [TopologicalSpace X]

/-- Upper convergence that permits general local-to-global transfers,
as with a compact limit set. -/
structure Hugs (K : Set X) (L : ℕ → Set X) : Prop where
  all {P : ℕ → X → Prop} :
    (∀ p ∈ K, ∀ᶠ z in atTop ×ˢ 𝓝 p, P z.1 z.2) →
    ∀ᶠ i in atTop, ∀ p ∈ L i, P i p

variable {K : Set X} {L : ℕ → Set X} {p : X}

lemma Hugs.on (h : Hugs K L) {P : ℕ → X → Prop}
    (hp : ∀ p ∈ K, ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 ∈ L z.1 → P z.1 z.2) :
    ∀ᶠ i in atTop, ∀ p ∈ L i, P i p :=
  (h.all (P := fun i p => p ∈ L i → P i p) hp).mono fun _ h p hp => h p hp hp

/-- Acceptable behavior of a constraint under perturbation, locally.
The first clause means local upper convergence through a neighborhood,
the second ensures closedness locally at the center. -/
structure Shut (A : Set X) (B : ℕ → Set X) (p : X) : Prop where
  upper : ∀ᶠ q in 𝓝 p, q ∉ A → ∀ᶠ z in atTop ×ˢ 𝓝 q, z.2 ∉ B z.1
  closed : ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 ∈ closure (B z.1) → z.2 ∈ B z.1

lemma Shut.inter {A : Set X} {B : ℕ → Set X} (h : Shut K L p) (h' : Shut A B p) :
    Shut (K ∩ A) (fun i => L i ∩ B i) p where
  upper := by
    filter_upwards [h.upper, h'.upper] with q h h' hq
    by_cases hk : q ∈ K
    · exact (h' (fun ha => hq ⟨hk, ha⟩)).mono fun _ h hz => h hz.2
    · exact (h hk).mono fun _ h hz => h hz.1
  closed := by
    filter_upwards [h.closed, h'.closed] with z h h' hz
    exact ⟨h (closure_mono inter_subset_left hz), h' (closure_mono inter_subset_right hz)⟩

lemma Shut.fixed (h : ∀ᶠ q in 𝓝 p, q ∉ K → ∀ᶠ x in 𝓝 q, x ∉ K) :
    Shut K (fun _ => K) p where
  upper := h.mono fun _ h hq => tendsto_snd.eventually (h hq)
  closed := by
    filter_upwards [tendsto_snd.eventually h] with z hz hm
    by_contra hn
    exact (mem_closure_iff_frequently.mp hm) (hz hn)

/-- Compact trimming of perturbed sets, keeping their germ near
the original compactum and adding no extraneous new boundary.
In the application this will cut out slabs with three faces
each: all by the local label inequalities, even on intersections. -/
structure Trimmed (K : Set X) (B L : ℕ → Set X) : Prop where
  hugs : Hugs K L
  compact (i : ℕ) : IsCompact (L i)
  mem {p : X} : p ∈ K → ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 ∈ L z.1 ↔ z.2 ∈ B z.1

lemma trim [LocallyCompactSpace X] {A : Set X} {B : ℕ → Set X} (hK : IsCompact K)
    (ha : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, q ∈ K ↔ q ∈ A)
    (hb : ∀ p ∈ K, Shut A B p) :
    ∃ L, Trimmed K B L := by
  let S := {q | q ∉ K → ∀ᶠ z in atTop ×ˢ 𝓝 q, z.2 ∉ B z.1}
  have hs : K ⊆ interior S := fun p hp => mem_interior_iff_mem_nhds.mpr
    (((ha p hp).and (hb p hp).upper).mono fun _ h hn => h.2 (mt h.1.mpr hn))
  obtain ⟨C, hc, hkc, hcs⟩ := exists_compact_between hK isOpen_interior hs
  refine ⟨fun i => C ∩ closure (B i), ⟨?_⟩, fun _ => hc.inter_right isClosed_closure, ?_⟩
  · intro P hp
    suffices ∀ᶠ i in atTop, ∀ q ∈ C, q ∈ closure (B i) → P i q from
      this.mono fun _ h q hq => h q hq.1 hq.2
    refine hc.eventually_all fun q hq => ?_
    by_cases hk : q ∈ K
    · exact (hp q hk).mono fun _ h _ => h
    · exact (egerm (interior_subset (hcs hq) hk)).mono fun _ h hz =>
        (mem_closure_iff_frequently.mp hz h).elim
  · intro p hp
    filter_upwards [(hb p hp).closed, tendsto_snd.eventually
      (mem_interior_iff_mem_nhds.mp (hkc hp))] with z hz hc
    exact ⟨fun h => hz h.2, fun h => ⟨hc, subset_closure h⟩⟩

lemma Trimmed.local_iff {B} (h : Trimmed K B L) :
    ∀ᶠ i in atTop, ∀ p ∈ L i, ∀ᶠ q in 𝓝 p, q ∈ L i ↔ q ∈ B i :=
  h.hugs.all fun _ hp => egerm (h.mem hp)

lemma Hugs.refine {K' : Set X} {L' : ℕ → Set X} (h : Hugs K L)
    (hle : ∀ᶠ i in atTop, L' i ⊆ L i)
    (hout : ∀ p ∈ K, p ∉ K' → ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 ∉ L' z.1) :
    Hugs K' L' where
  all {P} hp := by
    suffices ∀ᶠ i in atTop, ∀ p ∈ L i, p ∈ L' i → P i p from
      (this.and hle).mono fun _ h _ hx => h.1 _ (h.2 hx) hx
    apply h.all
    intro p hk
    by_cases hk' : p ∈ K'
    · exact (hp p hk').mono fun _ h _ => h
    · exact (hout p hk hk').mono fun _ h he => (h he).elim

end

/-!
## Marking a moved face
-/

section
/-- Perturb a level-set marking. Away from the zero set only
the strict sign is preserved; this is enough for upper convergence
of admissible sets. Through fixed margins near level zero
we have jet convergence at every nearby point of the ambient
region `A` (in practice, everywhere except possibly through null
infinity). -/
structure Mask (k : ℕ) (K A : Set (V 4)) (f : V 4 → ℝ) (u : ℕ → V 4 → ℝ) : Prop where
  sub : K ⊆ A
  nonpos {p} : p ∈ K → f p ≤ 0
  inside {p} : p ∈ K → f p < 0 → (∀ᶠ q in 𝓝 p, f q < 0) ∧
    ∀ᶠ z in atTop ×ˢ 𝓝 p, u z.1 z.2 < 0
  through {p} : p ∈ K → f p = 0 → ∀ᶠ q in 𝓝 p, q ∈ A → TendsCAt k atTop u f q

variable {k : ℕ} {K A : Set (V 4)} {f : V 4 → ℝ} {p : V 4} {u : ℕ → V 4 → ℝ}

namespace Mask
variable (h : Mask k K A f u)
include h

lemma tends (hp : p ∈ K) (hz : f p = 0) : TendsCAt k atTop u f p :=
  (h.through hp hz).self_of_nhds (h.sub hp)

lemma neg (hp : p ∈ K) (hn : f p < 0) : ∀ᶠ z in atTop ×ˢ 𝓝 p, u z.1 z.2 < 0 :=
  (h.inside hp hn).2

lemma shut {C} {B} (hp : p ∈ K) (hc : Shut C B p) (sub : C ⊆ A) :
    Shut (C ∩ {q | f q ≤ 0}) (fun i => B i ∩ {q | u i q ≤ 0}) p := by
  rcases (h.nonpos hp).lt_or_eq with hn | hz
  · obtain ⟨a, b⟩ := h.inside hp hn
    exact hc.inter ⟨a.mono (fun _ h hn => (hn h.le).elim), b.mono fun _ h _ => h.le⟩
  constructor
  · filter_upwards [h.through hp hz, hc.upper] with q h c hn
    by_cases ha : q ∈ C
    · have hf : 0 < f q := lt_of_not_ge fun he => hn ⟨ha, he⟩
      exact ((h (sub ha)).tendsto.eventually (lt_mem_nhds hf)).mono
        fun _ h hz => not_le.mpr h hz.2
    · exact (c ha).mono fun _ h hz => h hz.1
  · filter_upwards [(h.tends hp hz).eventually_contDiffAt le_rfl (nat_lt_smooth _).ne, hc.closed]
      with z d c hz
    refine ⟨c (closure_mono inter_subset_left hz), ?_⟩
    by_contra hn
    exact mem_closure_iff_frequently.mp hz
      ((d.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hn))).mono
        fun _ h hz => not_le.mpr h hz.2)

variable {L : ℕ → Set (V 4)}

lemma label (hu : Hugs K L)
    (hle : ∀ᶠ i in atTop, ∀ p ∈ L i, u i p ≤ 0) :
    ∀ᶠ i in atTop, Label k (L i) (u i) := by
  let P := fun i p => (u i p < 0 → ∀ᶠ q in 𝓝 p, u i q < 0) ∧
    (u i p = 0 → ContDiffAt ℝ k (u i) p)
  suffices ∀ᶠ i in atTop, ∀ p ∈ L i, P i p from
    (hle.and this).mono fun _ h _ hp => ⟨h.1 _ hp, h.2 _ hp⟩
  apply hu.all
  intro p hp
  rcases (h.nonpos hp).lt_or_eq with hn | hz
  · exact (egerm (h.neg hp hn)).mono fun _ h =>
      ⟨fun _ => h, fun hz => (h.self_of_nhds.ne hz).elim⟩
  · exact ((h.tends hp hz).eventually_contDiffAt le_rfl (nat_lt_smooth _).ne).mono
      fun _ d => ⟨fun h => d.continuousAt.eventually (gt_mem_nhds h), fun _ => d⟩

lemma zeros (hu : Hugs K L) :
    Hugs {p ∈ K | f p = 0} (fun i => {p ∈ L i | u i p = 0}) :=
  hu.refine (.of_forall fun _ => sep_subset _ _) fun _ hp hz =>
    (h.neg hp ((h.nonpos hp).lt_of_ne fun e => hz ⟨hp, e⟩)).mono fun _ h hz => h.ne hz.2

end Mask

variable {m : ℕ∞ω}

private lemma compact_zeros (hK : IsCompact K) (hl : Label m K f) :
    IsCompact {p ∈ K | f p = 0} :=
  compact_of_local hK _ fun _ hp hn =>
    ((hl hp).2.1 ((hl hp).1.lt_of_ne hn)).mono fun _ h => h.ne

lemma mask (sub : K ⊆ A) (hK : IsCompact K) (hl : Label m K f)
    (ht : ∀ p ∈ K, f p = 0 → ∀ᶠ q in 𝓝 p, q ∈ A → TendsCAt k atTop u f q) :
    ∃ v, Mask k K A f v ∧ ∀ p ∈ K, f p = 0 → ∀ᶠ z in atTop ×ˢ 𝓝 p, v z.1 z.2 = u z.1 z.2 := by
  classical
  have hi : {p ∈ K | f p = 0} ⊆ interior {p | p ∈ A → TendsCAt k atTop u f p} := by
    exact fun _ hp => mem_interior_iff_mem_nhds.mpr (ht _ hp.1 hp.2)
  obtain ⟨S, hc, hn, hs⟩ := exists_compact_between (compact_zeros hK hl) isOpen_interior hi
  let v := fun i p => if p ∈ S then u i p else -1
  have e : ∀ p ∈ K, f p = 0 → ∀ᶠ z in atTop ×ˢ 𝓝 p, v z.1 z.2 = u z.1 z.2 :=
    fun _ hp hz => (tendsto_snd.eventually
      (mem_interior_iff_mem_nhds.mp (hn ⟨hp, hz⟩))).mono fun _ h => ite_eq_left h
  refine ⟨v, ⟨sub, fun hp => (hl hp).1, ?_, ?_⟩, e⟩
  · intro p hp hn
    refine ⟨(hl hp).2.1 hn, ?_⟩
    by_cases h : p ∈ S
    · have t : TendsCAt k atTop u f p := interior_subset (hs h) (sub hp)
      filter_upwards [t.tendsto.eventually (gt_mem_nhds hn)] with z hz
      dsimp only [v]
      split
      · exact hz
      · norm_num
    · filter_upwards [tendsto_snd.eventually (hc.isClosed.isOpen_compl.eventually_mem h)]
        with z hz
      dsimp only [v]
      rw [ite_eq_right hz]
      norm_num
  · intro p hp hz
    filter_upwards [ht p hp hz, enear (e p hp hz)] with q hq e ha
    exact (hq ha).congr (e.mono fun _ h => h.symm) .rfl

end

/-!
## Remarking a face in moving coordinates

`Motion` gives the face label in the moving chart via inverse
maps, then masks it away from that chart. The label has C¹
stability where needed through the cut. It is also as regular as
the chart, but that higher regularity need not be convergent (e.g.
near scri).

To prove the face has precisely the required parametrization
after trimming, it suffices to check the correspondence locally,
even just near the original face, provided we have upper convergence
of both sets. In `Motion.next`, these sets are $U$ in AP coordinates
and the zero locus $F$ of the moved label in the slab.
-/

section
namespace Part

/-- A face whose marking and chart move with calibration preserved. -/
structure Motion (b : Part) (v : ℝ) (S A : Set (V 4))
    (χ : ℕ → V 4 → V 4) (f : ℕ → V 4 → ℝ) : Prop where
  ok : Ok 1 b v S
  compact : IsCompact S
  tends {p} : p ∈ S → TendsCAt 1 atTop χ b.χ p
  mask : Mask 1 b.K A b.f f
  cal {p} : p ∈ S → ∀ᶠ z in atTop ×ˢ 𝓝 p, f z.1 (χ z.1 z.2) = z.2 0 - v

variable {b : Part} {v : ℝ} {S A : Set (V 4)} {χ : ℕ → V 4 → V 4}

private lemma cdt : ContDiff ℝ 1 (fun x : V 4 => x 0 - v) :=
  (contDiff_apply ..).sub contDiff_const

lemma motion (h : Ok 1 b v S) (hc : IsCompact S)
    (sub : b.K ⊆ A)
    (ht : ∀ p ∈ S, ∀ᶠ q in 𝓝 p, b.χ q ∈ A → TendsCAt 1 atTop χ b.χ q) :
    ∃ f, Motion b v S A χ f := by
  have hc' := fun p hp => (h.chart (p := p) hp).1
  have hi := fun p hp => fderiv_inv (h.chart (p := p) hp).2
  have t := fun p hp => (ht p hp).self_of_nhds (sub (h.cut.mapsTo hp).1)
  obtain ⟨w, l⟩ := left_inverse_compact hc le_rfl h.cut.injOn t hi
  obtain ⟨w₀, l₀⟩ := fixed_left_inverse hc le_rfl h.cut.injOn hc' hi
  let r := fun i x => w i x 0 - v
  have through : ∀ x ∈ b.K, b.f x = 0 → ∀ᶠ y in 𝓝 x, y ∈ A → TendsCAt (1:ℕ) atTop r b.f y := by
    intro x hx hz
    obtain ⟨p, hp, rfl⟩ := h.cut.surjOn (show x ∈ _ from ⟨hx, hz⟩)
    have m := map_of_inv (hc' p hp) (hi p hp)
    have e : ∀ᶠ y in 𝓝 (b.χ p), w₀ y 0 - v = b.f y := by
      rw [← m, eventually_map]
      filter_upwards [h.calibration hp, (l₀ p hp).2] with q c l
      rw [c, l]
    have inv := ((hc' p hp).continuousAt_fderiv one_ne_zero).eventually
      (ContinuousLinearEquiv.isOpen.mem_nhds (hi p hp))
    rw [← m, eventually_map]
    filter_upwards [ht p hp, enear (l p hp), (l₀ p hp).2.eventually_nhds,
      (hc' p hp).continuousAt.eventually e.eventually_nhds, inv] with q t l l₀ e i a
    rw [Nat.cast_one]
    exact (((t a).inverse le_rfl i l l₀).post cdt.contDiffAt).congr (.of_forall fun _ => rfl) e
  obtain ⟨f, m, e⟩ := mask sub h.compact h.label through
  refine ⟨f, h, hc, fun hp => t _ hp, m, fun {p} hp => ?_⟩
  have x := h.cut.mapsTo hp
  filter_upwards [l p hp, ealong (t p hp).tendsto (e _ x.1 x.2)] with z l e
  exact e.trans (congrArg (fun q : V 4 => q 0 - v) l)

private lemma upgraded {k : ℕ∞ω} (hk : 1 ≤ k) (h : Ok 1 b v S)
    (d : ∀ p ∈ S, ContDiffAt ℝ k b.χ p) : Ok k b v S where
  compact := h.compact
  cut := h.cut
  calibration := h.calibration
  chart hp := ⟨d _ hp, (h.chart hp).2⟩
  label := by
    intro x hx
    refine ⟨(h.label hx).1, (h.label hx).2.1, fun hz => ?_⟩
    obtain ⟨p, hp, rfl⟩ := h.cut.surjOn (show x ∈ _ from ⟨hx, hz⟩)
    have i := fderiv_inv (h.chart hp).2
    obtain ⟨w, l⟩ := fixed_left_inverse (isCompact_singleton (x := p)) hk
      (injOn_singleton b.χ p) (fun _ e => e.symm ▸ d p hp) (fun _ e => e.symm ▸ i)
    obtain ⟨cd, left⟩ := l p rfl
    have g : ContDiffAt ℝ k (fun y => w y 0 - v) (b.χ p) :=
      ((contDiff_apply ..).contDiffAt.comp _ cd).sub contDiffAt_const
    apply g.congr_of_eventuallyEq
    rw [← map_of_inv (h.chart hp).1 i, EventuallyEq, eventually_map]
    filter_upwards [h.calibration hp, left] with q c l
    rw [c, l]

namespace Motion
variable {f : ℕ → V 4 → ℝ} (h : Motion b v S A χ f) {p : V 4} {U : ℕ → Set (V 4)}
include h

lemma inv (hp : p ∈ S) : (fderiv ℝ b.χ p).IsInvertible :=
  fderiv_inv (h.ok.chart hp).2

lemma map_eq (hp : p ∈ S) :
    map (fun z => (z.1, χ z.1 z.2)) (atTop ×ˢ 𝓝 p) = atTop ×ˢ 𝓝 (b.χ p) :=
  (h.tends hp).map_eq le_rfl (h.inv hp)

lemma det (hp : p ∈ S) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, (jacmat (χ z.1) z.2).det ≠ 0 := by
  have t : Tendsto (fun z : ℕ × V 4 => jacmat (χ z.1) z.2) (atTop ×ˢ 𝓝 p)
      (𝓝 (jacmat b.χ p)) := by
    have a := ((matCL 4 4).symm.continuous.tendsto _).comp
      ((h.tends hp).tendsto_fderiv le_rfl)
    simpa only [Function.comp_def, ← matCL_jacmat,
      ContinuousLinearEquiv.symm_apply_apply] using a
  exact t.matrix_det.eventually_ne (h.ok.chart hp).2

lemma inj (hu : Hugs S U) : ∀ᶠ i in atTop, InjOn (χ i) (U i) := by
  obtain ⟨w, l⟩ := left_inverse_compact h.compact le_rfl h.ok.cut.injOn
    (fun _ hp => h.tends hp) (fun _ hp => h.inv hp)
  exact (hu.all (P := fun i p => w i (χ i p) = p) l).mono
    fun _ hi _ hp _ hq e => (hi _ hp).symm.trans ((congrArg _ e).trans (hi _ hq))

lemma next {k : ℕ∞ω} (hk : 1 ≤ k) (hu : Hugs S U)
    {K : ℕ → Set (V 4)} (hm : Hugs b.K K) (hc : ∀ i, IsCompact (K i))
    (hle : ∀ᶠ i in atTop, ∀ q ∈ K i, f i q ≤ 0)
    (hd : ∀ᶠ i in atTop, ∀ p ∈ U i, ContDiffAt ℝ k (χ i) p)
    (he : ∀ p ∈ S, ∀ᶠ z in atTop ×ˢ 𝓝 p,
      z.2 ∈ U z.1 ↔ z.2 0 = v ∧ χ z.1 z.2 ∈ K z.1) :
    ∀ᶠ i in atTop, Ok k ⟨K i, f i, χ i⟩ v (U i) := by
  let F := fun i => {q ∈ K i | f i q = 0}
  have e (p) (hp : p ∈ S) : ∀ᶠ z in atTop ×ˢ 𝓝 p,
      z.2 ∈ U z.1 ↔ χ z.1 z.2 ∈ F z.1 := by
    filter_upwards [he p hp, h.cal hp] with z hv c
    rw [hv, mem_sep_iff, c, sub_eq_zero, and_comm]
  have surj : ∀ᶠ i in atTop, ∀ q ∈ F i, q ∈ χ i '' U i := by
    apply (h.mask.zeros hm).on
    intro q hq
    obtain ⟨p, hp, rfl⟩ := h.ok.cut.surjOn hq
    rw [← h.map_eq hp, eventually_map]
    exact (e p hp).mono fun _ e hm => mem_image_of_mem _ (e.mpr hm)
  have tmp : ∀ᶠ i in atTop, ∀ p ∈ U i, χ i p ∈ F i ∧
      (jacmat (χ i) p).det ≠ 0 ∧ ∀ᶠ q in 𝓝 p, f i (χ i q) = q 0 - v := by
    apply hu.on
    intro p hp
    filter_upwards [e p hp, h.det hp, egerm (h.cal hp)] with z e d c m using ⟨e.mp m, d, c⟩
  filter_upwards [surj, tmp, h.inj hu, hd, h.mask.label hm hle] with i s t inj d l
  refine upgraded hk ⟨hc i, ?_, ⟨fun _ hp => (t _ hp).1, inj, fun _ => s _⟩,
    fun hp => (t _ hp).2.2, fun hp => ⟨(d _ hp).of_le hk, (t _ hp).2.1⟩⟩ d
  rw [Nat.cast_one] at l
  exact l

end Motion
end Part

end

/-!
## Upper convergence of moving cuts
-/

section
lemma hugs_cut {k : ℕ∞ω} {ci : ℕ → Cut} {c : Cut} (h : c.Regular k)
    (hv : ∀ᶠ i in atTop, (ci i).v = c.v)
    (ht : ∀ n, rad n = 1 →
      Tendsto (fun z : ℕ × V 3 => (ci z.1).edge z.2) (atTop ×ˢ 𝓝 n) (𝓝 (c.edge n))) :
    Hugs c.cut (fun i => (ci i).cut) where
  all {P} hp := by
    let K := Icc 0 (2 : ℝ) ×ˢ {n : V 3 | rad n = 1}
    let A := fun x : ℝ × V 3 => ap c.v x.1 x.2
    have hk : IsCompact K := isCompact_Icc.prod (isCompact_rad_eq 1)
    have hc : Continuous A := continuous_ap.comp (continuous_const.prodMk continuous_id)
    have hm : ∀ᶠ i in atTop, ∀ x ∈ K, x.1 ≤ (ci i).edge x.2 → P i (A x) := by
      apply hk.eventually_all
      intro x hx
      rcases le_or_gt x.1 (c.edge x.2) with hw | hw
      · exact (evia (hc.tendsto x) (hp _ (h.ap_cut hx.2 ⟨hx.1.1, hw⟩))).mono fun _ h _ => h
      · have t := (ht _ hx.2).comp
          (tendsto_fst.prodMk ((continuous_snd.tendsto x).comp tendsto_snd))
        exact (t.eventually_lt ((continuous_fst.tendsto x).comp tendsto_snd) hw).mono
          fun _ h hw => (h.not_ge hw).elim
    filter_upwards [hm, hv] with i m v p ⟨pv, pw, pl, pu⟩
    have eq : A (W p, N p) = p := by simpa only [A, pv, v] using ap_WN p
    exact eq ▸ m _ ⟨⟨pl, pw.le⟩, rad_N pw⟩ pu

namespace Cut

structure Move (k : ℕ) (ci : ℕ → Cut) (c : Cut) : Prop where
  regular : c.Regular k
  v (i) : (ci i).v = c.v
  seam {n} : rad n = 1 → TendsCAt k atTop (fun i => (ci i).seam) c.seam n
  edge {n} : rad n = 1 → TendsCAt k atTop (fun i => (ci i).edge) c.edge n

namespace Move
variable {k : ℕ} {ci : ℕ → Cut} {c : Cut} (h : Move k ci c)
include h

lemma valid : ∀ᶠ i in atTop, (ci i).Regular k := by
  have fin := (nat_lt_smooth k).ne
  suffices ∀ᶠ i in atTop, ∀ n ∈ {n : V 3 | rad n = 1},
      (0 < (ci i).seam n ∧ (ci i).seam n < (ci i).edge n ∧ (ci i).edge n < 2) ∧
      ContDiffAt ℝ k (ci i).seam n ∧ ContDiffAt ℝ k (ci i).edge n from
    this.mono fun _ h => ⟨fun hn => (h _ hn).1, fun hn => (h _ hn).2.1, fun hn => (h _ hn).2.2⟩
  apply (isCompact_rad_eq 1).eventually_all
  intro n hn
  obtain ⟨a, b, d⟩ := h.regular.bounds hn
  have s := h.seam hn
  have e := h.edge hn
  filter_upwards [s.tendsto.eventually (lt_mem_nhds a), s.tendsto.eventually_lt e.tendsto b,
    e.tendsto.eventually (gt_mem_nhds d), s.eventually_contDiffAt le_rfl fin,
    e.eventually_contDiffAt le_rfl fin] with _ a b d s e using ⟨⟨a, b, d⟩, s, e⟩

lemma cut : Hugs c.cut (fun i => (ci i).cut) :=
  hugs_cut h.regular (.of_forall h.v) (fun _ hn => (h.edge hn).tendsto)

lemma tseam {p} (hw : W p < 2) : Tendsto (fun z : ℕ × V 4 => (ci z.1).seam (N z.2))
    (atTop ×ˢ 𝓝 p) (𝓝 (c.seam (N p))) :=
  (h.seam (rad_N hw)).tendsto.comp
    (tendsto_fst.prodMk ((cd_N (k := 0) hw).continuousAt.tendsto.comp tendsto_snd))

lemma tedge {p} (hw : W p < 2) : Tendsto (fun z : ℕ × V 4 => (ci z.1).edge (N z.2))
    (atTop ×ˢ 𝓝 p) (𝓝 (c.edge (N p))) :=
  (h.edge (rad_N hw)).tendsto.comp
    (tendsto_fst.prodMk ((cd_N (k := 0) hw).continuousAt.tendsto.comp tendsto_snd))

lemma lo : Hugs c.lo (fun i => (ci i).lo) :=
  h.cut.refine (.of_forall fun _ _ hx => hx.1) fun p hp hn =>
    ((h.tseam hp.2.1).eventually_lt ((continuous_W.tendsto p).comp tendsto_snd)
      (lt_of_not_ge fun hx => hn ⟨hp, hx⟩)).mono fun _ h hz => h.not_ge hz.2

lemma miss {p} (hp : p ∈ c.cut) (hn : p ∉ c.hi) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 ∉ (ci z.1).hi :=
  (((continuous_W.tendsto p).comp tendsto_snd).eventually_lt (h.tseam hp.2.1)
    (lt_of_not_ge fun hx => hn ⟨hp, hx⟩)).mono fun _ h hz => h.not_ge hz.2

lemma hi : Hugs c.hi (fun i => (ci i).hi) :=
  h.cut.refine (.of_forall fun _ _ hx => hx.1) fun _ => h.miss

lemma knot : Hugs (c.lo ∩ c.hi) (fun i => (ci i).lo ∩ (ci i).hi) :=
  h.lo.refine (.of_forall fun _ => inter_subset_left) fun _ hp hn =>
    (h.miss hp.1 (fun hx => hn ⟨hp, hx⟩)).mono fun _ h hz => h hz.2

end Move
end Cut

end

/-!
## Stability of transverse crossings

For a section given by a transverse zero, `Crossing.solve` gives
the moving coordinate of the new face section (the root). This is
a local IFT applied with a *consistent* choice of roots across
overlapping neighborhoods: nearest to the old section. The angular
functions are defined in full neighborhoods of sphere points,
with radial extensions of corrections as necessary.

`Crossing.sign` then translates a sign condition into comparison
of $w$ with this root, only on the sphere and cut.
-/

section
variable {n : V 3} {k : ℕ∞ω}

open SmoothBranching.Sphere

private lemma solve_small {r : ℕ → V 3 × ℝ → ℝ} {f : V 3 × ℝ → ℝ}
    (hk : 1 ≤ k) (h : TendsCAt k atTop r f (n, 0)) (hz : ∀ᶠ x in 𝓝 n, f (x, 0) = 0)
    (hi : (fderiv ℝ (fun w => f (n, w)) 0).IsInvertible) :
    TendsCAt k atTop (fun i => nearZero (r i)) (fun _ => 0) n ∧
    ∀ᶠ z in atTop ×ˢ 𝓝 n, r z.1 (z.2, nearZero (r z.1) z.2) = 0 := by
  obtain ⟨t, s, _⟩ := nearZero_tends h hk hz.self_of_nhds hi
  exact ⟨t.congr (.of_forall fun _ => rfl) (hz.mono fun _ hx => nearZero_zero hx), s⟩

/-- Transverse positive crossing in AP coordinates, under perturbation. -/
structure Crossing (k : ℕ∞ω) (v : ℝ) (e : V 3 → ℝ) (f : V 4 → ℝ)
    (u : ℕ → V 4 → ℝ) : Prop where
  hk : 1 ≤ k
  at_root {n : V 3} : rad n = 1 →
    let p := ap v (e n) n
    e n < 2 ∧ ContDiffAt ℝ k e n ∧ f p = 0 ∧ TendsCAt k atTop u f p ∧
      0 < fderiv ℝ f p (inward p)

/-- Roots of perturbed equations approaching a given section. -/
structure Roots (k : ℕ∞ω) (v : ℝ) (e : V 3 → ℝ)
    (u : ℕ → V 4 → ℝ) (s : ℕ → V 3 → ℝ) : Prop where
  tends {n : V 3} : rad n = 1 → TendsCAt k atTop s e n
  root {n : V 3} : rad n = 1 → ∀ᶠ z in atTop ×ˢ 𝓝 n,
    rad z.2 = 1 → u z.1 (ap v (s z.1 z.2) z.2) = 0

/-- $r$ and $a-b$ have the same sign. -/
structure Sense (r a b : ℝ) : Prop where
  nonpos : r ≤ 0 ↔ a ≤ b
  nonneg : 0 ≤ r ↔ b ≤ a

namespace Sense
variable {r a b : ℝ}

lemma zero (h : Sense r a b) : r = 0 ↔ a = b := by
  rw [le_antisymm_iff, h.nonpos, h.nonneg, ← le_antisymm_iff]

lemma pos (hr : 0 < r) (h : b < a) : Sense r a b :=
  ⟨iff_of_false hr.not_ge h.not_ge, iff_of_true hr.le h.le⟩

lemma neg (hr : r < 0) (h : a < b) : Sense r a b :=
  ⟨iff_of_true hr.le h.le, iff_of_false hr.not_ge h.not_ge⟩

lemma of_neg (h : Sense (-r) a b) : Sense r b a :=
  ⟨by simpa using h.nonneg, by simpa using h.nonpos⟩
end Sense

namespace Crossing

variable {v : ℝ} {e : V 3 → ℝ} {f : V 4 → ℝ} {u : ℕ → V 4 → ℝ}
  (h : Crossing k v e f u)
include h

lemma solve : ∃ s, Roots k v e u s := by
  let A := fun z : V 3 × ℝ => ap v (e (dir z.1) + z.2) (dir z.1)
  let r := fun i => u i ∘ A
  have step (n) (hn : rad n = 1) :
      TendsCAt k atTop (fun i => nearZero (r i)) (fun _ => 0) n ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 n, r z.1 (z.2, nearZero (r z.1) z.2) = 0 := by
    obtain ⟨hw, cd, _, t, d⟩ := h.at_root hn
    have he : A (n, 0) = ap v (e n) n := by simp [A, dir_eq hn]
    have hn0 := rad_pos_iff.mp (zero_lt_one.trans_eq hn.symm)
    have c : ContDiffAt ℝ k A (n, 0) := by
      have g : ContDiffAt ℝ k (dir ∘ Prod.fst) (n, (0:ℝ)) :=
        (contDiffAt_dir hn0).comp _ contDiffAt_fst
      have cd' : ContDiffAt ℝ k e ((dir ∘ Prod.fst) (n, (0:ℝ))) := by
        simpa only [Function.comp_apply, dir_eq hn] using cd
      exact cd_ap.contDiffAt.comp _ (contDiffAt_const.prodMk
        (((cd'.comp _ g).add contDiffAt_snd).prodMk g))
    apply solve_small (f := f ∘ A) h.hk (c.tendsCAt.andThen (he.symm ▸ t))
    · filter_upwards [eventually_ne_nhds hn0] with x hx
      simpa [A] using (h.at_root (rad_dir hx)).2.2.1
    · dsimp [A]
      rw [dir_eq hn]
      have dh := ((t.contDiffAt.of_le h.hk).differentiableAt one_ne_zero).hasFDerivAt
      have dv := (dh.comp_hasDerivAt _ (ap_hasDerivAt v hw hn)).comp_of_eq 0
        ((hasDerivAt_id' 0).const_add (e n)) (by simp)
      rw [mul_one] at dv
      exact ⟨_, (dv.hasFDerivAt_equiv d.ne').fderiv.symm⟩
  refine ⟨fun i n => e n + nearZero (r i) n, ?_, ?_⟩
  · intro n hn
    exact ((h.at_root hn).2.1.tendsCAt.add (step _ hn).1).congr
      (.of_forall fun _ => rfl) (.of_forall fun _ => add_zero _)
  · intro n hn
    filter_upwards [(step _ hn).2] with z hz hn'
    simpa only [r, A, Function.comp_apply, dir_eq hn'] using hz

lemma der_pos (hn : rad n = 1) :
    ∀ᶠ z in atTop ×ˢ 𝓝 (ap v (e n) n), DifferentiableAt ℝ (u z.1) z.2 ∧
      0 < fderiv ℝ (u z.1) z.2 (inward z.2) := by
  obtain ⟨hw, _, _, t, d⟩ := h.at_root hn
  have hw' : W (ap v (e n) n) < 2 := by rwa [W_ap _ hw hn]
  have tv := (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (((t.of_le h.hk).fderiv_right (m := 0) (by simp)).tendsto.prodMk_nhds
      ((cd_inward (k := 0) hw').continuousAt.tendsto.comp tendsto_snd))
  filter_upwards [tv.eventually (lt_mem_nhds d), t.eventually_contDiffAt h.hk (by decide)]
    with z hz cd using ⟨cd.differentiableAt one_ne_zero, hz⟩

private lemma mono (hn : rad n = 1) :
    ∃ S ∈ 𝓝 (e n), ∀ᶠ z in atTop ×ˢ 𝓝 n, rad z.2 = 1 →
      StrictMonoOn (fun w => u z.1 (ap v w z.2)) S := by
  have hc : Continuous (fun z : V 3 × ℝ => ap v z.2 z.1) :=
    continuous_ap.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
  have ev := evia (hc.tendsto (n, e n)) (h.der_pos hn)
  rw [nhds_prod_eq] at ev
  obtain ⟨_, a, _, bw, d⟩ := eventually_prod_iff.mp (tendsto_prodAssoc.eventually ev)
  obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhds_iff.mp (bw.and (gt_mem_nhds (h.at_root hn).1))
  refine ⟨_, Metric.ball_mem_nhds _ hδ, ?_⟩
  filter_upwards [a] with z hi hz
  let g := fun w => u z.1 (ap v w z.2)
  have hv w (hw : w ∈ Metric.ball (e n) δ) :
      ContinuousAt g w ∧ 0 < deriv g w := by
    obtain ⟨df, pos⟩ := d hi (sub hw).1
    have dg := df.hasFDerivAt.comp_hasDerivAt _ (ap_hasDerivAt v (sub hw).2 hz)
    exact ⟨dg.continuousAt, dg.deriv.symm ▸ pos⟩
  exact strictMonoOn_of_deriv_pos (convex_ball _ _)
    (fun x hx => (hv x hx).1.continuousWithinAt)
    (fun x hx => (hv x (interior_subset hx)).2)

lemma sign {s} (hs : Roots k v e u s) {p : V 4}
    (hw : W p < 2) (he : W p = e (N p)) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 0 = v →
      Sense (u z.1 z.2) (W z.2) (s z.1 (N z.2)) := by
  have hn := rad_N hw
  obtain ⟨S, d, m⟩ := h.mono hn
  have hc := (cd_N (k := 0) hw).continuousAt
  filter_upwards [evia hc.tendsto (m.and ((hs.root hn).and ((hs.tends hn).tendsto.eventually d))),
    tendsto_snd.eventually (continuous_W.continuousAt.eventually (gt_mem_nhds hw)),
    tendsto_snd.eventually ((continuous_W.tendsto p).eventually
      (he.symm ▸ d : S ∈ 𝓝 (W p)))] with z ⟨m, hz, hs⟩ hw d v'
  have e : ap v (W z.2) (N z.2) = z.2 := by simpa [v'] using ap_WN z.2
  have m := m (rad_N hw)
  constructor
  · simpa only [e, hz (rad_N hw)] using m.le_iff_le d hs
  · simpa only [e, hz (rad_N hw)] using m.le_iff_le hs d

end Crossing

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
