module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Objective
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone

/-!
# Crossing a seam

Two objectives end and begin on the same seam; chart transitions
there are given by a fixed germ. We know limit specks reach the start
of the right-hand objective. The stain seen there is only in the
causal future. And the left-limiting stain on the seam is sparse
(at most one point, locally). Then we must have limit specks reaching
into the left-hand objective.

We zoom into the earlier objective, using the fixed transition.
This gives two objectives good up to the seam in common coordinates.
They fuse to a full objective, still focused. It must splay in specks
and stain, and this can happen only to the left.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

/-!
## A fixed change of coordinates for an objective

We transport focus. The change needs only to be a C² local diffeomorphism,
as a germ. It can locally identify two different side conditions.
-/

sb_fix_matrix
attribute [local irreducible] CdWithinAt

section
variable {β : V 4 → V 4} {x : V 4}

/-- A germ of coordinate change. -/
public structure Turn (β : V 4 → V 4) (x : V 4) : Prop where
  cd : CdAt (flat 4) (flat 4) 2 β x
  det : (jac (flat 4) (flat 4) β x).det ≠ 0

lemma Turn.eventually (h : Turn β x) : ∀ᶠ y in 𝓝 x, Turn β y := by
  filter_upwards [h.cd.eventually reg_flat reg_flat (by decide),
    h.cd.eventually_det_ne (by decide) h.det] with y cd det using ⟨cd, det⟩

lemma Turn.map (h : Turn β x) : map β (𝓝 x) = 𝓝 (β x) :=
  h.cd.map_nhds_eq (by decide) h.det

lemma Turn.inj (h : Turn β x) : ∀ᶠ y in 𝓝 x, β y = β x → y = x := by
  obtain ⟨e, hx, eq, _⟩ := h.cd.local_inverse (by decide) h.det
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  rw [eq hy, eq hx]
  exact e.injOn hy hx

public lemma Turn.closure (h : Turn β x) {s : Set (V 4)} :
    x ∈ closure (β ⁻¹' s) ↔ β x ∈ closure s := by
  rw [mem_closure_iff_frequently, mem_closure_iff_frequently, ← h.map, frequently_map]
  rfl

lemma Turn.trace (h : Turn β x) (s : ℕ → Set (V 4)) :
    x ∈ trace (fun i => β ⁻¹' s i) ↔ β x ∈ trace s := by
  constructor
  · rintro ⟨y, hy, ym⟩
    exact ⟨_, h.cd.continuousAt.tendsto.comp hy, ym⟩
  · rintro ⟨y, hy, ym⟩
    refine select_near fun U u => ?_
    have hi : β '' U ∈ 𝓝 (β x) := by rw [← h.map]; exact image_mem_map u
    filter_upwards [hy.eventually hi, ym] with i ih im
    obtain ⟨z, hz, eq⟩ := ih
    exact ⟨z, hz, mem_preimage.mpr (eq.symm ▸ im)⟩

/-! ## Convergence through a change of coordinates -/

namespace Tracks
open SmoothBranching.Cone.Extensions SmoothBranching.Extensions
variable {G H : ℕ → Lor (flat 4)} {g h : Lor (flat 4)} {y : ℕ → V 4}

public lemma congr (t : Tracks G y g x)
    (e : ∀ᶠ i in beam, (G i).cone =ᶠ[𝓝 (y i)] (H i).cone)
    (e₀ : g.cone =ᶠ[𝓝 x] h.cone) :
    Tracks H y h x := by
  constructor
  · rw [← e₀.eq_of_nhds]
    exact t.1.congr' (e.mono fun _ eq => eq.eq_of_nhds)
  · exact t.2.congr (e.mono fun _ eq => eq.fun_comp Cone.g) (e₀.fun_comp Cone.g)

lemma pullback (t : Tracks G (β ∘ y) g (β x)) (good : (g.cone (β x)).Good)
    (hy : Tendsto y beam (𝓝 x)) (b : Turn β x) :
    Tracks (fun i => (G i).pullback (flat 4) β) y (g.pullback (flat 4) β) x := by
  have hβ := cdAt_flat_iff.mp b.cd
  let J := jac (flat 4) (flat 4) β
  have hj : ContDiffAt ℝ 1 J x := by
    rw [show J = jacmat β from funext fun _ => jac_flat]
    exact hβ.jacmat le_rfl
  have tj := hj.tendsJet (n := 1) hy
  constructor
  · exact t.1.cone_pull tj.tendsto good b.det
  · have tg := ((hβ.of_le (by decide)).tendsJet (n := 1) hy).andThen t.2
    have hp : ∀ p : Mat 4 4 × Mat 4 4, ContDiffAt ℝ 1 (fun z => pull z.1 z.2) p := by
      intro p
      have h₁ : ContDiffAt ℝ 1 Prod.fst p := contDiffAt_fst
      have h₂ : ContDiffAt ℝ 1 Prod.snd p := contDiffAt_snd
      exact (h₂.matrix_transpose.matrix_mul h₁).matrix_mul h₂
    have ht := (tg.prodMk tj).post (hp _)
    exact ht

end Tracks

section
variable {M N P : Mfd 4}

lemma cone_congr (g : Lor N) {f k : M → N} {x : M} (eq : f =ᶠ[𝓝 x] k) :
    (g.pullback M f).cone =ᶠ[𝓝 x] (g.pullback M k).cone := by
  filter_upwards [eq.eventuallyEq_nhds] with y e
  change (g.cone (f y)).pull (jac M N f y) = (g.cone (k y)).pull (jac M N k y)
  rw [jac_congr e, e.eq_of_nhds]

lemma cone_comp (g : Lor P) {f : M → N} {k : N → P} {x : M}
    (ck : CdAt N P 1 k (f x)) (cf : CdAt M N 1 f x) :
    (g.pullback M (k ∘ f)).cone =ᶠ[𝓝 x] ((g.pullback N k).pullback M f).cone := by
  have near := ck.eventually N.reg_one P.reg_one (by decide)
  filter_upwards [cf.eventually M.reg_one N.reg_one (by decide), cf.continuousAt.eventually near]
    with y df dk
  change (g.cone (k (f y))).pull (jac M P (k ∘ f) y) = _
  rw [jac_comp y dk df, Cone.pull_mul]
  rfl

end

/-! ## Zooming an objective -/

namespace Objective
variable {F : Film} {o : Objective F} {side small : Set (V 4)} {i : ℕ}

/-- Re-index a film chart. All of `pre`, `mark`, `speck`, `stain`, `clean`
are then re-indexed by taking preimage. -/
@[expose] public def zoom (o : Objective F) (β : V 4 → V 4) : Objective F where
  cell i := β ⁻¹' o.cell i
  e i := o.e i ∘ β

public lemma Good.zoom (h : o.Good side i (β x)) (b : Turn β x)
    (eq : ∀ᶠ y in 𝓝 x, β y ∈ side ↔ y ∈ small) :
    (o.zoom β).Good small i x where
  here := h.here
  side_mem := eq.self_of_nhds.mp h.side_mem
  dense := b.closure.mpr h.dense
  nbd := by
    intro ret
    apply eventually_nhdsWithin_iff.mpr
    have n := b.cd.continuousAt.eventually (eventually_nhdsWithin_iff.mp (h.nbd ret))
    filter_upwards [eq, n] with y e n using fun hy => n (e.mpr hy)
  maps := h.maps
  cd := h.cd.comp (M := flat 4) x b.cd
  det := by
    change (jac (flat 4) (F.S i).N (o.e i ∘ β) x).det ≠ 0
    rw [jac_comp (M := flat 4) x (h.cd.of_le (by decide)) (b.cd.of_le (by decide)), Matrix.det_mul]
    exact mul_ne_zero h.det b.det

public lemma Good.zoom_met (h : o.Good side i (β x)) (b : Turn β x) :
    ((o.zoom β).met i).cone =ᶠ[𝓝 x] ((o.met i).pullback (flat 4) β).cone :=
  cone_comp _ (h.cd.of_le (by decide)) (b.cd.of_le (by decide))

lemma Focused.zoom (h : o.Focused (β x) side) (hv : F.Valid) (b : Turn β x)
    (eq : ∀ᶠ y in 𝓝 x, β y ∈ side ↔ y ∈ small) :
    (o.zoom β).Focused x small where
  fits := by
    intro y hy hm
    have bn := hy.eventually b.eventually
    have hm' := (bn.and hm).mono fun i ⟨bi, mi⟩ => bi.closure.mp mi
    have near := h.fits _ (b.cd.continuousAt.tendsto.comp hy) hm'
    filter_upwards [near, bn, hy.eventually eq.eventually_nhds] with i g bi e using g.zoom bi e
  center := (b.trace _).mpr h.center
  anchor := h.anchor.zoom b eq
  zero := h.zero
  conv := by
    intro y hy hm
    have hy' := b.cd.continuousAt.tendsto.comp hy
    have t : Tracks o.met (β ∘ y) (o.met 0) (β x) := h.conv _ hy' hm
    have near := h.fits _ hy' (hm.mono fun _ m => subset_closure m)
    exact (t.pullback (h.anchor.good hv) hy b).congr
      ((near.and (hy.eventually b.eventually)).mono fun _ ⟨g, bi⟩ => (g.zoom_met bi).symm)
      (h.anchor.zoom_met b).symm
  clear := by
    filter_upwards [b.eventually, b.cd.continuousAt.eventually h.clear] with y t hy using
      fun hm => (t.trace _).mpr (hy ((t.trace _).mp hm))

end Objective

end

/-! ## Linking objectives through a seam -/

namespace Objective
variable {F : Film} {L R : Objective F} {x y : V 4} {a : ℝ}

public structure Head (R : Objective F) (x : V 4) (a : ℝ) : Prop where
  base : x 0 = a
  focus : R.Focused x {p | a ≤ p 0}
  hit : x ∈ trace R.speck
  forward : ∀ U ∈ 𝓝 x, ∀ᶠ y in 𝓝 x, y ∈ trace R.stain → (R.met 0).Causal U x y

/-- Compatible objective germs on two sides of a seam. The transition
β, from right coordinates to left, can be chosen fixed over the film.
Here `f` cuts out the seam in left coordinates (in right coordinates,
just set the time coordinate equal to a constant). -/
@[expose] public def Link (L R : Objective F) (f : V 4 → ℝ) (a : ℝ) (x y : V 4) : Prop :=
  ∃ β, Turn β y ∧ β y = x ∧
    ∀ᶠ p in 𝓝 y,
      (f (β p) ≤ 0 ↔ p 0 ≤ a) ∧
      (0 ≤ f (β p) ↔ a ≤ p 0) ∧
      (p 0 = a → ∀ i, (β p ∈ L.cell i ↔ p ∈ R.cell i) ∧
        (p ∈ R.cell i → L.e i ∘ β =ᶠ[𝓝 p] R.e i))

/-! ## Fusing objectives in the same coordinates -/

def fuse (L R : Objective F) (a : ℝ) : Objective F where
  cell i := L.cell i ∪ R.cell i
  e i p := if p 0 ≤ a then L.e i p else R.e i p

lemma met_eq {i : ℕ} (eq : L.e i =ᶠ[𝓝 x] R.e i) :
    (L.met i).cone =ᶠ[𝓝 x] (R.met i).cone :=
  cone_congr (M := flat 4) (F.S i).g eq

lemma Good.copy {side : Set (V 4)} {i : ℕ} (g : L.Good side i x)
    (eq : L.e i =ᶠ[𝓝 x] R.e i) (sub : L.cell i ⊆ R.cell i)
    (n : R.e i x ∈ (F.S i).R → R.cell i ∈ 𝓝 x) :
    R.Good univ i x where
  here := sub g.here
  side_mem := mem_univ _
  dense := by
    apply mem_closure_iff_frequently.mpr
    exact ((mem_closure_iff_frequently.mp g.dense).and_eventually eq).mono
      fun _ ⟨m, e⟩ => ⟨sub m.1, mem_preimage.mpr (e ▸ m.2)⟩
  nbd h := mem_nhdsWithin_of_mem_nhds (n h)
  maps := eq.eq_of_nhds ▸ g.maps
  cd := g.cd.congr_of_eventuallyEq eq.symm
  det := by rw [← jac_congr (M := flat 4) (N := (F.S i).N) eq]; exact g.det

lemma fuse_same {i : ℕ} (eq : L.e i =ᶠ[𝓝 x] R.e i) :
    L.e i =ᶠ[𝓝 x] (L.fuse R a).e i := by
  filter_upwards [eq] with p e
  simp only [fuse, e, ite_self]

structure Pair (L R : Objective F) (a : ℝ) (x : V 4) : Prop where
  seam : x 0 = a
  left : L.Focused x {p | p 0 ≤ a}
  right : R.Focused x {p | a ≤ p 0}
  lap : ∀ᶠ p in 𝓝 x, p 0 = a → ∀ i,
    (p ∈ L.cell i ↔ p ∈ R.cell i) ∧ (p ∈ R.cell i → L.e i =ᶠ[𝓝 p] R.e i)

namespace Pair

structure Patch (L R : Objective F) (a : ℝ) (i : ℕ) (p : V 4) : Prop where
  left : p ∈ L.cell i → L.e i =ᶠ[𝓝 p] (L.fuse R a).e i
  right : p ∈ R.cell i → R.e i =ᶠ[𝓝 p] (L.fuse R a).e i
  good : p ∈ closure ((L.fuse R a).cell i) → (L.fuse R a).Good univ i p

lemma patch {p : V 4} {i : ℕ}
    (gl : p ∈ closure (L.cell i) → L.Good {q | q 0 ≤ a} i p)
    (gr : p ∈ closure (R.cell i) → R.Good {q | a ≤ q 0} i p)
    (lap : p 0 = a → (p ∈ L.cell i ↔ p ∈ R.cell i) ∧
      (p ∈ R.cell i → L.e i =ᶠ[𝓝 p] R.e i)) :
    Patch L R a i p := by
  have sl : L.cell i ⊆ (L.fuse R a).cell i := subset_union_left
  have sr : R.cell i ⊆ (L.fuse R a).cell i := subset_union_right
  by_cases hp : p ∈ closure ((L.fuse R a).cell i)
  swap
  · exact ⟨fun m => (hp (subset_closure (sl m))).elim,
      fun m => (hp (subset_closure (sr m))).elim, fun m => (hp m).elim⟩
  change p ∈ closure (L.cell i ∪ R.cell i) at hp
  rw [closure_union] at hp
  rcases lt_trichotomy (p 0) a with lt | eq | gt
  · have no := fun m => lt.not_ge (gr m).side_mem
    have g := gl (hp.resolve_right no)
    have n : ∀ᶠ q in 𝓝 p, q 0 ≤ a :=
      ((continuous_apply _).tendsto p).eventually (ge_mem_nhds lt)
    have e : L.e i =ᶠ[𝓝 p] (L.fuse R a).e i := n.mono fun _ h => (ite_eq_left h).symm
    refine ⟨fun _ => e, fun m => (no (subset_closure m)).elim,
      fun _ => g.copy e sl fun m => ?_⟩
    have nb := eventually_nhdsWithin_iff.mp (g.nbd (e.eq_of_nhds.symm ▸ m))
    exact (n.and nb).mono fun _ ⟨le, b⟩ => sl (b le)
  · obtain ⟨both, germ⟩ := lap eq
    have here : p ∈ R.cell i := hp.elim (fun m => both.mp (gl m).here) (fun m => (gr m).here)
    have l := gl (subset_closure (both.mpr here))
    have r := gr (subset_closure here)
    have el := fuse_same (a := a) (germ here)
    have er := (germ here).symm.trans el
    refine ⟨fun _ => el, fun _ => er, fun _ => l.copy el sl fun m => ?_⟩
    have nl := eventually_nhdsWithin_iff.mp (l.nbd (el.eq_of_nhds.symm ▸ m))
    have nr := eventually_nhdsWithin_iff.mp (r.nbd (er.eq_of_nhds.symm ▸ m))
    exact (nl.and nr).mono fun q ⟨ql, qr⟩ =>
      (le_total (q 0) a).elim (fun le => sl (ql le)) (fun le => sr (qr le))
  · have no := fun m => gt.not_ge (gl m).side_mem
    have g := gr (hp.resolve_left no)
    have n : ∀ᶠ q in 𝓝 p, a < q 0 :=
      ((continuous_apply _).tendsto p).eventually (lt_mem_nhds gt)
    have e : R.e i =ᶠ[𝓝 p] (L.fuse R a).e i := n.mono fun _ h => (ite_eq_right h.not_ge).symm
    refine ⟨fun m => (no (subset_closure m)).elim, fun _ => e,
      fun _ => g.copy e sr fun m => ?_⟩
    have nb := eventually_nhdsWithin_iff.mp (g.nbd (e.eq_of_nhds.symm ▸ m))
    exact (n.and nb).mono fun _ ⟨gt, b⟩ => sr (b gt.le)

variable (pair : Pair L R a x)
include pair

lemma base : Patch L R a 0 x :=
  patch (fun _ => pair.left.anchor) (fun _ => pair.right.anchor)
    (fun e => pair.lap.self_of_nhds e 0)

lemma here (p : ℕ → V 4) (hp : Tendsto p beam (𝓝 x)) :
    ∀ᶠ i in beam, Patch L R a i (p i) := by
  filter_upwards [Ultrafilter.eventually_imp.mpr (pair.left.fits p hp),
    Ultrafilter.eventually_imp.mpr (pair.right.fits p hp), hp.eventually pair.lap]
    with i gl gr lap using patch gl gr (fun e => lap e i)

/-- Trace combines by union. This works for all the markings. -/
lemma split (s : Objective F → ℕ → Set (V 4)) (P : (i : ℕ) → (F.S i).N → Prop)
    (rule : ∀ o i p, p ∈ s o i ↔ p ∈ o.cell i ∧ P i (o.e i p)) :
    ∀ᶠ y in 𝓝 x, y ∈ trace (s (L.fuse R a)) ↔ y ∈ trace (s L) ∨ y ∈ trace (s R) := by
  obtain ⟨U, u, near⟩ := uniform (P := Patch L R a) pair.here
  filter_upwards [eventually_eventually_nhds.mpr u] with y uy
  constructor
  · rintro ⟨p, hp, pm⟩
    have either : ∀ᶠ i in beam, p i ∈ s L i ∨ p i ∈ s R i := by
      filter_upwards [pm, near, hp.eventually uy] with i m h u
      rw [rule, rule]
      obtain ⟨l | r, t⟩ := (rule _ _ _).mp m
      · exact .inl ⟨l, ((h _ u).left l).eq_of_nhds.symm ▸ t⟩
      · exact .inr ⟨r, ((h _ u).right r).eq_of_nhds.symm ▸ t⟩
    exact (Ultrafilter.eventually_or.mp either).imp
      (fun m => ⟨_, hp, m⟩) (fun m => ⟨_, hp, m⟩)
  · rintro (⟨p, hp, pm⟩ | ⟨p, hp, pm⟩)
    · refine ⟨p, hp, ?_⟩
      filter_upwards [pm, near, hp.eventually uy] with i m h u
      obtain ⟨l, t⟩ := (rule _ _ _).mp m
      exact (rule _ _ _).mpr ⟨.inl l, ((h _ u).left l).eq_of_nhds ▸ t⟩
    · refine ⟨p, hp, ?_⟩
      filter_upwards [pm, near, hp.eventually uy] with i m h u
      obtain ⟨r, t⟩ := (rule _ _ _).mp m
      exact (rule _ _ _).mpr ⟨.inr r, ((h _ u).right r).eq_of_nhds ▸ t⟩

lemma focus : (L.fuse R a).Focused x univ := by
  have bmem : x ∈ (L.fuse R a).cell 0 := .inl pair.left.zero.1
  have le := pair.base.left pair.left.zero.1
  have re := pair.base.right pair.right.zero.1
  have markers := pair.split mark (fun i q => q ∉ (F.S i).R) (fun _ _ _ => Iff.rfl)
  refine
    { fits := ?_
      center := markers.self_of_nhds.mpr (.inl pair.left.center)
      anchor := pair.base.good (subset_closure bmem)
      zero := ⟨bmem, fun ret => pair.left.zero.2 (mem_preimage.mpr (le.eq_of_nhds.symm ▸ ret))⟩
      conv := ?_
      clear := ?_ }
  · exact fun p hp m => ((pair.here p hp).and m).mono fun _ h => h.1.good h.2
  · intro p hp m
    change ∀ᶠ i in beam, p i ∈ L.cell i ∨ p i ∈ R.cell i at m
    have near := pair.here p hp
    rcases Ultrafilter.eventually_or.mp m with l | r
    · exact Tracks.congr (pair.left.conv p hp l)
        ((near.and l).mono fun _ h => met_eq (h.1.left h.2)) (met_eq le)
    · exact Tracks.congr (pair.right.conv p hp r)
        ((near.and r).mono fun _ h => met_eq (h.1.right h.2)) (met_eq re)
  · have cleans := pair.split clean (fun i q => q ∉ (F.S i).R ∧ q ∉ F.Spoiled i)
      (fun _ _ _ => and_assoc)
    filter_upwards [markers, cleans, pair.left.clear, pair.right.clear] with y m c l r using
      fun h => c.mpr ((m.mp h).imp l r)

end Pair

end Objective

section
variable {M : Mfd 4} {g h : Lor M}

lemma share {U : Set M} {x y : M} (c : g.Causal U x y)
    (eq : EqOn g.cone h.cone U) : h.Causal U x y := by
  refine c.change ?_
  intro p hp v
  unfold Lor.causal
  rw [eq hp]
  exact id

end

namespace Objective
variable {F : Film} {L R : Objective F} {x y : V 4} {a : ℝ}

lemma Head.right (hr : R.Head x a) :
    ∀ᶠ y in 𝓝 x, y ∈ trace R.speck → a ≤ y 0 := by
  obtain ⟨U, u, good⟩ := hr.focus.fits.near
  filter_upwards [eventually_eventually_nhds.mpr u] with y uy
  rintro ⟨p, hp, m⟩
  refine ge_of_tendsto ((continuous_apply (0 : Fin 4)).continuousAt.tendsto.comp hp) ?_
  filter_upwards [good, hp.eventually uy, m] with i g ih im using
    (g _ ih (subset_closure im.1)).side_mem

variable [Lor.PathTheory] [Lor.PushAPI] [Barrier.LocalAPI]

lemma Pair.back (pair : Pair L R a x) (hv : F.Valid) (hr : R.Head x a)
    (sparse : ∀ᶠ y in 𝓝 x, y ∈ trace L.stain → y ≠ x → y 0 < a) :
    ∃ᶠ y in 𝓝 x, y ∈ trace L.stain ∧ y ∈ trace L.speck ∧ y 0 < a := by
  have specks := pair.split speck (fun i q => q ∈ F.K i) (fun _ _ _ => Iff.rfl)
  have stains := pair.split stain (fun i q => q ∉ (F.S i).R ∧ q ∈ F.Spoiled i)
    (fun _ _ _ => and_assoc)
  have eq := met_eq (pair.base.right hr.focus.zero.1)
  obtain ⟨U, u, freq⟩ := pair.focus.splay hv (specks.self_of_nhds.mpr (.inr hr.hit))
  have fw := hr.forward _ (inter_mem u eq)
  refine (freq.and_eventually (specks.and (stains.and
    (sparse.and (hr.right.and fw))))).mono ?_
  rintro y ⟨⟨speck, stain, no⟩, sp, st, sparse, right, fw⟩
  have ne : y ≠ x := by
    rintro rfl
    exact no (.refl (mem_of_mem_nhds u))
  rcases st.mp stain with l | r
  · have lt := sparse l ne
    exact ⟨l, (sp.mp speck).resolve_right (fun m => lt.not_ge (right m)), lt⟩
  · exact (no ((share (fw r) (fun _ m => m.2)).mono inter_subset_left)).elim

/-- Follow accumulated specks backward through a seam. -/
public lemma Link.back {f : V 4 → ℝ} (h : L.Link R f a x y) (hv : F.Valid)
    (hl : L.Focused x {p | f p ≤ 0}) (hr : R.Head y a)
    (sparse : ∀ᶠ p in 𝓝 x, p ∈ trace L.stain → p ≠ x → f p < 0) :
    ∃ᶠ p in 𝓝 x, p ∈ trace L.stain ∧ p ∈ trace L.speck ∧ f p < 0 := by
  obtain ⟨β, t, rfl, link⟩ := h
  have pair : Pair (L.zoom β) R a y :=
    ⟨hr.base, hl.zoom hv t (link.mono fun _ z => z.1), hr.focus,
      link.mono fun _ z => z.2.2⟩
  have sp : ∀ᶠ p in 𝓝 y, p ∈ trace (L.zoom β).stain → p ≠ y → p 0 < a := by
    filter_upwards [t.cd.continuousAt.eventually sparse, link, t.eventually, t.inj]
      with p s z u inj
    intro m ne
    exact not_le.mp fun le => (s ((u.trace _).mp m) (ne ∘ inj)).not_ge (z.2.1.mpr le)
  apply t.cd.continuousAt.tendsto.frequently
  refine ((pair.back hv hr sp).and_eventually (t.eventually.and link)).mono ?_
  rintro p ⟨⟨m, s, lt⟩, u, z⟩
  exact ⟨(u.trace _).mp m, (u.trace _).mp s, not_le.mp fun le => lt.not_ge (z.2.1.mp le)⟩

end Objective

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT
