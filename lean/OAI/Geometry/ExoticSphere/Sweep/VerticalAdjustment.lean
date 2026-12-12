import OAI.Geometry.Manifold.TransverseHeight
import OAI.Geometry.Skein.FramedFamily.SmoothExtension
import OAI.Geometry.Skein.TangentDirections

/-!
Straighten a family of scalar functions near a vertical edge where its zeros are regular.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.FramedInsertion

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {K : Set X} {L : Set Y}

lemma tube {p : X × Y → Prop} (hL : IsCompact L)
    {x : X} (h : ∀ y ∈ L, ∀ᶠ z in 𝓝 (x, y), p z) :
    ∀ᶠ a in 𝓝 x, ∀ y ∈ L, p (a, y) := by
  have s : {x} ×ˢ L ⊆ interior {z | p z} := by
    rintro ⟨_, y⟩ ⟨rfl, hy⟩
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨u, _, ou, _, xu, sub, k⟩ :=
    generalized_tube_lemma isCompact_singleton hL isOpen_interior s
  filter_upwards [ou.mem_nhds (xu (mem_singleton x))]
    with a ha y hy using interior_subset (k ⟨ha, sub hy⟩)

abbrev bar : Set ℝ := Icc (-1) 1

lemma band_bar : Band ⊆ bar := Ioo_subset_Icc_self

variable {m : ℕ} {A : OpenManifold m}

structure VerticalAdjustment (A : OpenManifold m) where
  val : A.X × ℝ → ℝ
  smoothAt : ∀ z, SmoothAt (A.prod R) R val z
  vert : ∀ p y, LocalDiffeoAt R R (fun y => val (p, y)) y
  off : ∀ p y, y ∉ Band → val (p, y) = y

namespace VerticalAdjustment

variable (s : VerticalAdjustment A)

lemma mono (p) : StrictMono (fun y => s.val (p, y)) := by
  let f (y) := s.val (p, y)
  have hf : Continuous f :=
    continuous_iff_continuousAt.mpr fun y => (s.vert _ y).continuous
  have ne : ∀ a b : ℝ, a < b → f a ≠ f b := by
    intro a b h e
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_zero h hf.continuousOn e
    rw [← fderiv_apply_one_eq_deriv] at hc
    have k : derivAt R R f c (1 : ℝ) = 0 := by
      erw [d_self]
      exact hc
    exact (show (1 : ℝ) ≠ 0 from one_ne_zero) ((s.vert p c).bij.1
      (k.trans (map_zero _).symm))
  have inj : Injective f := fun a b e =>
    le_antisymm (le_of_not_gt fun i => ne b a i e.symm) (le_of_not_gt fun i => ne a b i e)
  rcases hf.strictMono_of_inj inj with h|h
  · exact h
  · have i := h (show (1 : ℝ) < 2 by norm_num)
    simp only [f, s.off p 1 (by norm_num [Band]), s.off p 2 (by norm_num [Band])] at i
    norm_num at i

lemma stay (p) : MapsTo (fun y => s.val (p, y)) bar bar := by
  rintro y ⟨l, r⟩
  have i := (s.mono p).monotone l
  have j := (s.mono p).monotone r
  rw [s.off p _ (by norm_num [Band])] at i
  rw [s.off p 1 (by norm_num [Band])] at j
  exact ⟨i, j⟩

end VerticalAdjustment

variable {K : Set A.X} [T2Space A.X] [SecondCountableTopology A.X]

private lemma adjust_near_closed (hK : IsClosed K) {u} (hu : u ∈ 𝓝ˢ K) (j : A.X × ℝ → ℝ)
    (hsmooth : ∀ z, SmoothAt (A.prod R) R j z) (off : ∀ p y, y ∉ Band → j (p, y) = 0)
    (start : ∀ p ∈ K, ∀ y, j (p, y) = 0) :
    ∃ s : VerticalAdjustment A, (∀ᶠ p in 𝓝ˢ K, ∀ y, s.val (p, y) = y + j (p, y)) ∧
      (∀ p, p ∉ u → ∀ y, s.val (p, y) = y) := by
  let turn p (t y : ℝ) := y + t * j (p, y)
  have tail p t y (hy : y ∉ Band) : turn p t y = y := by
    unfold turn; rw [off _ _ hy, mul_zero, add_zero]
  have stable : ∀ᶠ p in 𝓝ˢ K, ∀ t ∈ Icc 0 1, ∀ y ∈ bar, LocalDiffeoAt R R (turn p t) y := by
    refine mem_nhdsSet_iff_forall.mpr fun p hp =>
      tube isCompact_Icc (p := fun (p, t) => ∀ y ∈ bar, LocalDiffeoAt R R (turn p t) y) ?_
    intro t _
    refine tube (Y := ℝ) isCompact_Icc (p := fun ((p, t), y) => LocalDiffeoAt R R (turn p t) y) ?_
    intro y _
    have k : SmoothAt ((A.prod R).prod R) R (fun z => turn z.1.1 z.1.2 z.2) ((p, t), y) :=
      smoothAt_snd.add (smoothAt_fst.snd.mul
        ((hsmooth _).comp (smoothAt_fst.fst.pair smoothAt_snd)))
    have e : turn p t = id := by
      funext y
      unfold turn; rw [start _ hp, mul_zero, add_zero]; rfl
    exact localDiffeoAt_slice_near k (show LocalDiffeoAt R R (turn p t) y by rw [e]; exact localDiffeoAt_id)
  obtain ⟨o, oo, ko, ok⟩ := mem_nhdsSet_iff_exists.mp (inter_mem hu stable)
  obtain ⟨r, rs, rv, r0, r1⟩ := bump A oo.isClosed_compl hK
    (disjoint_left.mpr fun _ hx hy => hx (ko hy))
  have skip p (hp : p ∉ o) : turn p (r p) = id := by
    funext y
    have e : r p = 0 := (r0.filter_mono (nhds_le_nhdsSet hp)).eq_of_nhds
    unfold turn
    rw [e, zero_mul, add_zero]; rfl
  have vert p (y : ℝ) : LocalDiffeoAt R R (turn p (r p)) y := by
    by_cases hp : p ∈ o
    · by_cases hy : y ∈ bar
      · exact (ok hp).2 _ (rv p) _ hy
      · refine localDiffeoAt_id.congr ?_
        filter_upwards [(show IsClosed bar from isClosed_Icc).isOpen_compl.mem_nhds hy] with y hy
        exact (tail _ _ _ (fun h => hy (band_bar h))).symm
    · rw [skip p hp]
      exact localDiffeoAt_id
  refine ⟨⟨fun z => turn z.1 (r z.1) z.2,
    fun z => smoothAt_snd.add (((rs _).comp smoothAt_fst).mul (hsmooth _)),
    vert, fun p => tail p (r p)⟩, ?_, ?_⟩
  · filter_upwards [r1] with p hp y
    change r p = 1 at hp
    change y + r p * _ = _
    rw [hp, one_mul]
  · exact fun p hp y => congrFun (skip p (fun i => hp (ok i).1)) y

variable [Nonempty A.X]

private lemma adjust_near_compact {F G : A.X × ℝ → ℝ} {L : Set (A.X × ℝ)}
    (hL : IsCompact L) (base : ∀ z ∈ L, z.1 ∈ K ∧ z.2 ∈ Band)
    (hsmooth : ∀ z ∈ L, SmoothAt (A.prod R) R F z ∧ SmoothAt (A.prod R) R G z)
    (agree : ∀ p ∈ K, ∀ y, F (p, y) = G (p, y))
    (vert : ∀ z ∈ L, LocalDiffeoAt R R (fun y => F (z.1, y)) z.2) :
    ∃ j : A.X × ℝ → ℝ,
      (∀ z, SmoothAt (A.prod R) R j z) ∧
      (∀ p y, y ∉ Band → j (p, y) = 0) ∧
      (∀ p ∈ K, ∀ y, j (p, y) = 0) ∧
      (∀ᶠ z in 𝓝ˢ L, F (z.1, z.2 + j z) = G z) := by

  let D := A.prod R
  let P := D.prod R
  have : T2Space P.X := inferInstanceAs (T2Space ((A.X × ℝ) × ℝ))
  have : Nonempty P.X := inferInstanceAs (Nonempty ((A.X × ℝ) × ℝ))
  have : T2Space D.X := inferInstanceAs (T2Space (A.X × ℝ))
  have : SecondCountableTopology D.X :=
    inferInstanceAs (SecondCountableTopology (A.X × ℝ))
  let f (z : P.X) := F (z.1.1, z.2)
  let i (z : D.X) : P.X := (z, z.2)
  have ci : Continuous i := continuous_id.prodMk continuous_snd
  have h : ∀ z ∈ i '' L, LocalDiffeoAt P P («over» f) z := by
    rintro _ ⟨z, hz, rfl⟩
    have k : SmoothAt (D.prod R) R f (z, z.2) :=
      (hsmooth z hz).1.comp (x := (z, z.2)) (smoothAt_fst.fst.pair smoothAt_snd)
    exact k.localDiffeoAt_over (vert z hz)
  have inj : InjOn («over» f) (i '' L) := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ e
    exact congrArg i (congrArg Prod.fst e)
  obtain ⟨c, ce, cs, -⟩ := compact_partialDiffeo (A := P) (B := P) (hL.image ci) h inj univ_mem
  have eq (z : D.X) (hz : z.1 ∈ K) :
      c (i z) = (z, G z) :=
    (congrFun ce _).trans (Prod.ext rfl (agree z.1 hz z.2))
  let good (z : D.X) :=
    i z ∈ c.source ∧ (z, G z) ∈ c.target ∧ SmoothAt D R G z ∧ z.2 ∈ Band
  have soon : ∀ᶠ z in 𝓝ˢ L, good z := by
    refine mem_nhdsSet_iff_forall.mpr ?_
    intro z hz
    have a : i z ∈ c.source := cs (mem_image_of_mem i hz)
    have b : (z, G z) ∈ c.target := eq z (base z hz).1 ▸ c.map_source a
    exact inter_mem
      (ci.continuousAt (c.open_source.mem_nhds a))
      (inter_mem
        ((continuousAt_id.prodMk (hsmooth z hz).2.continuous) (c.open_target.mem_nhds b))
        (inter_mem (hsmooth z hz).2.near
          (continuousAt_snd ((show IsOpen Band from isOpen_Ioo).mem_nhds (base z hz).2))))
  obtain ⟨u, uo, lu, ug⟩ := mem_nhdsSet_iff_exists.mp soon
  obtain ⟨b, bs, -, b0, b1⟩ := bump D uo.isClosed_compl hL.isClosed
    (disjoint_left.mpr fun _ hz hz' => hz (lu hz'))
  let j (z : A.X × ℝ) := b z * ((show ℝ from (c.symm (z, G z)).2) - z.2)
  have blank z (hz : z ∉ u) : j =ᶠ[𝓝 z] 0 := by
    filter_upwards [b0.filter_mono (nhds_le_nhdsSet hz)] with z hz
    unfold j
    change b z = 0 at hz
    rw [hz, zero_mul]
    rfl
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ u
    · have g : good z := ug hz
      have l := (localDiffeoAt_partialDiffeo c.symm g.2.1).smoothAt.comp (smoothAt_id.pair g.2.2.1)
      exact (bs z).mul (l.snd.sub smoothAt_snd)
    · exact (smoothAt_const _).congr (blank z hz).symm
  · intro p y hy
    exact (blank _ fun e => hy (ug e).2.2.2).eq_of_nhds
  · intro p hp y
    let z := (p, y)
    by_cases hz : z ∈ u
    · have a : c.symm (z, G z) = i z := by
        rw [← eq z hp]
        exact c.left_inv (ug hz).1
      change j z = _
      unfold j
      rw [a]
      change b z * (y - y) = 0
      rw [sub_self, mul_zero]
    · exact (blank _ hz).eq_of_nhds
  · filter_upwards [soon, b1] with z gz e
    change b z = 1 at e
    let w := c.symm (z, G z)
    have v : «over» f w = (z, G z) :=
      (congrFun ce _).symm.trans (c.right_inv gz.2.1)
    have v₁ : w.1 = z := congrArg Prod.fst v
    have v₂ : F (w.1.1, w.2) = G z := congrArg Prod.snd v
    rw [v₁] at v₂
    have y : z.2 + j z = w.2 := by
      unfold j
      rw [e, one_mul]
      change z.2 + ((show ℝ from w.2) - z.2) = _
      rw [add_sub_cancel]
    rw [y]
    exact v₂

def AgreesNearZeros (f g : X → ℝ) (x : X) : Prop :=
  (f x = 0 ∨ g x = 0) → f =ᶠ[𝓝 x] g

lemma AgreesNearZeros.near {f g : X → ℝ} {x}
    (h : AgreesNearZeros f g x) (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ∀ᶠ y in 𝓝 x, AgreesNearZeros f g y := by
  by_cases b : f x = 0 ∨ g x = 0
  · exact (h b).eventually_nhds.mono fun _ e _ => e
  push Not at b
  filter_upwards [hf.eventually_ne b.1, hg.eventually_ne b.2] with y i j
  exact fun h => (h.elim i j).elim

theorem verticalAdjustment {F G : A.X × ℝ → ℝ} (hK : IsCompact K) {u} (hu : u ∈ 𝓝ˢ K)
    (hsmooth : ∀ z ∈ K ×ˢ bar, SmoothAt (A.prod R) R F z ∧ SmoothAt (A.prod R) R G z)
    (agree : ∀ p ∈ K, ∀ y, F (p, y) = G (p, y))
    (vert : ∀ z ∈ K ×ˢ bar, F z = 0 →
      z.2 ∈ Band ∧ LocalDiffeoAt R R (fun y => F (z.1, y)) z.2) :
    ∃ s : VerticalAdjustment A, (∀ p, p ∉ u → ∀ y, s.val (p, y) = y) ∧
      ∀ᶠ z in 𝓝ˢ (K ×ˢ bar), AgreesNearZeros (fun z => F (z.1, s.val z)) G z := by
  let L := (K ×ˢ bar) ∩ F ⁻¹' {0}
  have hf : ContinuousOn F (K ×ˢ bar) :=
    fun z hz => (hsmooth z hz).1.continuous.continuousWithinAt
  have kl := hK.prod (show IsCompact bar from isCompact_Icc)
  have hL : IsCompact L := kl.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed kl.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨j, js, joff, j0, d⟩ := adjust_near_compact hL
    (fun z hz => ⟨hz.1.1, (vert z hz.1 hz.2).1⟩)
    (fun z hz => hsmooth z hz.1) agree (fun z hz => (vert z hz.1 hz.2).2)
  obtain ⟨s, e, o⟩ := adjust_near_closed hK.isClosed hu j js joff j0
  refine ⟨s, o, mem_nhdsSet_iff_forall.mpr ?_⟩
  intro z hz
  let f (a : A.X × ℝ) := (a.1, s.val a)
  have e' := e.filter_mono (nhds_le_nhdsSet hz.1)
  have i : f z = z := Prod.ext rfl <| by
    have a := e'.self_of_nhds z.2
    rw [j0 z.1 hz.1, add_zero] at a
    exact a
  have c : ContinuousAt (F ∘ f) z :=
    (hsmooth (f z) (by rw [i]; exact hz)).1.continuous.comp
      (continuousAt_fst.prodMk (s.smoothAt z).continuous)
  refine AgreesNearZeros.near ?_ c (hsmooth z hz).2.continuous
  intro q
  have b : z ∈ L := ⟨hz, show F z = 0 from q.elim
    (fun a => (congrArg F i).symm.trans a) (fun a => (agree _ hz.1 _).trans a)⟩
  filter_upwards [d.filter_mono (nhds_le_nhdsSet b), continuousAt_fst.eventually e']
    with z p k
  have a : s.val z = z.2 + j z := k z.2
  change F (z.1, s.val z) = _
  rw [a, p]

def Wall (x : ℝ) : Prop := x = -1 ∨ x = 1

lemma Wall.mem {x} (h : Wall x) : x ∈ bar := by
  rcases h with rfl|rfl <;> constructor <;> norm_num

lemma Wall.ne {x} (h : Wall x) : x ≠ 0 := by
  rcases h with rfl|rfl <;> norm_num

lemma Wall.compact : IsCompact {x : ℝ | Wall x} :=
  isCompact_singleton.insert _

abbrev Face (A : OpenManifold m) := A.prod R

abbrev Patch (A : OpenManifold m) := (Face A).prod R

lemma AgreesNearZeros.right {f g k : X → ℝ} {x} (h : AgreesNearZeros f g x)
    (e : g =ᶠ[𝓝 x] k) : AgreesNearZeros f k x :=
  fun i => (h (by rw [e.eq_of_nhds]; exact i)).trans e

omit [Nonempty A.X] in

theorem verticalAdjustment_both {F : (A.X × ℝ) × ℝ → ℝ} (p : A.X) (c : ℝ) (hc : ¬Wall c)
    (hsmooth : ∀ x, Wall x → ∀ y ∈ bar, SmoothAt (Graph.Patch A) R F ((p, x), y))
    (vert : ∀ x, Wall x → ∀ y ∈ bar, F ((p, x), y) = 0 →
      y ∈ Band ∧ LocalDiffeoAt R R (fun y => F ((p, x), y)) y) :
    ∃ s : VerticalAdjustment (Face A), (∀ q y, s.val ((q, c), y) = y) ∧
      ∀ x, Wall x → ∀ᶠ a in 𝓝 (p, x), ∀ y ∈ bar,
        AgreesNearZeros (fun z => F (z.1, s.val z)) (fun z => F ((p, x), z.2)) (a, y) := by
  let w (x : ℝ) : ℝ := if x < 0 then -1 else 1
  have wc : ∀ x, Wall x → ∀ᶠ y in 𝓝 x, w y = x := by
    rintro x (rfl|rfl)
    · filter_upwards [gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)]
        with y h using ite_eq_left h
    · filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)]
        with y h using ite_eq_right (not_lt.mpr h.le)
  let G (z : (A.X × ℝ) × ℝ) := F ((p, w z.1.2), z.2)
  have e (x : ℝ) (hx : Wall x) (y) :
      G =ᶠ[𝓝 ((p, x), y)] (fun z => F ((p, x), z.2)) := by
    filter_upwards [(continuousAt_snd.comp continuousAt_fst).eventually (wc x hx)]
      with z hz
    unfold G; exact congrArg (fun a => F ((p, a), z.2)) hz
  let K : Set (A.X × ℝ) := {p} ×ˢ {x | Wall x}
  have hK : IsCompact K := isCompact_singleton.prod Wall.compact
  have hu : {a | a.2 ≠ c} ∈ 𝓝ˢ K :=
    (isClosed_eq continuous_snd continuous_const).isOpen_compl.mem_nhdsSet.mpr
      (fun _ h j => hc (j ▸ (show Wall _ from h.2)))
  have : T2Space (Face A).X := inferInstanceAs (T2Space (A.X × ℝ))
  have : SecondCountableTopology (Face A).X :=
    inferInstanceAs (SecondCountableTopology (A.X × ℝ))
  have : Nonempty (Face A).X := ⟨(p, c)⟩
  obtain ⟨s, so, sz⟩ := verticalAdjustment (A := Face A) (F := F) (G := G) hK hu
    (by
      rintro ⟨⟨q, x⟩, y⟩ ⟨⟨hq, hx⟩, hy⟩
      have : q = p := hq
      subst q
      exact ⟨hsmooth x hx y hy, ((hsmooth x hx y hy).comp
        (x := ((p, x), y)) (A := Graph.Patch A)
        ((smoothAt_const (B := Face A) (p, x)).pair smoothAt_snd)).congr (e x hx y).symm⟩)
    (by
      rintro ⟨q, x⟩ ⟨hq, hx⟩ y
      have : q = p := hq
      subst q
      exact (e x hx y).symm.eq_of_nhds)
    (by
      rintro ⟨⟨q, x⟩, y⟩ ⟨⟨hq, hx⟩, hy⟩
      have : q = p := hq
      subst q
      exact vert x hx y hy)
  refine ⟨s, fun q => so (q, c) (fun h => h rfl), fun x hx =>
    tube (show IsCompact bar from isCompact_Icc)
      (p := AgreesNearZeros _ _) ?_⟩
  intro y hy
  have i : ((p, x), y) ∈ K ×ˢ bar := ⟨⟨rfl, hx⟩, hy⟩
  filter_upwards [sz.filter_mono (nhds_le_nhdsSet i),
    (e x hx y).eventually_nhds] with z h e
  exact AgreesNearZeros.right (g := G) h e

abbrev Grid := R.prod R

/-- Points where the horizontal coordinate is critical on level zero. -/
private def regularZeroSet (f : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | SmoothAt Grid R f z ∧ Surjective (derivAt Grid R f z) ∧ f z = 0 ∧
    ∀ v, derivAt Grid R f z v = 0 → v.1 = (0 : ℝ)}

private lemma regularZeroSet_dim (f : ℝ × ℝ → ℝ) :
    dimH (Prod.fst '' regularZeroSet f) ≤ 1 / 3 := by
  refine Manifold.TransverseHeight.dimH_image_local ?_
  rintro z ⟨h, hs, -⟩
  obtain ⟨g, j⟩ := h.split hs
  let π (y : Skein.Euclidean 1) : ℝ × ℝ := j.inv (y, (0 : ℝ))
  let φ (y : Skein.Euclidean 1) := (π y).1
  let B := {y | ContDiffAt ℝ ∞ φ y ∧ fderiv ℝ φ y = 0}
  refine ⟨φ '' B, ?_, ?_⟩
  · refine (Analysis.CriticalValues.dimH_image_le_third_of_fderiv_eq_zero (A := B) (fun _ h => h.2)
      (fun _ h => h.1)).trans ?_
    have d := dimH_mono (subset_univ B)
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] at d
    norm_num at d
    gcongr
  filter_upwards [j.left, j.continuous.eventually j.localDiffeoAt_inv.near,
    j.continuous.eventually j.right.eventually_nhds] with w e hw r hw'
  change LocalDiffeoAt ((TangleCategory.Euclidean 1).prod R) Grid j.inv (g w, f w) at hw
  change ∀ᶠ x in 𝓝 (g w, f w), (g (j.inv x), f (j.inv x)) = x at r
  rcases hw' with ⟨hfw, -, q, dw⟩
  have i : π (g w) = w := by
    change j.inv (g w, f w) = w at e
    rw [q] at e
    exact e
  have s : SmoothAt (TangleCategory.Euclidean 1) Grid π (g w) := by
    rw [q] at hw
    exact hw.smoothAt.comp (A := TangleCategory.Euclidean 1)
      (B := (TangleCategory.Euclidean 1).prod R)
       (f := fun y => (y, (0 : ℝ))) (x := g w) (smoothAt_id.pair (smoothAt_const _))
  have zz : (f ∘ π) =ᶠ[𝓝 (g w)] fun _ => 0 := by
    rw [q] at r
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually r]
      with y k using congrArg Prod.snd k
  refine ⟨g w, ⟨?_, ?_⟩, congrArg Prod.fst i⟩
  · exact ((smoothAt_self_iff (TangleCategory.Euclidean 1).atlas.dim R.atlas.dim φ (g w)).mp
        s.fst).self_of_nhds
  · erw [← d_self (TangleCategory.Euclidean 1).atlas.dim R.atlas.dim]
    refine ContinuousLinearMap.ext fun v => ?_
    have n := mapsTangent_self (v := v) s
    have e := ((n.test (g := f) (C := R) (by rw [i]; exact hfw)).congr zz).deriv_eq
    erw [d_const (A := TangleCategory.Euclidean 1) (B := R) (0 : ℝ), i] at e
    exact n.fst.deriv_eq.trans (dw _ e.symm)

private lemma wall_of_no_regularZeroSet {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (off : z ∉ regularZeroSet f) (h : SmoothAt Grid R f z)
    (s : Surjective (derivAt Grid R f z)) (e : f z = 0) :
    LocalDiffeoAt R R (fun y => f (z.1, y)) z.2 := by
  have k : ¬ ∀ v, derivAt Grid R f z v = 0 → v.1 = (0 : ℝ) :=
    fun j => off ⟨h, s, e, j⟩
  push Not at k
  obtain ⟨v, hv, vx⟩ := k
  have sur : Surjective (derivAt Grid Grid («over» f) z) := by
    rintro ⟨a, b⟩
    obtain ⟨w, hw⟩ := s b
    let t : ℝ := ((show ℝ from a) - (show ℝ from w.1)) / (show ℝ from v.1)
    refine ⟨w + t • v, ?_⟩
    have n := mapsTangent_id Grid z (w + t • v)
    erw [(n.fst.pair (n.test h)).deriv_eq]
    refine Prod.ext ?_ ?_
    · change (show ℝ from w.1) + t * (show ℝ from v.1) = a
      unfold t
      rw [div_mul_cancel₀ _ vx, add_sub_cancel]
    · change derivAt Grid R f z _ = b
      rw [map_add, hw, map_smul, hv, smul_zero, add_zero]
  have inj : Injective (derivAt Grid Grid («over» f) z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (derivAt Grid Grid («over» f) z).toLinearMap) rfl).mpr sur
  exact localDiffeoAt_slice ((smoothAt_fst.pair h).localDiffeoAt ⟨inj, sur⟩)

theorem dense_wall (f : ℝ × ℝ → ℝ) :
    Dense {r : ℝ | ∀ x, Wall x → ∀ y : ℝ, SmoothAt Grid R f (r*x,y) →
      Surjective (derivAt Grid R f (r*x, y)) → f (r*x, y) = 0 →
      LocalDiffeoAt R R (fun t => f (r*x,t)) y} := by
  let w : Set ℝ := Prod.fst '' regularZeroSet f
  have h : dimH (w ∪ Neg.neg '' w) ≤ 1 / 3 := by
    rw [dimH_union]
    exact max_le (regularZeroSet_dim f)
      ((isometry_neg.lipschitzWith.dimH_image_le w).trans (regularZeroSet_dim f))
  have hd := dense_compl_of_dimH_lt_finrank (h.trans_lt (by
    rw [Module.finrank_self, ENNReal.div_lt_iff]
    all_goals norm_num))
  refine hd.mono ?_
  intro r hr x hx y
  refine wall_of_no_regularZeroSet (z := (r*x, y)) ?_
  intro bad
  apply hr
  have a : r*x ∈ w := ⟨_, bad, rfl⟩
  rcases hx with rfl|rfl
  · exact .inr ⟨_, a, show -(r * -1) = r by ring⟩
  · rw [mul_one] at a
    exact .inl a

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
