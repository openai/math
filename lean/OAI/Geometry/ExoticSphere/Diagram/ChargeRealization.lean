import OAI.Geometry.ExoticSphere.Diagram.CorrectionLinks
import OAI.Geometry.Tangle.OrientedCut

/-!
General position extends the local complex framing data to realize a prescribed charge by a
correction link.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

namespace ComplexFrame
open Skein Skein.TangleCategory OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.SeparatingCut.Phases (unitDirection inPlane)

section Pencil
variable {n m : ℕ} {M : OpenManifold n} {s : Set M.X}

/-- A curve chart for testing regularity, full if there are no tips. -/
private lemma test_squareChart (h : ∀ x ∈ s, LocallyEmbedded M s x) {x} (hx : x ∈ s) :
    ∃ f : ℝ → M.X, ∀ᶠ y in 𝓝[s] x,
      ∃ t, f t = y ∧ ImmersionAt R M f t ∧
        ((∀ z ∈ s, InteriorPoint M s z) → map f (𝓝 t) = 𝓝[s] y) := by
  by_cases a : ∀ z ∈ s, InteriorPoint M s z
  · obtain ⟨f, t, rfl, i, e⟩ := a x hx
    refine ⟨f, ?_⟩
    have k : ∀ᶠ r in 𝓝 t, f r ∈ s :=
      show s ∈ _root_.Filter.map f (𝓝 t) by rw [e]; exact self_mem_nhdsWithin
    rw [← e, eventually_map]
    filter_upwards [i.near, k, k.eventually_nhds] with r j m l using
      ⟨r, rfl, j, fun _ => (h _ m).full j (tendsto_nhdsWithin_iff.mpr ⟨j.smoothAt.continuous, l⟩)⟩
  rcases h x hx with ⟨f,t,rfl,i,e⟩|⟨f,t,rfl,i,e⟩
  · refine ⟨f, ?_⟩
    rw [← e, eventually_map]
    exact i.near.mono fun r j => ⟨r, rfl, j, fun b => (a b).elim⟩

  · refine ⟨f, ?_⟩
    rw [← e, eventually_map]
    exact (i.near.filter_mono nhdsWithin_le_nhds).mono fun r j =>
      ⟨r, rfl, j, fun b => (a b).elim⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {dim : Module.finrank ℝ E = m} {f : M.X → E} {b : M.X → ℝ} {x : M.X}

def bumpPerturbation {X : Type} (f : X → E) (b : X → ℝ) (p : E) (x : X) : E :=
  f x + b x • p

lemma bumpPerturbation_smoothAt (hf : SmoothAt M (.self E dim) f x) (hb : SmoothAt M R b x) (p) :
    SmoothAt M (.self E dim) (bumpPerturbation (E := E) f b p) x :=
  hf.add (hb.smul (smoothAt_const (B := .self E dim) p))

lemma usual_bumpPerturbation (M : OpenManifold n) [SecondCountableTopology M.X]
    (dim : Module.finrank ℝ E = m)
    (f : M.X → E) (b : M.X → ℝ) :
    ∀ᶠ p in haarAE E, ∀ x, bumpPerturbation f b p x = 0 → b x ≠ 0 →
      SmoothAt M (.self E dim) f x → SmoothAt M R b x →
      Surjective (derivAt M (.self E dim) (bumpPerturbation (E := E) f b p) x) := by
  refine (haarAE_slice dim M (.self E dim) (uncurry (bumpPerturbation f b)) (0 : E)).mono ?_
  intro p h x e ne hf hb

  have q : SmoothAt ((OpenManifold.self E dim).prod M) (.self E dim)
      (uncurry (bumpPerturbation (E := E) f b)) (p, x) :=
    (smoothAt_snd.comp_smoothMap hf).add ((smoothAt_snd.comp_smoothMap hb).smul smoothAt_fst)
  let L : E →L[ℝ] E := b x • ContinuousLinearMap.id ℝ E
  have jet :
      derivAt (.self E dim) (.self E dim) (fun y => bumpPerturbation (E := E) f b y x) p = L := by
    rw [d_self]
    exact (L.hasFDerivAt.const_add (f x)).fderiv
  refine h x e q ?_
  intro v
  change E at v
  refine ⟨((b x)⁻¹ • v, 0), ?_⟩
  rw [← q.d_slice_left]
  erw [jet]
  exact smul_inv_smul₀ ne v

lemma usual_prick [SecondCountableTopology M.X]
    (hf : ∀ x, SmoothAt M (.self E dim) f x) (hb : ∀ x, SmoothAt M R b x)
    (curve : ∀ x ∈ s, LocallyEmbedded M s x) :
    ∀ᶠ p in haarAE E, ∀ x ∈ s, bumpPerturbation f b p x = 0 → b x ≠ 0 →
      ∃ g t, g t = x ∧ ImmersionAt R M g t ∧
        ((∀ z ∈ s, InteriorPoint M s z) → _root_.Filter.map g (𝓝 t) = 𝓝[s] x) ∧
        Surjective (derivAt R (.self E dim) (bumpPerturbation (E := E) f b p ∘ g) t) := by
  let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  apply haarAE_patch
  intro p x bad
  have m : x ∈ s := by_contra fun n => bad (fun h => (n h).elim)
  obtain ⟨g, a⟩ := test_squareChart curve m
  refine ⟨_, continuous_snd.continuousAt.eventually (eventually_nhdsWithin_iff.mp a), ?_⟩
  refine (usual_bumpPerturbation R dim (f ∘ g) (b ∘ g)).mono ?_
  intro q h y k n e ne
  obtain ⟨t, rfl, i, d⟩ := k n
  exact ⟨g, t, rfl, i, d, h t e ne (i.smoothAt.comp_smoothMap (hf _))
      (i.smoothAt.comp_smoothMap (hb _))⟩

end Pencil

variable {M : OpenManifold 3} {x : M.X} {f : M.X → ℂ}

lemma usual_miss [SecondCountableTopology M.X] (hf : ∀ x, SmoothAt M C f x)
    {b} (hb : ∀ x, SmoothAt M R b x)
    {s} (curve : ∀ x ∈ s, LocallyEmbedded M s x) :
    ∀ᶠ p in haarAE ℂ, ∀ x ∈ s, b x ≠ 0 → bumpPerturbation f b p x ≠ 0 := by
  refine (usual_prick hf hb curve).mono ?_
  intro p h x m ne z
  obtain ⟨_, _, _, _, _, surj⟩ := h x m z ne
  have : 2 ≤ 1 := by
    rw [← C.atlas.dim, ← R.atlas.dim]
    exact LinearMap.finrank_le_finrank_of_surjective (f := (derivAt R C _ _).toLinearMap) surj
  omega

lemma jet_bumpPerturbation_zero {b : M.X → ℝ} (hf : SmoothAt M C f x)
    (hb : SmoothAt M R b x) (z : b x = 0) (p : ℂ) :
    jet M (bumpPerturbation f (fun y => b y * b y) p) x = jet M f x := by
  let g := fun y => b y • p
  have hsmooth : SmoothAt M C g x := hb.smul (smoothAt_const (B := C) _)
  have e : g x = 0 := by simp [g,z]

  have a : bumpPerturbation f (fun y => b y * b y) p = fun y => f y + b y • g y := by
    funext y; rw [bumpPerturbation, mul_smul]
  rw [a, jet]
  erw [hf.d_add (hb.smul hsmooth), hb.d_smul hsmooth, e, z]
  erw [zero_smul ℝ (A := ModelSpace M →L[ℝ] ℂ)]
  ext v
  simp [jet]

variable {K : Set M.X} {t : Set (Set M.X)}

lemma bumpPerturbation_extend [T2Space M.X] [SecondCountableTopology M.X]
    (compact : IsCompact K)
    (fin : t.Finite) (thin : ∀ s ∈ t, ∀ x ∈ s, LocallyEmbedded M s x)
    (reg : Prop)
    (good : ∀ᶠ x in 𝓝ˢ K, SmoothAt M C f x ∧ (reg → RegularAt M f x) ∧ (x ∈ ⋃₀ t → f x ≠ 0)) :
    ∃ g : M.X → ℂ, (∀ x, SmoothAt M C g x) ∧ (reg → ∀ x, RegularAt M g x) ∧
      (∀ x ∈ ⋃₀ t, g x ≠ 0) ∧ g =ᶠ[𝓝ˢ K] f := by
  have := locallyCompact M
  obtain ⟨U, op, sub, h⟩ := eventually_nhdsSet_iff_exists.mp good
  obtain ⟨L, k, l, u⟩ := exists_compact_between compact op sub
  obtain ⟨F, hF, eq⟩ : ∃ F : M.X → ℂ, (∀ x, SmoothAt M C F x) ∧ EqOn F f L :=
    extend_vec M C.atlas.dim k.isClosed (fun _ m => (h _ (u m)).1.smoothGermWithin)
  obtain ⟨r, hr, _, k0, k1⟩ := bump M compact.isClosed
    (isOpen_interior (s := L)).isClosed_compl (disjoint_left.mpr (fun _ m n => n (l m)))
  let b (x) : ℝ := r x * r x
  have hb : ∀ x, SmoothAt M R b x := fun x => (hr x).mul (hr x)

  obtain ⟨p, hp, miss⟩ := ((usual_bumpPerturbation M Complex.finrank_real_complex F b).and
    ((eventually_all_finite fin).mpr (fun s m => usual_miss hF hb (thin s m)))).exists
  have keep {x} (z : b x = 0) :
      x ∈ U ∧ bumpPerturbation F b p x = f x ∧ jet M (bumpPerturbation F b p) x = jet M f x := by
    have rz : r x = 0 := by simpa [b] using z
    have m : x ∈ interior L := by
      by_contra n
      have : r x = 1 := (k1.filter_mono (nhds_le_nhdsSet n)).eq_of_nhds
      linarith
    have e : F =ᶠ[𝓝 x] f := eventually_of_mem (mem_interior_iff_mem_nhds.mp m) (fun _ n => eq n)
    exact ⟨u (interior_subset m),by simp [bumpPerturbation,z,e.eq_of_nhds],
      (jet_bumpPerturbation_zero (hF _) (hr _) rz p).trans (d_congr (A := M) (B := C) e)⟩
  refine ⟨bumpPerturbation F b p, fun x => bumpPerturbation_smoothAt (hF x) (hb x) _, ?_, ?_, ?_⟩
  · intro d x
    refine ⟨bumpPerturbation_smoothAt (hF x) (hb x) _, ?_⟩
    by_cases z : b x = 0
    · obtain ⟨m, e, j⟩ := keep z
      rw [e, j]
      exact ((h x m).2.1 d).surj
    exact fun e => hp x e z (hF x) (hb x)

  · intro x m
    by_cases z : b x = 0
    · rw [(keep z).2.1]
      exact (h _ (keep z).1).2.2 m
    obtain ⟨s, n, j⟩ := m
    exact miss s n x j z
  · exact k0.mono (fun x hx => (keep (show b x = 0 by simp [b, show r x = 0 from hx])).2.1)

lemma regularAt_mid (h : ∀ x, RegularAt M f x) : ∀ x ∈ {y | f y = 0}, InteriorPoint M {y | f y = 0} x := by
  have k (x) : TransversePair M f 1 x := ⟨h x, smoothAt_const (B := C) _, fun _ => one_ne_zero⟩
  rw [← show TangleCategory.support (phaseFrame M f 1) = {y | f y = 0} from Set.ext (fun x => (k x).test)]
  exact fun x m => Tangle.OrientedCut.interior_of_regularFrame (k x).regularFrame m

variable [T2Space M.X] [SecondCountableTopology M.X]

theorem spread {g : M.X → ℂ} (compact : IsCompact K)
    (fin : t.Finite) (thin : ∀ s ∈ t, ∀ x ∈ s, LocallyEmbedded M s x)
    (good : ∀ᶠ x in 𝓝ˢ K, TransversePair M f g x ∧ (x ∈ ⋃₀ t → f x ≠ 0)) :
    ∃ F G, (∀ x, TransversePair M F G x) ∧ (∀ x ∈ ⋃₀ t, F x ≠ 0) ∧
      F =ᶠ[𝓝ˢ K] f ∧ G =ᶠ[𝓝ˢ K] g := by
  obtain ⟨F, _, c, away, e⟩ := bumpPerturbation_extend compact fin thin True
    (good.mono (fun _ ⟨h, a⟩ => ⟨h.smoothAt, fun _ => h.toRegularAt, a⟩))
  let s := {x | F x = 0}
  have t : ∀ u ∈ ({s} : Set (Set M.X)), ∀ x ∈ u, LocallyEmbedded M u x := by
    rintro _ (rfl : _ = s) x m
    exact Or.inl (regularAt_mid (c trivial) x m)
  obtain ⟨G, d, _, apart, eq⟩ :=
    bumpPerturbation_extend (f := g) compact (finite_singleton _) t False (by
    rw [sUnion_singleton]
    filter_upwards [good, e] with x h e
    exact ⟨h.1.hsmooth', False.elim, fun m => h.1.no_common_zero (e.symm.trans m)⟩)
  rw [sUnion_singleton] at apart
  exact ⟨F, G, fun x => ⟨c trivial x, d x, apart x⟩, away, e, eq⟩

theorem replay {w : Frame M} {q} (compact : IsCompact K)
    (fin : t.Finite) (thin : ∀ s ∈ t, ∀ x ∈ s, LocallyEmbedded M s x)
    (nice : ∀ᶠ x in 𝓝ˢ K, RegularFrameAt M w x ∧ (x ∈ ⋃₀ t → x ∉ TangleCategory.support w))
    (hq : ∀ x ∈ K, (phaseLine M w).SectionAt q x) :
    ∃ v g, (∀ x, RegularFrameAt M v x ∧ (x ∈ ⋃₀ t → x ∉ TangleCategory.support v)) ∧ (phaseLine M v).IsSection g ∧
      ∀ᶠ x in 𝓝ˢ K, v x = w x ∧ 0 < ((g x / q x : Circle) : ℂ).re := by
  obtain ⟨f, g, h⟩ := RealizesFrameAt.compact compact
    (fun _ m => (nice.filter_mono (nhds_le_nhdsSet m)).self_of_nhds.1) hq
  obtain ⟨F, G, lac, avoid, e, d⟩ := spread compact fin thin
    ((h.and nice).mono fun _ ⟨p, j, a⟩ => ⟨p.transversePair j, fun m => p.test.not.mp (a m)⟩)
  refine ⟨phaseFrame M F G, phaseSection F G,
    fun x => ⟨(lac x).regularFrame, fun m => (lac x).test.not.mpr (avoid x m)⟩,
    fun x => (lac x).sectionAt, ?_⟩
  rw [eventually_nhdsSet_iff_forall]
  intro x m
  have sub := nhds_le_nhdsSet m
  filter_upwards [h.filter_mono sub, (e.filter_mono sub).eventually_nhds,
    (d.filter_mono sub).eventually_nhds] with y k a b

  have h := k.congr (EventuallyEq.symm a) (EventuallyEq.symm b)
  exact ⟨h.phaseFrame_eq, h.phaseSection_ratio_re_pos⟩

private lemma cap {p : M.X → Circle}
    (compact : IsCompact K)
    (h : ∀ᶠ x in 𝓝ˢ K, ContinuousAt p x ∧ 0 < (p x : ℂ).re) :
    ∃ P, Continuous P ∧ P =ᶠ[𝓝ˢ K] p := by
  have := locallyCompact M
  obtain ⟨U, op, sub, t⟩ := eventually_nhdsSet_iff_exists.mp h
  obtain ⟨L, k, l, u⟩ := exists_compact_between compact op sub
  have cont : ContinuousOn (fun x => (p x : ℂ).arg) L := by
    intro x m
    obtain ⟨a, b⟩ := t x (u m)
    have d : ContinuousAt (fun y => (p y : ℂ)) x :=
      (show Continuous (fun z : Circle => (z : ℂ)) by fun_prop).continuousAt.comp a
    exact ((Complex.continuousAt_arg (Or.inl b)).comp (f := fun y => (p y : ℂ))
        d).continuousWithinAt
  obtain ⟨f, c, e⟩ := Line.extend_cont k.isClosed cont
  refine ⟨fun x => Circle.exp (f x), by fun_prop, eventually_nhdsSet_iff_forall.mpr (fun x m => ?_)⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (l m)] with y n
  rw [e n, Circle.exp_arg]

theorem replay_exact {w : Frame M} {q} (compact : IsCompact K)
    (fin : t.Finite) (thin : ∀ s ∈ t, ∀ x ∈ s, LocallyEmbedded M s x)
    (nice : ∀ᶠ x in 𝓝ˢ K, RegularFrameAt M w x ∧ (x ∈ ⋃₀ t → x ∉ TangleCategory.support w))
    (hq : ∀ᶠ x in 𝓝ˢ K, (phaseLine M w).SectionAt q x) :
    ∃ v g, (∀ x, RegularFrameAt M v x ∧ (x ∈ ⋃₀ t → x ∉ TangleCategory.support v)) ∧ (phaseLine M v).IsSection g ∧
      v =ᶠ[𝓝ˢ K] w ∧ g =ᶠ[𝓝ˢ K] q := by
  obtain ⟨v, g, k, hg, e⟩ := replay compact fin thin nice
    (fun _ m => (hq.filter_mono (nhds_le_nhdsSet m)).self_of_nhds)
  have eq : v =ᶠ[𝓝ˢ K] w := e.mono fun _ h => h.1
  obtain ⟨P, ct, p⟩ := cap (p := g/q) compact (by
    rw [eventually_nhdsSet_iff_forall]
    intro x m

    have sub := nhds_le_nhdsSet m
    filter_upwards [e.filter_mono sub, (eq.filter_mono sub).eventually_nhds, hq.filter_mono sub]
      with y h d a
    have b : (phaseLine M v).SectionAt q y := Eq.trans a ((k y).1.view_congr d).symm
    exact ⟨(hg y).continuousAt b, h.2⟩)
  refine ⟨v, g/P, k, by simpa using hg.div (Line.has_one.mpr ct), eq, ?_⟩
  filter_upwards [p] with x h
  rw [Pi.div_apply, h, Pi.div_apply, div_div_cancel]

abbrev FrameWithPhase (M : OpenManifold 3) := M.X → (ModelSpace M →L[ℝ] Skein.Euclidean 2) × Circle

def blueOf (a : FrameWithPhase M) : Frame M := Prod.fst ∘ a

def phase (a : FrameWithPhase M) : M.X → Circle := Prod.snd ∘ a

def CompatibleAt (L : Line M.X) (t : Set (Set M.X)) (a : FrameWithPhase M) (x : M.X) :=
  (RegularFrameAt M (blueOf a) x ∧ (x ∈ ⋃₀ t → x ∉ TangleCategory.support (blueOf a))) ∧
  (phaseLine M (blueOf a) / L).SectionAt (ComplexFrame.phase a) x

variable {L : Line M.X} {a b : FrameWithPhase M}

abbrev CompatibleNear (L : Line M.X) (t : Set (Set M.X)) (K : Set M.X) (a : FrameWithPhase M) :=
  ∀ᶠ x in 𝓝ˢ K, CompatibleAt L t a x

omit [T2Space M.X] [SecondCountableTopology M.X] in
lemma CompatibleAt.congr (h : CompatibleAt L t a x) (e : a =ᶠ[𝓝 x] b) : CompatibleAt L t b x := by
  obtain ⟨⟨n, avoid⟩, q⟩ := h
  have d : blueOf a =ᶠ[𝓝 x] blueOf b := e.fun_comp Prod.fst
  refine ⟨⟨n.congr d, by simpa [TangleCategory.support, d.eq_of_nhds] using avoid⟩, ?_⟩
  refine Eq.trans (q.congrAt (e.symm.fun_comp Prod.snd)) ?_
  rw [map_div, map_div, n.view_congr d]

omit [T2Space M.X] [SecondCountableTopology M.X] in
lemma CompatibleNear.congr (h : CompatibleNear L t K a) (e : a =ᶠ[𝓝ˢ K] b) :
    CompatibleNear L t K b :=
  eventually_nhdsSet_iff_forall.mpr fun _ m =>
    ((h.filter_mono (nhds_le_nhdsSet m)).and
      (e.filter_mono (nhds_le_nhdsSet m)).eventually_nhds).mono fun _ w => w.1.congr w.2

variable {P : Set M.X}

lemma CompatibleNear.join (safe : IsClosed K) (part : IsClosed P)
    (h : CompatibleNear L t K a) (k : CompatibleNear L t P b) (e : b =ᶠ[𝓝ˢ (K ∩ P)] a) :
    ∃ c, CompatibleNear L t (K ∪ P) c ∧ c =ᶠ[𝓝ˢ K] a ∧ c =ᶠ[𝓝ˢ P] b := by
  classical
  have := locallyCompact M
  obtain ⟨U, o, l, w⟩ := eventually_nhdsSet_iff_exists.mp e
  obtain ⟨V, op, m, r⟩ := normal_exists_closure_subset safe
    (part.isOpen_compl.union o) (fun x hx => by
      by_cases n : x ∈ P
      · exact Or.inr (l ⟨hx, n⟩)
      exact Or.inl n)
  let c : FrameWithPhase M := fun x => if x ∈ V then a x else b x
  have left : c =ᶠ[𝓝ˢ K] a := eventually_nhdsSet_iff_forall.mpr
    (fun x hx => (op.eventually_mem (m hx)).mono fun _ hv => ite_eq_left hv)
  have right : c =ᶠ[𝓝ˢ P] b := by
    refine eventually_nhdsSet_iff_forall.mpr (fun x hx => ?_)
    by_cases n : x ∈ closure V
    · filter_upwards [o.eventually_mem ((r n).resolve_left (fun d => d hx))]
        with y u using by simp [c,w y u]
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds n]
      with y d using ite_eq_right (fun m => d (subset_closure m))

  refine ⟨c, ?_, left, right⟩
  rw [CompatibleNear, nhdsSet_union, eventually_sup]
  exact ⟨h.congr left.symm, k.congr right.symm⟩

lemma CompatibleNear.join_squareChart (safe : IsClosed K) (part : IsCompact P)
    {q} (patch : ∀ᶠ x in 𝓝ˢ P, L.SectionAt q x)
    (fin : t.Finite) (thin : ∀ s ∈ t, ∀ x ∈ s, LocallyEmbedded M s x)
    (h : CompatibleNear L t K a) :
    ∃ c, CompatibleNear L t (K ∪ P) c ∧ c =ᶠ[𝓝ˢ K] a := by
  have d := h.filter_mono (nhdsSet_mono (inter_subset_left (t := P)))
  obtain ⟨v, g, k, hg, e, n⟩ := replay_exact (q := ComplexFrame.phase a * q) (part.inter_left safe)
    fin thin (d.mono fun _ j => j.1) (by
      filter_upwards [d, patch.filter_mono (nhdsSet_mono inter_subset_right)] with x j p
      simpa only [div_mul_cancel] using j.2.mul p)
  let b : FrameWithPhase M := fun x => (v x, g x / q x)
  have p : CompatibleNear L t P b := patch.mono fun x j => ⟨k x, (hg x).div j⟩
  have r : b =ᶠ[𝓝ˢ (K ∩ P)] a := by
    filter_upwards [e, n] with x eq t
    refine Prod.ext eq ?_
    change g x / q x = _
    rw [t, Pi.mul_apply, mul_div_cancel_right]
    rfl
  obtain ⟨c, j, u, _⟩ := h.join safe part.isClosed p r
  exact ⟨c, j, u⟩

def CanFill (L : Line M.X) (t : Set (Set M.X)) (P : Set M.X) : Prop :=
  ∀ K, IsClosed K → ∀ a, CompatibleNear L t K a →
    ∃ V c, IsClosed V ∧ K ⊆ V ∧ P ⊆ V ∧ CompatibleNear L t V c ∧ c =ᶠ[𝓝ˢ K] a

lemma canFill (part : IsCompact P) (line : L.LocallyTrivial)
    (fin : t.Finite) (thin : ∀ s ∈ t, ∀ x ∈ s, LocallyEmbedded M s x) :
    CanFill L t P := by
  have := locallyCompact M
  refine part.induction_on ?_ ?_ ?_ ?_
  · exact fun _ s _ h => ⟨_, _, s, Subset.rfl, empty_subset _, h, .rfl⟩
  · intro _ _ le p K s a h
    obtain ⟨_, _, u, b, c, d, e⟩ := p K s a h
    exact ⟨_, _, u, b, le.trans c, d, e⟩
  · intro _ _ p q K s a h
    obtain ⟨_, _, u, b, c, d, e⟩ := p K s a h
    obtain ⟨_, _, v, b', c', d', e'⟩ := q _ u _ d
    exact ⟨_, _, v, b.trans b', union_subset (c.trans b') c', d',
      (e'.filter_mono (nhdsSet_mono b)).trans e⟩
  intro x _
  obtain ⟨q, S, m, hs⟩ := line x (mem_univ _)
  rw [nhdsWithin_univ] at m
  obtain ⟨U, sub, o, xu⟩ := mem_nhds_iff.mp m

  obtain ⟨D, k, d, l⟩ := exists_compact_between isCompact_singleton o
    (singleton_subset_iff.mpr xu)
  have patch : ∀ᶠ y in 𝓝ˢ D, L.SectionAt q y :=
    eventually_nhdsSet_iff_exists.mpr
      ⟨U, o, l, fun _ n => (hs.mono sub).at_of_mem (o.mem_nhds n)⟩
  refine ⟨D, nhdsWithin_le_nhds
    (mem_interior_iff_mem_nhds.mp (d (mem_singleton _))), ?_⟩
  intro K s a h
  obtain ⟨_, f, e⟩ := h.join_squareChart s k patch fin thin
  exact ⟨_, _, s.union k.isClosed, subset_union_left, subset_union_right, f, e⟩

def inversePhase (q : M.X → Circle) : FrameWithPhase M := fun x => (0, (q x)⁻¹)

omit [T2Space M.X] [SecondCountableTopology M.X] in
lemma compatibleNear_blank {q} (j : ∀ᶠ x in 𝓝ˢ K, L.SectionAt q x) :
    CompatibleNear L t K (inversePhase q) := by
  refine j.mono (fun x h => ⟨⟨regularFrameAt_zero, fun _ m => m rfl⟩, ?_⟩)
  change (phaseLine M 0 / L).SectionAt q⁻¹ x
  rw [phaseLine_zero, one_div]
  exact h.inv

lemma finish {u} (pic : IsLineClass L u)
    (compact : IsCompact K) {g} (triv : L.SectionOn g K)
    (fin : t.Finite) (thin : ∀ s ∈ t, ∀ x ∈ s, LocallyEmbedded M s x) :
    ∃ w, CompactFraming M w ∧ cohomologyClass M w = u ∧
      Disjoint (TangleCategory.support w) K ∧ ∀ s ∈ t, Disjoint (TangleCategory.support w) s := by
  have := locallyCompact M
  obtain ⟨U, q, o, s, hq, _⟩ := pic.locallyTrivial.extend_nhds compact.isClosed triv
  have start : CompatibleNear L t K (inversePhase q) :=
    compatibleNear_blank (eventually_nhdsSet_iff_exists.mpr
      ⟨U, o, s, fun _ n => hq.at_of_mem (o.mem_nhds n)⟩)
  obtain ⟨F, k, e⟩ := mem_cocompact.mp pic.tail
  obtain ⟨B, b, l, _⟩ := exists_compact_between (compact.union k) isOpen_univ (subset_univ _)
  let T := (interior B)ᶜ
  have tail : CompatibleNear L t T (inversePhase 1) := by
    refine compatibleNear_blank (eventually_nhdsSet_iff_exists.mpr
      ⟨Fᶜ, k.isClosed.isOpen_compl,
        compl_subset_compl.mpr (subset_union_right.trans l), ?_⟩)
    intro x m
    rw [Line.SectionAt, Line.SectionWithinAt, map_one, Line.view_univ]
    exact (e m).symm

  have closed : IsClosed T := isOpen_interior.isClosed_compl
  obtain ⟨a, j, s₁, s₂⟩ := start.join compact.isClosed closed tail
    (eventually_nhdsSet_iff_forall.mpr fun _ m => (m.2 (l (Or.inl m.1))).elim)
  obtain ⟨V, d, _, v₁, v₂, h, z⟩ := canFill b pic.locallyTrivial fin thin (K ∪ T)
    (compact.isClosed.union closed) a j
  have all (x) : CompatibleAt L t d x := by
    have xv : x ∈ V := by
      by_cases m : x ∈ interior B
      · exact v₂ (interior_subset m)
      exact v₁ (Or.inr m)
    exact (h.filter_mono (nhds_le_nhdsSet xv)).self_of_nhds
  have off {x} (m : x ∉ B) : d x = inversePhase 1 x := by
    have n : x ∈ T := fun w => m (interior_subset w)
    exact ((z.filter_mono (nhds_le_nhdsSet (Or.inr n))).trans
      (s₂.filter_mono (nhds_le_nhdsSet n))).eq_of_nhds
  have nice x := (all x).1.1
  have tidy : CompactFraming M (blueOf d) := by
    have c : IsClosed (TangleCategory.support (blueOf d)) :=
      isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x m => (nice x).off m)
    exact ⟨nice, b.of_isClosed_subset c (fun _ n =>
      by_contra (fun m => n (congrArg Prod.fst (off m))))⟩

  refine ⟨_, tidy, ?_, disjoint_left.mpr ?_, ?_⟩
  · refine sub_eq_zero.mp ((tidy.pic.div pic).eq_zero.mpr
      ⟨ComplexFrame.phase d, fun x => (all x).2, ?_⟩)
    exact eventually_of_mem b.compl_mem_cocompact
      (fun _ m => (congrArg Prod.snd (off m)).trans inv_one)
  · intro x n m
    exact n (congrArg Prod.fst ((z.filter_mono (nhds_le_nhdsSet (Or.inl m))).trans
      (s₁.filter_mono (nhds_le_nhdsSet m))).eq_of_nhds)
  · exact fun s m => disjoint_left.mpr
      (fun x n k => (all x).1.2 ⟨s, m, k⟩ n)

end ComplexFrame

theorem chargeRealization : ChargeRealization where
  evade rep _ compact _ triv _ fin thin :=
    ComplexFrame.finish rep compact triv fin (fun _ m => (thin _ m).curve)

end Diagram

end

end OAI.Geometry.ExoticSphere
