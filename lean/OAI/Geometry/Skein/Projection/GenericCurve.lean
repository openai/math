import OAI.Geometry.Skein.Projection.GenericProjection
import OAI.Geometry.Skein.Projection.MovingSingularities

/-!
Construct generic projections of compact framed curves by perturbing their ambient coordinates.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Support and conormal prescription for codimension two. -/
@[ext]
structure FramedLocus (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
 support : Set E
 conormal : E→E→L[ℝ]TransversePlane

namespace FramedLocus

def pullback (L : FramedLocus E) (f : F→E) : FramedLocus F where
 support := f ⁻¹' L.support
 conormal x := L.conormal (f x) ∘L fderiv ℝ f x

lemma pullback_id (L : FramedLocus E) : L.pullback (fun x => x) = L := by
 ext1
 · rfl
 funext x; simp only [pullback, fderiv_fun_id]; rfl

def LocalEquations (σ : J→FramedLocus E) (p : J) (x : E) :=
  ∃g : J×E→TransversePlane, SmoothNear g (p, x) ∧
   (∀ᶠ z in 𝓝 (p, x), z.2 ∈ (σ z.1).support ↔ g z = 0) ∧
   ∀ᶠ z in 𝓝 (p, x), z.2 ∈ (σ z.1).support → fiberDeriv g z = (σ z.1).conormal z.2

variable {σ : J→ FramedLocus E} {l : K→F→E} {r : K→J} {p : K} {x : F}

lemma LocalEquations.pullback (a : SmoothNear r p) (b : SmoothNear (uncurry l) (p, x))
 (h : LocalEquations σ (r p) (l p x)) :
 LocalEquations (fun k => (σ (r k)).pullback (l k)) p x := by
 obtain ⟨g, h, u, w⟩ := h

 let k := fun z : K×F => (r z.1, l z.1 z.2)
 have n : SmoothNear k (p, x) := ((continuousAt_fst.eventually a).and b).mono
     fun _ e => (e.1.comp _ contDiffAt_fst).prodMk e.2
 have y : Tendsto k (𝓝 (p, x)) (𝓝 (r p, l p x)) := n.self_of_nhds.continuousAt
 refine ⟨g ∘ k, ((y.eventually h).and n).mono fun _ e => e.1.comp _ e.2, y.eventually u, ?_⟩
 filter_upwards [y.eventually h, y.eventually w, b] with z t v j d
 have o := hasFiberDeriv (t.differentiableAt (by simp))
 rw [v d] at o
 exact (o.comp z.2 (hasFiberDeriv (j.differentiableAt (by simp)))).fderiv

lemma LocalEquations.pull (a : SmoothNear r p) {y} (h : LocalEquations σ (r p) y) :
    LocalEquations (σ ∘ r) p y := by
 have i := h.pullback a (l := fun _ y => y) (Eventually.of_forall fun _ => contDiffAt_snd)
 simp_rw [pullback_id] at i
 exact i

structure RegularAt (σ : J→FramedLocus E) (p : J) (x : E) : Prop where
 away : x ∉ (σ p).support → ∀ᶠ z in 𝓝 (p, x), z.2 ∉ (σ z.1).support
 rank : x ∈ (σ p).support→ Surjective ((σ p).conormal x)
 form : x ∈ (σ p).support→ LocalEquations σ p x

lemma RegularAt.pullback (a : SmoothNear r p) (b : SmoothNear (uncurry l) (p, x))
 (h : RegularAt σ (r p) (l p x))
 (c : Surjective (fderiv ℝ (l p) x)) :
 RegularAt (fun k => (σ (r k)).pullback (l k)) p x := by

 exact ⟨fun m => (((a.self_of_nhds.comp (p, x) contDiffAt_fst).prodMk
         b.self_of_nhds).continuousAt).eventually
    (h.away m), fun e => (h.rank e).comp c, fun z => (h.form z).pullback a b⟩

lemma RegularAt.pull (a : SmoothNear r p) {y} (h : RegularAt σ (r p) y) :
    RegularAt (σ ∘ r) p y := by
 have i := h.pullback a (l := fun _ y => y) (Eventually.of_forall fun _ => contDiffAt_snd)
    (by rw [fderiv_fun_id];exact surjective_id)
 simp_rw [pullback_id] at i
 exact i

open GenericProjection in
lemma opens (u : SliceEmbedding E J) {q : J} {e : E}
   (h : RegularAt (fun j => ⟨u.support j, u.conormal j⟩) q e)
   (m : e ∈ u.support q) :
    u.localSubmersion q e := by
   obtain ⟨f, w, l, c⟩ := h.form m
   exact ⟨f, w, (c.self_of_nhds m).symm ▸ h.rank m,
     (l.and c).mono fun _ h j => ⟨h.1.mp j, h.2 j⟩⟩

end FramedLocus

@[simp] def framedSurface (L : FramedCurve) : FramedLocus Space := ⟨L.support, L.conormal⟩

@[simp] def framedLocus (W : FramedSurface) : FramedLocus SpaceTime := ⟨W.support, W.conormal⟩

variable {p : J} {t : ℝ} {σ : J→FramedSurface}

lemma RegularSlice.framedLocus (h : RegularSlice σ p t) (v : Space) :
    FramedLocus.RegularAt (framedLocus ∘ σ) p (t, v) := by
 refine ⟨fun i => ?_, h.rank v, h.implicitSurface v⟩

 exact (((continuousAt_fst.prodMk continuousAt_snd.fst).prodMk continuousAt_snd.snd
       (x := (p, t, v)))).eventually
     (h.upperCompact.absent i)

lemma RegularSlice.of_framedLocus (s : ∀v, FramedLocus.RegularAt (Projection.framedLocus ∘ σ) p (t, v))
 (b : ∃K, IsCompact K ∧ ∀ᶠ z in 𝓝 (p, t), ((σ z.1).slice z.2).support ⊆ K) :
    RegularSlice σ p t := by
 refine ⟨ UpperCompactAt.of_local_bound b ?_, fun v => (s v).rank, fun v => (s v).form⟩
 intro x i
 exact (continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk continuousAt_snd)
     (x := ((p, t), x))).eventually
     ((s x).away i)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma cutoff {K U : Set E}
 (k : IsCompact K) (h : IsOpen U) :
 ∃g : E→ℝ, ContDiff ℝ ∞ g ∧ K∩U ⊆ support g ∧ support g ⊆ U ∧ IsCompact (closure (support g)) ∧
     ∀x, 0 ≤ g x := by
 obtain ⟨L, b, m⟩ := exists_compact_superset k
 obtain ⟨f, e, w, y⟩ :=
   (isOpen_interior.inter h (s := interior L)).exists_contDiff_support_eq (n:=⊤)

 refine ⟨f,w,by rw [e]; exact inter_subset_inter_left _ m,
   e ▸ inter_subset_right, b.of_isClosed_subset isClosed_closure
     (closure_minimal (e ▸ inter_subset_left.trans interior_subset) b.isClosed),
   fun x => (y (mem_range_self x)).1⟩

end

open GenericProjection
variable {E Θ J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {q : PerturbationFamily E Θ E} {g : J×E→ℝ}

def perturb (q : PerturbationFamily E Θ E) (g : J×E→ℝ) (p : J) (t : Θ) (e : E) :=
 e + g (p, e) • q e t

omit [FiniteDimensional ℝ E] in
lemma smooth_perturb (h : InterpolatesPolynomials q 23)
 (d : ContDiff ℝ ∞ g) : ContDiff ℝ ∞
    (fun v : (J×Θ)×E => perturb q g v.1.1 v.1.2 v.2) :=
 contDiff_snd.add ((d.comp (f := fun z : (J×Θ)×E => (z.1.1, z.2))
       (contDiff_fst.fst.prodMk contDiff_snd)).smul
     (h.smooth.comp (f := fun z : (J×Θ)×E => (z.2, z.1.2)) (contDiff_snd.prodMk contDiff_fst.snd)))

omit [FiniteDimensional ℝ E] [NormedAddCommGroup J] [NormedSpace ℝ J] in

lemma perturb_zero (q : PerturbationFamily E Θ E) (g : J×E→ℝ) (p : J) :
 perturb q g p 0=(fun x=>x) := by funext; simp [perturb]

omit [FiniteDimensional ℝ E] [NormedAddCommGroup J] [NormedSpace ℝ J] in
lemma perturb_eq_self (q : PerturbationFamily E Θ E) {p : J} {e : E}
    (j : g (p, e) = 0) (t : Θ) :
    perturb q g p t e=e:= by simp [perturb,j]

lemma eventually_invertible_perturb {I : Set J}
 (a : IsCompact I)
 (h : InterpolatesPolynomials q 23) (d : ContDiff ℝ ∞ g) (s : IsCompact (closure (support g))) :
 ∀ᶠ t in 𝓝 (0 : Θ), ∀p ∈ I, SmoothInvertible (perturb q g p t) := by
 let F : (Θ×J)×E→E := fun z => g (z.1.2, z.2) • q z.2 z.1.1
 have u : ContDiff ℝ ∞ F :=
    (d.comp (f := fun z : (Θ×J)×E => (z.1.2, z.2)) (contDiff_fst.snd.prodMk contDiff_snd)).smul
      (h.smooth.comp (f := fun z : (Θ×J)×E => (z.2, z.1.1)) (contDiff_snd.prodMk contDiff_fst.fst))
 refine UpperCompactAt.near_uniform a ?_
 intro p e

 exact SmoothInvertible.supported u (q := (0, p)) (by simp [F])
    (s.image continuous_snd) fun t x m => by
     have i : g (t.2, x) = 0 :=
       by_contra (fun k => m (mem_image_of_mem _ (subset_closure (mem_support.mpr k))))
     simp [F, i]

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
namespace FramedCurve

def generic (L : FramedCurve) := ∀x, L.GenericAt x

def regular (L : FramedCurve) : Prop :=
 IsCompact L.support ∧ ∀x, FramedLocus.RegularAt (fun _ : ℝ => framedSurface L) 0 x

def pullback (L : FramedCurve) (f : Space→Space) : FramedCurve where
 support := f ⁻¹' L.support
 conormal x := L.conormal (f x) ∘L fderiv ℝ f x

open GenericProjection

lemma exists_generic_perturbation {L : FramedCurve}
   (v : L.regular)
   (U : Set Space) (y : IsOpen U) (e : L.support ⊆ U) :
   ∃(Θ : Type) (_ : NormedAddCommGroup Θ) (_ : NormedSpace ℝ Θ) (_ : FiniteDimensional ℝ Θ),
    ∃f : Θ→Space→Space, ContDiff ℝ ∞ (uncurry f) ∧ (f 0 = fun x => x) ∧
      (∀ᶠ t in 𝓝 (0 : Θ), SmoothInvertible (f t)) ∧
      (∃K, IsCompact K ∧ ∀t x, x ∉ U∩K → f t x = x) ∧
      LowerDimensional {t|¬(L.pullback (f t)).generic}:=by
 let D : Set (ℝ×Space) := univ ×ˢ U
 obtain ⟨g, i, r, h, a, _⟩ := cutoff (isCompact_singleton (x := (0 : ℝ)) |>.prod v.1)
    (show IsOpen D from isOpen_univ.prod y)
 obtain ⟨Θ, _, _, _, q, c⟩ := InterpolatesPolynomials.exists_polynomial_family Space Space 23
 let u : SliceEmbedding Space ℝ :=
   ⟨id, fun _ => id, fun _ x => g (0, x), fun _ => L.support, fun _ => L.conormal⟩

 have sle : u.SmoothEmbedding := by
   refine ⟨contDiff_id, contDiff_snd, i.comp (f := fun z : ℝ×Space => (0, z.2))
      (contDiff_const.prodMk contDiff_snd), fun _ => injective_id, ?_⟩
   exact fun j p=>show Injective (fderiv ℝ id p) by rw [fderiv_id];exact injective_id
 have m := (sle.incidenceBounds c).nongeneric_small (by simp)
 refine ⟨Θ, _, _, inferInstance, perturb q g 0, ?_, perturb_zero ..,
     (eventually_invertible_perturb (isCompact_singleton (x := 0)) c i a).mono fun _ n => n _ rfl,
     ⟨Prod.snd '' (closure (Function.support g)), a.image continuous_snd, ?_⟩, m.mono ?_⟩
 · exact (smooth_perturb c i).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
 · intro t x d
   exact perturb_eq_self q (by_contra (fun b => d ⟨(h (mem_support.mpr b)).2,
       mem_image_of_mem _ (subset_closure (mem_support.mpr b))⟩)) t
 intro θ n
 obtain ⟨x, w⟩ := not_forall.mp n
 refine ⟨x, ?_, w⟩
 intro p z
 change perturb q g 0 θ (x, p) ∈ L.support at z
 refine ⟨fun b => by
   have o := perturb_eq_self q b θ
   change perturb q g 0 θ (x, p) = (x, p) at o
   rw [o] at z
   exact (r (show (0, x, p) ∈ _ from ⟨⟨rfl, z⟩, trivial, e z⟩)) b, ?_⟩
 exact FramedLocus.opens u
    ((v.2 _).pull (r := fun _ : ℝ => 0) (p := x) (Eventually.of_forall fun _ => contDiffAt_const)) z

end FramedCurve

end

end OAI.Geometry.Skein.Projection
