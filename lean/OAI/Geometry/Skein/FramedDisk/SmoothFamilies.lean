import Mathlib.LinearAlgebra.Transvection.Basic
import OAI.Geometry.Skein.PhasedTangle.Families
import OAI.Topology.PlotCovers

/-!
Smooth and piecewise smooth parameter families are stable under restriction, composition and
differentiation. The calculus includes families of invertible linear maps.
-/

/-! Piecewise smooth calculus, including smoothness of vertical derivatives. -/

namespace OAI.Geometry.Skein.FramedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory PhasedTangle Set Function Filter _root_.Topology

universe v u

open Manifold.Gluing _root_.Manifold
open scoped ContDiff
open OAI.Topology.AffinePlot FramedFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
variable {P Q : Topology.Prism}

def retractParam (P : Topology.Prism) : P.E → P := (exists_retract P.cell.nonempty).choose

lemma retractParam_spec : Retracts (retractParam P) := (exists_retract P.cell.nonempty).choose_spec

abbrev coverFilter (P : Topology.Prism) := cover P.s

def PiecewiseSmooth (f : P → F) : Prop :=
  ∀ᶠ q in coverFilter P, ∀ p ∈ q.v, SmoothGermWithin (vec P.E) (vec F) (f ∘ retractParam P) q.v p

lemma piecewiseSmooth_iff (f : P → F) : PiecewiseSmooth f ↔ (smoothPlot (vec F)).IsPlot f :=
  ⟨fun h => ⟨_, Piecewise.of_cover P.cell h, fun p => congrArg f (retractParam_spec p)⟩,
   fun h => (h.piecewise (g := f ∘ retractParam P) (fun p => congrArg f (retractParam_spec p))).cover⟩

lemma smooth_of_open {f : E → F} {U : Set E} (h : ContDiffOn ℝ ∞ f U)
    {x} (hx : U ∈ 𝓝 x) : SmoothAt (vec E) (vec F) f x :=
  (smoothAt_self_iff ..).mpr ((eventually_eventually_nhds.mpr hx).mono fun _ hy => h.contDiffAt hy)

namespace PiecewiseSmooth
variable {f : P → F} {g : P → G}

lemma pull (h : PiecewiseSmooth f) (r : Q ⟶ P) : PiecewiseSmooth (fun q => f (r q)) :=
  (piecewiseSmooth_iff _).mpr (((piecewiseSmooth_iff _).mp h).reindex
      (Topology.Prism.piecewiseLinear r))

lemma const (v : F) : PiecewiseSmooth (fun _ : P => v) :=
  Eventually.of_forall fun _ _ _ => (smoothAt_const _).smoothGermWithin

lemma coord (P : Topology.Prism) : PiecewiseSmooth (fun p : P => p.val) :=
  Eventually.of_forall fun q _ _ => smoothAt_id.smoothGermWithin.congr
    ((Filter.eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ m => (retractParam_spec.fix
          (q.sub m)).symm)

lemma via (r : P ⟶ Q) : PiecewiseSmooth (fun p => (r p : Q).val) :=
  (coord _).pull r

lemma pair (h : PiecewiseSmooth f) (k : PiecewiseSmooth g) :
    PiecewiseSmooth (fun p => (f p, g p)) :=
  (h.and k).mono fun _ ⟨i, j⟩ p m => (i p m).prodVec (j p m)

lemma post (h : PiecewiseSmooth f) (g : F → G) (k : ContDiff ℝ ∞ g) :
    PiecewiseSmooth (fun p => g (f p)) :=
  h.mono fun _ i p m => (i p m).post _ k rfl

lemma map (h : PiecewiseSmooth f) (g : F → G) (k : ∀ p, SmoothAt (vec F) (vec G) g (f p)) :
    PiecewiseSmooth (fun p => g (f p)) :=
  h.mono fun _ i p m => (k _).compOn (i p m) m

lemma postOn (h : PiecewiseSmooth f) (g : F → G) {U : Set F}
    (k : ContDiffOn ℝ ∞ g U) (m : ∀ p, U ∈ 𝓝 (f p)) :
    PiecewiseSmooth (fun p => g (f p)) :=
  h.map g (fun p => smooth_of_open k (m p))

variable {w : P → F × G}

lemma fst (h : PiecewiseSmooth w) : PiecewiseSmooth (fun p => (w p).1) :=
  h.post _ contDiff_fst

lemma snd (h : PiecewiseSmooth w) : PiecewiseSmooth (fun p => (w p).2) :=
  h.post _ contDiff_snd

lemma apply {L : P → F →L[ℝ] G} (h : PiecewiseSmooth L) (k : PiecewiseSmooth f) :
    PiecewiseSmooth (fun p => L p (f p)) :=
  (h.pair k).post (fun z => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)

lemma smul {t : P → ℝ} (h : PiecewiseSmooth t) (k : PiecewiseSmooth f) :
    PiecewiseSmooth (fun p => t p • f p) :=
  (h.pair k).post (fun z => z.1 • z.2) (contDiff_fst.smul contDiff_snd)

end PiecewiseSmooth

abbrev paramCylinder (s : Set E) : Set (E × F) := Prod.fst ⁻¹' s

abbrev pairModel (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] := (vec E).prod (vec G)

/-- Family of smooth maps near U (jointly smooth in space and parameters, piecewise). -/
def SmoothFamilyOn (U : Set G) (f : P → G → F) : Prop :=
  ∀ᶠ q in coverFilter P, ∀ p ∈ q.v, ∀ z ∈ U,
    SmoothGermWithin (pairModel P.E G) (vec F)
      (fun x => f (retractParam P x.1) x.2) (paramCylinder q.v) (p, z)

namespace SmoothFamilyOn
variable {f : P → G → F} {U : Set G}

lemma pull (h : SmoothFamilyOn U f) (r : Q ⟶ P) :
    SmoothFamilyOn U (fun q => f (r q)) := by
  apply ((Topology.Prism.piecewiseLinear r).base_change h).mono
  rintro q ⟨w, a, hw, m, e⟩ p mp z mz
  have maps {x} (hx : x ∈ q.v) : a x ∈ w.v := by
    rw [← show (r (q.i ⟨x, hx⟩) : P).val = a x from e _]
    exact m _
  let g (x : Q.E × G) := (a x.1, x.2)
  have hg : SmoothAt (pairModel Q.E G) (pairModel P.E G) g (p, z) :=
    ((smoothAt_affine _ _).comp smoothAt_fst).pair smoothAt_snd

  refine ((hw _ (maps mp) z mz).comp hg.smoothGermWithin mp
    ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ b => maps b)).congr ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  suffices retractParam P (a x.1) = r (retractParam Q x.1) from congrArg (fun p => f p x.2) this
  rw [← show (r (q.i ⟨x.1, hx⟩) : P).val = a x.1 from e _, retractParam_spec]
  exact congrArg _ (retractParam_spec (q.i ⟨x.1, hx⟩)).symm

lemma mono (h : SmoothFamilyOn U f) {V} (k : V ⊆ U) : SmoothFamilyOn V f :=
  Filter.Eventually.mono h fun _ i p m z mz => i p m z (k mz)

lemma eval (h : SmoothFamilyOn U f) {g : P → G} (k : PiecewiseSmooth g) (m : ∀ p, g p ∈ U) :
    PiecewiseSmooth (fun p => f p (g p)) :=
  (h.and k).mono fun _ ⟨i, j⟩ p mp =>
    (i p mp _ (m _)).comp (smoothAt_id.smoothGermWithin.pair (j p mp))
      mp (eventually_mem_set.mpr self_mem_nhdsWithin)

lemma eval_const (h : SmoothFamilyOn U f) {z : G} (m : z ∈ U) :
    PiecewiseSmooth (fun p => f p z) :=
  h.eval (.const z) (fun _ => m)

lemma base {a : P → F} (h : PiecewiseSmooth a) : SmoothFamilyOn U (fun p _ => a p) :=
  h.mono fun q i p m z _ => (i p m).comp (A := pairModel P.E G)
    (s := paramCylinder q.v) (x := (p, z)) smoothAt_fst.smoothGermWithin m
    (eventually_mem_set.mpr self_mem_nhdsWithin)

lemma space : SmoothFamilyOn U (fun _ : P => fun z => z) :=
  Eventually.of_forall fun _ _ _ _ _ => smoothAt_snd.smoothGermWithin

lemma compParam (h : SmoothFamilyOn U f) {g : P → H → G} {V : Set H}
    (k : SmoothFamilyOn V g) (m : ∀ p, MapsTo (g p) V U) :
    SmoothFamilyOn V (fun p z => f p (g p z)) :=
  (h.and k).mono fun _ ⟨i, j⟩ p mp z mz =>
    (i p mp _ (m _ mz)).comp
      (smoothAt_fst.smoothGermWithin.pair (j p mp z mz)) mp
        (eventually_mem_set.mpr self_mem_nhdsWithin)

lemma pair (h : SmoothFamilyOn U f) {g : P → G → H} (k : SmoothFamilyOn U g) :
    SmoothFamilyOn U (fun p z => (f p z, g p z)) :=
  (h.and k).mono fun _ ⟨i, j⟩ p mp z mz => (i p mp z mz).prodVec (j p mp z mz)

lemma post (h : SmoothFamilyOn U f) (g : F → H) (k : ContDiff ℝ ∞ g) :
    SmoothFamilyOn U (fun p z => g (f p z)) :=
  Eventually.mono h fun _ i p mp z mz => (i p mp z mz).post _ k rfl

lemma apply {L : P → G → F →L[ℝ] H} (h : SmoothFamilyOn U L) (k : SmoothFamilyOn U f) :
    SmoothFamilyOn U (fun p z => L p z (f p z)) :=
  (h.pair k).post (fun z => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)

lemma smul {t : P → G → ℝ} (h : SmoothFamilyOn U t) (k : SmoothFamilyOn U f) :
    SmoothFamilyOn U (fun p z => t p z • f p z) :=
  (h.pair k).post (fun z => z.1 • z.2) (contDiff_fst.smul contDiff_snd)

lemma add {t : P → G → F} (h : SmoothFamilyOn U t) (k : SmoothFamilyOn U f) :
    SmoothFamilyOn U (fun p z => t p z + f p z) :=
  (h.pair k).post (fun z => z.1 + z.2) (contDiff_fst.add contDiff_snd)

lemma sub {t : P → G → F} (h : SmoothFamilyOn U t) (k : SmoothFamilyOn U f) :
    SmoothFamilyOn U (fun p z => t p z - f p z) :=
  (h.pair k).post (fun z => z.1 - z.2) (contDiff_fst.sub contDiff_snd)

lemma smooth_pairModel {f : E × G → F} {x} :
    SmoothAt (pairModel E G) (vec F) f x ↔ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y := by
  rw [← smoothAt_self_iff rfl rfl]
  constructor
  · intro h
    exact h.comp (A := vec (E × G)) (B := pairModel E G) (f := id)
      ((smooth_of_open contDiff_fst.contDiffOn univ_mem).pair
      (smooth_of_open contDiff_snd.contDiffOn univ_mem))
  · exact fun h => h.comp (A := pairModel E G) (B := vec (E × G)) (f := id)
      (smoothAt_fst.prodVec smoothAt_snd)

lemma smooth_deriv {f : E × G → F} {x}
    (h : SmoothAt (pairModel E G) (vec F) f x) :
    SmoothAt (pairModel E G) (vec (G →L[ℝ] F))
      (fun z => fderiv ℝ (fun b => f (z.1, b)) z.2) x := by
  rw [smooth_pairModel] at h ⊢
  filter_upwards [h] with y hy
  have d : ContDiffAt ℝ ∞ (uncurry (fun z : E × G => fun b => f (z.1, b))) (y, y.2) :=
    hy.comp _ (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
  exact d.fderiv contDiff_snd.contDiffAt (by simp)

lemma smoothOn_deriv {f : E × G → F} {s : Set E} {x}
    (h : SmoothGermWithin (pairModel E G) (vec F) f (paramCylinder s) x) :
    SmoothGermWithin (pairModel E G) (vec (G →L[ℝ] F))
      (fun z => fderiv ℝ (fun b => f (z.1, b)) z.2) (paramCylinder s) x := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨_, smooth_deriv hg, ?_⟩
  rw [eventuallyEq_nhdsWithin_iff] at e ⊢
  filter_upwards [e.eventually_nhds] with y hy m
  have eq : (fun b => g (y.1, b)) =ᶠ[𝓝 y.2] (fun b => f (y.1, b)) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually hy).mono
      (fun _ h => h m)
  exact eq.fderiv_eq (𝕜 := ℝ) (E := G) (F := F)

lemma deriv (h : SmoothFamilyOn U f) :
    SmoothFamilyOn U (fun p => fderiv ℝ (f p)) :=
  Eventually.mono h fun _ i p mp z mz => smoothOn_deriv (i p mp z mz)

omit [NormedSpace ℝ G] [FiniteDimensional ℝ G] in
lemma local_patch {z : G} {q : Piece P.s} {R : P.E × G → Prop}
    (h : ∀ p ∈ q.v, ∀ᶠ y in 𝓝[paramCylinder q.v] (p, z), R y) :
    ∀ᶠ w in 𝓝 z, ∀ p ∈ q.v, R (p, w) := by
  let n := {y | y ∈ paramCylinder q.v → R y}
  have i : q.v ×ˢ ({z} : Set G) ⊆ interior n := by
    rintro ⟨p, w⟩ ⟨m, (rfl : w = z)⟩
    exact mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp (h p m))
  obtain ⟨_, _, _, hv, iu, iv, k⟩ := generalized_tube_lemma q.cell.compact
    isCompact_singleton isOpen_interior i
  filter_upwards [hv.mem_nhds (iv (mem_singleton z))] with w mw p mp
  exact interior_subset (k ⟨iu mp, mw⟩) mp

lemma all_pieces {K : Type*} {l : Filter K} {R : P → K → Prop}
    (h : ∀ᶠ q in coverFilter P, ∀ᶠ x in l, ∀ p ∈ q.v, R (retractParam P p) x) :
    ∀ᶠ x in l, ∀ p, R p x := by
  obtain ⟨_, ha, j, e⟩ := cover_finite P.cell h
  filter_upwards [(eventually_all_finite ha).mpr j] with x hx p
  obtain ⟨q, mq, m⟩ := mem_iUnion₂.mp (e.ge p.prop)
  exact (retractParam_spec p) ▸ hx q mq p.val m

lemma pieces {R : P → Prop}
    (h : ∀ᶠ q in coverFilter P, ∀ p ∈ q.v, R (retractParam P p)) :
    ∀ p, R p :=
  (all_pieces (l := pure ()) (R := fun p _ => R p)
    (h.mono fun _ i => Eventually.of_forall fun _ => i))

omit [NormedSpace ℝ G] [FiniteDimensional ℝ G] in
lemma eventually_uniform {z : G} {R : P → G → Prop}
    (h : ∀ᶠ q in coverFilter P, ∀ p ∈ q.v, ∀ᶠ y in 𝓝[paramCylinder q.v] (p, z),
        R (retractParam P y.1) y.2) :
    ∀ᶠ w in 𝓝 z, ∀ p, R p w :=
  all_pieces (h.mono fun _ i => local_patch i)

lemma near (h : SmoothFamilyOn U f) {z} (m : z ∈ U) {V : Set F}
    (k : ∀ p, V ∈ 𝓝 (f p z)) :
    ∀ᶠ w in 𝓝 z, ∀ p, f p w ∈ V :=
  eventually_uniform (Eventually.mono h fun _ i p mp => (i p mp z m).continuous mp (k _))

lemma cong (h : SmoothFamilyOn U f) {g}
    (e : ∀ z ∈ U, ∀ᶠ w in 𝓝 z, ∀ p, f p w = g p w) :
    SmoothFamilyOn U g :=
  Eventually.mono h fun _ i p mp z mz => (i p mp z mz).congr
    ((continuousWithinAt_snd.eventually (e z mz)).mono fun _ k => k _)

lemma cong_open (h : SmoothFamilyOn U f) (openU : IsOpen U) {g}
    (e : ∀ p, EqOn (f p) (g p) U) :
    SmoothFamilyOn U g :=
  h.cong fun _ m => ((eventually_mem_set.mpr (openU.mem_nhds m)).mono fun _ n p => e p n)

lemma slice (h : SmoothFamilyOn U f) (p : P) {z} (m : z ∈ U) :
    SmoothAt (vec G) (vec F) (f p) z := by
  refine pieces (R := fun p => SmoothAt (vec G) (vec F) (f p) z) ?_ p
  refine Eventually.mono h fun q i p mp =>
    SmoothGermWithin.smoothAt (s := univ) ?_ univ_mem
  exact (i p mp z m).comp (B := pairModel P.E G) (f := Prod.mk p)
    ((smoothAt_const _).pair smoothAt_id).smoothGermWithin trivial (Eventually.of_forall fun _ => mp)

lemma spread (h : SmoothFamilyOn U f) {z} (m : z ∈ U) :
    ∃ V ∈ 𝓝 z, SmoothFamilyOn V f := by
  suffices a : ∀ᶠ V in (𝓝 z).smallSets, SmoothFamilyOn V f by
    obtain ⟨V, m, i⟩ := eventually_smallSets.mp a
    exact ⟨V, m, i V subset_rfl⟩
  apply cover_uniform P.cell
  filter_upwards [h] with q i

  have k := local_patch (z := z) fun p mp => (i p mp z m).near.filter_mono nhdsWithin_le_nhds
  exact k.smallSets.mono fun _ j _ s p mp w mw =>
    (j w mw p (s mp)).mono (mem_of_superset self_mem_nhdsWithin (fun _ m => s m))

end SmoothFamilyOn

end

/-! Smooth paths in GL⁺ of any finite dimensional real normed space. Using (rank-one) positive
determinant dilatations. No inner product required. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

section

open Module Set
open scoped ContDiff

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def PositivePath (L : End ℝ E) : Prop :=
  ∃ g : ℝ → End ℝ E, ContDiff ℝ ∞ (fun t => End.toContinuousLinearMap E (g t)) ∧
    g 0 = 1 ∧ g 1 = L ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 < (g t).det

namespace PositivePath

variable {L M : End ℝ E}

lemma mul (h : PositivePath L) (k : PositivePath M) : PositivePath (L * M) := by
  obtain ⟨g, hg, a, b, c⟩ := h
  obtain ⟨g', hg', a', b', c'⟩ := k
  exact ⟨fun t => g t * g' t, by simpa only [map_mul] using hg.mul hg',
    by simp only [a,a',one_mul], by simp only [b,b'], fun t ht => by
      rw [map_mul]; exact mul_pos (c t ht) (c' t ht)⟩

lemma det_pos (h : PositivePath L) : 0 < L.det := by
  obtain ⟨_, _, _, rfl, k⟩ := h
  exact k 1 (right_mem_Icc.mpr zero_le_one)

lemma transvection (f : Dual ℝ E) (x : E) (h : 0 < 1 + f x) :
    PositivePath (LinearMap.transvection f x) := by
  let g (t : ℝ) := LinearMap.transvection f (t • x)
  have e : g = fun t => 1 + t • (LinearMap.transvection f x - 1) := by
    funext t
    apply LinearMap.ext
    intro v
    simp [g, LinearMap.transvection.apply]
    exact smul_comm _ _ _
  refine ⟨g, ?_, by simp [e], by simp [g], fun t ht => ?_⟩
  · rw [e]
    simp only [map_add, map_smul]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  change 0 < (LinearMap.transvection _ _).det
  rw [LinearMap.transvection.det, map_smul, smul_eq_mul]
  rcases ht.1.eq_or_lt with e|p
  · simp [← e]
  linarith [mul_pos p h, ht.2]

def Reach (s : Set E) (x y : E) : Prop :=
  ∃ M : End ℝ E, PositivePath M ∧ (∀ z ∈ s, M z = z) ∧ M x = y

lemma Reach.trans {s : Set E} {x y z : E} (h : Reach s x y) (k : Reach s y z) : Reach s x z := by
  obtain ⟨M, dM, eM, w⟩ := h
  obtain ⟨N, dN, eN, v⟩ := k
  exact ⟨N * M, dN.mul dM, fun a ha => by rw [End.mul_apply,eM a ha,eN a ha],
    by rw [End.mul_apply,w,v]⟩

lemma Reach.of_dual {s : Set E} {x y : E} (f : Dual ℝ E)
    (h : ∀ z ∈ s, f z = 0) (hx : 0 < f x) (hy : 0 < f y) :
    Reach s x y := by
  let v := (f x)⁻¹ • (y - x)
  refine ⟨LinearMap.transvection f v, transvection _ _ ?_, ?_, ?_⟩
  · rw [show v = _ from rfl, map_smul, map_sub, smul_eq_mul, mul_sub,
      inv_mul_cancel₀ hx.ne']
    linarith [mul_pos (inv_pos.mpr hx) hy]
  · intro z hz; simp [LinearMap.transvection.apply, h z hz]
  · rw [LinearMap.transvection.apply]
    simp [v, smul_smul, hx.ne']

variable {ι : Type*} (b : Basis ι ℝ E)

lemma step (r : Finset ι) (i : ι) (hi : i ∈ r) (j : ι) (hj : j ∈ r) (ne : i ≠ j)
    (hp : 0 < L.det) (h : ∀ k, k ∉ r → L (b k) = b k) :
    Reach {z | ∃ k ∉ r, b k = z} (b i) (L (b i)) := by
  classical
  obtain ⟨N, _, hN⟩ := isUnit_iff_exists.mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp.ne'))
  let g := (b.coord i).comp N
  have gy (k) : g (L (b k)) = b.coord i (b k) := by
    change b.coord i ((N * L) (b k)) = _
    rw [hN, End.one_apply]
  have vg : 0 < g (L (b i)) := by rw [gy]; simp
  have : ∃ z, 0 < g z ∧ b.coord j z ≠ 0 := by
    rcases lt_trichotomy 0 (g (b j)) with p|e|p
    · exact ⟨b j, p, by simp⟩
    · by_cases k : b.coord j (L (b i)) = 0
      · exact ⟨L (b i) + b j,by rw [map_add,← e,add_zero]; exact vg,
          by rw [map_add,k]; simp⟩
      · exact ⟨_, vg, k⟩
    · exact ⟨-b j, by rw [map_neg]; exact neg_pos.mpr p, by simp⟩
  obtain ⟨z, zg, k⟩ := this
  let f := b.coord i + ((1 - b.coord i z) / b.coord j z) • b.coord j
  refine Reach.trans (Reach.of_dual f ?_ ?_ ?_) (Reach.of_dual g ?_ zg vg)
  · rintro _ ⟨k, hk, rfl⟩
    have ei : k ≠ i := by rintro rfl; exact hk hi
    have ej : k ≠ j := by rintro rfl; exact hk hj
    simp [f, ei, ej]
  · simp [f, ne]
  · change 0 < b.coord i z + (_ / b.coord j z) * _
    rw [div_mul_cancel₀ _ k]; linarith
  · rintro _ ⟨k, hk, rfl⟩
    have ei : k ≠ i := by rintro rfl; exact hk hi
    rw [← h k hk, gy]; simp [ei]

lemma last (i : ι) (hp : 0 < L.det) (h : ∀ k, k ≠ i → L (b k) = b k) :
    PositivePath L := by
  classical
  have e : LinearMap.transvection (b.coord i) (L (b i) - b i) = L := by
    apply b.ext
    intro k
    by_cases hk : k = i
    · subst k
      simp [LinearMap.transvection.apply]
    · simp [LinearMap.transvection.apply, hk, h k hk]
  rw [← e]; apply transvection
  rw [← LinearMap.transvection.det, e]
  exact hp

lemma finish (r : Finset ι) (hp : 0 < L.det) (h : ∀ k, k ∉ r → L (b k) = b k) :
    PositivePath L := by
  classical
  induction r using Finset.induction_on generalizing L with
  | empty =>
    have e : L = 1 := b.ext (fun i => h i (Finset.notMem_empty _))
    exact ⟨fun _ => L, contDiff_const, e, rfl, fun _ _ => hp⟩
  | @insert i r hi ih =>
    rcases r.eq_empty_or_nonempty with e|⟨j,hj⟩
    · subst r
      exact last b i hp (fun k hk => h k (by simpa))
    obtain ⟨M, d, q, p⟩ := step b _ i (Finset.mem_insert_self ..)
      j (Finset.mem_insert_of_mem hj) (by rintro rfl; exact hi hj) hp h
    obtain ⟨N, e, f⟩ := isUnit_iff_exists.mp
      ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr d.det_pos.ne'))
    have t : M * (N * L) = L := by rw [← mul_assoc,e,one_mul]
    rw [← t]; apply d.mul; apply ih
    · exact pos_of_mul_pos_right (by rw [← map_mul, t]; exact hp) d.det_pos.le
    · intro k hk
      have a : M (b k) = L (b k) := by
        by_cases c : k = i
        · subst k; exact p
        have : k ∉ insert i r := by simp [c,hk]
        rw [h k this, q _ ⟨k, this, rfl⟩]
      rw [End.mul_apply, ← a, ← End.mul_apply, f, End.one_apply]

lemma of_det (hp : 0 < L.det) : PositivePath L :=
  finish (Module.finBasis ℝ E) Finset.univ hp (by simp)

end PositivePath
end

open Set _root_.CategoryTheory Module
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P Q : Topology.Prism}

abbrev cl (A : E ≃L[ℝ] E) : E →L[ℝ] E := A

def SmoothLinearEquivs (f : P → E ≃L[ℝ] E) : Prop :=
  PiecewiseSmooth (fun p => cl (f p))

namespace SmoothLinearEquivs
variable {f g : P → E ≃L[ℝ] E}

lemma clm (h : SmoothLinearEquivs f) : PiecewiseSmooth (fun p => cl (f p)) := h

lemma const (L : E ≃L[ℝ] E) : SmoothLinearEquivs (fun _ : P => L) :=
  PiecewiseSmooth.const _

lemma pull (h : SmoothLinearEquivs f) (r : Q ⟶ P) : SmoothLinearEquivs (fun q => f (r q)) :=
  h.clm.pull r

lemma mul (h : SmoothLinearEquivs f) (k : SmoothLinearEquivs g) :
    SmoothLinearEquivs (fun p => f p * g p) :=
  (h.clm.pair k.clm).post (fun z => z.1 * z.2) (contDiff_fst.mul contDiff_snd)

lemma inv (h : SmoothLinearEquivs f) : SmoothLinearEquivs (fun p => (f p)⁻¹) := by
  have m := h.clm.map ContinuousLinearMap.inverse (fun p =>
    (FramedFamily.smoothAt_self_iff ..).mpr (((contDiffAt_map_inverse (n := ⊤) (f p)).eventually
      (by simp)).mono fun _ c => c.of_le le_top))
  simpa only [cl, ContinuousLinearMap.inverse_equiv] using! m

lemma eval (h : SmoothLinearEquivs f) {z : P → E} (k : PiecewiseSmooth z) :
    PiecewiseSmooth (fun p => f p (z p)) :=
  h.clm.apply k

open OAI.Topology.Prism

lemma path (A : E ≃L[ℝ] E) (pos : 0 < (cl A).toLinearMap.det) :
    ∃ g : interval → (E ≃L[ℝ] E), g 0 = 1 ∧ g 1 = A ∧ SmoothLinearEquivs g := by
  obtain ⟨f, hf, a, b, c⟩ := PositivePath.of_det pos
  let g (t : interval) : E ≃L[ℝ] E :=
    ((f t.val).equivOfDetNeZero (c _ t.prop).ne').toContinuousLinearEquiv
  refine ⟨g, ?_, ?_, ?_⟩
  · apply ContinuousLinearEquiv.ext
    funext x; change f 0 x = _; rw [a]; rfl
  · apply ContinuousLinearEquiv.ext
    funext x; change f 1 x = _; rw [b]; rfl
  · exact (PiecewiseSmooth.coord interval).post _ hf

end SmoothLinearEquivs

end

end OAI.Geometry.Skein.FramedDisk
