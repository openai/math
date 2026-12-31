module

public import OAI.AlgebraicGeometry.Langlands.CFF.View.Shell.Star

public import OAI.NumberTheory.Langlands.Study.StudyLine
import OAI.NumberTheory.Langlands.BLine.Dirichlet

/-! # Approximating germs on a shell -/

@[expose] public section

noncomputable section
open Topology Set Filter OAI.NumberTheory.Langlands.BLine

namespace OAI.AlgebraicGeometry.Langlands.CFF.View

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}
  {Γ : Frame K S A} {V : View Γ R} {P : Plane S}

open Polynomial NumberTheory.Langlands.Study
namespace Shell

open NumberTheory.Langlands

variable [IsAlgClosed K] (c : V.Shell P)
  (p : ℕ) [Fact p.Prime] [CharP k p] (h : LocalFinite p k)

def image_poly :=
  aevalAeval (R := K) (c.star p h).z (c.star p h).u

def poly :=
  (c.image_poly p h).range

theorem poly_k (q : k[X][X]) :
    (fun x => V.reading x (aevalAeval P.t P.u q)) ∈ c.poly p h := by
  let B := c.poly p h
  let t : B := ⟨(fun x => V.reading x P.t), by
    have hz : (c.star p h).z ∈ B := ⟨_,aevalAeval_X ..⟩
    have := B.mul_mem (B.algebraMap_mem c.a⁻¹) hz
    refine Eq.mp (congrArg (· ∈ B) ?_) this
    exact funext (fun _ => inv_mul_cancel_left₀ c.ne _)⟩
  let u : B := ⟨(fun x => V.reading x P.u), by
    have hz : (c.star p h).u ∈ B := ⟨_,aevalAeval_Y ..⟩
    have := B.mul_mem (B.algebraMap_mem c.scale.b⁻¹) hz
    refine Eq.mp (congrArg (· ∈ B) ?_) this
    exact funext (fun _ => inv_mul_cancel_left₀ c.scale.ne_zero _)⟩
  let B' := B.restrictScalars k
  let t' : B' := t
  let u' : B' := u
  suffices (aevalAeval t' u' q).val = (fun x => V.reading x (aevalAeval P.t P.u q)) from
    this ▸ (aevalAeval t' u' q).property
  funext x
  rw [← plane_nat]
  exact (plane_nat ((Pi.evalAlgHom k _ x).comp B'.val) t' u' q).symm

def scope : Set K := pt ⁻¹' c.d.box.set

theorem frac_reading (f) :
    FracOn (c.poly p h) c.scope (fun x => V.reading x f) := by
  obtain ⟨q,hq⟩ := P.rep f
  obtain ⟨d,hd,he⟩ := c.bound p h _ c.reading_denom
  have := c.poly_k p h (C P.denom)
  rw [aevalAeval_C] at this
  refine ⟨_, c.poly_k p h q, _, this, d,hd,fun x hx => ⟨?_,he _ hx⟩⟩
  rw [← map_mul, mul_comm,hq]

theorem perf_alg (a : A) (ha : a ∈ Γ.alg) :
    PerfOn (c.poly p h) c.scope (fun x => V.point x a) := by
  unfold Frame.alg at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨f,rfl⟩ := ha
    exact ⟨0, by rw [pow_zero,pow_one]; exact c.frac_reading p h f⟩
  | algebraMap r =>
    simp_rw [AlgHom.commutes]
    exact perfOn_mem ((c.poly p h).algebraMap_mem r)
  | add _ _ _ _ hf hg =>
    simp_rw [map_add]
    exact hf.add hg
  | mul _ _ _ _ hf hg =>
    simp_rw [map_mul]
    exact hf.mul hg

theorem approx_eval (a : A) :
    ApproxOn (c.poly p h) c.scope (fun x => V.point x a) := by
  intro ε hε
  obtain ⟨b,hb,hb'⟩ := V.m.dense.exists_dist_lt a hε
  refine ⟨_, c.perf_alg p h b hb, fun x _ => le_trans ?_ hb'.le⟩
  rw [dist_eq_norm_sub, ← map_sub, dist_eq_norm_sub]
  exact (Berk.pt (V.point x)).le_norm _

omit [CompleteSpace K] [IsAlgClosed K] in
private theorem approx_aux {S : Study K} (s₀ : Star S) {f}
    (hf' : ApproxOn (aevalAeval (R := K) s₀.z s₀.u).range (pt ⁻¹' s₀.dom.set) f) :
    s₀.Approx f := by
  intro ε hε
  obtain ⟨g, ⟨m,_,⟨r,rfl⟩,_,⟨s,rfl⟩,d,hd,he⟩, hg⟩ := hf' ε hε
  refine ⟨m,r,s,g,d,hd,fun x hx => ⟨hg x hx,?_⟩⟩
  have ee (q : K[X][X]) : (baseEval q (s₀.z x)).eval (s₀.u x) =
      aevalAeval s₀.z s₀.u q x := by
    rw [plane_base]
    let G : (K → K) →ₐ[K] K := Pi.evalAlgHom K _ x
    have g (w) : G w = w x := rfl
    simpa only [g] using plane_nat G s₀.z s₀.u q
  rw [ee,ee]
  exact he x hx

theorem approx {f} (hf : ApproxOn (V.chart p h).alg c.scope f) :
    (c.star p h).Approx f := by
  have hf' : ApproxOn (c.poly p h) c.scope (f ∘ id) :=
    hf.transport (mapsTo_id _) (by rintro _ ⟨a,rfl⟩; exact c.approx_eval p h a)
      (by rintro _ ⟨a,rfl⟩; exact ⟨_, fun x _ => (Berk.pt (V.point x)).le_norm a⟩)
  exact approx_aux _ hf'

private theorem gauge (d : Disk K) (hd : d ∈ c.d.box.holes) :
    ∃ (f : K → K) (r : ℝ), (c.star p h).Approx f ∧
      (∃ d₀ : ℝ, 0 < d₀ ∧ ∀ x, pt x ∈ c.d.box.set → d₀ ≤ ‖f x‖) ∧
      ∀ x, pt x ∈ c.d.box.set → Real.log (pt x d.c) = r * Real.log ‖f x‖ := by
  obtain ⟨w,hw,hwp,rfl⟩ := c.d.mem_holes.mp hd
  obtain ⟨n,hn,f,hf,hf',he⟩ := V.c.witness p h hwp
  let g : affine (S : Set (Place k F)) := ⟨_,hf⟩
  have eq x (hx : pt x ∈ c.d.box.set) :
      ‖V.reading x g‖ = (pt x (c.d.hole w hw).c)^n :=
    (V.norm_point_eval (interior_subset (c.region hx)) (f := g)
      (fun e => hf' (congrArg Subtype.val e))).trans (he _)
  refine ⟨_, (n : ℝ)⁻¹, approx_aux _ (c.approx_eval p h (Γ.eval g)), ?_, ?_⟩
  · refine ⟨_,pow_pos (c.d.hole w hw).pos n,fun x hx =>
      (pow_le_pow_left₀ (c.d.hole w hw).pos.le (hx.2 _ hd) n).trans_eq (eq x hx).symm⟩
  · intro x hx
    change _ = _ * Real.log ‖V.reading x g‖
    rw [eq x hx, Real.log_pow, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

theorem gauged : (c.star p h).Gauged := by
  intro u hu
  obtain ⟨b,n,d,a,hd,he⟩ := hu.exists_sum
  choose f r hf hb he' using fun i => c.gauge p h (d i) (hd i)
  refine ⟨b, n, (fun i => a i * r i), f, fun i => ⟨hf i, hb i⟩, fun x hx => ?_⟩
  rw [← (hu _ hx).extend_pt, he _ hx]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [he' i x hx, mul_assoc])

end Shell

variable (V P)

include P in
theorem spot_center [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP k p] (h : LocalFinite p k) :
    (V.chart p h).study.Spot (gauss 0 1) where
  expand U hU :=
    let ⟨c,hc⟩ := V.exists_shell P hU
    ⟨_, c.d.box_nhds, hc, c.expandable p h⟩
  approx s hs U hU := by
    have H (f : s) : ∃ W ∈ 𝓝 (gauss (0:K) 1),
        ApproxOn (V.chart p h).alg (pt ⁻¹' W) f := by
      obtain ⟨D, ⟨W,hW,hD⟩, ha⟩ := hs _ f.2
        (mem_interior_iff_mem_nhds.mpr V.c.box_nhds)
      exact ⟨_, hW, ha.mono hD⟩
    choose W hW ha using H
    obtain ⟨c,hc⟩ := V.exists_shell P (inter_mem hU (iInter_mem.mpr hW))
    exact ⟨c.star p h, c.d.box_nhds, hc.trans inter_subset_left, c.gauged p h,
      fun f hf => c.approx p h ((ha ⟨f,hf⟩).mono (fun _ hx =>
        mem_iInter.mp (hc hx).2 _))⟩

include P in
theorem admissible_chart [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : LocalFinite p k) (hL : LineFacts K) :
    (V.chart p h).study.Admissible := by
  intro x hx
  by_cases he : x = gauss 0 1
  · rw [he]
    exact V.spot_center P p h
  obtain ⟨U, hU, w, hp⟩ := V.exists_patch he
  rw [V.cn_eq hx] at hU
  let ch := V.chart p h
  have hmem (a) : (fun x => V.point x a) ∈ ch.alg := ⟨a,rfl⟩
  apply hL.spot_of_le _ _ hx
  · obtain ⟨a,b,d,hd,e⟩ := hp.read
    refine fun _ => ⟨U,hU,PerfOn.approx ⟨0, ?_⟩⟩
    rw [pow_zero,pow_one]
    exact ⟨_,hmem a,_,hmem b,d,hd,e⟩
  · intro f hf
    apply mem_line_germ.mpr
    have H : ApproxAt ch.alg x.cn f := hf hx
    exact H.transport tendsto_id hU (by
        rintro _ ⟨a,rfl⟩
        exact V.approx_all (hp.approx_eval id_mem_poly) a)
      (by rintro _ ⟨a,rfl⟩; exact ⟨_,fun x _ => (Berk.pt (V.point x)).le_norm a⟩)

end OAI.AlgebraicGeometry.Langlands.CFF.View
