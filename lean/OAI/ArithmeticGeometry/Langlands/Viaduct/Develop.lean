module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Shot.Half
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ULExist
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.RankUL.PPUL
import OAI.ArithmeticGeometry.Langlands.Viaduct.Scanner.Faithful.Embedding
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.WireSys.MetricClosure
import OAI.NumberTheory.Langlands.WireSys.Generate

/-!
# Developing calibration

The key mixed PP exactness argument of P5 bridge_base on an
ultrafilter of samples; once we know calibration (vanishing of three
defects almost surely in the limit), this is all close to formal,
using the half-defect calculations in `Shot.Half`.

## A reel: ultralimit of a sequence of shots
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open Filter ArithmeticIntersections Arith
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {I : Type}

/-- The wire system given by rank ultralimit over shots. -/
structure Reel (U : UFrame I) (s : I → Shot B) where
  world : WireSys B.R.N
  Q : RankUL U (fun i => (s i).r) world.toRankPP
  cls_cyl (Y) {X} (u : ∀ i, (s i).pp.pred X) :
    Q.cls (fun i => (s i).ten.cyl Y (u i)) = world.ten.cyl Y (Q.cls u)

namespace Reel

variable {U : UFrame I} {s : I → Shot B}

theorem exists_reel [RankQuotients.{0}] (U : UFrame I) (s : I → Shot B) :
    Nonempty (Reel U s) := by
  have hb : RankUL.Bdd U (fun i => (s i).r) :=
    fun X => ⟨_, Eventually.of_forall fun i => ((s i).top X).le⟩
  obtain ⟨M, ⟨Q⟩⟩ := hb.exists_ul (fun i => (s i).mono)
  have ht (X) : M.len (⊤ : M.pred X) = B.R.wires.mass X := by
    have l := Q.tendsto_len (X := X) (fun _ => ⊤)
    rw [Q.cls_top] at l
    exact tendsto_nhds_unique l (tendsto_const_nhds.congr fun i => ((s i).top X).symm)
  obtain ⟨ten, h, e⟩ := Q.exists_tensor (fun i => (s i).ten) B.R.wires.mass (fun Y X u =>
    ((Q.tendsto_len u).mul_const _).congr fun i => ((s i).cyl ..).symm)
  let world : WireSys B.R.N :=
    { toRankPP := M
      ten := ten
      len_unit := (ht _).trans B.R.wires.mass_unit
      len_cyl := by simpa only [ht] }
  exact ⟨⟨world, Q, h⟩⟩

variable (R : Reel U s) {X Y : B.R.N}

theorem complete [U.CI] : R.world.Complete := R.Q.complete

def z (u : R.world.pred X) : ℝ :=
  2 * rk (u ⊓ R.Q.cls (fun i => (s i).first X)) - rk u

theorem tendsto_z (u : ∀ i, (s i).pp.pred X) :
    Tendsto (fun i => (s i).z (u i)) U.f (𝓝 (R.z (R.Q.cls u))) := by
  rw [z, ← R.Q.cls_inf]
  exact ((R.Q.tendsto_len _).const_mul _).sub (R.Q.tendsto_len u)

theorem z_nonneg (u : R.world.pred X) : 0 ≤ R.z u := by
  obtain ⟨u, rfl⟩ := R.Q.surj u
  exact ge_of_tendsto' (R.tendsto_z u) (fun i => (s i).z_nonneg _)

theorem z_map (f : Mor X Y) (u : R.world.pred X) :
    R.z (R.world.map f u) ≤ R.z u + R.z (u ⊓ R.world.pre f ⊥) := by
  obtain ⟨u, rfl⟩ := R.Q.surj u
  rw [← R.Q.cls_map, ← R.Q.cls_bot, ← R.Q.cls_pre, ← R.Q.cls_inf]
  exact le_of_tendsto_of_tendsto' (R.tendsto_z _) ((R.tendsto_z _).add (R.tendsto_z _))
    (fun i => (s i).z_map f _)

theorem cls_rect (u : ∀ i, (s i).pp.pred X) (v : ∀ i, (s i).pp.pred Y) :
    R.Q.cls (fun i => (s i).ten.rect (u i) (v i)) =
      R.world.ten.rect (R.Q.cls u) (R.Q.cls v) := by
  simp only [TensorPP.rect, TensorPP.lcyl, RankUL.cls_inf, RankUL.cls_map, cls_cyl]

theorem independent_of_flat [EvalSimplex] {u : R.world.pred X} (hu : R.z u = 0)
    (v : R.world.pred Y) :
    rk (R.world.ten.rect u v) = rk u * rk v := by
  rw [← sub_eq_zero, ← abs_eq_zero]
  apply le_antisymm _ (abs_nonneg _)
  rw [← mul_zero (B.R.wires.mass Y), ← hu]
  obtain ⟨u, rfl⟩ := R.Q.surj u
  obtain ⟨v, rfl⟩ := R.Q.surj v
  rw [← R.cls_rect]
  exact le_of_tendsto_of_tendsto'
    ((R.Q.tendsto_len _).sub ((R.Q.tendsto_len u).mul (R.Q.tendsto_len v))).abs
    ((R.tendsto_z u).const_mul _) (fun i => (s i).rect_bound _ _)

end Reel

end OAI.ArithmeticGeometry.Langlands.Viaduct

/-!
## Calibrated shots: the high and low embeddings on a reel
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open Filter ArithmeticIntersections Arith
open scoped Topology

variable {B : Base} [B.R.NeutralTensor] {I : Type}

/-- Three vanishing defects along which mixed rank calculations
are exact in the limiting system. -/
structure Calibrated (U : UFrame ℕ) (V : UFrame I) (s : I → Shot B) (n : I → ℕ) : Prop where
  along : Tendsto n V.f U.f
  high {X} (x y : B.R.wires.pred X) :
    (B.R.ofN X).Rational x → (B.R.ofN X).Rational y →
    Tendsto (fun i => (s i).excess x y) V.f (𝓝 0)
  low {X} (x y : ℕ → B.R.wires.pred X) :
    Cheap U x → Cheap U y →
    Tendsto (fun i => (s i).excess (x (n i)) (y (n i))) V.f (𝓝 0)
  flat {X} (x : B.R.wires.pred X) (y : ℕ → B.R.wires.pred X) :
    Tendsto (fun i => (s i).z ((s i).sp x ⊓ (s i).sp (y (n i)))) V.f (𝓝 0)

private theorem of_dense {A D : Type} [Lattice A] [Lattice D] [Ranked A] [Ranked D]
    [MetricSpace A] [MetricSpace D] [RankMetric A] [RankMetric D]
    {f : A → D} {s : Set A} (c : Continuous f) (d : Dense s)
    (h : ∀ x ∈ s, ∀ y ∈ s, rk (f x ⊓ f y) = rk (x ⊓ y)) (x y) :
    rk (f x ⊓ f y) = rk (x ⊓ y) := by
  let := RankMetric.topologicalLattice A
  let := RankMetric.topologicalLattice D
  have cl : IsClosed {z : A × A | rk (f z.1 ⊓ f z.2) = rk (z.1 ⊓ z.2)} :=
    isClosed_eq (continuous_rk.comp ((c.comp continuous_fst).inf (c.comp continuous_snd)))
      (continuous_rk.comp continuous_inf)
  exact closure_minimal (fun _ hz => h _ hz.1 _ hz.2) cl (d.prod d (x, y))

namespace Reel

variable {U : UFrame ℕ} (N : Negative B U)
  {V : UFrame I} {s : I → Shot B} (R : Reel V s) {n : I → ℕ} {X Y : B.R.N}

def take (n : I → ℕ) (x : ℕ → B.R.wires.pred X) :=
  R.Q.cls (fun i => (s i).sp (x (n i)))

private def image (n : I → ℕ) (u : N.big.pred X) := R.take n (N.Q.surj u).choose

variable [(p : Nat.Primes) → (B.prime p).canSpec.Good] [EvalRank] (h : Calibrated U V s n)
include h

private theorem dist_take (x y : ℕ → B.R.wires.pred X) :
    dist (R.take n x) (R.take n y) ≤ dist (N.Q.cls x) (N.Q.cls y) := by
  nth_rw 1 [dist_eq_rdist, rdist_eq]
  exact le_of_tendsto_of_tendsto'
    (R.Q.tendsto_dist _ _) ((N.Q.tendsto_dist x y).comp h.along)
    (fun i => (s i).sp_dist _ _)

private theorem image_cls (x : ℕ → B.R.wires.pred X) :
    R.image N n (N.Q.cls x) = R.take n x := by
  rw [image, ← dist_le_zero]
  exact (R.dist_take N h ..).trans (by rw [(N.Q.surj _).choose_spec, dist_self])

private theorem emb {S : WireSys B.R.N} (j : S.Emb N.big)
    (law : ∀ {X} (x y : S.pred X),
      rk (R.image N n (j x) ⊓ R.image N n (j y)) = rk (x ⊓ y)) :
    ∃ f : S.Emb R.world, ∀ {X} (x : S.pred X), f x = R.image N n (j x) := by
  apply Scanner.Faithful.exists_emb
  refine ⟨?_, ?_, ?_, ?_, law⟩
  · intro
    rw [j.app_top, ← N.Q.cls_top, R.image_cls N h, take]
    simpa only [Shot.sp_top] using R.Q.cls_top
  · intro
    rw [j.app_bot, ← N.Q.cls_bot, R.image_cls N h, take]
    simpa only [Shot.sp_bot] using R.Q.cls_bot
  · intro Y X x
    obtain ⟨u, hu⟩ := N.Q.surj (j x)
    rw [j.app_cyl, ← hu, ← N.Q.cls_cyl, R.image_cls N h, R.image_cls N h]
    simp only [take, Shot.sp_cyl, cls_cyl]
  · intro X Y f x
    obtain ⟨u, hu⟩ := N.Q.surj (j x)
    rw [j.app_map, ← hu, ← N.Q.cls_map, R.image_cls N h, R.image_cls N h, take, ← R.Q.cls_map]
    exact R.Q.cls_le (Eventually.of_forall (fun i => (s i).map_sp _ _))

private theorem law {S : WireSys B.R.N} (j : S.Emb N.big)
    {x y : S.pred X} {u v} (hu : N.Q.cls u = j x) (hv : N.Q.cls v = j y)
    (he : Tendsto (fun i => (s i).excess (u (n i)) (v (n i))) V.f (𝓝 0)) :
    rk (R.image N n (j x) ⊓ R.image N n (j y)) = rk (x ⊓ y) := by
  rw [← j.rk_app, j.app_inf, ← hu, ← hv, R.image_cls N h, R.image_cls N h,
    take, take, ← R.Q.cls_inf, ← N.Q.cls_inf, ← sub_eq_zero]
  exact tendsto_nhds_unique
    ((R.Q.tendsto_len _).sub ((N.Q.tendsto_rk _).comp h.along)) he

theorem exists_right :
    ∃ f : N.L.Emb R.world, ∀ {X} (y : N.L.pred X) u, N.Rep y u → f y = R.take n u := by
  have law {X} (x y : N.L.pred X) :
      rk (R.image N n (N.low.incl x) ⊓ R.image N n (N.low.incl y)) = rk (x ⊓ y) := by
    obtain ⟨_, hu, hu'⟩ := N.exists_cheap x
    obtain ⟨_, hv, hv'⟩ := N.exists_cheap y
    exact R.law N h _ hu' hv' (h.low _ _ hu hv)
  obtain ⟨f, hf⟩ := R.emb N h N.low.incl law
  refine ⟨f, ?_⟩
  intro X y u hu
  rw [hf, ← hu, R.image_cls N h]

include N in
theorem exists_left [B.R.IsDense] :
    ∃ f : B.R.wires.Emb R.world, ∀ {X} (x : B.R.wires.pred X), f x = R.take n (fun _ => x) := by
  have law {X} (x y : B.R.wires.pred X) :
      rk (R.image N n (N.Q.diag x) ⊓ R.image N n (N.Q.diag y)) = rk (x ⊓ y) := by
    have cl : LipschitzWith 1 (R.image N n (X := X)) := by
      apply LipschitzWith.mk_one
      intro u v
      obtain ⟨u, rfl⟩ := N.Q.surj u
      obtain ⟨v, rfl⟩ := N.Q.surj v
      rw [R.image_cls N h, R.image_cls N h]
      exact R.dist_take N h ..
    have c := cl.continuous.comp N.Q.diag.continuous
    have d : Dense {x : B.R.wires.pred X | (B.R.ofN X).Rational x} :=
      (B.R.ofN X).dense
    refine of_dense c d ?_ x y
    intro u hu v hv
    exact R.law N h N.Q.diag (N.Q.diag_app u).symm (N.Q.diag_app v).symm
      (h.high _ _ hu hv)
  obtain ⟨f, hf⟩ := R.emb N h N.Q.diag law
  refine ⟨f, fun x => ?_⟩
  rw [hf, N.Q.diag_app, R.image_cls N h]

end Reel

end OAI.ArithmeticGeometry.Langlands.Viaduct

/-!
## Mixed PP exactness for calibrated sequences

In the sub-world generated by high and low, rectangles are independent.
This considerably shortens the flatness argument of P5 `bridge:exact`:
half defect vanishes on intersections (by dyadic calibration);
by PP normal form every member is an image of a high/low intersection;
the half defect inequality for maps and rectangle estimate do the rest!

Result also gives limiting **mixed ranks**, i.e. ranks of terms in this world.
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open Filter ArithmeticIntersections Arith
open scoped Topology

variable {B : Base} [B.R.NeutralTensor] {U : UFrame ℕ} {I : Type}

/-- The high and low in a common world; one fiber of a joint system. -/
structure Splice (N : Negative B U) where
  world : WireSys B.R.N
  left : B.R.wires.Emb world
  right : N.L.Emb world
  complete : world.Complete
  independent : world.Independent

variable {V : UFrame I} {s : I → Shot B}

namespace Reel

variable (R : Reel V s)

private theorem z_cont (X) : Continuous (R.z (X := X)) := by
  let := RankMetric.topologicalLattice (R.world.pred X)
  exact (continuous_const.mul (continuous_rk.comp (continuous_id.inf continuous_const))).sub
    continuous_rk

private theorem independent_of_span [EvalSimplex] (L H : R.world.Sub)
    (flat : ∀ {X} (x y : R.world.pred X), L.mem x → H.mem y → R.z (x ⊓ y) = 0) :
    (L ⊔ H).metricClosure.sys.Independent := by
  let S := (L ⊔ H).metricClosure
  have cl {X} : (L ⊔ H).cuts X ⊆ {x | R.z x = 0} := by
    intro u hu
    obtain ⟨Y, f, x, y, hx, hy, rfl⟩ := WireSys.Sub.exists_map_inf_of_sup hu
    refine le_antisymm ((R.z_map f (x ⊓ y)).trans ?_) (R.z_nonneg _)
    rw [flat _ _ hx hy, inf_assoc, flat _ _ hx (H.inf hy (H.pre f H.bot)), zero_add]
  refine ⟨fun {X Y} x y => ?_⟩
  rw [← S.incl.rk_app (S.sys.ten.rect x y), S.incl.app_rect, ← S.incl.rk_app x, ← S.incl.rk_app y]
  apply R.independent_of_flat
  exact closure_minimal cl (isClosed_eq (R.z_cont X) continuous_const) (S.incl_mem x)

private theorem cls_term {N : Negative B U} (w : Splice N)
    (j : w.world.Emb R.world) (n : I → ℕ)
    (hl : ∀ {X} (x : B.R.wires.pred X), j (w.left x) = R.take n (fun _ => x))
    (hr : ∀ {X} (y : N.L.pred X) u, N.Rep y u → j (w.right y) = R.take n u)
    {X} (x : MixedTerm N X) :
    R.Q.cls (fun i => x.red (n i) (s i).p (s i).d) = j (x.eval w.left w.right) := by
  unfold MixedTerm.red MixedTerm.eval
  induction x with
  | atom a =>
    simp only [MixedTerm.run]
    cases a with
    | high x => exact (hl x).symm
    | low y u h => exact (hr y u h).symm
  | top => simp only [MixedTerm.run, RankUL.cls_top, RawPP.Hom.app_top]
  | bot => simp only [MixedTerm.run, RankUL.cls_bot, RawPP.Hom.app_bot]
  | meet _ _ x y => simp only [MixedTerm.run, RankUL.cls_inf, x, y, RawPP.Hom.app_inf]
  | join _ _ x y => simp only [MixedTerm.run, RankUL.cls_sup, x, y, RawPP.Hom.app_sup]
  | map _ _ x => simp only [MixedTerm.run, RankUL.cls_map, x, RawPP.Hom.app_map]
  | pre _ _ x => simp only [MixedTerm.run, RankUL.cls_pre, x, RawPP.Hom.app_pre]
  | cyl _ _ x => simp only [MixedTerm.run, cls_cyl, x, WireSys.Emb.app_cyl]

end Reel

variable {n : I → ℕ}

theorem Calibrated.develop [RankQuotients.{0}] [B.R.IsDense] [EvalRank] [EvalSimplex]
    [(p : Nat.Primes) → (B.prime p).canSpec.Good] [V.CI]
    (h : Calibrated U V s n) (N : Negative B U) :
    ∃ w : Splice N, ∀ {X} (x : MixedTerm N X),
      Tendsto (fun i => (s i).r (x.red (n i) (s i).p (s i).d)) V.f
        (𝓝 (rk (x.eval w.left w.right))) := by
  obtain ⟨R⟩ := Reel.exists_reel V s
  obtain ⟨l, hl⟩ := R.exists_left N h
  obtain ⟨r, hr⟩ := R.exists_right N h
  let S := (l.range ⊔ r.range).metricClosure
  have := R.complete
  have ind : S.sys.Independent := by
    apply R.independent_of_span
    rintro X _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    obtain ⟨u, -, hu⟩ := N.exists_cheap y
    rw [hl x, hr y u hu, Reel.take, Reel.take, ← R.Q.cls_inf]
    exact tendsto_nhds_unique (R.tendsto_z _) (h.flat x u)
  let w : Splice N :=
    ⟨S.sys, l.into S (le_sup_left.trans (WireSys.Sub.le_metricClosure _)),
      r.into S (le_sup_right.trans (WireSys.Sub.le_metricClosure _)),
      by unfold S; infer_instance, ind⟩
  refine ⟨w, fun x => ?_⟩
  rw [← S.incl.rk_app, ← R.cls_term w S.incl n hl hr]
  exact R.Q.tendsto_len _

end OAI.ArithmeticGeometry.Langlands.Viaduct
