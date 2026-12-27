module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Chord.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Rapid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky.SkyEstimate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension

/-!
# Upper bound on limiting flag by cutoff

Assume compact specialization on complex cohomology, invariant
and satisfying tube restriction. For any functional coming from
a dual form as in `Pericarp.Dual`, we obtain rapid decay by
collar collapse and testing. Thus the functional kills the
limiting step.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open BSD.Plate BSD.Common.TruncPath BSD.Ad.Door
open Sing Matrix
open scoped BSD.Common.Analytic

variable {L : Latch} {n : ℕ} {F : Flower L (2*n)}
    {t : Tip L.U} {a : Arc t.base L.one} {S : Sky F t a}
    {b : BaseLeaf (2*n) L.K} {h : F.Splits b} {R : ℝ}
    {f : h.Flask R}

namespace Chime
variable (c : Chime S f)
    (P : Pericarp (U b.g) L.σ)
    (l : Betti ((U b.g).pt L.σ) ℂ →ₗ[ℂ] ℂ)

private lemma estimate (G : P.Gloss)
    {u} (hu : Tests ((U b.g).scene L.σ) (2*n : ℕ) l u)
    {τ : ℂ} (ht : t.floor < τ.im)
    {z : L.U} {p : Arc t.base z} (hp : t.mark τ = ⟨z, p⟩)
    (hs : ((U b.g).scene L.σ).supp u ⊆ f.tube.domain z)
    {g} (hg : VHS.Ortho S.seed.w S.seed.BC (S.seed.F ⟨_, p⟩) g)
    (i : S.ι) :
    ‖l (c.j (g.col i))‖ ≤
      G.metric.L2 (((U b.g).scene L.σ).left (n - S.seed.w i) u) := by
  have := F.proj
  exact hu.estimate hs G.metric G.strict G.curv (match_visit f z)
    (c.restrict ht hp _) (by push_cast; ring) (S.eval_prim p hg i)

/-- Collar decay kills a limiting step. Filtration index p here is
already in the twisted coordinates of the Sky. Thus dual form
type ≥ n + 1 − p. -/
lemma kills (m : ℕ)
    (radius : ∀ x, f.c * P.ρ (P.j.pt L.σ x)^m ≤ f.tube.radius x)
    (p : ℤ) (d : P.Dual (2*n : ℕ) (n + 1 - p) l) :
    ∀ v ∈ S.seed.limit p, l (c.j v) = 0 := by
  have := P.proj
  obtain ⟨G⟩ := P.exists_gloss
  obtain ⟨N, B, hB, h⟩ := P.collar G d
  obtain ⟨k, hk, tend, rate⟩ := radius_rate _ f.pos (N*m)
  refine rapid_limit S.seed.cusp (l ∘ₗ c.j) p
    (fun v => congrArg l (c.inv v)) B k hB hk ?_
  filter_upwards [tend.eventually h, rate,
    tendsto_vertical.eventually (high_im t.floor)] with y h rate ht g hg i hi
  obtain ⟨u, hu, support, energy⟩ := h
  obtain ⟨z, q, hq⟩ : ∃ z q, t.mark (vertical y) = ⟨z, q⟩ :=
    ⟨_, _, rfl⟩
  have hs : ((U b.g).scene L.σ).supp u ⊆ f.tube.domain z := by
    intro x hx
    change ‖(z : ℂ)‖ < _
    have hz := t.proj_mark ht
    rw [hq] at hz
    rw [show (z : ℂ) = _ from hz]
    rw [pow_mul] at rate
    exact rate.trans_le ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (support x hx) m)
      f.pos.le).trans (radius x))
  rw [Function.comp_apply, hq] at hg
  exact (c.estimate P l G hu ht hq hs hg i).trans (energy _ (by omega))

private lemma detect (A : DG) [Module ℂ A] [A.Linear ℂ]
    (W : A.Sub) [W.Linear ℂ] {i : ℤ} {x : A} (hx : A.Deg i x)
    (h : ∀ l : A →ₗ[ℂ] ℂ, (∀ y, l (A.part i y) = l y) →
      (∀ y ∈ W, l y = 0) → l x = 0) : x ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (W.toSubmodule ℂ) x).mp
  intro l hl
  rw [← hx.eq]
  exact h (l ∘ₗ A.partLinear ℂ i) (by simp)
    (fun y hy => (Submodule.mem_dualAnnihilator _).mp hl _ (W.part_mem hy i))

lemma upper (p : ℤ)
    (W : (Betti ((U b.g).pt L.σ) ℂ).Sub) [W.Linear ℂ]
    (dual : ∀ (P : Pericarp (U b.g) L.σ) (l : Betti ((U b.g).pt L.σ) ℂ →ₗ[ℂ] ℂ),
      (∀ x, l ((Betti ((U b.g).pt L.σ) ℂ).part (2*n : ℕ) x) = l x) →
      (∀ x ∈ W, l x = 0) → P.Dual (2*n : ℕ) (n + 1 - p) l)
    {v} (hv : v ∈ S.seed.limit p) : c.j v ∈ W := by
  obtain ⟨P, m, radius⟩ := exists_pericarp f
  exact detect _ W (c.deg v) fun l hl hz =>
    c.kills P l m radius p (dual P l hl hz) v hv

end Chime

namespace Pericarp

variable {k : Type} [Field k] {A : QP k} {s : k →+* ℂ} (P : Pericarp A s)

lemma dim {d : ℕ} (hd : A.Dim d) : P.X.Dim d := by
  have e x : P.X.dimAt x = d := by
    have := P.good.dense
    refine P.j.hom.scheme.left.denseRange.induction_on x
      (isClosed_eq P.X.dimAt_lc.continuous continuous_const) ?_
    intro y
    obtain ⟨_, _, _, z, rfl⟩ := Common.Sch.exists_support_field y
    rw [P.j.dimAt_etale, A.dimAt_support, hd.rank]
  exact (P.X.dim_iff _).mpr fun x => (P.X.dimAt_support x).symm.trans (e _)

lemma boundary (x : P.X.pt s) :
    x ∉ range (P.j.pt s) ↔ ∃ i, x ∈ edge P.D s i := by
  rw [P.good.mem_range]
  simp only [mem_edge, Boundary.Good, (P.D.cut _).field, not_forall, not_not]

private lemma dual {d : ℕ} (hd : A.Dim d)
    (p : ℤ) (l : Betti (A.pt s) ℂ →ₗ[ℂ] ℂ)
    (hl : ∀ x, l ((Betti (A.pt s) ℂ).part d x) = l x)
    (van : ∀ x ∈ (A.MH s).F p, l x = 0) :
    P.Dual d (d + 1 - p) l := by
  let K : SNC k := ⟨P.X, P.proj, P.D, A, P.j, P.good⟩
  obtain ⟨a, ha, deg, high, quiet, formula⟩ :=
    K.cut s (P.dim hd) d p l hl van
  rw [show (2 * d - d : ℤ) = d by ring] at deg
  refine ⟨a, ha.good, ha.d, deg, high, ?_, ?_⟩
  · intro i f x hf h
    exact quiet _ (hf x) (h.mono fun _ hy => (P.boundary _).mpr ⟨i, hy⟩)
  · intro f program
    obtain ⟨h, smooth, start, finish, stable⟩ := program.homotopy
    have eq : (fun x => h (1, x)) = f := funext finish
    subst f
    intro support b hb
    rw [← (A.scene s).period_val]
    refine formula smooth start ?_ support b.val ((A.scene s).holds_val hb)
    intro t x hx
    obtain ⟨i, hi⟩ := (P.boundary _).mp hx
    exact (P.boundary _).mpr ⟨i, stable t i hi⟩

end Pericarp

namespace Chord

attribute [local instance_reducible] Strip.emb AlgHom.comp RingHomClass.toRingHom
  MonoidHomClass.toMonoidHom MulHomClass.toMulHom

variable (S f)

/-- The spill takes limiting flag into the Hodge filtration. -/
lemma upper (p : ℤ) (v) (hv : v ∈ S.seed.limit p) :
    spill (sp S f) v ∈ (mid b).F p := by
  refine ((U b.g).mem_realizeN_F (foot L) (2*n : ℕ) (p + n) (spill (sp S f) v)).mpr ?_
  change (inflateN _ ℂ _ (spill (sp S f) v)).val ∈ ((U b.g).MH L.σ).F (p + n)
  rw [inflate_spill]
  refine (chime S f).upper p _ ?_ hv
  intro P l hl van
  rw [show (n + 1 - p : ℤ) = (2*n : ℕ) + 1 - (p + n : ℤ) by push_cast; ring]
  exact P.dual (by infer_instance) _ l hl van

end Chord
end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
