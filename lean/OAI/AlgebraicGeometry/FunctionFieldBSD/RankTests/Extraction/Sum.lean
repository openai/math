module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Extraction.Frame

/-!
# Direct sums of good codes and frames
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function Module

variable {k : Type} [Field k]

namespace Code
open Setup

variable {d : ℕ} {q : Setup d} {I : Type} [Fintype I]
    {A : I → Code k d} {D : Code k d}

structure Direct (f : ∀ i, (A i).Hom D) : Prop where
  sections : Bijective (assemble fun i => (f i).s)
  corners (x) : Bijective (assemble fun i => ((f i).cor x).f)

namespace Direct

variable {f : ∀ i, (A i).Hom D} (h : Direct f)
include h

theorem square (x n) : Surjective (assemble fun i => ((f i).cor x).sq n) := by
  intro y
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨w, rfl⟩ := (h.corners x).2 v
  refine ⟨fun i => ((A i).corner x).square n (w i), ?_⟩
  rw [assemble_apply, assemble_apply, map_sum]; rfl

theorem laws (l : ∀ i, (A i).Laws q) : D.Laws q := by
  intro x
  have eq (u v : Module.End k (D.J x)) (e : ∀ i w, u (((f i).cor x).f w) =
      v (((f i).cor x).f w)) : u = v := by
    apply LinearMap.ext; intro w
    obtain ⟨w, rfl⟩ := (h.corners x).2 w
    simp [assemble_apply, e]
  constructor
  · apply eq; intro i w
    simp only [End.mul_apply, ← ((f i).cor x).x, ← ((f i).cor x).t]
    rw [← End.mul_apply, (l i x).commute.eq]; rfl
  · apply eq; intro i w
    simpa [Corner.mon, (l i x).x_nil] using (((f i).cor x).mon q.m 0 w).symm
  · apply eq; intro i w
    simpa [Corner.mon, (l i x).t_nil] using (((f i).cor x).mon 0 q.B w).symm

theorem good {r : I → ℕ} (g : ∀ i, (A i).Good q (r i)) :
    D.Good q (∑ i, r i) := by
  have : ∀ i, Module.Finite k (A i).S := fun i => (g i).finite
  refine { laws := h.laws (fun i => (g i).laws), finite :=
             Module.Finite.of_surjective _ h.sections.2, corner := ?_, dim := ?_, lifts := ?_ }
  · intro x
    have : ∀ i, Module.Finite k ((A i).corner x).J := fun i => ((g i).corner x).finite
    refine ⟨Module.Finite.of_surjective _ (h.corners x).2, ?_, Corner.generators_iff.mpr ?_⟩
    · rw [← (LinearEquiv.ofBijective _ (h.corners x)).finrank_eq, finrank_pi_fintype,
        Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => ((g i).corner x).dim
    refine (LinearMap.finrank_le_finrank_of_surjective (h.square x 1)).trans ?_
    rw [finrank_pi_fintype]
    exact Finset.sum_le_sum fun i _ => (((g i).full x).head.1).le
  · rw [← (LinearEquiv.ofBijective _ h.sections).finrank_eq, finrank_pi_fintype, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (g i).dim
  · intro l al v
    choose w hw using fun x => (h.corners x).2 (v x)
    choose s hs using fun i => (g i).lifts l al (fun x => w x i)
    refine ⟨∑ i, (f i).s (s i), fun x => ?_⟩
    rw [← hw, assemble_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← (f i).ev, ← map_sub]
    exact ((f i).cor x).stair _ (hs i x)

theorem frame (F : ∀ i, (A i).Frame q) :
    ∃ G : D.Frame q, (Tuple.pi fun i => (F i).tuple).Iso G.tuple := by
  classical
  choose r g using fun i => (F i).has
  have d := h.good g
  have sq x : Bijective (assemble fun i => (f i).sq q x) := by
    have : ∀ i, Module.Finite k ((A i).corner x).J := fun i => ((g i).corner x).finite
    have := (d.corner x).finite
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr (h.square x _),
      h.square x _⟩
    rw [finrank_pi_fintype, d.sq_dim, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (g i).sq_dim x
  let p := fun s => assemble fun i => (f i).strips q s ∘ₗ ((F i).U s).subtype
  have bij s x (w : q.weight s x = 0) : Bijective (D.query q s x ∘ₗ p s) := by
    convert (sq x).comp (Bijective.piMap fun i => (F i).bij s x w) using 1
    funext v
    simp only [p, assemble_apply, LinearMap.comp_apply, map_sum, comp_apply]
    exact Finset.sum_congr rfl fun i _ => ((f i).query ..).symm
  let G : D.Frame q := ⟨⟨_, d⟩, fun s => LinearMap.range (p s), fun s x w => raw _ (bij s x w)⟩
  have preserves i : (f i).Preserves (F i) G :=
    fun s v hv => ⟨Pi.single i ⟨v,hv⟩, by unfold p; rw [assemble_single]; rfl⟩
  refine ⟨G, LinearEquiv.ofBijective _ (sq q.root), fun a v => ?_⟩
  change (∀ i, (F i).tuple.V) at v
  change assemble _ (fun i => (F i).tuple.op a (v i)) =
    G.tuple.op a (assemble (fun i => (f i).sq q q.root) v)
  rw [assemble_apply, assemble_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (preserves i).op _ _

end Direct

variable {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

private theorem assemble_unit {f : X →ₗ[k] Y} (hf : Bijective f) :
    Bijective (assemble fun _ : Unit => f) := by
  constructor
  · intro v w e
    funext ⟨⟩
    apply hf.1
    simpa [assemble_apply] using e
  · intro y
    obtain ⟨v, rfl⟩ := hf.2 y
    exact ⟨fun _ => v, by simp [assemble_apply]⟩

theorem Hom.Iso.direct {E : Code k d} {f : E.Hom D} (h : f.Iso) :
    Direct (fun _ : Unit => f) :=
  ⟨assemble_unit h.1, fun x => assemble_unit (h.2 x)⟩

private theorem assemble_pi [DecidableEq I] {V : I → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] :
    Bijective (assemble (LinearMap.single k V)) := by
  convert bijective_id using 1
  funext v
  rw [assemble_apply]
  exact Finset.univ_sum_single v

omit [Fintype I] in
theorem natural [DecidableEq I] {V W : I → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (f : ∀ i, V i →ₗ[k] W i) (i v) :
    Pi.single i (f i v) = (fun j => f j (Pi.single i v j) : ∀ j, W j) := by
  funext j
  by_cases e : j = i
  · subst j; simp
  simp [e]

variable (A)

def single [DecidableEq I] (i) : (A i).Hom (pi A) where
  s := LinearMap.single k (fun i => (A i).S) i
  cor x := {
    f := LinearMap.single k (fun i => (A i).J x) i
    x := natural (fun j => ((A j).corner x).x) i
    t := natural (fun j => ((A j).corner x).t) i
  }
  ev x := natural (fun j => (A j).ev x) i

theorem direct_pi [DecidableEq I] : Direct (single A) :=
  ⟨assemble_pi, fun _ => assemble_pi⟩

end Code
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
