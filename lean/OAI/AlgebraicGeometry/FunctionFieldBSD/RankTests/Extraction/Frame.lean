module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Extraction.Strips
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Frames and transition coefficients

A frame chooses for each side a subspace projecting isomorphically under every query
required there (weight-zero points). The root query is common; its square is memory,
identifying the subspaces. Each such choice on a good code yields a tuple.

The association is functorial for morphisms preserving frames.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function Module

variable {k : Type} [Field k]

namespace Code
open Setup

variable {d : ℕ} {q : Setup d} {A D E : Code k d} {r : ℕ}


private theorem simultaneous [Infinite k] {X : Type} [AddCommGroup X] [Module k X]
    [Module.Finite k X] {I : Type} [_root_.Finite I] (i₀ : I)
    {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)] [∀ i, Module.Finite k (Y i)]
    (f : ∀ i, X →ₗ[k] Y i) (s : ∀ i, Surjective (f i)) {n} (d : ∀ i, finrank k (Y i) = n) :
    ∃ U : Submodule k X, ∀ i, Bijective ((f i).domRestrict U) := by
  have aux m (h : m ≤ n) : ∃ U : Submodule k X, finrank k U = m ∧
      ∀ i, finrank k (U.map (f i)) = m := by
    induction m with
    | zero => exact ⟨⊥, by simp⟩
    | succ m ih =>
      obtain ⟨U, hu, hi⟩ := ih (by omega)
      have ne i : (U.map (f i)).comap (f i) ≠ ⊤ := by
        intro e
        have eq : U.map (f i) = ⊤ :=
          Submodule.comap_injective_of_surjective (s i) (by rw [e, Submodule.comap_top])
        specialize hi i
        rw [eq, finrank_top, d i] at hi
        omega
      obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ ne
      refine ⟨U ⊔ k ∙ x, ?_, fun i => ?_⟩
      · rw [Submodule.finrank_sup_span_singleton (fun h => hx i₀ ⟨x, h, rfl⟩), hu]
      · rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton,
          Submodule.finrank_sup_span_singleton, hi]
        exact hx i
  obtain ⟨U, hu, hi⟩ := aux n le_rfl
  refine ⟨U, fun i => ?_⟩
  have t : Surjective ((f i).domRestrict U) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_domRestrict]
    exact Submodule.eq_top_of_finrank_eq (by rw [hi, d])
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hu, d])).mpr t, t⟩

structure Frame (A : Code k d) (q : Setup d) where
  has : ∃ r, A.Good q r
  U (s) : Submodule k (A.Strips q s)
  bij (s i) : q.weight s i = 0 → Bijective ((A.query q s i).domRestrict (U s))

theorem Good.frame [Infinite k] (h : A.Good q r) : Nonempty (A.Frame q) := by
  have := h.finite
  have : ∀ i, Module.Finite k (A.corner i).J := fun i => (h.corner i).finite
  choose U hU using fun s => simultaneous (k := k) (X := A.Strips q s)
    (I := {i // q.weight s i = 0}) ⟨_, q.query_root s⟩ (fun i => A.query q s i)
    (fun i => h.query i.2) (fun i => h.sq_dim i)
  exact ⟨⟨⟨_, h⟩, U, fun s i w => hU s ⟨i, w⟩⟩⟩

namespace Frame

variable (F : A.Frame q)

def root (s) : F.U s ≃ₗ[k] A.Mem q :=
  LinearEquiv.ofBijective _ (F.bij s _ (q.query_root s))

def launch (s) : A.Mem q →ₗ[k] A.Strips q s :=
  (F.U s).subtype ∘ₗ (F.root s).symm.toLinearMap

theorem launch_mem (s v) : F.launch s v ∈ F.U s :=
  ((F.root s).symm v).property

theorem norm (s v) : A.query q s q.root (F.launch s v) = v :=
  (F.root s).apply_symm_apply v

theorem uniq {s v w} (hw : w ∈ F.U s) (h : A.query q s q.root w = v) :
    w = F.launch s v :=
  congrArg Subtype.val ((F.root s).injective
    (show (F.root s) ⟨w, hw⟩ = (F.root s) ((F.root s).symm v) from
      h.trans ((F.root s).apply_symm_apply v).symm))

def sections (s) := A.total q s ∘ₗ F.launch s

def atY (s i) := A.ev (Y i) ∘ₗ F.sections s

theorem sections_bij {s i} (h : q.weight s i = 0) :
    Bijective ((A.corner i).square q.P ∘ₗ A.ev i ∘ₗ F.sections s) :=
  (F.bij s i h).comp (F.root s).symm.bijective

theorem synth_bij (i) :
    Bijective (((A.corner (Y i)).coarse q.P).synth q.h q.l (F.atY .V i)) := by
  obtain ⟨r, h⟩ := F.has
  have : ∀ i, Module.Finite k (A.corner i).J := fun i => (h.corner i).finite
  refine Corner.Laws.coarse_bij (h.laws _) (F.sections_bij (q.query_V i)).2 ?_
  rw [(h.corner _).dim, h.sq_dim, m, B]
  ring

def coeff (i) :=
  (LinearEquiv.ofBijective _ (F.synth_bij i)).symm.toLinearMap ∘ₗ F.atY .H i

abbrev tuple : Tuple k q.Λ where
  V := A.Mem q
  finite := by
    obtain ⟨_, h⟩ := F.has
    have := (h.corner q.root).finite
    infer_instance
  op p := LinearMap.proj p.2 ∘ₗ F.coeff p.1

theorem synth_eq (i v) :
    (((A.corner (Y i)).coarse q.P).synth q.h q.l (F.atY .V i)) (F.coeff i v) =
      A.ev (Y i) (F.sections .H v) :=
  (LinearEquiv.ofBijective _ (F.synth_bij i)).apply_symm_apply _

theorem solve (i v) (z : Fin q.h × Fin q.l → A.Mem q) :
    (∑ p, (A.corner (Y i)).mon (p.1.val*q.P) (p.2.val*q.P)
      (A.ev (Y i) (F.sections .V (z p)))) = A.ev (Y i) (F.sections .H v) ↔
      ∀ p, z p = F.tuple.op (i,p) v := by
  change _ ↔ ∀ p, z p = F.coeff i v p
  rw [← F.synth_eq, ← funext_iff, ← (F.synth_bij i).1.eq_iff]
  simp only [Corner.synth, assemble_apply, LinearMap.comp_apply, Corner.coarse_mon]
  rfl

theorem frames : A.Frames q F.tuple := by
  refine ⟨F.sections .H, F.sections .V, fun i => F.sections_bij (q.query_H i),
    fun i => F.sections_bij (q.query_V i), fun i v => ?_, fun i a b hp => ?_⟩
  · simpa only [Fintype.sum_prod_type] using
      ((F.solve i v (fun p => F.tuple.op (i,p) v)).mpr (fun _ => rfl)).symm
  obtain ⟨_, h⟩ := F.has
  apply LinearMap.ext; intro v
  refine Corner.Laws.zero_coeff (.coarse (h.laws _)) (F.synth_bij i) (F.coeff i v) (a,b) ?_
  rw [F.synth_eq]
  exact h.coarse_zero i _ hp _

theorem compare (G : D.Frame q) (p : A.Mem q → D.Mem q)
    (u : ∀ i, A.J i →ₗ[k] D.J i)
    (P : Side → A.Mem q → Prop)
    (rel : ∀ s v, P s v → ∀ i a b,
      u i ((A.corner i).mon a b (A.ev i (F.sections s v))) =
        (D.corner i).mon a b (D.ev i (G.sections s (p v))))
    (v : A.Mem q) (hv : P .H v)
    (hz : ∀ a, P .V (F.tuple.op a v)) (a : q.Λ) :
    p (F.tuple.op a v) = G.tuple.op a (p v) := by
  obtain ⟨i, a⟩ := a
  let z := fun b => F.tuple.op (i,b) v
  apply (G.solve i (p v) (fun b => p (z b))).mp _ a
  have e : u (Y i) (A.ev (Y i) (F.sections .H v)) =
      D.ev (Y i) (G.sections .H (p v)) := by
    simpa [Corner.mon] using rel _ _ hv (Y i) 0 0
  rw [← e, ← (F.solve i v z).mpr (fun _ => rfl), map_sum]
  exact Finset.sum_congr rfl fun b _ => (rel _ _ (hz _) ..).symm

end Frame

def Hom.Preserves (f : A.Hom D) (F : A.Frame q) (G : D.Frame q) : Prop :=
  ∀ s, ∀ v ∈ F.U s, f.strips q s v ∈ G.U s

theorem Hom.Preserves.op {f : A.Hom D} {F : A.Frame q} {G : D.Frame q}
    (h : f.Preserves F G) (a v) :
    f.mem q (F.tuple.op a v) = G.tuple.op a (f.mem q v) := by
  refine F.compare G (f.mem q) (fun i => (f.cor i).f) (fun _ _ => True) ?_
    v trivial (fun _ => trivial) a
  intro s w _ i a b
  have e := G.uniq (v := f.mem q w) (h s _ (F.launch_mem s w))
    (by rw [← f.query, F.norm])
  rw [(f.cor i).mon, f.ev]
  simp only [Frame.sections, LinearMap.comp_apply, f.total, e]

/-- Construct the side by giving a map isolated by each query. -/
theorem raw {X : Type} [AddCommGroup X] [Module k X] {s : Side}
    (p : X →ₗ[k] A.Strips q s) {i}
    (h : Bijective (A.query q s i ∘ₗ p)) :
    Bijective ((A.query q s i).domRestrict (LinearMap.range p)) := by
  constructor
  · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ e
    obtain rfl : x = y := h.1 e
    rfl
  · intro v
    obtain ⟨x, rfl⟩ := h.2 v
    exact ⟨⟨_, x, rfl⟩, rfl⟩

end Code
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
