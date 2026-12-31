module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Duet.Play.Allocation
public import OAI.NumberTheory.Langlands.BlochKato.TP.DuetDef

-- Private helper lemmas from the original real-choir synthesis.
import all OAI.NumberTheory.Langlands.BlochKato.TP.Panel
import all OAI.NumberTheory.Langlands.BlochKato.TP.Synthesis

/-! Casting the intertwiners as paired marker data. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Duet

open Matrix Module
open scoped InnerProductSpace

namespace Play

variable {K V : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace K]
  {H : HilbRep (TimeGroup K)}
  (A : Play K V) {P : Submodule ℝ V}
  {I : Type} [Fintype I] [DecidableEq I]

attribute [local instance] ips

private def block (a : Panel.Atom A.ρ P) (g : K) : P →ₗ[ℝ] P :=
  (A.ρ g).restrict (a.stable g)

private abbrev paired (j : Basis I ℝ V) (a : Panel.Atom A.ρ P)
    (q : A.Focus P) {n : ℕ} (u : Fin n × Bool) :
    Bard K (Fin n × Fin q.wide) I where
  wide := q.wide
  W g := LinearMap.toMatrix q.b.toBasis q.b.toBasis (A.block a g)
  first := q.pivot u.2
  ins := LinearMap.toMatrix q.b.toBasis j (A.ins P u.2)
  test := LinearMap.toMatrix j q.b.toBasis (A.test P u.2).choose
  mark l := (u.1,l)

private abbrev keys (q : A.Focus P) {n : ℕ} (f : Fin n → P →ₗᵢ[ℝ] H)
    (u : Fin n × Fin q.wide) : H := f u.1 (q.b u.2)

private theorem perform (j : Basis I ℝ V) (a : Panel.Atom A.ρ P)
    (q : A.Focus P) {n : ℕ} (f : Fin n → P →ₗᵢ[ℝ] H)
    (hf : ∀ i (z : TimeGroup K) x, f i (A.block a z.2 x) = H.ρ z (f i x))
    (ho : ∀ i j, i ≠ j → ∀ c d, ⟪f i (q.b (q.pivot c)), f j (q.b (q.pivot d))⟫_ℝ = 0) :
    Duet (LinearMap.toMatrix j j A.J) (Chime.byVectors (A.keys q f))
      (fun g => LinearMap.toMatrix j j (A.ρ g)) n := by
  refine ⟨A.paired j a q, ⟨?_,?_⟩, ?_⟩
  · rintro ⟨i,c⟩
    constructor
    · intro g
      exact Panel.ortho q.b (A.block a g) (fun x => A.unit g x)
    · have e : A.block a 1 = LinearMap.id := LinearMap.ext fun x =>
        Subtype.ext (show A.ρ 1 x = x.val by rw [A.one]; rfl)
      dsimp only [paired]
      rw [e, LinearMap.toMatrix_id]
    · intro g
      dsimp only [paired]
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
      congr 1
      cases c
      · rfl
      · exact LinearMap.ext fun x => A.comm g x
    · dsimp only [paired]
      rw [← LinearMap.toMatrix_comp, (A.test P c).choose_spec, LinearMap.toMatrix_id]
    · intro g k l
      dsimp only [paired]
      rw [Panel.entry]
      change ⟪f i (q.b k), H.ρ (1,g) (f i (q.b l))⟫_ℝ = _
      rw [← hf, (f i).inner_map_map]
  · rintro ⟨_,c⟩
    obtain ⟨T,l,hc,hi,hr⟩ := q.row c
    refine ⟨Finset.univ ×ˢ T, LinearMap.toMatrix j (Basis.singleton Unit ℝ) l,
      by simp [hc], ?_, ?_, ?_, ?_⟩
    · rintro ⟨i,d⟩ hd
      simp only [Finset.mem_product, Finset.mem_univ, true_and] at hd
      dsimp only [paired]
      ext
      rw [← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply, Basis.singleton_repr,
        LinearMap.comp_apply, OrthonormalBasis.coe_toBasis, hr]
      simp [hd]
    · rintro ⟨i,d⟩ hd
      simp only [Finset.mem_product, Finset.mem_univ, true_and] at hd
      dsimp only [paired]
      ext
      rw [← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply, Basis.singleton_repr,
        LinearMap.comp_apply, OrthonormalBasis.coe_toBasis, hr]
      simp [hd]
    · rintro ⟨i,d⟩ _
      change ⟪f i (q.b (q.pivot d)), H.ρ 1 (f i (q.b (q.pivot d)))⟫_ℝ = 1
      rw [map_one, one_apply_eq_self, (f i).inner_map_map]
      exact (orthonormal_iff_ite.mp q.b.orthonormal _ _).trans (ite_eq_left rfl)
    · rintro ⟨i,d⟩ hd ⟨k,e⟩ he ne
      change ⟪f i (q.b (q.pivot d)), H.ρ 1 (f k (q.b (q.pivot e)))⟫_ℝ = 0
      rw [map_one, one_apply_eq_self]
      by_cases h : i = k
      · subst k
        rw [(f i).inner_map_map]
        simp only [Finset.mem_product, Finset.mem_univ, true_and] at hd he
        exact q.b.orthonormal.2 (fun eq => ne (Prod.ext rfl (hi hd he eq)))
      · exact ho _ _ h _ _
  · intro i
    let p := A.paired j a q (i,true)
    refine ⟨p.first,p.test, ?_⟩
    dsimp only [paired]
    rw [← LinearMap.toMatrix_comp]
    rfl

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem synthesis [FiniteDimensional ℝ V] (j : Basis I ℝ V) (hu : H.Unitary)
    (F : E →ₗ[ℝ] V →ₗ[ℝ] H) (inj : Function.Injective F) (hF : ∀ e, A.Voice (F e))
    {n : ℕ} (hn : 2*n ≤ finrank ℝ E) :
    let U g := LinearMap.toMatrix j j (A.ρ g)
    ∃ (d : Type) (_ : Fintype d) (x : d → H),
      (∀ (z : TimeGroup K), U z.2 = U 1 → ∀ i, H.ρ z (x i) = x i) ∧
      Duet (LinearMap.toMatrix j j A.J) (Chime.byVectors x) U n := by
  intro U
  rcases n.eq_zero_or_pos with rfl|pos
  · refine ⟨Empty, inferInstance, Empty.elim, fun _ _ i => i.elim, ?_⟩
    exact ⟨fun p => p.1.elim0, ⟨fun p => p.1.elim0, fun p => p.1.elim0⟩, fun i => i.elim0⟩
  have : Nontrivial V := by
    have : Nontrivial E := finrank_pos_iff.mp (show 0 < finrank ℝ E by omega)
    rcases subsingleton_or_nontrivial V with h|h
    · obtain ⟨e,ne⟩ := exists_ne (0 : E)
      refine False.elim (ne (inj (LinearMap.ext fun v => ?_)))
      rw [Subsingleton.elim v 0, map_zero, map_zero]
    · exact h
  have st : Panel.Stable A.ρ ⊤ := fun _ _ _ => Submodule.mem_top
  obtain ⟨P,-,a⟩ := Panel.atom_exists st top_ne_bot
  obtain ⟨q⟩ := A.focus a
  obtain ⟨g,hg,ho⟩ := manyVoices F inj hF a hu q hn
  let f (i : Fin n) : P →ₗᵢ[ℝ] H :=
    ⟨g i ∘ₗ P.subtype, fun x => (hg i).2 _ x.property⟩
  refine ⟨_, inferInstance, A.keys q f, ?_,
    A.perform j a q f (fun i z x => (hg i).1 z x) ho⟩
  rintro z hz ⟨i,k⟩
  have e : A.ρ z.2 = A.ρ 1 := (LinearMap.toMatrix j j).injective hz
  change H.ρ z (g i (q.b k)) = g i (q.b k)
  rw [← (hg i).1, e, A.one]
  rfl

end Play
end Duet

end OAI.NumberTheory.Langlands.BlochKato.TP
