module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Stencil

/-! # Points of grid and solutions over extension -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

namespace Stencil
open Grid

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {x : Ω} (S : Stencil K x)
  {T : Type} [Field T] [Algebra K T] {I : Type} (σ : I → (Ω →ₐ[K] T))

private lemma sep_nz (i : I) : ∃ j, σ i (S.b j) ≠ 0 := by
  obtain ⟨j,h⟩ := S.nz
  exact ⟨j,(map_ne_zero _).mpr h⟩

private lemma sep_small (j k) :
    (fun i => σ i (S.b j)) * (fun i => σ i (S.b k)) ∈
      sp T (fun i => σ i x) (fun b i => σ i (S.b b)) S.r := by
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (S.small j k)
  refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun a => algebraMap K T (c a),?_⟩
  ext i
  rw [Finset.sum_apply,Pi.mul_apply, ← map_mul, ← e,map_sum]
  simp [mon, Algebra.smul_def]

variable [Fintype I] {n : ℕ} {J : Type} [Fintype J]

lemma interp (sep : Function.Injective (fun i => S.tag (σ i)))
    (c : J → T) (pos : 0 < Fintype.card J) (hn : Fintype.card J ≤ n)
    (roots : ∀ i, σ i x ∈ Set.range c)
    (y : I → T) : ∃ q : Fin n × Fin S.d → T, ∀ i,
      dot (σ i x) (fun j => σ i (S.b j)) q = y i :=
  Grid.interpolate (S.sep_nz σ) sep (S.sep_small σ) c pos hn roots y

lemma bound (sep : Function.Injective (fun i => S.tag (σ i)))
    (c : J → T) (pos : 0 < Fintype.card J) (hn : n+S.r ≤ Fintype.card J)
    (q : Fin n × Fin S.d → T)
    (eqn : ∀ i, sectionEqn (σ i x) (fun j => σ i (S.b j)) c q = 0) :
    Fintype.card I ≤ Fintype.card J * S.d :=
  Grid.bound (S.sep_nz σ) sep (S.sep_small σ) c pos hn q eqn

lemma exhaust (sep : Function.Injective (fun i => S.tag (σ i)))
    (size : Fintype.card J * S.d ≤ Fintype.card I)
    (c : J → T) (pos : 0 < Fintype.card J) (hn : n+S.r ≤ Fintype.card J)
    (q : Fin n × Fin S.d → T)
    (eqn : ∀ i, sectionEqn (σ i x) (fun j => σ i (S.b j)) c q = 0)
    (τ : Ω →ₐ[K] T) (e : sectionEqn (τ x) (fun j => τ (S.b j)) c q = 0) :
    ∃ i, S.tag τ = S.tag (σ i) := by
  by_contra! h
  let σ' : Option I → (Ω →ₐ[K] T) := (Option.elim · τ σ)
  have inj : Function.Injective (fun i => S.tag (σ' i)) := by
    rintro (_|i) (_|j) g
    · rfl
    · exact (h _ g).elim
    · exact (h _ g.symm).elim
    · exact congrArg some (sep g)
  have := S.bound σ' inj c pos hn q (by rintro (_|i); exact e; exact eqn i)
  rw [Fintype.card_option] at this
  omega

lemma permutes (sep : Function.Injective (fun i => S.tag (σ i)))
    (size : Fintype.card J * S.d ≤ Fintype.card I)
    (c : J → T) (pos : 0 < Fintype.card J) (hn : n+S.r ≤ Fintype.card J)
    (q : Fin n × Fin S.d → T)
    (eqn : ∀ i, sectionEqn (σ i x) (fun j => σ i (S.b j)) c q = 0)
    (g : T →ₐ[K] T) (hc : ∀ i, g (c i) = c i) (hq : ∀ i, g (q i) = q i) :
    ∃ e : Equiv.Perm I, ∀ i y, S.Reads y → g (σ i y) = σ (e i) y := by
  choose f h using fun i => S.exhaust σ sep size c pos hn q eqn (g.comp (σ i))
    (by simpa [sectionEqn,dot,mon,hc,hq] using congrArg g (eqn i))
  have inj : Function.Injective f := fun i j p => by
    have u := (h i).trans ((congrArg (fun k => S.tag (σ k)) p).trans (h j).symm)
    exact sep (Prod.ext (g.injective (congrArg Prod.fst u))
      (funext fun k => g.injective (congrFun (congrArg Prod.snd u) k)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun i y t => t T _ _ (h i)⟩

/-- Center grid. -/
structure Chart {J : Type} (first : J) where
  c : J → Ω
  uniq : Function.Injective c
  roots : J × Fin S.d → (Ω →ₐ[K] Ω)
  roots_x (a) : roots a x = c a.1
  sep : Function.Injective (fun a => S.tag (roots a))
  origin : roots (first,S.main) = .id K Ω

variable [IsAlgClosed Ω] [Infinite K]

lemma chart (hx : Transcendental K x) (first : J) : Nonempty (S.Chart first) := by
  let t : J ↪ K := (Fintype.equivFin J).toEmbedding.trans
    ((Fin.valEmbedding).trans (Infinite.natEmbedding K))
  let c j := x + algebraMap K Ω (t j - t first)
  have un : Function.Injective c := fun _ _ e => t.injective
    (sub_left_injective ((algebraMap K Ω).injective (add_left_cancel e)))
  have step j : ∃ g : Gal(Ω/K), g x = c j ∧ (j = first → g = 1) := by
    by_cases h : j = first
    · exact ⟨1,by simp [c,h]⟩
    · obtain ⟨g,e⟩ := aut_add hx (t j - t first)
      exact ⟨g,e,fun p => (h p).elim⟩
  choose g e p using step
  let f (a : J × Fin S.d) := (g a.1).toAlgHom.comp (S.base a.2)
  have eq a : f a x = c a.1 := by simp [f,S.base_x,e]
  refine ⟨c,un,f,eq, ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hi : i = k := un ((eq (i,j)).symm.trans ((congrArg Prod.fst h).trans (eq (k,l))))
    subst k
    exact Prod.ext rfl (S.inj (funext fun r => (g i).injective (congrFun (congrArg Prod.snd h) r)))
  · simp [f,p,S.ident]; rfl

end Stencil
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

