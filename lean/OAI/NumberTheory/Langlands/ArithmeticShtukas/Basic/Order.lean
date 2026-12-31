module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Scope
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic.Conjugate
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Above

/-!
# Ordering Satake parameters

We use the same order at a place whenever accessed at the different
arithmetic evaluations. This also allows the mating order: the inverse
parameters, in the same order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {F : Type} [Field F] [NumberField F]

namespace Basic

variable {n b : ℕ} (a : Basic F n b)

structure Garland where
  list : FinPlace F → Fin n → ℂˣ
  map (v) (hv : ¬v.p.val ∣ b) :
    Finset.univ.val.map (fun i => (list v i : ℂ)) = a.roots v

variable {a} in
def Garland.mate (r : a.Garland) : a.mate.Garland where
  list v i := (r.list v i)⁻¹
  map v hv := by
    simp_rw [Units.val_inv_eq_inv_val]
    change _ = (a.roots v).map _
    rw [← r.map v hv, Multiset.map_map]
    rfl

private lemma ordering (s : Multiset ℂ) (hs : 0 ∉ s) {n : ℕ} (hn : s.card = n) :
    ∃ f : Fin n → ℂˣ, Finset.univ.val.map (fun i => (f i : ℂ)) = s := by
  obtain ⟨l,rfl⟩ := Quotient.exists_rep s
  subst n
  have hn (i : Fin l.length) : l.get i ≠ 0 := fun h =>
    hs (show 0 ∈ l from h ▸ List.get_mem ..)
  refine ⟨fun i => .mk0 _ (hn i), ?_⟩
  change Finset.univ.val.map l.get = (l : Multiset ℂ)
  rw [Fin.univ_val_map]
  simp

lemma garland : Nonempty a.Garland := by
  have h (v : FinPlace F) : ∃ f : Fin n → ℂˣ,
      ¬ v.p.val ∣ b → Finset.univ.val.map (fun i => (f i : ℂ)) = a.roots v := by
    by_cases hv : ¬ v.p.val ∣ b
    · obtain ⟨f,hf⟩ := ordering _ (a.nonzero hv) (a.card hv)
      exact ⟨f,fun _ => hf⟩
    · exact ⟨1,fun h => (hv h).elim⟩
  choose list hl using h
  exact ⟨⟨list,hl⟩⟩

end Basic

namespace Basic.Garland

open FundamentalCurve

variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [B.R.NeutralTensor]
    {T : Tower B} {g : Config F} {a : Basic F g.n g.b} (r : a.Garland)

/-- Parameters ordered at each donor, via the sector place. -/
def roots (d : Donor T.K) (σ : g.Emb) : Fin g.n → ℂˣ :=
  r.list ((B.sector d.p d.eval g.split).restrict σ.toRingHom)

lemma roots_eq (P : PlaceTower) (d : Donor T.K) (hd : d.p ∉ g.S₀) (σ : g.Emb) :
    r.roots d σ = r.list ((g.scope P d hd).above σ) := rfl

omit [B.Regular] [B.R.Grouping] [B.R.GroupingEval] in
lemma map_above (d : Donor T.K) (hd : d.p ∉ g.S₀) (v : AbovePrime F d.p) :
    Finset.univ.val.map (fun i => (r.list v i : ℂ)) = a.roots v := by
  apply r.map
  rw [v.property]
  exact (g.good hd).level

lemma ordered (P : PlaceTower) (d : Donor T.K) (hd : d.p ∉ g.S₀) (σ : g.Emb) :
    Finset.univ.val.map (fun i => (r.roots d σ i : ℂ)) =
      a.roots ((g.scope P d hd).above σ) :=
  r.map_above d hd ((g.scope P d hd).above σ)

end Basic.Garland
end OAI.NumberTheory.Langlands.ArithmeticShtukas
