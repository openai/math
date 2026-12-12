module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
import OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.HodgeWeights

/-!
# IsAdjointProjection types from a spanning set

Based on MixedTate.Jets.Shimura.SiegelAxioms (`Sym.grades`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary
open OAI.NumberTheory.Transcendence Groups Pink Matrix

variable {G : QGrp}

/-- Vector weights in a prescribed range. -/
def Spans (h : Hodge G) (P : ℤ → ℤ → Prop) : Prop :=
  ∀ W : Submodule ℂ G.V,
    (∀ p q, P p q → ∀ v, (∀ s, run (h.rep s) v = char p q s • v) → v ∈ W) → ⊤ ≤ W

variable {h : Hodge G} {P : ℤ → ℤ → Prop}

open OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura in
lemma Spans.allowed (hs : Spans h P) {p q : ℤ} {v : G.V} (hv : v ≠ 0)
    (he : ∀ s, run (h.rep s) v = char p q s • v) : P p q := by
  let ρ : Representation ℂ SDel G.V := (tautRep G.sub).comp h.hom
  by_contra hp
  refine hv (Submodule.disjoint_def.mp (independent_charWeight ρ (deligneCharacter (p,q))) v
    (mem_charWeight.mpr (fun s => ?_)) (hs _ ?_ trivial))
  · rw [deligneCharacter_apply]; exact he s
  · intro a b hab w hw
    have hd : deligneCharacter (a,b) ≠ deligneCharacter (p,q) := by
      intro e
      injection deligneCharacter_injective e with e1 e2
      exact hp (e1 ▸ e2 ▸ hab)
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hd
      (mem_charWeight.mpr fun s => by rw [deligneCharacter_apply]; exact hw s))

lemma char_add (p q a b : ℤ) (s) :
    char (p+a) (q+b) s = char p q s * char a b s := by
  simp only [char, neg_add, zpow_add₀ s.1.ne_zero, zpow_add₀ s.2.ne_zero]
  ring

lemma Spans.adj (hs : Spans h P) {p q : ℤ} {A : G.Mat} (hnt : A ≠ 0)
    (he : ∀ s, G.mat (h s) * A * G.mat ((h s)⁻¹) = char p q s • A) :
    ∃ a b, P a b ∧ P (p+a) (q+b) := by
  by_contra hno
  have H : ⊤ ≤ LinearMap.ker (toLin' A) := by
    refine hs _ (fun a b hab v hv => ?_)
    change A *ᵥ v = 0
    by_contra hn
    refine hno ⟨a,b,hab,hs.allowed hn (fun s => ?_)⟩
    rw [char_add, ← smul_smul, ← mulVec_smul, ← hv, ← smul_mulVec, ← he,
      ← mulVec_mulVec]
    change _ = _ *ᵥ run (h.rep s)⁻¹ (run (h.rep s) v)
    rw [run_inv_mul, ← mulVec_mulVec]
    rfl
  exact hnt (toLin'.injective (by rw [map_zero]; exact LinearMap.ext fun _ => H trivial))

variable {n : Type} [Fintype n] [DecidableEq n] (S : Seed n)

lemma Seed.spans : Spans S.hG (fun p q => (p = -1 ∧ q = 0) ∨ (p = 0 ∧ q = -1)) := by
  intro W hW v _
  obtain ⟨x,y,rfl,hx,hy⟩ := S.types v
  refine W.add_mem (hW _ _ (.inl ⟨rfl,rfl⟩) _ ?_) (hW _ _ (.inr ⟨rfl,rfl⟩) _ ?_)
  · simpa [char] using! hx
  · simpa [char] using! hy

lemma Seed.types_hG : S.hG.Types := by
  intro p q hn
  by_contra h
  refine hn (bot_unique (Submodule.span_le.mpr ?_))
  rintro A ⟨-,he⟩
  change A = 0
  by_contra hnt
  obtain ⟨a,b,hab,h'⟩ := S.spans.adj hnt he
  omega

end OAI.AlgebraicGeometry.ZilberPink.Boundary
