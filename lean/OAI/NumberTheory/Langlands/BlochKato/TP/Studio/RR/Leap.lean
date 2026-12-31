module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Bundle

/-!
# Positive single layer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

section
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {M : Type*} [ConditionallyCompleteLattice M] [Ranked M] [OrderBot M] [Valley M]
variable {P : Type*} [AddCommGroup P] {i j : ℕ} {te : P → P → Prop}

private theorem peel {W : Box P → L} {V S : Box P → M}
    (tw : Twin (Sum.elim W (sieve W i j te)) (Sum.elim V S)) :
    Twin W V ∧ ∀ B, sieve V i j te B = S B := by
  have atom B : Match (Sum.elim W (sieve W i j te)) (Sum.elim V S) (W B) (V B) :=
    Match.atom (w := Sum.elim W (sieve W i j te)) (w' := Sum.elim V S) (.inl B)
  refine ⟨tw.more atom,fun B => ?_⟩
  refine (tw.eq_iff (x := sieve W i j te B) (x' := sieve V i j te B)
    ?_ (.atom (.inr B))).mp rfl
  apply Match.meet
  rintro (_|⟨⟨x,y⟩,g⟩)
  · exact atom B
  · exact (atom _).sup (atom _)
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
open Pebble
variable {R : Rates K} [Fine K] [HaveEdgeGeometry] [Mirror R]

variable {E : Point} {X : Bundle K E} {t : Weight} {i j : ℕ} {p : Seam K}
  (h : Price (coin R) t X.W) (fill : Fills (inks X.W))
  (ne : i ≠ j) (hs : Hush R p)
include h fill ne hs

private theorem jump :
    ∃ (Y : Bundle K E) (f : X.A →ₗ[E.R] Y.A),
      Price (coin R) (t.lift (loss i j p)) Y.W ∧ Function.Injective f ∧
      ∀ B, soak Y.W i j p B = send f (X.W B) := by
  rcases hs.1.eq_or_lt with hp|hp
  · subst p
    refine ⟨X, LinearMap.id, by simpa [loss,t.lift_zero], fun _ _ e => e,
      fun B => ?_⟩
    rw [h.toRect.soak_zero ne]
    exact ext_sub (Submodule.map_id _).symm
  obtain ⟨W,g,tw⟩ := h.model ne hs
  obtain ⟨C,f,V,pair,inj⟩ := (g.dip ne hs hp).reprint tw
  obtain ⟨twin,eq⟩ := peel pair
  refine ⟨⟨C,V⟩,f,g.twin twin, ?_, eq⟩
  · intro a b e
    obtain ⟨B,m⟩ := fill a
    obtain ⟨D,n⟩ := fill b
    have mo : Monotone (inks X.W) := h.toRect.mono
    exact inj (B ⊔ D) (mo le_sup_left m) (mo le_sup_right n) e

theorem leap :
    ∃ (Y : Bundle K E) (f : X.A →ₗ[E.R] Y.A),
      Price (coin R) (t.lift (loss i j p)) Y.W ∧ Fills (inks Y.W) ∧
      Function.Injective f ∧ ∀ B, soak Y.W i j p B = send f (X.W B) := by
  obtain ⟨Z,g,k,ig,eq⟩ := jump h fill ne hs
  obtain ⟨Y,m,l,F,im,s⟩ := crop k
  have lift (x) : ∃ y, m y = g x := by
    obtain ⟨B,b⟩ := fill x
    have le : send g (X.W B) ≤ send m (Y.W B) := by rw [← eq,s]; exact sieve_le
    obtain ⟨y,_,e⟩ := (sub_le.mpr le) (show g x ∈ (send g (X.W B)).sub from ⟨x,b,rfl⟩)
    exact ⟨y,e⟩
  choose z hz using lift
  let f : X.A →ₗ[E.R] Y.A := {
    toFun := z
    map_add' := fun a b => im (by rw [map_add,hz,hz,hz,map_add])
    map_smul' := fun r a => im (by rw [map_smul,hz,hz,map_smul]; rfl) }
  have comp : m.comp f = g := LinearMap.ext hz
  refine ⟨Y,f,l,F,?_,fun B => send_injective im ?_⟩
  · intro a b e
    apply ig
    rw [← comp,LinearMap.comp_apply,LinearMap.comp_apply,e]
  · rw [← soak_send l im,funext s,← send_comp,comp,eq]
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
