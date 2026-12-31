module

public import OAI.AlgebraicGeometry.Langlands.Betti.Z.Image
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Lens

/-! # Diagonal yields isomorphism and filtered duality -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Z
open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {T B : HTheory ℂ ℂ}
variable {f : Map T B}
variable (h : T.Basic) (hf : Natural f) (s : Sink B)

variable {X : Over (spec ℂ)} {d : ℕ} {S : Square X d}

include hf s in
lemma Sealed.pd_image {z} (a : Sealed f S z) : B.PD S (f S.spY _ z) where
  connected := a.sealedBy.connected
  kunneth := s.kunneth S
  central := a.sealedBy.central
  pl {i} hi x := by
    rw [← pull_comp_apply, Square.slice, Square.pair_l, pull_comp_apply,
      (s.point.2 i hi).allEq (B.pull _ _ x) 0, map_zero]
  pr := Basic.slice_right S _
  nonzero := by rw [← hf S.spX S.spY]; exact a.sealedBy.ne

/-- All source diagonals sealed under f. -/
def Closed (f : Map T B) : Prop :=
  ∀ ⦃X : Over (spec ℂ)⦄ ⦃d : ℕ⦄ (S : Square X d), ∃ z, Sealed f S z

variable (g : Forms ℂ)

include h hf s g in
lemma Closed.bijective (a : Closed f) : Bijective f := by
  intro X hx n
  obtain ⟨C⟩ := g.components hx
  have p i : Function.Bijective (f (C.sp i) n) := by
    obtain ⟨d, ⟨S⟩⟩ := g.square (C.csp i)
    obtain ⟨_, hz⟩ := a S
    exact hz.sealedBy.bijective n
  constructor
  · intro x y e
    refine h.components_ext C fun i => (p i).1 ?_
    rw [hf (C.sp i) hx, hf (C.sp i) hx, e]
  · intro y
    choose x hx' using fun i => (p i).2 (B.pull (C.inc i) n y)
    obtain ⟨x, e⟩ := (h.split C n).surjective x
    refine ⟨x, (s.disjoint hx C.sp C.pieces n).1 (funext fun i => ?_)⟩
    rw [piecesMap_apply, piecesMap_apply, ← hf (C.sp i) hx, ← h.split_apply, e, hx' i]

include h hf s g in
lemma Closed.finite (a : Closed f) (hx : SP X) (n : ℕ) :
    Module.Finite ℂ (B.H X n) := by
  obtain ⟨C⟩ := g.components hx
  have : Module.Finite ℂ (T.H X n) := by
    apply h.components_finite C
    intro i
    obtain ⟨_, ⟨S⟩⟩ := g.square (C.csp i)
    obtain ⟨_, hz⟩ := a S
    exact hz.pd.finite n
  exact Module.Finite.of_surjective _ (a.bijective h hf s g hx n).2

/-- Filtered version. -/
def Layered (f : Map T B) (F : T.Filtration) : Prop :=
  ∀ ⦃X : Over (spec ℂ)⦄ ⦃d : ℕ⦄ (S : Square X d), ∃ z, Sealed f S z ∧ z ∈ F S.Y (2*d) d

namespace Layered

variable {F : T.Filtration} {G : B.Filtration}
variable (hfF : T.Filtered F) (hc : Preserves f F G) (t : Thin B G) (a : Layered f F)

include a

lemma closed : Closed f :=
  fun _ _ U => (a U).imp fun _ h => h.1

include hfF hc t

lemma square (S : Square X d) :
    GAlg.OppositeCup (G X) (2*d) d ∧
    ∀ n p x, f S.spX n x ∈ G X n p → x ∈ F X n p := by
  obtain ⟨z, hz, hz'⟩ := a S
  exact hz.sealedBy.filtered (fun _ _ _ hm => hc S.spX hm) (hfF.anti S.spX)
    (t.cupFil S.csp S.dim_eq) (hfF.kunneth S.spX S.spX S.spY S.sq hz')

include hf g

lemma strict : Strict f F G := by
  intro X hx n p x
  refine ⟨fun hm => ?_, fun hm => hc hx hm⟩
  obtain ⟨C⟩ := g.components hx
  refine hfF.disjoint hx C.sp C.pieces fun i => ?_
  obtain ⟨d, ⟨S⟩⟩ := g.square (C.csp i)
  apply (a.square hfF hc t S).2
  rw [hf (C.sp i) hx]
  exact t.pull (C.sp i) hx _ hm

include h s in
lemma duality : Duality G where
  finite hx := a.closed.finite h hf s g hx
  pd S :=
    let ⟨_, hz⟩ := a.closed S
    ⟨_, hz.pd_image hf s⟩
  opposite hx _ hd := by
    obtain ⟨k, ⟨S⟩⟩ := g.square hx
    obtain rfl := Nat.cast_injective (R := WithBot ℕ∞) (hd.symm.trans S.dim_eq)
    exact (a.square hfF hc t S).1

end Layered

end OAI.AlgebraicGeometry.Langlands.Betti.Z
