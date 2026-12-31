module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sylow
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pre

/-!
# Constant summand of permutation packet
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site Sh
set_option autoImplicit false

variable {S : Site} {X : Spc} {p : S.Pt X}
variable {I : Type 1} [Finite I]

theorem Carousel.constant_summand (C : Carousel p I) (h : S.PathBase X)
    (M : Type 1) [AddCommGroup M] [Finite M]
    {n : ℕ} (coprime : n.Coprime (Nat.card I)) (k : ∀ x : M, n • x = 0) :
    ∃ (f : (Sh.const S X (Ab.of M)).Hom (C.packet h M)) (g : (C.packet h M).Hom _),
      g.comp f = (Sh.const S X (Ab.of M)).id := by
  classical
  have c : (Sh.const S X (Ab.of M)).Framed (𝟙 X) :=
    ⟨_,inferInstanceAs (Finite M),fun x _ => x,const_mem S (M := Ab.of M) (𝟙 X),
      fun _ => Function.bijective_id⟩
  have t (a : Loop p) (x : M) : a.map c.lisse x = x :=
    (c.lisse.global_iff h.refines).mp (const_mem S (M := Ab.of M) (𝟙 X) x) a
  let u : M →+ (I → M) := ⟨⟨fun x _ => x,rfl⟩,fun _ _ => rfl⟩
  obtain ⟨f,hf⟩ := h.full (p := p) c.lisse (C.lisse h M) u (fun a x => by
    rw [t]
    exact funext (fun i => C.packet_transport h M a (u x) i))
  let := Fintype.ofFinite I
  let b := n.gcdB (Nat.card I)
  let v : (I → M) →+ M :=
    { toFun := fun x => b • ∑ i, x i
      map_zero' := by simp
      map_add' := by intros; simp [Finset.sum_add_distrib] }
  obtain ⟨g,hg⟩ := h.full (p := p) (C.lisse h M) c.lisse v (fun a x => by
    rw [t]
    change b • ∑ i, x i = b • ∑ i, (a.map (C.lisse h M) x : I → M) i
    simp_rw [C.packet_transport]
    rw [Equiv.sum_comp])
  refine ⟨f,g,h.faithful c.lisse c.lisse p (DFunLike.ext _ _ fun x => ?_)⟩
  change g.pt p (f.pt p x) = x
  rw [hf,hg]
  change b • (∑ _ : I, (x : M)) = x
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card]
  exact Devise.bezout coprime (k x)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
