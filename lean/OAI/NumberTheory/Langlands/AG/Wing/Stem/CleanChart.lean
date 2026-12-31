module

public import OAI.NumberTheory.Langlands.AG.Wing.Clean
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Clean cutters among chart coordinates -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing
open Space

variable {k : Type} [CommRing k] {X U : Space k}
  {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] {u : Stem X ι}

lemma Stem.clean_chart {i : U ⟶ X}
    (hi : OpenImm i) (c : u.C ⟶ U) (hc : c ≫ i = u.c)
    (h : Plain X (Nat.card κ))
    {f : U ⟶ AffSpace (pt k) κ} (hf : OpenImm f)
    {r : ι → κ} (hr : Function.Injective r)
    (e : ∀ j, (u.x j).pull i = (AffSpace.coord (pt k) (r j)).pull f) :
    u.Clean (Nat.card κ) := by
  classical
  let J := {j : κ // j ∉ Set.range r}
  let e' : ι ⊕ J ≃ κ := (Equiv.ofInjective r hr).sumCongr (.refl _) |>.trans
    (Equiv.sumCompl (· ∈ Set.range r))
  have hcard : Nat.card J = Nat.card κ - Nat.card ι := by
    rw [← Nat.card_congr e',Nat.card_sum,Nat.add_sub_cancel_left]
  let B := AffSpace (pt k) J
  let g : AffSpace (pt k) κ ⟶ B :=
    AffSpace.lift (toPt _) (fun j => AffSpace.coord _ j.val)
  let t := AffSpace.lift g (fun j => AffSpace.coord _ (r j))
  refine ⟨inferInstance,inferInstance,Nat.card_le_card_of_injective _ hr,h,
    _,_,_,hi,hc,B,f ≫ g,⟨J,inferInstance,hcard,𝟙 _,.of_isIso _⟩,?_⟩
  suffices IsIso t by
    rw [funext e]; exact hf.comp (.of_isIso t)
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · intro x y hxy
    refine Prod.ext (Subsingleton.elim ..) (funext fun j => ?_)
    obtain ⟨v|v,rfl⟩ := e'.surjective j
    · exact congrArg (fun z => z.2 v) hxy
    · exact congrArg (fun z => z.1.2 v) hxy
  · intro z
    let x : AffSpace (pt k) κ A :=
      ((), Sum.elim z.2 z.1.2 ∘ e'.symm)
    have h (v) : x.2 (e' v) = Sum.elim z.2 z.1.2 v :=
      congrArg _ (e'.symm_apply_apply v)
    exact ⟨x,Prod.ext (Prod.ext rfl (funext fun v => h (.inr v))) (funext fun v => h (.inl v))⟩

lemma Stem.clean_coords {f : X ⟶ AffSpace (pt k) κ} (hf : OpenImm f)
    {r : ι → κ} (hr : Function.Injective r)
    (e : ∀ j, u.x j = (AffSpace.coord (pt k) (r j)).pull f) :
    u.Clean (Nat.card κ) :=
  clean_chart (.of_isIso (𝟙 X)) u.c rfl ⟨κ,inferInstance,rfl,f,hf⟩ hf hr e

end OAI.NumberTheory.Langlands.AG.Wing
