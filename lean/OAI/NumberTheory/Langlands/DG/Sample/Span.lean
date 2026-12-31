module

public import OAI.NumberTheory.Langlands.DG.Sample.Patch

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Sample

open CategoryTheory Vec

variable {T : Type*}


private structure Span {A : T → vec.Obj} {S : Type} (b : S → ∀ t, A t) where
  V : Type
  [add : AddCommGroup V]
  [smul : Module ℚ V]
  p : ∀ t, V →ₗ[ℚ] A t
  ext {x y} : (∀ t, p t x = p t y) → x = y
  B : S → V
  hit s t : p t (B s) = b s t
  ind (R : V → Prop) : R 0 → (∀ x y, R x → R y → R (x+y)) →
    (∀ s (q : ℚ), R (q • B s)) → ∀ x, R x

attribute [local instance] Span.add Span.smul

variable {A : T → vec.Obj} {S : Type} {b : S → ∀ t, A t}


private theorem span (b : S → ∀ t, A t) : Nonempty (Span b) := by
  let f := Finsupp.linearCombination ℚ b
  let m := LinearMap.ker f
  let g := m.liftQ f (le_refl _)
  refine ⟨{ V := (S →₀ ℚ) ⧸ m
            p := fun t => LinearMap.proj t ∘ₗ g
            ext := ?_
            B := fun s => m.mkQ (Finsupp.single s 1)
            hit := ?_
            ind := ?_ }⟩
  · intro x y h
    obtain ⟨x,rfl⟩ := m.mkQ_surjective x
    obtain ⟨y,rfl⟩ := m.mkQ_surjective y
    have : f x = f y := funext h
    exact (Submodule.Quotient.eq m).mpr (show f (x-y) = 0 by rw [map_sub,this,sub_self])
  · intro s t
    change f (Finsupp.single s 1) t = b s t
    simp [f]
  · intro R z a one x
    obtain ⟨x,rfl⟩ := m.mkQ_surjective x
    induction x using Finsupp.induction_linear with
    | zero => rwa [map_zero]
    | add _ _ p q => rw [map_add]; exact a _ _ p q
    | single s q => simpa only [← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one] using one s q

private theorem Span.unary (L : Span b) (f : ∀ t, A t →ₗ[ℚ] A t)
    (h : ∀ s, ∃ x, ∀ t, L.p t x = f t (b s t)) :
    ∃ g : L.V →ₗ[ℚ] L.V, ∀ t x, L.p t (g x) = f t (L.p t x) := by
  apply represent L.p L.ext (fun t => f t ∘ₗ L.p t)
  refine L.ind _ ⟨0,by simp⟩ ?_ ?_
  · rintro _ _ ⟨x,p⟩ ⟨y,q⟩
    exact ⟨x+y,by intro t; rw [map_add,p,q,map_add]⟩
  intro s q
  obtain ⟨x,e⟩ := h s
  exact ⟨q • x,by intro t; rw [map_smul,e,map_smul,LinearMap.comp_apply,L.hit]⟩

/-- Span in a large product by homogeneous generators closed under differential. -/
theorem spans (b : S → ∀ t, A t)
    (homog : ∀ s, ∃ n, ∀ t, Deg n (b s t))
    (closed : ∀ s, ∃ s', ∀ t, b s' t = (A t).d (b s t)) :
    ∃ P : Patch A, P.Spans b := by
  obtain ⟨L⟩ := span b
  obtain ⟨w,ew⟩ := L.unary (fun t => (A t).wt) (by
    intro s
    obtain ⟨n,h⟩ := homog s
    exact ⟨(n:ℚ) • L.B s,fun t => by rw [map_smul,L.hit,h t]⟩)
  obtain ⟨d,ed⟩ := L.unary (fun t => (A t).d) (by
    intro s
    obtain ⟨s',h⟩ := closed s
    exact ⟨L.B s',fun t => by rw [L.hit,h]⟩)
  have wt {x} {n : ℤ} : w x = (n:ℚ) • x ↔ ∀ t, Deg n (L.p t x) := by
    constructor
    · intro h t
      rw [Deg,← ew,h,map_smul]
    · exact fun h => L.ext (fun t => by rw [ew,h t,map_smul])
  let G : Gr := {
    carrier := L.V
    wt := w
    ind := fun R pure add => L.ind R (pure 0 0 (by simp)) add (fun s q => by
      obtain ⟨n,h⟩ := homog s
      exact pure n _ (wt.mpr (fun t => by rw [map_smul,L.hit]; exact (h t).smul q))) }

  let X : vec.Obj := {
    toGr := G
    d := d
    d_deg := fun h => wt.mpr (fun t => by rw [ed]; exact (wt.mp h t).d)
    dd := fun x => L.ext (fun t => by rw [ed,ed,Ch.dd,map_zero]) }
  let P : Patch A := {
    X := X
    p := fun t => ⟨L.p t,fun h => wt.mp h t,fun x => (ed t x).symm⟩
    ext := L.ext
    deg := wt.mpr }
  refine ⟨P,⟨fun s => ⟨L.B s,L.hit s⟩,?_⟩⟩
  intro R z a q k
  let m := LinearMap.pi L.p
  refine L.ind (fun x => R (m x)) (by rwa [map_zero]) ?_ ?_
  · intro _ _ h₁ h₂; rw [map_add]; exact a _ _ h₁ h₂
  intro s r
  rw [map_smul,show m (L.B s) = b s from funext (L.hit s)]
  exact q _ _ (k s)

end Sample
end OAI.NumberTheory.Langlands.DG
