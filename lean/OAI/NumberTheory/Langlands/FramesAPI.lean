module

public import OAI.NumberTheory.Langlands.ED.Framed.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.EllPointBasic

/-!
# From division-tower frames to elliptic points

`Framed.phi` reads off rationalized points from the frame. Their linearity
in the row and the theta-coordinate formula are the link between width pencils
and heights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ED FundamentalCurve.Forms CategoryTheory

variable [Division]

namespace FundamentalCurve.Forms

/-- Evaluation of a row in Φ. -/
class Points.FramesAPI (k : Type) [Field k] [Algebra K0 k] [Points k] where
  phi {d R : Type} [Fintype d] [CommRing R] [Algebra k R] :
    Framed k d R → (d → GaussRat) →ₗ[ℚ] Phi (.of k R)
  phi_I {d R : Type} [Fintype d] [CommRing R] [Algebra k R] (p : Framed k d R) (x) :
    phi p (GaussRat.I • x) = Phi.i (phi p x)
  phi_coord {d R : Type} [Fintype d] [CommRing R] [Algebra k R] (p : Framed k d R)
      (W : Width d) (x) :
    (BillAtom.theta k).Coord (𝟙 _) (phi p x)
      (fun o => o.elim (p.eval (Division.sqS W x)) (fun _ => p.eval (Division.sqT W x)))
  phi_map {d R S : Type} [Fintype d] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      (p : Framed k d R) (f : R →ₐ[k] S) (x) :
    phi (p.map f) x = Phi.map (CommAlgCat.ofHom f) (phi p x)
  splits {d e R : Type} [Fintype d] [Fintype e] [CommRing R] [Algebra k R]
      {p : Framed k (d ⊕ e) R} {p₁ : Framed k d R} {p₂ : Framed k e R}
      (h : p.Splits p₁ p₂) (x y) :
    phi p (Sum.elim x y) = phi p₁ x + phi p₂ y

end FundamentalCurve.Forms

namespace ED.Framed

variable {k : Type} [Field k] [Algebra K0 k] [Points k] [Points.FramesAPI k]
  {d e R S : Type} [Fintype d] [Fintype e] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- Elliptic points read off from the frame. -/
def phi (p : Framed k d R) : (d → GaussRat) →ₗ[ℚ] Phi (.of k R) :=
  Points.FramesAPI.phi p

theorem phi_I (p : Framed k d R) (x) : p.phi (GaussRat.I • x) = Phi.i (p.phi x) :=
  Points.FramesAPI.phi_I _ _

theorem phi_coord (p : Framed k d R) (W : Width d) (x) :
    (BillAtom.theta k).Coord (𝟙 _) (p.phi x)
      (fun o => o.elim (p.eval (Division.sqS W x)) (fun _ => p.eval (Division.sqT W x))) :=
  Points.FramesAPI.phi_coord _ _ _

theorem phi_map (p : Framed k d R) (f : R →ₐ[k] S) (x) :
    (p.map f).phi x = Phi.map (CommAlgCat.ofHom f) (p.phi x) :=
  Points.FramesAPI.phi_map _ _ _

theorem Splits.phi {p : Framed k (d ⊕ e) R} {p₁ : Framed k d R} {p₂ : Framed k e R}
    (h : p.Splits p₁ p₂) (x y) :
    p.phi (Sum.elim x y) = p₁.phi x + p₂.phi y :=
  Points.FramesAPI.splits h _ _

end ED.Framed

namespace ED.Framed

variable {k : Type} [Field k] [Algebra K0 k] {d R : Type} [Fintype d] [CommRing R] [Algebra k R]

/-- A frame descends as soon as the subring contains a certain countable set. -/
theorem countable_supp (p : Framed k d R) :
    ∃ s : Set R, s.Countable ∧ ∀ {S : Type} [CommRing S] [Algebra k S] (f : S →ₐ[k] R),
      Function.Injective f → s ⊆ Set.range f → ∃ q : Framed k d S, q.map f = p := by
  choose a b hab using fun i : Width d × (d → GaussRat) => p.coprime i.1 i.2
  let g := fun x : Σ W V : Width d, Division.Arrow W V => p.eval x.2.2
  refine ⟨_, (Set.countable_range g).union ((Set.countable_range a).union (Set.countable_range b)), ?_⟩
  intro S _ _ f hf h
  choose ev hev using fun x => h (Or.inl ⟨x, rfl⟩)
  let ev' {W V : Width d} (x : Division.Arrow W V) := ev ⟨W, V, x⟩
  have he' {W V : Width d} (x : Division.Arrow W V) : f (ev' x) = p.eval x := hev ⟨W, V, x⟩
  refine ⟨{
    eval := ev'
    eval_id W := hf (by rw [he', map_one, p.eval_id])
    eval_comp x y := hf (by rw [map_mul, he', he', he', p.eval_comp])
    eval_add x y := hf (by rw [map_add, he', he', he', p.eval_add])
    eval_smul c x := hf (by rw [map_smul, he', he', p.eval_smul])
    coprime W x := by
      obtain ⟨u, hu⟩ := h (Or.inr (Or.inl ⟨(W,x), rfl⟩))
      obtain ⟨v, hv⟩ := h (Or.inr (Or.inr ⟨(W,x), rfl⟩))
      exact ⟨u, v, hf (by
        rw [map_add, map_mul, map_mul, he', he', map_one, hu, hv]
        exact hab (W,x))⟩
  }, ?_⟩
  ext
  exact he' _

end ED.Framed

end OAI.NumberTheory.Langlands
