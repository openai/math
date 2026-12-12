module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.SynchronizedClass

/-! Yields from board families, by a common residue. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open Grid ValuedLattice Nonstandard Availability

variable [M : World] [Arith M] [SmallKit M] {ρ : ★ ℝ} {I : Type*}
  {b : I → ValuedLattice ρ} {A B C D : Wire}

abbrev pair (x : ObjectFamily b A) (y : ObjectFamily b B) :
    ObjectFamily b (A.prod B) := fun i => prod (x i) (y i)

def Yields (x : ObjectFamily b A) (y : ObjectFamily b B) :=
  ∃ p : DropSpec A B, ∀ i, residue p (x i) = y i

namespace Yields

variable {x : ObjectFamily b A} {y : ObjectFamily b B} {u : ObjectFamily b C} {v : ObjectFamily b D}

lemma small (h : Yields x y) (hρ : 0 ≤ ρ) (a : A.Small ρ) : B.Small ρ :=
  h.choose.small hρ a

lemma residue (x : ObjectFamily b A) (p : DropSpec A B) :
    Yields x (fun i => residue p (x i)) :=
  ⟨_,fun _ => rfl⟩

lemma trans (h : Yields x y) (g : Yields y u) : Yields x u := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  obtain ⟨r,e⟩ := residue_compose p q
  exact ⟨r, fun i => by rw [e,h,g]⟩

lemma of_push (f : Hom A B) (h : f.Surj)
    (e : ∀ i, push f (x i) = y i) : Yields x y :=
  ⟨.ofSurj f h, fun i => by rw [residue_ofSurj,e]⟩

lemma refl (x : ObjectFamily b A) : Yields x x :=
  of_push _ (Hom.bij_id _).surj (fun _ => push_id _)

lemma left (x : ObjectFamily b A) (y : ObjectFamily b B) : Yields (pair x y) x :=
  of_push _ Hom.fst_surj (fun _ => push_fst ..)

lemma right (x : ObjectFamily b A) (y : ObjectFamily b B) : Yields (pair x y) y :=
  of_push _ Hom.snd_surj (fun _ => push_snd ..)

lemma prod (h : Yields x y) (k : Yields u v) : Yields (pair x u) (pair y v) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨p.prod q, fun i => by simp only [pair,residue_prod,h,k]⟩

lemma shuffle : Yields (pair (pair x y) (pair u v)) (pair (pair x u) (pair y v)) := by
  apply of_push (((Hom.inl A C).prodMap (.inl B D)).coprod
    ((Hom.inr A C).prodMap (.inr B D)))
  · intro p
    obtain ⟨a,b,rfl⟩ := Wire.surjective_pair p
    obtain ⟨a,c,rfl⟩ := Wire.surjective_pair a
    obtain ⟨b,d,rfl⟩ := Wire.surjective_pair b
    exact ⟨Wire.pair (Wire.pair a b) (Wire.pair c d),by simp⟩
  · intro i
    simp [pair,push_coprod,push_prodMap,push_inl,push_inr,← prod_sup]

end Yields
end OAI.AlgebraicGeometry.ZilberPink.Transport
