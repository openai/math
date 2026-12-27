module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Shannon

/-!
# Uniform-law functions

The condition that averaging be preserved when precomposing with f.
Lemmas for product and pi samples.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Info

variable {X Y Z A B : Type*}

/-- The image-law of a uniform sample is uniform. -/
def UniformLaw (f : X → Y) := ∀ g : Y → ℝ, avg (fun x ↦ g (f x)) = avg g

namespace UniformLaw

variable {f : X → Y}

lemma relabel (e : X ≃ Y) : UniformLaw e := avg_relabel e

lemma id (X : Type*) : UniformLaw (fun x : X ↦ x) := fun _ ↦ rfl

lemma comp {g : Y → Z} (hg : UniformLaw g) (hf : UniformLaw f) :
    UniformLaw (fun x ↦ g (f x)) :=
  fun h ↦ (hf (fun y ↦ h (g y))).trans (hg h)

lemma avg (hf : UniformLaw f) (g : Y → ℝ) :
    Info.avg (fun x ↦ g (f x)) = Info.avg g := hf g

lemma prob (hf : UniformLaw f) (p : Y → Prop) :
    Info.prob (fun x ↦ p (f x)) = Info.prob p := hf (tick <| p ·)

lemma mass (hf : UniformLaw f) (g : Y → A) :
    Info.mass (fun x ↦ g (f x)) = Info.mass g :=
  funext fun a ↦ hf.prob (g · = a)

lemma surprise (hf : UniformLaw f) (g : Y → A) (x : X) :
    Info.surprise (fun x ↦ g (f x)) x = Info.surprise g (f x) := by
  simp [Info.surprise, hf.mass]

lemma shannon (hf : UniformLaw f) (g : Y → A) :
    Info.shannon (fun x ↦ g (f x)) = Info.shannon g :=
  (avg_congr <| hf.surprise g).trans (hf _)

lemma given (hf : UniformLaw f) (g : Y → A) (h : Y → B) :
    Info.given (fun x ↦ g (f x)) (fun x ↦ h (f x)) = Info.given g h :=
  congrArg₂ (· - ·) (hf.shannon (both g h)) (hf.shannon h)

section Finite

variable [Finite X] [Finite Y]

omit [Finite X] in
lemma surjective (hf : UniformLaw f) : Function.Surjective f := by
  intro y
  by_contra! h
  have h' := hf.prob (· = y)
  simp [h] at h'
  exact (prob_pos (p := (· = y)) ⟨y,rfl⟩).ne h'

lemma fst [Nonempty Y] : UniformLaw (Prod.fst : X × Y → X) := avg_fst
lemma snd [Nonempty X] : UniformLaw (Prod.snd : X × Y → Y) := avg_snd

lemma bindLeft [Nonempty X] {f : X → Y → Z} (hf : ∀ x, UniformLaw (f x)) :
    UniformLaw (fun p : X × Y ↦ f p.1 p.2) := by
  intro g
  rw [avg_prod]
  simpa using avg_congr (fun x ↦ hf x g)

lemma bindRight [Nonempty Y] {f : Y → X → Z} (hf : ∀ y, UniformLaw (f y)) :
    UniformLaw (fun p : X × Y ↦ f p.2 p.1) :=
  (bindLeft hf).comp (relabel (Equiv.prodComm ..))

lemma skew [Finite A] [Finite B] {g : X → A → B}
    (hf : UniformLaw f) (hg : ∀ x, UniformLaw (g x)) :
    UniformLaw (fun p : X × A ↦ (f p.1, g p.1 p.2)) := by
  intro h
  rw [avg_prod,avg_prod]
  rw [← hf]
  exact avg_congr fun x ↦ hg x (fun b ↦ h (f x,b))

lemma prod [Finite A] [Finite B] {g : A → B} (hf : UniformLaw f) (hg : UniformLaw g) :
    UniformLaw (Prod.map f g) := hf.skew (fun _ ↦ hg)

end Finite

section Pi

variable {I : Type*} [Finite I] (A : I → Type*) [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]

lemma eval (i : I) : UniformLaw (fun x : ∀ j, A j => x i) := by
  classical
  exact fst.comp (relabel (Equiv.piSplitAt i A))

lemma eval₂ {i j : I} (h : i ≠ j) : UniformLaw (fun x : ∀ k, A k => (x i,x j)) := by
  classical
  exact ((id _).prod <| eval (fun k : {k // k ≠ i} => A k) ⟨j,h.symm⟩).comp
    (relabel (Equiv.piSplitAt i A))

lemma restrict (p : I → Prop) : UniformLaw (fun x : ∀ j, A j => fun i : {i // p i} ↦ x i) := by
  classical
  exact fst.comp (relabel (Equiv.piEquivPiSubtypeProd p A))

end Pi
end UniformLaw
end Info
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
