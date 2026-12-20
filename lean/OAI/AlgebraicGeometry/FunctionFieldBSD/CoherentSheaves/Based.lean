module
public import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC

/-!
# Bases of algebras, explicit ring-map version

A small wrapper around a bijectivity condition, with conversion to/from
`Module.Basis`, transport by pushouts, and a product-ring criterion.
-/

@[expose] public section
noncomputable section

open Function CategoryTheory OAI.NumberTheory.Transcendence

namespace RingHom

universe u
variable {ι A B : Type*} [Fintype ι] [CommRing A] [CommRing B]

def Based (f : A →+* B) (b : ι → B) : Prop :=
  Bijective fun a : ι → A => ∑ i, f (a i) * b i

lemma basis_iff_bijective {M : Type*} [AddCommMonoid M] [Module A M] (b : ι → M) :
    (∃ c : Module.Basis ι A M, ⇑c = b) ↔
      Bijective fun a : ι → A => ∑ i, a i • b i := by
  classical
  constructor
  · rintro ⟨c, rfl⟩
    rw [← funext c.equivFun_symm_apply]
    exact c.equivFun.symm.bijective
  · intro h
    let e := LinearEquiv.ofBijective (Fintype.linearCombination A b)
      (by rw [funext (Fintype.linearCombination_apply A b)]; exact h)
    refine ⟨.ofEquivFun e.symm, ?_⟩
    rw [Module.Basis.coe_ofEquivFun]
    ext i
    simp [e, Fintype.linearCombination_apply, Pi.single_apply]

lemma based_iff (f : A →+* B) (b : ι → B) :
    f.Based b ↔ letI := f.toAlgebra; ∃ c : Module.Basis ι A B, ⇑c = b :=
  letI := f.toAlgebra
  (basis_iff_bijective (A := A) b).symm

lemma based_algebraMap_iff [Algebra A B] (b : ι → B) :
    (algebraMap A B).Based b ↔ ∃ c : Module.Basis ι A B, ⇑c = b := by
  rw [basis_iff_bijective]
  simp only [Based, Algebra.smul_def]

variable {κ C D : Type*} [Fintype κ] [CommRing C] [CommRing D]
  {f : A →+* B} {g : C →+* D} {i : A →+* C} {j : B →+* D} {b : ι → B}

namespace Based

lemma map (h : f.Based b)
    (bc : letI := f.toAlgebra; letI := g.toAlgebra; IsBC i j) :
    g.Based (j ∘ b) := by
  let := f.toAlgebra
  let := g.toAlgebra
  obtain ⟨c, rfl⟩ := (based_iff f b).mp h
  exact (based_iff ..).mpr ⟨bc.basis c, funext (bc.basis_apply c)⟩

lemma isBC (h : f.Based b) (h' : g.Based (j ∘ b)) (e : ∀ x, j (f x) = g (i x)) :
    letI := f.toAlgebra; letI := g.toAlgebra; IsBC i j := by
  let := f.toAlgebra
  let := g.toAlgebra
  obtain ⟨c, rfl⟩ := (based_iff f b).mp h
  obtain ⟨d, hd⟩ := (based_iff ..).mp h'
  exact IsBC.of_basis c d (σ := i)
    { toFun := j
      map_add' := map_add j
      map_smul' := fun a x => (map_mul j (f a) x).trans (by rw [e]; rfl) }
    (fun _ => congrFun hd.symm _)

lemma transfer (h : f.Based b) (i : A →+* C) (e : ∀ x, j (f x) = g (i x))
    {c : κ → B} (h₁ : f.Based c) (h₂ : g.Based (j ∘ c)) : g.Based (j ∘ b) :=
  h.map (h₁.isBC h₂ e)

open CommRingCat in
lemma pushout {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {f : A →+* B} {g : C →+* D} {i : A →+* C} {j : B →+* D} {b : ι → B}
    (h : f.Based b) (sq : IsPushout (ofHom f) (ofHom i) (ofHom j) (ofHom g)) :
    g.Based (j ∘ b) :=
  h.map ((IsBC.ringHom j).restrict_pushout sq.flip)

end Based

lemma based_iff_pi {Y : Type*} {C D : Y → Type*} [∀ y, CommRing (C y)] [∀ y, CommRing (D y)]
    (f : A →+* B) (b : ι → B) (g : ∀ y, C y →+* D y) (i : ∀ y, A →+* C y) (j : ∀ y, B →+* D y)
    (hi : Bijective fun a y => i y a) (hj : Bijective fun a y => j y a)
    (e : ∀ y a, j y (f a) = g y (i y a)) :
    f.Based b ↔ ∀ y, (g y).Based (j y ∘ b) := by
  classical
  let p y (a : ι → C y) := ∑ k, g y (a k) * j y (b k)
  have h : Bijective fun (a : ι → A) y k => i y (a k) :=
    (Equiv.piComm _).bijective.comp (Bijective.piMap fun _ => hi)
  unfold Based
  rw [← hj.of_comp_iff']
  have r (a : ι → A) (y : Y) :
      j y (∑ k, f (a k) * b k) = p y fun k => i y (a k) := by
    simp only [p, map_sum, map_mul, e]
  simp only [Function.comp_def, r]
  refine (h.of_comp_iff (Pi.map p)).trans ⟨fun w y =>
    ⟨Pi.map_injective.mp w.1 y, fun d => ?_⟩, Bijective.piMap⟩
  obtain ⟨a, ha⟩ := w.2 (update 0 y d)
  exact ⟨a y, (congrFun ha y).trans (update_self ..)⟩

lemma based_iff_of_bijective (hi : Bijective i) (hj : Bijective j)
    (e : ∀ a, j (f a) = g (i a)) :
    f.Based b ↔ g.Based (j ∘ b) := by
  have h : Bijective fun (a : ι → A) k => i (a k) :=
    Bijective.piMap fun _ => hi
  unfold Based
  rw [← hj.of_comp_iff', ← h.of_comp_iff (fun a => ∑ k, g (a k) * (j ∘ b) k)]
  simp only [Function.comp_def, map_sum, map_mul, e]

end RingHom
