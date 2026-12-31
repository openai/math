module

public import OAI.NumberTheory.Langlands.AG.BComplex.TensorExact
public import OAI.NumberTheory.Langlands.AG.BComplex.TensorCart

/-!
# Derived-exactness of naive scalar extension
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Function

namespace CArt

open BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C P Q D : BComplex R}

lemma qi_right {X : BComplex S} {Y : BComplex T} {f : Map σ A X} {g : Map τ X Y}
    (i : f.QI) (e : (g.comp f).QI) : g.QI := by
  intro n
  have : ⇑((g.comp f).H n) = g.H n ∘ f.H n := funext (comp_H g f)
  exact ((i n).of_comp_iff _).mp (this ▸ e n)

lemma qi_shift_back {f : Hom A B} (i : f.shift.QI) : f.QI := i.unshift

/-- `P` admits a perfect resolution and tensoring with `D` needs no correction. -/
def Solid (D P : BComplex R) :=
  ∃ A, A.IsPerf ∧ ∃ f : Hom A P, f.QI ∧ (f.tensor D.id).QI

lemma Solid.res (h : Solid D P) : P.Res := by
  obtain ⟨_, a, _, i, _⟩ := h
  exact ⟨_, a, _, i⟩

lemma tensor_one (f : Hom A B) (g : Hom B C) (D : BComplex R) :
    (g.tensor D.id).comp (f.tensor D.id) ≈ₕ
      @Map.tensor _ _ _ _ (RingHom.id _) _ _ _ _ (g.comp f) D.id :=
  tensor_comp_rel ..

lemma Solid.tensor {f : Hom A P} (h : Solid D P) (a : A.IsPerf)
    (i : f.QI) : (f.tensor D.id).QI := by
  obtain ⟨B, b, g, j, t⟩ := h
  obtain ⟨l, e⟩ := j.lift a.projective f
  have el := (j.cancel_left (f := l) (i.congr e)).eqv a.projective b.projective
  exact (t.comp (el.tensor (isEqv_id D)).qi).congr
    ((tensor_one l g D).trans (e.symm.tensor₁ D.id))

lemma Solid.of_eqv {f : Hom A B} (e : f.IsEqv) (h : Solid D A) : Solid D B := by
  obtain ⟨_, p, j, i, t⟩ := h
  exact ⟨_, p, f.comp j, e.qi.comp i, ((e.tensor (isEqv_id D)).qi.comp t).congr
    (tensor_one j f D)⟩

lemma qi_sh (P D : BComplex R) : (sh P D).QI :=
  (isEqv_of_bijective (f := sh P D) bijective_id).qi

lemma solid_shift : Solid D A.shift ↔ Solid D A := by
  constructor
  · intro h
    obtain ⟨P, p, f, i⟩ := res_shift.mp h.res
    refine ⟨_, p, f, i, qi_shift_back (qi_right (qi_sh P D) ?_)⟩
    have t := h.tensor (A := P.shift) p i.shift
    exact ((qi_sh _ _).comp t).congr (sh_nat ..).symm
  · rintro ⟨P, p, f, i, t⟩
    exact ⟨P.shift, p, f.shift, i.shift, (qi_sh _ _).cancel_left
      ((t.shift.comp (qi_sh _ _)).congr (sh_nat ..))⟩

private lemma joinRel {f : Hom A B} {g : Hom B C} {h : Hom C D}
    {i : Hom B P} {j : Hom P D} {k : Hom A Q} {l : Hom Q P}
    (e : h.comp g ≈ₕ j.comp i) (d : i.comp f ≈ₕ l.comp k) :
    h.comp (g.comp f) ≈ₕ (j.comp l).comp k :=
  (e.pre f).trans (d.post j)

lemma solid_cone (f : Hom A B) (a : Solid D A) (b : Solid D B) : Solid D (cone f) := by
  obtain ⟨X, x, i, u, r⟩ := a
  obtain ⟨Y, y, j, v, s⟩ := b
  obtain ⟨g, e⟩ := v.lift x.projective (f.comp i)
  obtain ⟨k, l⟩ := ladder_cone (f := g) (f' := f) (a := i) (b := j) e.symm
  refine ⟨_, perf_cone g x y, k, l.qi_c (les_cone _) (les_cone _) u v, ?_⟩
  have tg : Triangle g (inCone g) (outCone g) :=
    ⟨_, isEqv_id _, .of rfl, .of rfl⟩
  have tf : Triangle f (inCone f) (outCone f) :=
    ⟨_, isEqv_id _, .of rfl, .of rfl⟩
  refine Ladder.qi_c ?_ (tg.tensor D).les (tf.tensor D).les r s
  refine ⟨(tensor_one g j D).trans ((l.left.tensor₁ D.id).trans (tensor_one i f D).symm),
    (tensor_one (inCone g) k D).trans
      ((l.mid.tensor₁ D.id).trans (tensor_one j (inCone f) D).symm), ?_⟩
  exact joinRel (i := i.shift.tensor D.id) (sh_nat i D.id)
    ((tensor_one (outCone g) i.shift D).trans
      ((l.last.tensor₁ D.id).trans (tensor_one k (outCone f) D).symm))

lemma qi_retract {f : Hom A B} {g : Hom P Q} {i : Hom A P} {j : Hom B Q}
    {a : Hom P A} {b : Hom Q B}
    (e : j.comp f ≈ₕ g.comp i) (d : b.comp g ≈ₕ f.comp a)
    (r : a.comp i ≈ₕ A.id) (s : b.comp j ≈ₕ B.id) (h : g.QI) : f.QI := by
  intro n
  constructor
  · intro x y hxy
    have t z : a.H n (i.H n z) = z := by rw [←comp_H, r.H, id_H]
    rw [← t x, ← t y]
    congr 1
    apply (h n).injective
    rw [←comp_H, ←comp_H, ←e.H, ←e.H, comp_H, comp_H, hxy]
  · intro y
    obtain ⟨x, hx⟩ := (h n).surjective (j.H n y)
    exact ⟨a.H n x, by rw [←comp_H, ←d.H, comp_H, hx, ←comp_H, s.H, id_H]⟩

lemma tensor_retract {i : Hom A B} {p : Hom B A} (r : p.comp i ≈ₕ A.id) (D : BComplex R) :
    (p.tensor D.id).comp (i.tensor D.id) ≈ₕ (A.tensor D).id :=
  (tensor_one ..).trans ((r.tensor₁ D.id).trans (.of (tensor_id ..)))

lemma Solid.retract {i : Hom A B} {p : Hom B A} (h : Solid D B) (r : p.comp i ≈ₕ A.id)
    (a : A.Res) : Solid D A := by
  obtain ⟨X, x, f, u⟩ := a
  obtain ⟨Y, y, g, v, t⟩ := h
  obtain ⟨j, e⟩ := v.lift x.projective (i.comp f)
  obtain ⟨q, d⟩ := u.lift y.projective (p.comp g)
  have z : q.comp j ≈ₕ X.id := u.cancel x.projective <|
    (d.symm.pre j).trans ((e.symm.post p).trans (r.pre f))
  exact ⟨_, x, f, u, qi_retract ((tensor_one ..).trans
    ((e.tensor₁ _).trans (tensor_one ..).symm))
    ((tensor_one ..).trans ((d.tensor₁ _).trans (tensor_one ..).symm))
    (tensor_retract z D) (tensor_retract r D) t⟩

def scalar (σ : R →+* S) : ModuleCat.{0} R :=
  letI := Module.compHom S σ
  ModuleCat.of R S

abbrev scalarC (σ : R →+* S) := single (scalar σ) 0

lemma qi_sqr {X Y : BComplex S} {f : Hom A B} {g : Hom X Y}
    {a : Map σ A X} {b : Map σ B Y}
    (e : b.comp f ≈ₕ g.comp a) (x : a.QI) (y : b.QI) : f.QI ↔ g.QI :=
  ⟨fun i => qi_right x ((y.comp i).congr e), fun j => y.cancel_left ((j.comp x).congr e.symm)⟩

lemma qi_base {X Y : BComplex S} {f : Hom A B} {g : Hom X Y}
    {a : Map σ A X} {b : Map σ B Y}
    (e : b.comp f ≈ₕ g.comp a) (x : a.IsCart) (y : b.IsCart) :
    (f.tensor (scalarC σ).id).QI ↔ g.QI := by
  let d : Map σ (scalarC σ) (unit S) :=
    singleMap (σ := σ) (M := scalar σ) (N := ModuleCat.of S S)
      ⟨⟨fun x => x, fun _ _ => rfl⟩, fun _ _ => rfl⟩ _
  calc
    _ ↔ (g.tensor (unit S).id).QI :=
      qi_sqr ((tensor_comp_rel f (scalarC σ).id b d).trans
        ((e.tensor₁ d).trans (tensor_comp_rel a d g (unit S).id).symm))
        (x.qi_tensor d bijective_id) (y.qi_tensor d bijective_id)
    _ ↔ ((unit S).id.tensor g).QI :=
      qi_sqr (comm_nat ..) (isEqv_comm ..).qi (isEqv_comm ..).qi
    _ ↔ _ :=
      (qi_sqr (lun_nat (unit S).id rfl g).symm isEqv_lun.qi isEqv_lun.qi).symm

end CArt
end OAI.NumberTheory.Langlands.AG
