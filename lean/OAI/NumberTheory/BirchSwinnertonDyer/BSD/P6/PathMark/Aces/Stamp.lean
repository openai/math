module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Tex

/-!
# Explicit stamps

A `Stamp` has coefficient sum zero and vanishes on every face, including the
middle faces. These conditions make it a normalized cycle.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}
variable {m n k : ℕ}

def FlatFaces : {k : ℕ} → Free (A.Tube k) → Prop
  | 0, _ => True
  | _+1, x => ∀ i a, Free.map (A.face i a).obj x = 0

/-- Stamps of horizontal degree k: linear combinations of exact cubes,
vanishing separately at every face (even middle), and coefficient sum zero. -/
def Stamp (A : Aces C) (k) : Submodule ℚ (Free (A.Tube k)) where
  carrier := { x | aug x = 0 ∧ FlatFaces x }
  zero_mem' := ⟨map_zero _, by cases k <;> simp [FlatFaces]⟩
  add_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    refine ⟨by simp [hx,hy], ?_⟩
    cases k
    · trivial
    · intro i a; rw [map_add, fx, fy, add_zero]
  smul_mem' := by
    rintro c x ⟨hx,fx⟩
    refine ⟨by simp [hx], ?_⟩
    cases k
    · trivial
    · intro i a; rw [map_smul, fx, smul_zero]

theorem stamp_mem (x : Free (A.Tube k)) :
    x ∈ A.Stamp k ↔ aug x = 0 ∧ FlatFaces x := Iff.rfl

theorem OK.stamp {F} (hf : A.OK B F) (x : A.Stamp k) :
    Free.map (hf.on k).obj x.val ∈ B.Stamp k := by
  refine ⟨by rw [aug_map, x.property.1], ?_⟩
  cases k
  · trivial
  · intro i a
    rw [Free.map_map]
    change Free.map ((hf.on _).obj ∘ (A.face i a).obj) _ = _
    rw [← Free.map_map, x.property.2, map_zero]


def OK.post {F} (hf : A.OK B F) : A.Stamp k →ₗ[ℚ] B.Stamp k :=
  (Free.map _).restrict (fun {x} hx => hf.stamp ⟨x,hx⟩)

@[simp] theorem OK.post_val {F} (hf : A.OK B F) (x : A.Stamp k) :
    (hf.post x).val = Free.map (hf.on k).obj x.val := rfl

def tracePoint : Free C →ₗ[ℚ] Row C :=
  Free.map fun X => ⟨0, (Functor.const _).obj X⟩

@[simp] theorem tp_dot (X : C) : tracePoint (dot X) = point X := Free.map_dot ..
@[simp] theorem tp_aug (x : Free C) : aug (tracePoint x) = aug x := aug_map ..
@[simp] theorem tp_bd (x : Free C) : bd (tracePoint x) = 0 := by
  induction x using Free.ind <;> simp_all

@[simp] theorem tp_cure (x : Free C) : cure (tracePoint x) = tracePoint x := by
  induction x using Free.ind <;> simp_all

theorem tp_at (x : Free C) : At 0 (tracePoint x) := by
  induction x using Free.ind with
  | atom => rw [tp_dot]; exact at_point _
  | zero => simp
  | add x y h g => rw [map_add]; exact h.add g
  | smul c x h => rw [map_smul]; exact h.smul c

theorem tp_push (F : C ⥤ D) (x) :
    push F (tracePoint x) = tracePoint (Free.map F.obj x) := by
  induction x using Free.ind <;> simp_all

theorem tp_inj : Function.Injective (tracePoint (C := C)) :=
  Free.inj (fun _ _ e => congrArg (fun t => t.p.obj 0) e)

theorem tp_face (x : A.Stamp (k+1)) (i a) :
    push (A.face i a) (tracePoint x.val) = 0 := by rw [tp_push, x.property.2, map_zero]

theorem stamp_lap (x : A.Stamp k) : strip k (tracePoint x.val) ∈ A.lap k := by
  rw [mem_lap]; constructor
  · apply tone_strip; rw [sub_self]
    refine ⟨tp_at _, by simp [Cured,x.property.1], ?_⟩
    cases k
    · trivial
    · exact fun i a _ => tp_face x i a
  · cases k
    · simp [δ_strip_zero]
    · simp [δ_strip_succ, cut_apply, tp_face]

/-- Realization of stamps in K. -/
def stamp (A : Aces C) {k} : A.Stamp k →ₗ[ℚ] A.K k :=
  ink.comp (((strip _).comp tracePoint).restrict (fun {x} hx => stamp_lap ⟨x,hx⟩))

theorem stamp_eq (x : A.Stamp k) : A.stamp x = ink ⟨_,stamp_lap x⟩ := rfl

theorem OK.map_stamp {F} (hf : A.OK B F) (x : A.Stamp k) :
    hf.map (A.stamp x) = B.stamp (hf.post x) := by
  rw [stamp_eq, stamp_eq, OK.map_ink]; simp [draft_strip, tp_push]

def stick (s : Split m n k) :
    Free (A.Tube m) →ₗ[ℚ] Free (B.Tube n) →ₗ[ℚ] Free ((A.duo B).Tube k) :=
  Free.lift fun X => Free.lift fun Y => dot ((loom A B s).obj (X,Y))

@[simp] theorem stick_dot (s : Split m n k) (X : A.Tube m) (Y : B.Tube n) :
    stick s (dot X) (dot Y) = dot ((loom A B s).obj (X,Y)) := by simp [stick]

theorem tp_stick (s : Split m n k) (x : Free (A.Tube m)) (y : Free (B.Tube n)) :
    tracePoint (stick s x y) = weave s (tracePoint x) (tracePoint y) := by
  induction x using Free.ind with
  | atom X =>
    induction y using Free.ind with
    | atom Y => simp [weave_apply, point_cross]
    | _ => simp_all
  | _ => simp_all

theorem stick_stamp (s : Split m n k) (x : A.Stamp m) (y : B.Stamp n) :
    stick s x.val y.val ∈ (A.duo B).Stamp k := by
  constructor
  · rw [← tp_aug, tp_stick, weave_apply, aug_push, aug_cross, tp_aug, x.property.1, zero_mul]
  cases k
  · trivial
  intro i a; apply tp_inj
  rw [map_zero, ← tp_push, tp_stick]
  rcases s.either i with ⟨i,rfl⟩|⟨i,rfl⟩
  · cases m
    · exact Fin.elim0 i
    · simp [weave_l, tp_face]
  · cases n
    · exact Fin.elim0 i
    · simp [weave_r, tp_face]

def paste (s : Split m n k) : A.Stamp m →ₗ[ℚ] B.Stamp n →ₗ[ℚ] (A.duo B).Stamp k :=
  restrictPair (stick s) _ _ _ (fun x hx y hy => stick_stamp s ⟨x,hx⟩ ⟨y,hy⟩)

@[simp] theorem paste_val (s : Split m n k) (x : A.Stamp m) (y : B.Stamp n) :
    (paste s x y).val = stick s x.val y.val := rfl

theorem splitDegree (s : Split m n k) : (m:ℤ)+n=k := by rw [← s.eqn, Nat.cast_add]

theorem knot_stamp (s : Split m n k) (x : A.Stamp m) (y : B.Stamp n) :
    knot (splitDegree s) (A.stamp x) (B.stamp y) = (A.duo B).stamp (paste s x y) := by
  rw [stamp_eq, stamp_eq, knot_ink, stamp_eq]
  simp [cloth_strip _ s, hem, tp_stick]

theorem OK.tex_stamp {F} (hf : (A.duo B).OK S F) (s : Split m n k) (x y) :
    hf.tex (splitDegree s) (A.stamp x) (B.stamp y) =
    S.stamp (hf.post (paste s x y)) := by
  rw [OK.tex_apply, knot_stamp, hf.map_stamp]

end BSD.P6.PathMark.Aces
end
end

/-!
# Degree-one stamp identifications

Take two short sequences with the same second arrow. If the first arrows are
an automorphism and the identity, respectively, their difference represents
the automorphism loop by `stamp_step`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}

def once : Tri 1 ⥤ Peg :=
  Monotone.functor (f := fun x => x.c 0) (by intro x y h; exact h 0)

/-- Build a 1-cube from a short. -/
def bars {v : Peg ⥤ C} (h : A.Trail v) : A.Tube 1 where
  val := once ⋙ v
  sharp := by
    intro i f hf
    have e : f ⋙ once = 𝟭 _ := by
      have e (x) : (f.obj x).c 0 = x := by
        rw [← Subsingleton.elim i 0]; exact hf.here x
      exact CategoryTheory.Functor.ext e (fun _ _ _ => rfl)
    rw [← Functor.assoc, e]; exact h

variable {X Y Z : C}

def bar (A : Aces C) (i : X ⟶ Y) (p : Y ⟶ Z) (h : A.short i p) : A.Tube 1 :=
  bars (v := Peg.walk i p) h

theorem on_bar {F} (hf : A.OK B F) (i : X ⟶ Y) (p : Y ⟶ Z) (h) :
    (hf.on 1).obj (A.bar i p h) = B.bar (F.map i) (F.map p) (hf h) :=
  Tube.ext (congrArg (fun v => once ⋙ v) (Peg.walk_comp F i p))

theorem face_bar (i : X ⟶ Y) (p : Y ⟶ Z) (h a) :
    (A.face 0 a).obj (A.bar i p h) = A.bare.obj (Peg.choose X Y Z a) :=
  Tube.ext (tri0ext rfl)


/-- Stamp for changing first arrow of a short from identity to a given map. -/
def step (A : Aces C) (i : X ⟶ X) (p : X ⟶ Z) (h : A.short i p)
    (h' : A.short (𝟙 X) p) : A.Stamp 1 :=
  ⟨dot (A.bar i p h) - dot (A.bar (𝟙 X) p h'), by
    constructor
    · simp
    · intro j a; rw [show j = 0 from @Subsingleton.elim (Fin 1) _ _ _]; simp [face_bar]⟩

def barsIso {v w : Peg ⥤ C} (e : v ≅ w) (hv : A.Trail v) (hw : A.Trail w) :
    bars hv ≅ bars hw :=
  let j := ((Functor.whiskeringLeft ..).obj once).mapIso e
  ⟨j.hom,j.inv,j.hom_inv_id,j.inv_hom_id⟩

section
variable (i : X ≅ X) (p : X ⟶ Z) (hp : i.hom ≫ p = p)

def claw : (a : Peg) →
    ((Peg.walk (𝟙 X) p).obj a ≅ (Peg.walk i.hom p).obj a)
  | L => Iso.refl X
  | M => i
  | R => Iso.refl Z

include hp

def shiftIso : Peg.walk (𝟙 X) p ≅ Peg.walk i.hom p :=
  NatIso.ofComponents (claw i p) (by
    intro a b f; cases f using Peg.paths
    · simp
    · rfl
    · change p ≫ 𝟙 _ = i.hom ≫ p; rw [hp, Category.comp_id]
    · change (𝟙 _ ≫ p) ≫ 𝟙 _ = 𝟙 _ ≫ i.hom ≫ p; simp [hp])

variable (h : A.short i.hom p) (h' : A.short (𝟙 X) p)

def shiftPath : A.bar (𝟙 X) p h' ≅ A.bar i.hom p h :=
  barsIso (shiftIso i p hp) h' h

def stepPath : Row (A.Tube 1) :=
  edge (shiftPath i p hp h h') - edge (.refl (A.bar (𝟙 X) p h'))

theorem stepPath_face (a) :
    push (A.face 0 a) (stepPath i p hp h h') =
    push A.bare (edge (claw i p a) - edge (.refl (Peg.choose X X Z a))) := by
  let x := stepPath i p hp h h'
  have e : push (A.face 0 a ⋙ A.peel) x = edge (claw i p a) - edge (.refl (Peg.choose X X Z a)) := by
    simp only [x, stepPath, map_sub, push_edge]
    rfl
  rw [← e, push_push, Functor.assoc, peel_bare]
  rfl

theorem nice_stepPath : Nice 1 (stepPath i p hp h h') := by
  refine ⟨(at_edge _).sub (at_edge _), cured_edge_sub .., ?_⟩
  intro j a ha
  rw [show j = 0 from @Subsingleton.elim (Fin 1) _ _ _, stepPath_face]
  cases a
  · exact (by change push _ (edge (.refl X) - edge (.refl X)) = _; simp)
  · contradiction
  · exact (by change push _ (edge (.refl Z) - edge (.refl Z)) = _; simp)

theorem bd_stepPath : bd (stepPath i p hp h h') =
    tracePoint (A.step i.hom p h h').val := by simp [stepPath, step]

/-- Step of an endomorphism iso with unchanged composite realizes its loop. -/
theorem stamp_step :
    A.stamp (A.step i.hom p h h') = A.loop i := by
  let x : Cy C 1 :=
    ⟨edge i - edge (.refl X), mem_cy.mpr ⟨(at_edge _).sub (at_edge _), by simp⟩⟩
  have z : Cured x.val := cured_edge_sub ..
  symm
  change A.red ⟨mark x,light_mark x z⟩ = _
  rw [red_mark _ _ z, stamp_eq]
  apply (ink_eq (d := 1) ..).mpr
  refine ⟨strip 1 (stepPath i p hp h h'), tone_strip ?_, ?_⟩
  · simp; exact nice_stepPath ..
  · rw [δ_strip_succ (k := 0), bd_stepPath, cut_apply, Fin.sum_univ_succ]
    rw [stepPath_face, sgn_succ, sgn_zero]
    rw [neg_smul, one_smul]
    simp only [Fin.val_zero, sgn_zero, one_smul, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    exact (sub_eq_neg_add _ _).symm

end
end BSD.P6.PathMark.Aces
end
end

end OAI.NumberTheory.BirchSwinnertonDyer
