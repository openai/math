module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Grade

/-!
# Maps on forms
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R A S B : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  {f : R →+* A} {g : S →+* B}

def Allows (f : R →+* A) (g : S →+* B) (i : A →+* B) : Prop :=
  ∀ r, D g (i (f r)) = 0

lemma Allows.of_comm (σ : R →+* S) (i : A →+* B) (h : ∀ r, i (f r) = g (σ r)) :
    Allows f g i := fun r => by rw [h, D_const]

lemma Allows.id (f : R →+* A) : Allows f f (RingHom.id _) := D_const f

def mapAdd (i : A →+* B) (h : Allows f g i) : Forms f →+ Forms g :=
  lift f (fun a l => sym g (i a) (l.map i)) (by
    constructor
    · intros; rw [map_add, (good g).add]
    · intros; simp only [List.map_append, List.map_cons, map_add]; apply (good g).sum
    · intros; simp only [List.map_append, List.map_cons, map_mul]; apply (good g).prod
    · intro a l b r
      simp only [List.map_append, List.map_cons]
      have := sym_mul_sym g (i a) (l.map i) 1 (i (f b)::r.map i)
      rw [mul_one] at this
      rw [← this, ← D_sym, h, zero_mul, mul_zero]
    · intros; simp only [List.map_append, List.map_cons]; apply (good g).alt)

variable (i : A →+* B) (h : Allows f g i)

def map (i : A →+* B) (h : Allows f g i) : Forms f →+* Forms g where
  __ := mapAdd i h
  map_one' := by
    change mapAdd i h 1 = _
    simp [← sym_one_nil, mapAdd]
  map_mul' x y := by
    change mapAdd i h (x*y) = mapAdd i h x * mapAdd i h y
    induction x using induction with
    | sym a l =>
      induction y using induction with
      | sym => simp [mapAdd, sym_mul_sym]
      | add _ _ ih jh => rw [mul_add, map_add, map_add, mul_add, ih, jh]
    | add _ _ ih jh => rw [add_mul, map_add, map_add, add_mul, ih, jh]

lemma map_sym (a : A) (l : List A) :
    map i h (sym f a l) = sym g (i a) (l.map i) := by
  change mapAdd i h (sym f a l) = _
  rw [mapAdd, lift_sym]

lemma map_C (a : A) : map i h (C f a) = C g (i a) := map_sym i h a []

lemma map_form_smul (a : A) (x : Forms f) : map i h (a • x) = i a • map i h x := by
  rw [← C_mul, map_mul, map_C, C_mul]

lemma map_d (x : Forms f) : map i h (d f x) = d g (map i h x) := by
  induction x using induction with
  | sym => simp [d_sym, map_sym]
  | add _ _ ih jh => rw [map_add, map_add, map_add, map_add, ih, jh]

lemma map_D (a : A) : map i h (D f a) = D g (i a) := by
  rw [← d_C, map_d, map_C, d_C]

lemma map_mem {n : ℕ} {x : Forms f} (hx : x ∈ grade f n) : map i h x ∈ grade g n := by
  induction x, hx using grade_induction with
  | sym _ _ h' =>
    rw [map_sym]
    exact sym_mem _ _ _ (by simpa using h')
  | add _ _ _ _ ih jh => rw [map_add]; exact (grade g _).add_mem ih jh

lemma map_id (f : R →+* A) (x : Forms f) : map _ (.id f) x = x := by
  induction x using induction with
  | sym => simp [map_sym]
  | add _ _ ih jh => rw [map_add, ih, jh]

variable {T E : Type} [CommRing T] [CommRing E] {k : T →+* E}

lemma Allows.comp {i : A →+* B} {j : B →+* E}
    (hj : Allows g k j) (hi : Allows f g i) :
    Allows f k (j.comp i) :=
  fun r => (map_D j hj _).symm.trans (by rw [hi, map_zero])

lemma map_comp (j : B →+* E) (hj : Allows g k j) (x : Forms f) :
    map (j.comp i) (hj.comp h) x = map j hj (map i h x) := by
  induction x using induction with
  | sym => simp [map_sym]
  | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
