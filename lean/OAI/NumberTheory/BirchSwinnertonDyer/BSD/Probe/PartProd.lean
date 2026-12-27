module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Part.PartOps

/-!
# Product subsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Probe

universe u v

/-- Intersection of covering sieves. -/
class LocChoice (P : Probe.{u}) (ι : Type v) : Prop where
  all {U : P.C} (p : ι → {V : P.C} → (V ⟶ U) → Prop)
      (h : ∀ i, Loc (p i)) : Loc (fun f => ∀ i, p i f)

theorem Loc.all {P : Probe.{u}} {ι : Type v} [LocChoice P ι] {U : P.C}
    {p : ι → {V : P.C} → (V ⟶ U) → Prop}
    (h : ∀ i, Loc (p i)) : Loc (fun f => ∀ i, p i f) :=
  LocChoice.all p h

instance {P : Probe.{u}} {ι : Type v} [Finite ι] : LocChoice P ι where
  all {U} p h := by
    classical
    have := Fintype.ofFinite ι
    suffices ∀ s : Finset ι, Loc (fun f => ∀ i ∈ s, p i f) by simpa using this Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => apply Loc.pure; simp
    | @insert i s hi ih =>
      simpa only [Finset.forall_mem_insert] using (h i).and ih

namespace RAb.Part

section bin

variable {P : Probe.{u}} {X Y X' Y' : P.RAb} {U : P.C}

/-- Product of two subsets. -/
def prod (A : X.Part) (B : Y.Part) : (X.prod Y).Part :=
  A.preimage (fst _ _) ⊓ B.preimage (snd _ _)

@[simp] theorem prod_apply (A : X.Part) (B : Y.Part) (z : X.prod Y U) :
    A.prod B z ↔ A z.1 ∧ B z.2 := .rfl

@[simp] theorem top_prod_top : (⊤ : X.Part).prod (⊤ : Y.Part) = ⊤ := by
  ext; simp

@[simp] theorem bot_prod_bot : (⊥ : X.Part).prod (⊥ : Y.Part) = ⊥ := by
  ext; simp; rw [Prod.ext_iff]; rfl

@[simp] theorem zero_prod_zero : (0 : X.Part).prod (0 : Y.Part) = 0 := bot_prod_bot

@[simp] theorem image_fst (A : X.Part) (B : Y.Part) :
    (A.prod B).image (fst X Y) = A :=
  le_antisymm (image_le_iff.mpr fun _ _ h => h.1) fun _ x hx =>
    mem_image (A := A.prod B) (x := (x,0)) _ ⟨hx,B.zero⟩

@[simp] theorem image_snd (A : X.Part) (B : Y.Part) :
    (A.prod B).image (snd X Y) = B :=
  le_antisymm (image_le_iff.mpr fun _ _ h => h.2) fun _ y hy =>
    mem_image (A := A.prod B) (x := (0,y)) _ ⟨A.zero,hy⟩

@[gcongr] theorem prod_mono {A A' : X.Part} {B B' : Y.Part}
    (a : A ≤ A') (b : B ≤ B') :
    A.prod B ≤ A'.prod B' := fun _ _ h => ⟨a h.1,b h.2⟩

@[simp] theorem prod_le_prod {A A' : X.Part} {B B' : Y.Part} :
    A.prod B ≤ A'.prod B' ↔ A ≤ A' ∧ B ≤ B' :=
  ⟨fun h => ⟨by simpa using image_mono (fst _ _) h, by simpa using image_mono (snd _ _) h⟩,
    fun h => prod_mono h.1 h.2⟩

theorem le_prod_iff {A : X.Part} {B : Y.Part} {C : (X.prod Y).Part} :
    C ≤ A.prod B ↔ C.image (fst _ _) ≤ A ∧ C.image (snd _ _) ≤ B := by
  rw [prod, le_inf_iff, image_le_iff_le_preimage, image_le_iff_le_preimage]

theorem neg_prod (A : X.Part) (B : Y.Part) :
    -(A.prod B) = (-A).prod (-B) := rfl

theorem prod_add_prod (A A' : X.Part) (B B' : Y.Part) :
    A.prod B + A'.prod B' = (A + A').prod (B + B') := by
  apply le_antisymm
  · exact add_le_iff.mpr fun _ _ _ h h' => ⟨mem_add h.1 h'.1, mem_add h.2 h'.2⟩
  · intro U z h
    rw [prod_apply, add_apply, add_apply] at h
    rw [add_apply]
    apply (h.1.and h.2).mono

    rintro V f ⟨⟨x,x',a,a',hx⟩,⟨y,y',b,b',hy⟩⟩
    exact ⟨(x,y),(x',y'),⟨a,b⟩,⟨a',b'⟩,Prod.ext hx hy⟩

theorem prod_sub_prod (A A' : X.Part) (B B' : Y.Part) :
    A.prod B - A'.prod B' = (A - A').prod (B - B') :=
  prod_add_prod A (-A') B (-B')

theorem image_prodMap (A : X.Part) (B : Y.Part) (f : X ⟶ X') (g : Y ⟶ Y') :
    (A.prod B).image (prodMap f g) = (A.image f).prod (B.image g) := by
  apply le_antisymm
  · exact image_le_iff.mpr fun _ _ h => ⟨mem_image f h.1, mem_image g h.2⟩
  · intro U z h
    rw [prod_apply, image_apply, image_apply] at h
    rw [image_apply]
    apply (h.1.and h.2).mono
    rintro V a ⟨⟨x,hx,e⟩,⟨y,hy,e'⟩⟩
    exact ⟨(x,y),⟨hx,hy⟩,Prod.ext e e'⟩

theorem preimage_prodMap (A : X'.Part) (B : Y'.Part) (f : X ⟶ X') (g : Y ⟶ Y') :
    (A.prod B).preimage (prodMap f g) = (A.preimage f).prod (B.preimage g) := rfl

theorem image_add_prod (A B : X.Part) :
    (A.prod B).image (fst X X + snd X X) = A + B := by
  apply le_antisymm
  · exact image_le_iff.mpr fun _ _ h => mem_add h.1 h.2
  · exact add_le_iff.mpr fun _ x y a b =>
      mem_image (x := (x,y)) (A := A.prod B) _ ⟨a,b⟩

end bin

section Pi

variable {P : Probe.{max u v}} {ι : Type v} {X Y : ι → P.RAb} {U : P.C}

def pi (A : ∀ i, (X i).Part) : (RAb.pi X).Part :=
  ⨅ i, (A i).preimage (proj X i)

@[simp] theorem pi_apply (A : ∀ i, (X i).Part) (x : RAb.pi X U) :
    pi A x ↔ ∀ i, A i (x i) := by simp [pi]

@[simp] theorem pi_top : pi (fun i => (⊤ : (X i).Part)) = ⊤ := by ext; simp
@[simp] theorem pi_bot : pi (fun i => (⊥ : (X i).Part)) = ⊥ := by
  ext; simp; rw [funext_iff]; rfl
@[simp] theorem pi_zero : pi (fun i => (0 : (X i).Part)) = 0 := pi_bot

@[gcongr] theorem pi_mono {A B : ∀ i, (X i).Part} (h : ∀ i, A i ≤ B i) :
    pi A ≤ pi B :=
  iInf_mono fun i => preimage_mono _ (h i)


@[simp] theorem image_proj (A : ∀ i, (X i).Part) (i : ι) :
    (pi A).image (proj X i) = A i := by
  classical
  apply le_antisymm
  · exact image_le_iff.mpr fun _ _ h => (pi_apply ..).mp h i
  · intro U x hx
    have hy : pi A (U := U) (Pi.single i x) := by
      rw [pi_apply]
      intro j
      obtain rfl | h := eq_or_ne j i
      · simpa
      · simp [Pi.single_eq_of_ne h]
    simpa using mem_image (proj X i) hy

@[simp] theorem pi_le_pi {A B : ∀ i, (X i).Part} :
    pi A ≤ pi B ↔ ∀ i, A i ≤ B i :=
  ⟨fun h i => by simpa using image_mono (proj X i) h, pi_mono⟩

theorem le_pi_iff {A : ∀ i, (X i).Part} {B : (RAb.pi X).Part} :
    B ≤ pi A ↔ ∀ i, B.image (proj X i) ≤ A i := by
  simp only [pi, le_iInf_iff, image_le_iff_le_preimage]

theorem neg_pi (A : ∀ i, (X i).Part) :
    -(pi A) = pi (fun i => -A i) := by ext; simp

theorem pi_add_pi_le (A B : ∀ i, (X i).Part) :
    pi A + pi B ≤ pi (fun i => A i + B i) := by
  rw [le_pi_iff]; simp [image_add]

theorem image_piMap_le (A : ∀ i, (X i).Part) (f : ∀ i, X i ⟶ Y i) :
    (pi A).image (piMap f) ≤ pi (fun i => (A i).image (f i)) :=
  image_le_iff.mpr fun _ _ h => (pi_apply ..).mpr fun i =>
    mem_image (f i) ((pi_apply ..).mp h i)

theorem preimage_piMap (B : ∀ i, (Y i).Part) (f : ∀ i, X i ⟶ Y i) :
    (pi B).preimage (piMap f) = pi (fun i => (B i).preimage (f i)) := by ext; simp

variable [LocChoice P ι]

theorem pi_add_pi (A B : ∀ i, (X i).Part) :
    pi A + pi B = pi (fun i => A i + B i) := by
  refine le_antisymm (pi_add_pi_le ..) ?_
  intro U z h
  simp only [pi_apply, add_apply] at h ⊢
  apply (Loc.all h).mono
  intro V a h
  choose x y hx hy eq using h
  exact ⟨x,y,hx,hy,funext eq⟩

theorem pi_sub_pi (A B : ∀ i, (X i).Part) :
    pi A - pi B = pi (fun i => A i - B i) := by
  simp only [sub_eq_add_neg, neg_pi, pi_add_pi]

theorem image_piMap (A : ∀ i, (X i).Part) (f : ∀ i, X i ⟶ Y i) :
    (pi A).image (piMap f) = pi (fun i => (A i).image (f i)) := by
  refine le_antisymm (image_piMap_le ..) ?_
  intro U y h
  simp only [pi_apply,image_apply] at h ⊢
  apply (Loc.all h).mono
  intro V a h
  choose x hx eq using h
  exact ⟨x,hx,funext eq⟩

end Pi

end RAb.Part
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
