module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum

/-!
# Binary sum data with a fixed point

Same data as `BinSum A B` but `pt` required to be a given object `T`.

Use `s.fst`, `s.inl`, etc. as normal forms; for constructors use e.g.
`s.bin.desc`, where `s.bin` is the corresponding `BinSum`. Simp rules
adapted to this usage. When a simp lemma fails to fire due to a mismatch
between `s.bin.pt` and `T`, use explicit `rw` instead.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD

noncomputable section

variable {C : Type*} [Category C] [Preadditive C]

structure SumFrame (A B T : C) where
  fst : T ⟶ A
  snd : T ⟶ B
  inl : A ⟶ T
  inr : B ⟶ T
  inl_fst : inl ≫ fst = 𝟙 _
  inl_snd : inl ≫ snd = 0
  inr_fst : inr ≫ fst = 0
  inr_snd : inr ≫ snd = 𝟙 _
  total : fst ≫ inl + snd ≫ inr = 𝟙 _

variable {A B T : C} (s : SumFrame A B T)

/-- Regard as a `BinSum`. Its `pt` reduces to `T`, its `inl` etc. to
`s.inl` etc. -/
abbrev SumFrame.bin : BinSum A B := { s with pt := T }

@[simps]
def BinSum.fixed (u : BinSum A B) : SumFrame A B u.pt := { u with }

@[simp] lemma BinSum.fixed_bin (u : BinSum A B) : u.fixed.bin = u := rfl

namespace SumFrame

@[simp] lemma bin_fixed : s.bin.fixed = s := rfl

attribute [reassoc (attr := simp)] inl_fst inl_snd inr_fst inr_snd
attribute [simp] total

variable {X Y : C}

lemma hom_ext {f g : X ⟶ T}
    (hf : f ≫ s.fst = g ≫ s.fst) (hs : f ≫ s.snd = g ≫ s.snd) : f = g :=
  s.bin.hom_ext hf hs

lemma hom_ext' {f g : T ⟶ X}
    (hl : s.inl ≫ f = s.inl ≫ g) (hr : s.inr ≫ f = s.inr ≫ g) : f = g :=
  s.bin.hom_ext' hl hr

/-! Simp rules along the sum legs. -/

@[reassoc (attr := simp)]
lemma lift_fst (f : X ⟶ A) (g : X ⟶ B) :
    s.bin.lift f g ≫ s.fst = f := s.bin.lift_fst ..

@[reassoc (attr := simp)]
lemma lift_snd (f : X ⟶ A) (g : X ⟶ B) :
    s.bin.lift f g ≫ s.snd = g := s.bin.lift_snd ..

@[reassoc (attr := simp)]
lemma inl_desc (f : A ⟶ X) (g : B ⟶ X) :
    s.inl ≫ s.bin.desc f g = f := s.bin.inl_desc ..

@[reassoc (attr := simp)]
lemma inr_desc (f : A ⟶ X) (g : B ⟶ X) :
    s.inr ≫ s.bin.desc f g = g := s.bin.inr_desc ..

@[simp]
lemma lift_fst_snd (f : X ⟶ T) : s.bin.lift (f ≫ s.fst) (f ≫ s.snd) = f :=
  s.bin.lift_fst_snd f

@[simp]
lemma desc_inl_inr (f : T ⟶ X) : s.bin.desc (s.inl ≫ f) (s.inr ≫ f) = f :=
  s.bin.desc_inl_inr f

@[simp]
lemma lift_id : s.bin.lift s.fst s.snd = 𝟙 T := s.total

@[simp]
lemma desc_id : s.bin.desc s.inl s.inr = 𝟙 T := s.total

section

variable (t : BinSum X Y)

@[reassoc (attr := simp)]
lemma inl_mat (a : A ⟶ X) (b : B ⟶ X) (c : A ⟶ Y) (d : B ⟶ Y) :
    s.inl ≫ s.bin.mat t a b c d = t.lift a c := s.bin.inl_mat ..

@[reassoc (attr := simp)]
lemma inr_mat (a : A ⟶ X) (b : B ⟶ X) (c : A ⟶ Y) (d : B ⟶ Y) :
    s.inr ≫ s.bin.mat t a b c d = t.lift b d := s.bin.inr_mat ..

@[reassoc (attr := simp)]
lemma mat_fst (a : X ⟶ A) (b : Y ⟶ A) (c : X ⟶ B) (d : Y ⟶ B) :
    t.mat s.bin a b c d ≫ s.fst = t.desc a b :=
  t.mat_fst s.bin ..

@[reassoc (attr := simp)]
lemma mat_snd (a : X ⟶ A) (b : Y ⟶ A) (c : X ⟶ B) (d : Y ⟶ B) :
    t.mat s.bin a b c d ≫ s.snd = t.desc c d :=
  t.mat_snd s.bin ..

@[reassoc (attr := simp)]
lemma inl_map (f : A ⟶ X) (g : B ⟶ Y) :
    s.inl ≫ s.bin.map t f g = f ≫ t.inl := s.bin.inl_map ..

@[reassoc (attr := simp)]
lemma inr_map (f : A ⟶ X) (g : B ⟶ Y) :
    s.inr ≫ s.bin.map t f g = g ≫ t.inr := s.bin.inr_map ..

@[reassoc (attr := simp)]
lemma map_fst (f : X ⟶ A) (g : Y ⟶ B) :
    t.map s.bin f g ≫ s.fst = t.fst ≫ f := t.map_fst s.bin ..

@[reassoc (attr := simp)]
lemma map_snd (f : X ⟶ A) (g : Y ⟶ B) :
    t.map s.bin f g ≫ s.snd = t.snd ≫ g := t.map_snd s.bin ..

end

/-! Some operations. Use the projection lemmas explicitly (not simp) so that
one can work abstractly w.r.t. the resulting frames. -/

@[simps -isSimp]
def swap : SumFrame B A T where
  fst := s.snd
  snd := s.fst
  inl := s.inr
  inr := s.inl
  inl_fst := s.inr_snd
  inl_snd := s.inr_fst
  inr_fst := s.inl_snd
  inr_snd := s.inl_fst
  total := by rw [add_comm]; exact s.total

@[simps -isSimp]
def image {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    SumFrame (F.obj A) (F.obj B) (F.obj T) where
  fst := F.map s.fst
  snd := F.map s.snd
  inl := F.map s.inl
  inr := F.map s.inr
  inl_fst := by rw [← F.map_comp, inl_fst, F.map_id]
  inl_snd := by rw [← F.map_comp, inl_snd, F.map_zero]
  inr_fst := by rw [← F.map_comp, inr_fst, F.map_zero]
  inr_snd := by rw [← F.map_comp, inr_snd, F.map_id]
  total := by rw [← F.map_comp, ← F.map_comp, ← F.map_add, total, F.map_id]

lemma image_bin {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    (s.image F).bin = s.bin.image F := rfl

@[simps -isSimp]
def zeroRight (A : C) (h : IsZero B) : SumFrame A B A where
  fst := 𝟙 _
  snd := 0
  inl := 𝟙 _
  inr := 0
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := h.eq_of_tgt _ _
  total := by simp

@[simps -isSimp]
def changePt (i : T ≅ X) : SumFrame A B X where
  fst := i.inv ≫ s.fst
  snd := i.inv ≫ s.snd
  inl := s.inl ≫ i.hom
  inr := s.inr ≫ i.hom
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := (s.bin.changePt i).total

/-- Shear in the second column. -/
@[simps -isSimp]
def shear (u : B ⟶ A) : SumFrame A B T where
  fst := s.fst - s.snd ≫ u
  snd := s.snd
  inl := s.inl
  inr := s.inr + u ≫ s.inl
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := by apply s.hom_ext <;> simp

section

variable {Z : C} (l : SumFrame X Y A) (r : SumFrame Y B Z)

/-- Reassociate `(X + Y) + B` to `X + (Y + B)`. -/
@[simps -isSimp]
def assoc : SumFrame X Z T where
  fst := s.fst ≫ l.fst
  snd := r.bin.lift (s.fst ≫ l.snd) s.snd
  inl := l.inl ≫ s.inl
  inr := r.bin.desc (l.inr ≫ s.inl) s.inr
  inl_fst := by simp
  inl_snd := by apply r.hom_ext <;> simp
  inr_fst := by apply r.hom_ext' <;> simp
  inr_snd := by apply r.hom_ext <;> apply r.hom_ext' <;> simp
  total := by
    apply s.hom_ext
    · apply l.hom_ext <;> simp
    · simp

end

section

variable {X' Y' X'' Y'' : C} (l : SumFrame X Y A) (r : SumFrame X' Y' B)
  (u : SumFrame X X' X'') (v : SumFrame Y Y' Y'')

/-- Reframe `(X + Y) + (X' + Y')` as `(X + X') + (Y + Y')`. -/
@[simps -isSimp]
def interchange : SumFrame X'' Y'' T where
  fst := s.bin.map u.bin l.fst r.fst
  snd := s.bin.map v.bin l.snd r.snd
  inl := u.bin.map s.bin l.inl r.inl
  inr := v.bin.map s.bin l.inr r.inr
  inl_fst := by simp [BinSum.map_map]
  inl_snd := by simp [BinSum.map_map]
  inr_fst := by simp [BinSum.map_map]
  inr_snd := by simp [BinSum.map_map]
  total := by rw [BinSum.map_map, BinSum.map_map, ← BinSum.map_add, total, total, BinSum.map_id]

end

lemma ext {s t : SumFrame A B T} (hf : s.fst = t.fst) (hs : s.snd = t.snd) :
    s = t := by
  have hl : s.inl = t.inl := t.hom_ext
    (by rw [inl_fst, ← hf, inl_fst]) (by rw [inl_snd, ← hs, inl_snd])
  have hr : s.inr = t.inr := t.hom_ext
    (by rw [inr_fst, ← hf, inr_fst]) (by rw [inr_snd, ← hs, inr_snd])
  cases s; cases t; congr

lemma ext' {s t : SumFrame A B T} (hl : s.inl = t.inl) (hr : s.inr = t.inr) :
    s = t := by
  apply ext
  · exact t.hom_ext' (by rw [inl_fst, ← hl, inl_fst]) (by rw [inr_fst, ← hr, inr_fst])
  · exact t.hom_ext' (by rw [inl_snd, ← hl, inl_snd]) (by rw [inr_snd, ← hr, inr_snd])

lemma fst_inl (h : IsZero B) : s.fst ≫ s.inl = 𝟙 _ :=
  s.hom_ext (by simp) (h.eq_of_tgt ..)

lemma snd_inr (h : IsZero A) : s.snd ≫ s.inr = 𝟙 _ := s.swap.fst_inl h

lemma isIso_fst (h : IsZero B) : IsIso s.fst := ⟨s.inl, s.fst_inl h, s.inl_fst⟩

lemma isIso_inl (h : IsZero B) : IsIso s.inl := ⟨s.fst, s.inl_fst, s.fst_inl h⟩

lemma isIso_snd (h : IsZero A) : IsIso s.snd := s.swap.isIso_fst h

lemma isIso_inr (h : IsZero A) : IsIso s.inr := s.swap.isIso_inl h

instance : IsSplitMono s.inl := ⟨⟨s.fst, s.inl_fst⟩⟩
instance : IsSplitMono s.inr := ⟨⟨s.snd, s.inr_snd⟩⟩
instance : IsSplitEpi s.fst := ⟨⟨s.inl, s.inl_fst⟩⟩
instance : IsSplitEpi s.snd := ⟨⟨s.inr, s.inr_snd⟩⟩

end SumFrame

end

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
