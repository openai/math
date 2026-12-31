module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

@[expose] public section

noncomputable section

open Function

/-!
# Subcomplexes and quotients
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

/-- Subcomplex. -/
@[ext] structure Sub (X : DC R) where
  space : Submodule R X
  d_mem : ∀ {x}, x ∈ space → X.d x ∈ space
  p_mem : ∀ i {x}, x ∈ space → X.p i x ∈ space

variable {X Y Z : DC R}

namespace Sub

def cxData (A : DC.Sub X) : DCData (X.ob.sub A.space) where
  d := X.d.restrict (fun _ ↦ A.d_mem)
  p i := (X.p i).restrict (fun _ ↦ A.p_mem i)
  dd _ := Subtype.ext (X.dd _)
  pp i j x := by
    split_ifs with h <;> exact Subtype.ext (by simpa only [h, ite_true, ite_false] using! X.pp i j x)
  dp i _ := Subtype.ext (X.dp i _)

abbrev cx (A : DC.Sub X) : DC R :=
  ⟨X.ob.sub A.space, cxData A⟩

@[simp] theorem cx_d (A : DC.Sub X) (x : A.space) : (A.cx.d x).1 = X.d x := rfl
@[simp] theorem cx_p (A : DC.Sub X) (i : ℤ) (x : A.space) : (A.cx.p i x).1 = X.p i x := rfl

def incl (A : DC.Sub X) : A.cx ⟶d X :=
  ⟨A.space.subtype, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem incl_f (A : DC.Sub X) : A.incl.f = A.space.subtype := rfl

def quotData (A : DC.Sub X) : DCData (X.ob.quot A.space) where
  d := A.space.mapQ _ X.d (fun _ ↦ A.d_mem)
  p i := A.space.mapQ _ (X.p i) (fun _ ↦ A.p_mem i)
  dd x := by
    obtain ⟨x, rfl⟩ := A.space.mkQ_surjective x
    change A.space.mkQ (X.d (X.d x)) = _
    rw [dd, map_zero]
  pp i j x := by
    obtain ⟨x, rfl⟩ := A.space.mkQ_surjective x
    change A.space.mkQ (X.p i (X.p j x)) = _
    rw [pp]; split_ifs
    · rfl
    · rw [map_zero]
  dp i x := by
    obtain ⟨x, rfl⟩ := A.space.mkQ_surjective x
    exact congrArg A.space.mkQ (X.dp i x)

abbrev quot (A : DC.Sub X) : DC R :=
  ⟨X.ob.quot A.space, quotData A⟩

def proj (A : DC.Sub X) : X ⟶d A.quot :=
  ⟨A.space.mkQ, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem proj_f (A : DC.Sub X) : A.proj.f = A.space.mkQ := rfl

theorem ses (A : DC.Sub X) : SES A.incl.f A.proj.f := SES.sub _

theorem short (A : DC.Sub X) : Short A.incl A.proj := .ofSES A.ses

theorem proj_zero (A : DC.Sub X) {x : X} : A.proj.f x = 0 ↔ x ∈ A.space :=
  Submodule.Quotient.mk_eq_zero _

def liftQ (A : DC.Sub X) (f : X ⟶d Y) (h : A.space ≤ LinearMap.ker f.f) :
    A.quot ⟶d Y where
  f := A.space.liftQ f.f h
  d_f x := by obtain ⟨x, rfl⟩ := A.ses.surj x; exact f.d_f x
  p_f i x := by obtain ⟨x, rfl⟩ := A.ses.surj x; exact f.p_f i x

@[simp] theorem liftQ_proj (A : DC.Sub X) (f : X ⟶d Y) (h) (x) :
    (A.liftQ f h).f (A.proj.f x) = f.f x := rfl

end Sub

namespace Hom

def codRestrict (f : X ⟶d Y) (B : DC.Sub Y) (h : ∀ x, f.f x ∈ B.space) :
    X ⟶d B.cx :=
  ⟨f.f.codRestrict _ h, fun x ↦ Subtype.ext (f.d_f x), fun i x ↦ Subtype.ext (f.p_f i x)⟩

@[simp] theorem val_codRestrict (f : X ⟶d Y) (B : DC.Sub Y) (h) (x) :
    ((f.codRestrict B h).f x).1 = f.f x := rfl

def restrict (f : X ⟶d Y) (A : DC.Sub X) (B : DC.Sub Y)
    (h : ∀ x ∈ A.space, f.f x ∈ B.space) :
    A.cx ⟶d B.cx :=
  (f.comp A.incl).codRestrict B (fun x ↦ h _ x.2)

@[simp] theorem val_restrict (f : X ⟶d Y) (A : DC.Sub X) (B : DC.Sub Y) (h) (x : A.space) :
    ((f.restrict A B h).f x).1 = f.f x := rfl

def mapQ (f : X ⟶d Y) (A : DC.Sub X) (B : DC.Sub Y)
    (h : ∀ x ∈ A.space, f.f x ∈ B.space) : A.quot ⟶d B.quot :=
  A.liftQ (B.proj.comp f) (fun x hx ↦ B.proj_zero.mpr (h x hx))

@[simp] theorem mapQ_proj (f : X ⟶d Y) (A : DC.Sub X) (B : DC.Sub Y) (h) (x) :
    (f.mapQ A B h).f (A.proj.f x) = B.proj.f (f.f x) := rfl

@[instance_reducible] def ker (f : X ⟶d Y) : DC.Sub X where
  space := LinearMap.ker f.f
  d_mem := by intro x hx; rw [LinearMap.mem_ker, ← d_f, LinearMap.mem_ker.mp hx, map_zero]
  p_mem i := by intro x hx; rw [LinearMap.mem_ker, ← p_f, LinearMap.mem_ker.mp hx, map_zero]

@[simp] theorem mem_ker (f : X ⟶d Y) (x : X) : x ∈ f.ker.space ↔ f.f x = 0 := .rfl

@[instance_reducible] def range (f : X ⟶d Y) : DC.Sub Y where
  space := LinearMap.range f.f
  d_mem := by rintro _ ⟨x, rfl⟩; exact ⟨_, (f.d_f _).symm⟩
  p_mem i := by rintro _ ⟨x, rfl⟩; exact ⟨_, (f.p_f _ _).symm⟩

@[simp] theorem mem_range (f : X ⟶d Y) (y : Y) : y ∈ f.range.space ↔ ∃ x, f.f x = y := .rfl

theorem short_ker (f : X ⟶d Y) (h : Surjective f.f) : Short f.ker.incl f :=
  .ofSES ⟨f.ker.ses.inj, fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩, h⟩

abbrev coker (f : X ⟶d Y) : DC R := f.range.quot

theorem short_coker (f : X ⟶d Y) (h : Injective f.f) : Short f f.range.proj :=
  .ofSES ⟨h, fun _ ↦ f.range.proj_zero, f.range.ses.surj⟩

end Hom

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP

/-!
# Lattice of subcomplexes; interval quotients
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

namespace Sub

variable {X Y Z : DC R}

instance : LE (DC.Sub X) := ⟨fun A B ↦ A.space ≤ B.space⟩
instance : LT (DC.Sub X) := ⟨fun A B ↦ A.space < B.space⟩
instance : Top (DC.Sub X) := ⟨⟨⊤, fun _ ↦ trivial, fun _ _ _ ↦ trivial⟩⟩
instance : Bot (DC.Sub X) := ⟨⟨⊥, by simp, by simp⟩⟩

instance : Min (DC.Sub X) := ⟨fun A B ↦
  ⟨A.space ⊓ B.space, fun h ↦ ⟨A.d_mem h.1, B.d_mem h.2⟩,
    fun i _ h ↦ ⟨A.p_mem i h.1, B.p_mem i h.2⟩⟩⟩

instance : Max (DC.Sub X) := ⟨fun A B ↦
  ⟨A.space ⊔ B.space, by
    simp only [Submodule.mem_sup]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, A.d_mem hx, _, B.d_mem hy, (map_add ..).symm⟩, by
    simp only [Submodule.mem_sup]
    rintro i _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, A.p_mem i hx, _, B.p_mem i hy, (map_add ..).symm⟩⟩⟩

instance : InfSet (DC.Sub X) := ⟨fun s ↦
  ⟨⨅ A ∈ s, A.space, by
    simp only [Submodule.mem_iInf]
    exact fun h A ha ↦ A.d_mem (h A ha), by
    simp only [Submodule.mem_iInf]
    exact fun i _ h A ha ↦ A.p_mem i (h A ha)⟩⟩

instance : SupSet (DC.Sub X) := ⟨fun s ↦
  ⟨⨆ A ∈ s, A.space, by
    change (⨆ A ∈ s, A.space) ≤ Submodule.comap X.d (⨆ A ∈ s, A.space)
    refine iSup₂_le fun A ha x hx ↦ ?_
    rw [Submodule.mem_comap]
    exact Submodule.mem_iSup_of_mem A (Submodule.mem_iSup_of_mem ha (A.d_mem hx)), by
    intro i
    change (⨆ A ∈ s, A.space) ≤ Submodule.comap (X.p i) (⨆ A ∈ s, A.space)
    refine iSup₂_le fun A ha x hx ↦ ?_
    rw [Submodule.mem_comap]
    exact Submodule.mem_iSup_of_mem A (Submodule.mem_iSup_of_mem ha (A.p_mem i hx))⟩⟩

theorem space_injective : Injective (space (X := X)) :=
  fun _ _ e ↦ Sub.ext e

instance : CompleteLattice (DC.Sub X) :=
  Injective.completeLattice space space_injective .rfl .rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

theorem le_iff {A B : DC.Sub X} : A ≤ B ↔ A.space ≤ B.space := .rfl

@[simp] theorem top_space : (⊤ : DC.Sub X).space = ⊤ := rfl
@[simp] theorem bot_space : (⊥ : DC.Sub X).space = ⊥ := rfl
@[simp] theorem inf_space (A B : DC.Sub X) : (A ⊓ B).space = A.space ⊓ B.space := rfl
@[simp] theorem sup_space (A B : DC.Sub X) : (A ⊔ B).space = A.space ⊔ B.space := rfl
theorem sInf_space (s : Set (DC.Sub X)) : (sInf s).space = ⨅ A ∈ s, A.space := rfl
theorem sSup_space (s : Set (DC.Sub X)) : (sSup s).space = ⨆ A ∈ s, A.space := rfl
@[simp] theorem iInf_space {ι : Sort*} (A : ι → DC.Sub X) :
    (⨅ i, A i).space = ⨅ i, (A i).space := by unfold iInf; rw [sInf_space]; exact iInf_range
@[simp] theorem iSup_space {ι : Sort*} (A : ι → DC.Sub X) :
    (⨆ i, A i).space = ⨆ i, (A i).space := by unfold iSup; rw [sSup_space]; exact iSup_range

@[instance_reducible] def map (A : DC.Sub X) (f : X ⟶d Y) : DC.Sub Y where
  space := A.space.map f.f
  d_mem := by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, A.d_mem hx, (f.d_f _).symm⟩
  p_mem i := by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, A.p_mem i hx, (f.p_f _ _).symm⟩

@[instance_reducible] def comap (B : DC.Sub Y) (f : X ⟶d Y) : DC.Sub X where
  space := B.space.comap f.f
  d_mem h := by rw [Submodule.mem_comap, ← f.d_f]; exact B.d_mem h
  p_mem i _ h := by rw [Submodule.mem_comap, ← f.p_f]; exact B.p_mem i h

@[simp] theorem map_space (A : DC.Sub X) (f : X ⟶d Y) :
    (A.map f).space = A.space.map f.f := rfl

@[simp] theorem comap_space (B : DC.Sub Y) (f : X ⟶d Y) :
    (B.comap f).space = B.space.comap f.f := rfl

theorem map_le_iff_le_comap {A : DC.Sub X} {f : X ⟶d Y} {B : DC.Sub Y} :
    A.map f ≤ B ↔ A ≤ B.comap f := Submodule.map_le_iff_le_comap

def inclusion {A B : DC.Sub X} (h : A ≤ B) : A.cx ⟶d B.cx :=
  A.incl.codRestrict B (fun x ↦ h x.2)

@[simp] theorem val_inclusion {A B : DC.Sub X} (h : A ≤ B) (x : A.space) :
    ((inclusion h).f x).1 = x := rfl

@[instance_reducible] def inside (A B : DC.Sub X) : DC.Sub B.cx := A.comap B.incl

@[simp] theorem inside_space (A B : DC.Sub X) :
    (A.inside B).space = A.space.submoduleOf B.space := rfl

/-- Interval (A, B], i.e. B / (A ∩ B). -/
abbrev interval (A B : DC.Sub X) : DC R := (A.inside B).quot

abbrev cut (A B : DC.Sub X) : B.cx ⟶d A.interval B := (A.inside B).proj

theorem cut_zero (A B : DC.Sub X) (x : B.space) :
    (A.cut B).f x = 0 ↔ (x : X) ∈ A.space := (A.inside B).proj_zero

theorem cut_surj (A B : DC.Sub X) : Surjective (A.cut B).f := (A.inside B).ses.surj

theorem cut_ses {A B : DC.Sub X} (h : A ≤ B) : SES (inclusion h).f (A.cut B).f where
  inj := fun _ _ e ↦ Subtype.ext (congrArg (fun x : B.space ↦ x.1) e)
  surj := A.cut_surj B
  ex x := by rw [cut_zero]; exact ⟨fun hx ↦ ⟨⟨_, hx⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩

end Sub

namespace Hom

variable {X Y : DC R}

def interval (f : X ⟶d Y) (A B : DC.Sub X) (A' B' : DC.Sub Y)
    (a : A ≤ A'.comap f) (b : B ≤ B'.comap f) :
    A.interval B ⟶d A'.interval B' :=
  (f.restrict _ _ (fun _ hx ↦ b hx)).mapQ _ _ (fun _ hx ↦ a hx)

theorem interval_cut (f : X ⟶d Y) (A B : DC.Sub X) (A' B' : DC.Sub Y) (a b) (x : B.space) :
    (f.interval A B A' B' a b).f ((A.cut B).f x) =
      (A'.cut B').f ⟨f.f x, b x.2⟩ := rfl

end Hom

namespace Sub

variable {X : DC R} {A B C A' B' : DC.Sub X}

/-- Monotonicity in both endpoints. -/
def push (a : A ≤ A') (b : B ≤ B') :
    A.interval B ⟶d A'.interval B' :=
  X.id.interval _ _ _ _ (fun _ hx ↦ a hx) (fun _ hx ↦ b hx)

theorem push_cut (a : A ≤ A') (b : B ≤ B') (x : B.space) :
    (push a b).f ((A.cut B).f x) = (A'.cut B').f ⟨x, b x.2⟩ := rfl

theorem push_ses (a : A ≤ B) (b : B ≤ C) :
    SES (push (le_refl A) b).f (push a (le_refl C)).f where
  inj := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x, rfl⟩ := A.cut_surj B x
    rw [push_cut, cut_zero, cut_zero]
    exact fun h ↦ h
  surj := by
    intro y
    obtain ⟨y, rfl⟩ := B.cut_surj C y
    exact ⟨(A.cut C).f y, rfl⟩
  ex y := by
    constructor
    · obtain ⟨y, rfl⟩ := A.cut_surj C y
      rw [push_cut, cut_zero]
      exact fun h ↦ ⟨(A.cut B).f ⟨y, h⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := A.cut_surj B x
      rw [push_cut, push_cut, cut_zero]
      exact x.2

end Sub

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP
