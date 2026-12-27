module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Order

/-!
# Subcomplexes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG

/-- DG subgroups. -/
structure Sub (A : DG) extends AddSubgroup A where
  d_mem' ⦃x⦄ : x ∈ carrier → A.d x ∈ carrier
  part_mem' ⦃x⦄ : x ∈ carrier → ∀ i, A.part i x ∈ carrier

variable {A B C : DG} {i j : ℤ}

namespace Sub

instance : SetLike A.Sub A where
  coe s := s.carrier
  coe_injective := by
    rintro ⟨s,_,_⟩ ⟨t,_,_⟩ h
    obtain rfl : s = t := SetLike.coe_injective h
    rfl

instance : PartialOrder A.Sub := .ofSetLike A.Sub A

instance : AddSubgroupClass A.Sub A where
  add_mem {s} := s.add_mem'
  zero_mem s := s.zero_mem'
  neg_mem {s} := s.neg_mem'

@[ext] theorem ext {s t : A.Sub} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t :=
  SetLike.ext h

variable (s : A.Sub)

@[simp] theorem coe_toAddSubgroup : (s.toAddSubgroup : Set A) = s := rfl

@[simp] theorem mem_toAddSubgroup {x : A} : x ∈ s.toAddSubgroup ↔ x ∈ s := Iff.rfl

theorem add_mem {x y : A} : x ∈ s → y ∈ s → x+y ∈ s := s.add_mem'

@[simp] theorem zero_mem : (0 : A) ∈ s := s.zero_mem'

theorem neg_mem {x : A} : x ∈ s → -x ∈ s := s.neg_mem'

theorem sub_mem {x y : A} : x ∈ s → y ∈ s → x-y ∈ s := _root_.sub_mem

theorem sum_mem {I : Type*} {f : I → A} {t : Finset I} (h : ∀ i ∈ t, f i ∈ s) :
    ∑ i ∈ t, f i ∈ s := Finset.sum_induction _ (· ∈ s) (fun _ _ => s.add_mem) s.zero_mem h

theorem d_mem {x} : x ∈ s → A.d x ∈ s := fun h => s.d_mem' h
theorem part_mem {x} (hx : x ∈ s) (i) : A.part i x ∈ s := s.part_mem' hx i

theorem tw_mem {x} (hx : x ∈ s) (i) : tw i x ∈ s := by
  unfold tw
  split
  · exact hx
  · exact s.neg_mem hx

theorem mem_of_parts {x} (h : ∀ i, A.part i x ∈ s) : x ∈ s :=
  of_parts (· ∈ s) s.zero_mem (fun _ _ => s.add_mem) h

theorem mem_iff_parts {x} : x ∈ s ↔ ∀ i, A.part i x ∈ s :=
  ⟨s.part_mem,s.mem_of_parts⟩

theorem odd_mem {x} (hx : x ∈ s) : A.odd x ∈ s := by
  refine s.mem_of_parts fun i => ?_
  rw [part_odd]
  exact s.tw_mem (s.part_mem hx i) i

theorem par_mem {x} (hx : x ∈ s) (i) : A.par i x ∈ s := by
  unfold par; split
  · exact hx
  · exact s.odd_mem hx

/-- The subcomplex itself. -/
@[instance_reducible]
def dg : DG where
  carrier := s
  d := (A.d.comp (AddSubgroupClass.subtype s)).codRestrict _ fun x => s.d_mem x.prop
  part i := ((A.part i).comp (AddSubgroupClass.subtype s)).codRestrict _
    fun x => s.part_mem x.prop i
  d_d x := Subtype.ext (A.d_d x)
  part_d i x := Subtype.ext (A.part_d i x)
  part_part i j x := by
    have e := A.part_part i j x
    split <;> simp_all only [↓reduceIte] <;> exact Subtype.ext e
  sum_part x := by
    obtain ⟨t,h⟩ := A.sum_part x
    use t
    apply Subtype.ext
    change AddSubgroupClass.subtype s (∑ i ∈ t, _) = _
    rw [map_sum]
    exact h

instance : CoeOut s.dg A := ⟨Subtype.val⟩

variable {s}

@[simp] theorem coe_d (x : s.dg) : (s.dg.d x : A) = A.d x := rfl
@[simp] theorem coe_part (i) (x : s.dg) : (s.dg.part i x : A) = A.part i x := rfl

@[ext] theorem dg_ext {x y : s.dg} (h : (x : A) = (y : A)) : x = y :=
  Subtype.ext h

@[simp] theorem coe_zero (s : A.Sub) : ((0 : s.dg) : A) = 0 := rfl
@[simp] theorem coe_add (x y : s.dg) : ((x + y : s.dg) : A) = (x : A) + (y : A) := rfl
@[simp] theorem coe_neg (x : s.dg) : ((-x : s.dg) : A) = -(x : A) := rfl
@[simp] theorem coe_sub (x y : s.dg) : ((x - y : s.dg) : A) = (x : A) - (y : A) := rfl
@[simp] theorem coe_nsmul (n : ℕ) (x : s.dg) : ((n • x : s.dg) : A) = n • (x : A) := rfl

def ι (s : A.Sub) : s.dg.Hom A :=
  .mkZero (AddSubgroupClass.subtype s) (.of_part (fun _ _ => rfl)) (fun _ => rfl)

@[simp] theorem ι_apply (s : A.Sub) (x) : s.ι x = (x : A) := rfl

theorem injective_ι (s : A.Sub) : Function.Injective s.ι := fun _ _ => Subtype.ext

@[simp] theorem coe_odd (x : s.dg) : (s.dg.odd x : A) = A.odd x :=
  (s.ι.odd_apply₀ x).symm

@[simp] theorem coe_par (i) (x : s.dg) : (s.dg.par i x : A) = A.par i x :=
  (s.ι.graded.par i x).symm

@[simp] theorem coe_tw (i) (x : s.dg) : ((tw i x : s.dg) : A) = tw i (x : A) :=
  map_tw s.ι ..

@[simp] theorem coe_sum {I : Type*} (t : Finset I) (f : I → s.dg) :
    ((∑ i ∈ t, f i : s.dg) : A) = ∑ i ∈ t, (f i : A) :=
  map_sum s.ι ..

theorem dg_deg {x : s.dg} : s.dg.Deg i x ↔ A.Deg i x :=
  ⟨s.ι.deg₀,s.ι.deg_of₀ s.injective_ι⟩

theorem dg_cycle {x : s.dg} : s.dg.Cycle x ↔ A.Cycle x :=
  ⟨s.ι.cycle,s.ι.cycle_of s.injective_ι⟩

theorem ge (s : A.Sub) (h : A.GE i) : s.dg.GE i := h.of_injective s.ι s.injective_ι
theorem le (s : A.Sub) (h : A.LE i) : s.dg.LE i := h.of_injective s.ι s.injective_ι

class Linear (s : A.Sub) (R : Type) [CommRing R] [Module R A] : Prop where
  smul_mem (r : R) ⦃x⦄ : x ∈ s → r • x ∈ s

instance (s : A.Sub) : s.Linear ℤ where smul_mem r _ h := s.toAddSubgroup.zsmul_mem h r

@[instance_reducible]
def toSubmodule (s : A.Sub) (R : Type) [CommRing R] [Module R A] [s.Linear R] :
    Submodule R A :=
  { s.toAddSubgroup with smul_mem' := fun r _ h => Linear.smul_mem (s:=s) r h }

section
variable (s) {R : Type} [CommRing R] [Module R A] [s.Linear R]

theorem smul_mem (r : R) {x} (hx : x ∈ s) : r • x ∈ s :=
  Linear.smul_mem r hx

instance : Module R s := (inferInstance : Module R (s.toSubmodule R))
instance : Module R s.dg := (inferInstance : Module R s)

@[simp] theorem coe_smul (r : R) (x : s.dg) : ((r • x : s.dg) : A) = r • (x : A) := rfl

@[simp] theorem coe_smul' (r : R) (x : s) : ((r • x : s) : A) = r • (x : A) := rfl

variable (R)
theorem ι_linear : s.ι.Linear R := fun _ _ => rfl

instance [A.Linear R] : s.dg.Linear R :=
  .of_injective s.ι s.injective_ι (s.ι_linear R)

end
end Sub

namespace Hom

/-- Restrict codomain. -/
def codRestrict (f : A.Hom B i) (s : B.Sub) (h : ∀ x, f x ∈ s) :
    A.Hom s.dg i where
  toAddMonoidHom := f.toAddMonoidHom.codRestrict s h
  map_deg _ _ hx := Sub.dg_deg.mpr (f.deg hx)
  d_map x := by
    apply Sub.dg_ext
    rw [Sub.coe_d,Sub.coe_tw]
    exact f.d_apply x

@[simp] theorem coe_codRestrict (f : A.Hom B i) (s : B.Sub) (h) (x) :
    (f.codRestrict s h x : B) = f x := rfl

/-- Restrict a homogeneous chain map to compatible subcomplexes. -/
def restrict (f : A.Hom B i) (s : A.Sub) (t : B.Sub) (h : ∀ x ∈ s, f x ∈ t) :
    s.dg.Hom t.dg i :=
  (f.composeRight s.ι).codRestrict t fun x => h _ x.prop

@[simp] theorem coe_restrict (f : A.Hom B i) (s : A.Sub) (t : B.Sub) (h) (x) :
    (f.restrict s t h x : B) = f x := rfl

variable {R S : Type} [CommRing R] [CommRing S] [Module R A] [Module S B]
  {σ : R →+* S} {f : A.Hom B i}

theorem Semilinear.codRestrict (hf : f.Semilinear σ) (s : B.Sub) [s.Linear S] (h) :
    (f.codRestrict s h).Semilinear σ :=
  fun r x => Subtype.ext (hf r x)

theorem Semilinear.restrict (hf : f.Semilinear σ) (s : A.Sub) (t : B.Sub)
    [s.Linear R] [t.Linear S] (h) :
    (f.restrict s t h).Semilinear σ :=
  fun r x => Subtype.ext (hf r x)

end Hom

namespace Pair

def codRestrict (p : A.Pair B C) (u : C.Sub) (h : ∀ x y, p x y ∈ u) :
    A.Pair B u.dg :=
  mk' (fun x y => ⟨p x y,h x y⟩)
    (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ _ hx hy => Sub.dg_deg.mpr (p.deg hx hy))
    (fun _ _ => Subtype.ext (by simp))

@[simp] theorem coe_codRestrict (p : A.Pair B C) (u : C.Sub) (h) (x y) :
    (p.codRestrict u h x y : C) = p x y := rfl

def restrict (p : A.Pair B C) (s : A.Sub) (t : B.Sub) (u : C.Sub)
    (h : ∀ x ∈ s, ∀ y ∈ t, p x y ∈ u) :
    s.dg.Pair t.dg u.dg :=
  (p.comp s.ι t.ι).codRestrict u fun x y => h _ x.prop _ y.prop

@[simp] theorem coe_restrict (p : A.Pair B C) (s : A.Sub) (t : B.Sub) (u : C.Sub)
    (h) (x y) :
    (p.restrict s t u h x y : C) = p x y := rfl

variable {R : Type} [CommRing R] [Module R A] [Module R B] [Module R C] {p : A.Pair B C}

theorem Bilinear.codRestrict (hp : p.Bilinear R) (u : C.Sub) [u.Linear R] (h) :
    (p.codRestrict u h).Bilinear R where
  smul_left _ _ _ := Subtype.ext (hp.smul_left ..)
  smul_right _ _ _ := Subtype.ext (hp.smul_right ..)

theorem Bilinear.restrict (hp : p.Bilinear R) (s : A.Sub) (t : B.Sub) (u : C.Sub)
    [s.Linear R] [t.Linear R] [u.Linear R] (h) :
    (p.restrict s t u h).Bilinear R :=
  (hp.comp (s.ι_linear R) (t.ι_linear R)).codRestrict ..

end Pair

namespace Sub

variable {s t : A.Sub}

def inclusion (h : s ≤ t) : s.dg.Hom t.dg :=
  s.ι.codRestrict t fun x => h x.prop

@[simp] theorem coe_inclusion (h : s ≤ t) (x) : (inclusion h x : A) = x := rfl

theorem injective_inclusion (h : s ≤ t) : Function.Injective (inclusion h) :=
  fun _ _ e => Subtype.ext (congrArg (fun x : t.dg => x.val) e)

theorem inclusion_linear (R : Type) [CommRing R] [Module R A] [s.Linear R] [t.Linear R]
    (h : s ≤ t) : (inclusion h).Linear R :=
  fun _ _ => rfl

section Lattice

theorem toAddSubgroup_injective : Function.Injective (toAddSubgroup (A:=A)) :=
  fun _ _ e => SetLike.coe_injective (congrArg (fun s : AddSubgroup A => (s : Set A)) e)

theorem toAddSubgroup_le : s.toAddSubgroup ≤ t.toAddSubgroup ↔ s ≤ t := Iff.rfl

/-- Package an additive subgroup as subcomplex. -/
def ofAdd (s : AddSubgroup A) (d : ∀ x ∈ s, A.d x ∈ s)
    (part : ∀ i x, x ∈ s → A.part i x ∈ s) : A.Sub where
  toAddSubgroup := s
  d_mem' x := d x
  part_mem' _ h i := part i _ h

instance : Top A.Sub :=
  ⟨ofAdd ⊤ (by simp) (by simp)⟩

instance : Bot A.Sub :=
  ⟨ofAdd ⊥ (by simp) (by simp)⟩

instance : Min A.Sub :=
  ⟨fun s t => ofAdd { s.toAddSubgroup ⊓ t.toAddSubgroup with carrier := {x | x ∈ s ∧ x ∈ t} }
    (fun _ h => ⟨s.d_mem h.1,t.d_mem h.2⟩)
    (fun i _ h => ⟨s.part_mem h.1 i,t.part_mem h.2 i⟩)⟩

instance : InfSet A.Sub :=
  ⟨fun S => ofAdd (⨅ s ∈ S, s.toAddSubgroup)
    (by simp only [AddSubgroup.mem_iInf, mem_toAddSubgroup]
        exact fun _ h s hs => s.d_mem (h s hs))
    (by simp only [AddSubgroup.mem_iInf, mem_toAddSubgroup]
        exact fun i _ h s hs => s.part_mem (h s hs) i)⟩

instance : Max A.Sub :=
  ⟨fun s t => ofAdd (s.toAddSubgroup ⊔ t.toAddSubgroup)
    (by simp only [AddSubgroup.mem_sup, mem_toAddSubgroup]
        rintro _ ⟨x,hx,y,hy,rfl⟩
        exact ⟨_,s.d_mem hx,_,t.d_mem hy,(map_add ..).symm⟩)
    (by simp only [AddSubgroup.mem_sup, mem_toAddSubgroup]
        rintro i _ ⟨x,hx,y,hy,rfl⟩
        exact ⟨_,s.part_mem hx i,_,t.part_mem hy i,(map_add ..).symm⟩)⟩

theorem stable_sSup (S : Set A.Sub) (f : A →+ A)
    (h : ∀ s ∈ S, ∀ x ∈ s, f x ∈ s) :
    ∀ x ∈ (⨆ s ∈ S, s.toAddSubgroup), f x ∈ (⨆ s ∈ S, s.toAddSubgroup) := by
  let t := ⨆ s ∈ S, s.toAddSubgroup
  change ∀ x ∈ t, x ∈ t.comap f
  have le : t ≤ t.comap f :=
    iSup₂_le fun s hs _ hx =>
      (show s.toAddSubgroup ≤ t from le_iSup₂ (f := fun s (_ : s ∈ S) => s.toAddSubgroup) s hs)
        (h s hs _ hx)
  exact fun _ h => le h

instance : SupSet A.Sub :=
  ⟨fun S => ofAdd (⨆ s ∈ S, s.toAddSubgroup)
    (stable_sSup S A.d (fun s _ _ => s.d_mem))
    (fun i => stable_sSup S (A.part i) (fun s _ _ h => s.part_mem h i))⟩

instance : CompleteLattice A.Sub :=
  toAddSubgroup_injective.completeLattice _ toAddSubgroup_le Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl

variable {x : A}

@[simp] theorem mem_top : x ∈ (⊤ : A.Sub) := trivial
@[simp] theorem mem_bot : x ∈ (⊥ : A.Sub) ↔ x = 0 := Iff.rfl
@[simp] theorem mem_inf : x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t := Iff.rfl

theorem mem_sup : x ∈ s ⊔ t ↔ ∃ y ∈ s, ∃ z ∈ t, y+z = x :=
  AddSubgroup.mem_sup (s:=s.toAddSubgroup) (t:=t.toAddSubgroup)

@[simp] theorem mem_sInf {S : Set A.Sub} :
    x ∈ sInf S ↔ ∀ s ∈ S, x ∈ s := by
  change x ∈ (⨅ s ∈ S, s.toAddSubgroup) ↔ _
  simp

@[simp] theorem mem_iInf {I : Sort*} {s : I → A.Sub} :
    x ∈ (⨅ i, s i) ↔ ∀ i, x ∈ s i := by simp [iInf]

theorem iSup_toAddSubgroup {I : Sort*} (s : I → A.Sub) :
    (⨆ i, s i).toAddSubgroup = ⨆ i, (s i).toAddSubgroup := by
  change (⨆ t ∈ Set.range s, t.toAddSubgroup) = _
  exact iSup_range

theorem mem_iSup_of_directed {I : Sort*} [Nonempty I] {s : I → A.Sub}
    (h : Directed (· ≤ ·) s) :
    x ∈ (⨆ i, s i) ↔ ∃ i, x ∈ s i := by
  rw [← mem_toAddSubgroup, iSup_toAddSubgroup, AddSubgroup.mem_iSup_of_directed h]
  rfl

theorem iSup_induction {I : Sort*} (s : I → A.Sub) (P : A → Prop)
    (mem : ∀ i x, x ∈ s i → P x) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    {x} (hx : x ∈ ⨆ i, s i) : P x := by
  let t : AddSubgroup A :=
    { carrier := { x | P x ∧ P (-x) }
      zero_mem' := ⟨zero, by simpa⟩
      add_mem' := fun {x y} hx hy => ⟨add _ _ hx.1 hy.1, (neg_add x y).symm ▸ add _ _ hx.2 hy.2⟩
      neg_mem' := fun {x} h => ⟨h.2, (neg_neg x).symm ▸ h.1⟩ }
  rw [← mem_toAddSubgroup, iSup_toAddSubgroup] at hx
  have le : (⨆ i, (s i).toAddSubgroup) ≤ t :=
    iSup_le fun i _ h => ⟨mem i _ h, mem i _ ((s i).neg_mem h)⟩
  exact (le hx).1

instance : IsModularLattice A.Sub where
  sup_inf_le_assoc_of_le t _ h :=
    (sup_inf_assoc_of_le t.toAddSubgroup (toAddSubgroup_le.mpr h)).le

variable {R : Type} [CommRing R] [Module R A]

instance : (⊤ : A.Sub).Linear R := ⟨fun _ _ _ => mem_top⟩
instance : (⊥ : A.Sub).Linear R := ⟨by simp⟩

instance [s.Linear R] [t.Linear R] : (s ⊓ t).Linear R where
  smul_mem r _ h := ⟨s.smul_mem r h.1, t.smul_mem r h.2⟩

instance [s.Linear R] [t.Linear R] : (s ⊔ t).Linear R where
  smul_mem r _ h := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp h
    exact mem_sup.mpr ⟨_,s.smul_mem r hx,_,t.smul_mem r hy,(smul_add ..).symm⟩

variable {I : Sort*} (f : I → A.Sub) [∀ i, (f i).Linear R]

instance : (⨅ i, f i).Linear R where
  smul_mem r _ h := mem_iInf.mpr fun i => (f i).smul_mem r (mem_iInf.mp h i)

instance : (⨆ i, f i).Linear R where
  smul_mem r _ h := iSup_induction f (fun x => r • x ∈ ⨆ i, f i)
    (fun i _ hx => (show f i ≤ _ from le_iSup f i) ((f i).smul_mem r hx))
    (by simp) (fun _ _ hx hy => by rw [smul_add]; exact add_mem _ hx hy) h

end Lattice

/-- Image. -/
def map (f : A.Hom B i) (s : A.Sub) : B.Sub :=
  ofAdd { s.toAddSubgroup.map f.toAddMonoidHom with carrier := {y | ∃ x ∈ s, f x = y} }
    (by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,s.tw_mem (s.d_mem hx) i,(map_tw f i _).trans (f.d_apply x).symm⟩)
    (by
      rintro j _ ⟨x,hx,rfl⟩
      exact ⟨_,s.part_mem hx _,(f.part_apply j x).symm⟩)

/-- Inverse image. -/
def comap (f : A.Hom B i) (u : B.Sub) : A.Sub :=
  ofAdd { u.toAddSubgroup.comap f.toAddMonoidHom with carrier := {x | f x ∈ u} }
    (fun x h => show f (A.d x) ∈ u by rw [f.map_d]; exact u.tw_mem (u.d_mem h) _)
    (fun j x h => show f (A.part j x) ∈ u by rw [f.map_part]; exact u.part_mem h _)

variable {u v : B.Sub} {f : A.Hom B i} {x : A} {y : B}

theorem mem_map : y ∈ s.map f ↔ ∃ x ∈ s, f x = y := Iff.rfl

theorem map_mem (hx : x ∈ s) : f x ∈ s.map f := ⟨x,hx,rfl⟩

theorem lift_mem_deg (hy : y ∈ s.map f) (dy : B.Deg j y) :
    ∃ x ∈ s, A.Deg (j-i) x ∧ f x = y := by
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨_,s.part_mem hx _, deg_part ..,(f.part_apply j x).symm.trans dy.eq⟩

@[simp] theorem mem_comap : x ∈ u.comap f ↔ f x ∈ u := Iff.rfl

theorem map_le_iff_le_comap : s.map f ≤ u ↔ s ≤ u.comap f :=
  ⟨fun h _ hx => h (map_mem hx), by rintro h _ ⟨x,hx,rfl⟩; exact h hx⟩

theorem map_le : s.map f ≤ u ↔ ∀ x ∈ s, f x ∈ u := by
  rw [map_le_iff_le_comap]
  exact ⟨fun h _ hx => h hx,fun h _ hx => h _ hx⟩

theorem gc (f : A.Hom B i) : GaloisConnection (map f) (comap f) :=
  fun _ _ => map_le_iff_le_comap

theorem map_mono (h : s ≤ t) : s.map f ≤ t.map f := (gc f).monotone_l h
theorem comap_mono (h : u ≤ v) : u.comap f ≤ v.comap f := (gc f).monotone_u h

theorem le_comap_map : s ≤ (s.map f).comap f := (gc f).le_u_l _
theorem map_comap_le : (u.comap f).map f ≤ u := (gc f).l_u_le _

@[simp] theorem map_bot : map f ⊥ = ⊥ := (gc f).l_bot
@[simp] theorem comap_top : comap f ⊤ = ⊤ := (gc f).u_top

theorem map_sup : (s ⊔ t).map f = s.map f ⊔ t.map f := (gc f).l_sup

theorem comap_inf : (u ⊓ v).comap f = u.comap f ⊓ v.comap f := (gc f).u_inf

theorem map_iSup {I : Sort*} (s : I → A.Sub) :
    (⨆ i, s i).map f = ⨆ i, (s i).map f :=
  (gc f).l_iSup

theorem comap_iInf {I : Sort*} (u : I → B.Sub) :
    (⨅ i, u i).comap f = ⨅ i, (u i).comap f :=
  (gc f).u_iInf

@[simp] theorem comap_id : s.comap A.id = s := rfl
@[simp] theorem map_id : s.map A.id = s :=
  ext fun _ => by simp [mem_map]

theorem comap_compose (g : B.Hom C j) (t : C.Sub) :
    t.comap (g.compose f) = (t.comap g).comap f := rfl

theorem map_compose (g : B.Hom C j) :
    s.map (g.compose f) = (s.map f).map g :=
  le_antisymm (map_le.mpr fun _ h => map_mem (map_mem h)) (by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact map_mem hx)

theorem map_inf_comap :
    (s ⊓ u.comap f).map f = s.map f ⊓ u := by
  refine le_antisymm (map_le.mpr fun x hx => ⟨map_mem hx.1,hx.2⟩) ?_
  rintro _ ⟨⟨x,hx,rfl⟩,h⟩
  exact map_mem ⟨hx,h⟩

theorem comap_sup_map :
    (u ⊔ s.map f).comap f = u.comap f ⊔ s := by
  refine le_antisymm ?_ (sup_le (comap_mono le_sup_left) (map_le_iff_le_comap.mp le_sup_right))
  intro x hx
  obtain ⟨y,hy,_,⟨z,hz,rfl⟩,e⟩ := mem_sup.mp (mem_comap.mp hx)
  refine mem_sup.mpr ⟨x-z,?_,z,hz,sub_add_cancel ..⟩
  rw [mem_comap,map_sub,← e,add_sub_cancel_right]
  exact hy

section

variable {R S : Type} [CommRing R] [CommRing S] [Module R A] [Module S B]

theorem linear_comap [u.Linear S] {σ : R →+* S} (hf : f.Semilinear σ) :
    (u.comap f).Linear R where
  smul_mem r _ h := mem_comap.mpr (by rw [hf.map_smul]; exact u.smul_mem _ h)

theorem semilinear_map [s.Linear R] {σ : R →+* S} (hf : f.Semilinear σ)
    (surj : Function.Surjective σ) :
    (s.map f).Linear S where
  smul_mem r _ h := by
    obtain ⟨r,rfl⟩ := surj r
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨r • x,s.smul_mem r hx,hf r x⟩

end

theorem linear_map {R : Type} [CommRing R] [Module R A] [Module R B] [s.Linear R]
    (hf : f.Linear R) : (s.map f).Linear R :=
  semilinear_map hf (fun r => ⟨r,rfl⟩)

end Sub

namespace Hom

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub

def ker (f : A.Hom B i) : A.Sub :=
  { comap f ⊥ with carrier := {x | f x = 0} }

def range (f : A.Hom B i) : B.Sub :=
  ofAdd { f.toAddMonoidHom.range with carrier := {y | ∃ x, f x = y} }
    (by
      rintro _ ⟨x,rfl⟩
      exact ⟨_,(map_tw f i _).trans (f.d_apply x).symm⟩)
    (by
      rintro j _ ⟨x,rfl⟩
      exact ⟨_,(f.part_apply j x).symm⟩)

variable {f : A.Hom B i} {x : A} {y : B}

@[simp] theorem mem_ker : x ∈ f.ker ↔ f x = 0 := Iff.rfl

theorem mem_range : y ∈ f.range ↔ ∃ x, f x = y := Iff.rfl

@[simp] theorem apply_mem_range (f : A.Hom B i) (x) : f x ∈ f.range := ⟨_,rfl⟩

theorem le_ker {s : A.Sub} : s ≤ f.ker ↔ ∀ x ∈ s, f x = 0 :=
  ⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩

theorem range_le {u : B.Sub} : f.range ≤ u ↔ ∀ x, f x ∈ u :=
  ⟨fun h _ => h ⟨_,rfl⟩, by rintro h _ ⟨x,rfl⟩; exact h x⟩

theorem range_le_ker {g : B.Hom C j} :
    f.range ≤ g.ker ↔ ∀ x, g (f x) = 0 :=
  range_le

theorem ker_eq_bot : f.ker = ⊥ ↔ Function.Injective f := by
  rw [injective_iff_map_eq_zero f, eq_bot_iff]
  exact ⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩

theorem range_eq_top : f.range = ⊤ ↔ Function.Surjective f := by
  rw [eq_top_iff]
  exact ⟨fun h _ => h mem_top, fun h _ _ => h _⟩

def rangeRestrict (f : A.Hom B i) : A.Hom f.range.dg i :=
  f.codRestrict _ f.apply_mem_range

@[simp] theorem coe_rangeRestrict (f : A.Hom B i) (x) :
    (f.rangeRestrict x : B) = f x := rfl

theorem rangeRestrict_surjective (f : A.Hom B i) :
    Function.Surjective f.rangeRestrict := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,Subtype.ext rfl⟩

theorem Semilinear.linear_ker {R S : Type} [CommRing R] [CommRing S] [Module R A] [Module S B]
    {σ : R →+* S} (hf : f.Semilinear σ) : f.ker.Linear R :=
  linear_comap (u := ⊥) hf

theorem Linear.linear_range {R : Type} [CommRing R] [Module R A] [Module R B]
    (hf : f.Linear R) : f.range.Linear R where
  smul_mem r _ h := by obtain ⟨x,rfl⟩ := h; exact ⟨_,hf.map_smul r x⟩

end Hom

namespace Sub

variable {s t : A.Sub} {u v : B.Sub} {f : A.Hom B i}

@[simp] theorem map_top : map f ⊤ = f.range := ext fun _ => by simp [mem_map, Hom.mem_range]
@[simp] theorem comap_bot : comap f ⊥ = f.ker := rfl

theorem map_comap : (u.comap f).map f = f.range ⊓ u := by
  simpa using (map_inf_comap (s := ⊤) (u := u) (f := f))

theorem comap_map : (s.map f).comap f = f.ker ⊔ s := by
  simpa using (comap_sup_map (s := s) (u := ⊥) (f := f))

theorem comap_map_of_injective (inj : Function.Injective f) :
    (s.map f).comap f = s := by rw [comap_map, Hom.ker_eq_bot.mpr inj, bot_sup_eq]

theorem map_comap_of_surjective (surj : Function.Surjective f) :
    (u.comap f).map f = u := by rw [map_comap, Hom.range_eq_top.mpr surj, top_inf_eq]

theorem map_inf (inj : Function.Injective f) :
    (s ⊓ t).map f = s.map f ⊓ t.map f := by
  rw [← map_inf_comap, comap_map_of_injective inj]

theorem comap_sup (surj : Function.Surjective f) :
    (u ⊔ v).comap f = u.comap f ⊔ v.comap f := by
  rw [← comap_sup_map, map_comap_of_surjective surj]

@[simp] theorem range_ι (s : A.Sub) : s.ι.range = s :=
  le_antisymm (Hom.range_le.mpr fun x => x.prop)
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩)

@[simp] theorem comap_ι (s : A.Sub) : s.comap s.ι = ⊤ :=
  eq_top_iff.mpr fun x _ => x.prop

instance linear_comap_ι {R : Type} [CommRing R] [Module R A] [s.Linear R] [t.Linear R] :
    (s.comap t.ι).Linear R := linear_comap (t.ι_linear R)

instance linear_map_ι {R : Type} [CommRing R] [Module R A] [s.Linear R]
    {t : s.dg.Sub} [t.Linear R] :
    (t.map s.ι).Linear R := linear_map (s.ι_linear R)

end Sub
end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
