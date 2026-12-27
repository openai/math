module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Hom
public import Mathlib.Algebra.Exact.Basic

/-!
# Exact sequences

Short and periodic long exact sequences of homogeneous morphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG
open Function

variable {A B C D A' B' C' : DG} {i j k : ℤ} {R S : Type} [CommRing R] [CommRing S]

section

variable {f : A.Hom B i} {g : B.Hom C j}

theorem exact_of_deg
    (zero : ∀ x, g (f x) = 0)
    (h : ∀ k y, B.Deg k y → g y = 0 → ∃ x, f x = y) : Exact f g := by
  intro y
  constructor
  · intro e
    choose x hx using fun k => h k (B.part k y) (deg_part ..) (by rw [g.map_part,e,map_zero])
    obtain ⟨s,hs⟩ := B.sum_part y
    exact ⟨∑ k ∈ s, x k, by simp [hx,hs]⟩
  · rintro ⟨x,rfl⟩
    exact zero x

theorem exact_sliceMap (h : Exact f g) (n m l e e') :
    Exact (f.sliceMap n m e) (g.sliceMap m l e') := by
  intro y
  constructor
  · intro k
    obtain ⟨x,dx,hx⟩ := f.lift_deg (mem_slice.mp y.prop)
      ((h _).mp (congrArg Subtype.val k))
    exact ⟨⟨x,dx.cast (by omega)⟩,Subtype.ext hx⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext (h.apply_apply_eq_zero _)

theorem exact_iff_slice {f : A.Hom B} {g : B.Hom C} :
    Exact f g ↔ ∀ i, Exact (f.slice i) (g.slice i) := by
  refine ⟨fun h i => exact_sliceMap h i i i (add_zero _) (add_zero _), fun h => exact_of_deg ?_ ?_⟩
  · intro x
    apply part_ext; intro i
    rw [map_zero,Hom.part_apply₀,Hom.part_apply₀]
    exact congrArg Subtype.val ((h i).apply_apply_eq_zero ⟨_,deg_part ..⟩)
  · intro i y dy e
    obtain ⟨x,hx⟩ := (h i ⟨y,dy⟩).mp (Subtype.ext e)
    exact ⟨x,congrArg Subtype.val hx⟩

theorem exact_tw_left (h : Exact f g) (n : ℤ) : Exact ⇑(tw n f) g := by
  intro y
  rw [h]
  constructor <;> rintro ⟨x,rfl⟩ <;> exact ⟨tw n x,by simp⟩

theorem exact_tw_right (h : Exact f g) (n : ℤ) : Exact f ⇑(tw n g) :=
  fun y => by rw [Hom.tw_apply,tw_eq_zero,h]

theorem Vanishes.of_exact (h : Exact f g)
    (a : A.Vanishes (k-i)) (c : C.Vanishes (k+j)) : B.Vanishes k := by
  intro x dx
  obtain ⟨x,d,rfl⟩ := f.lift_deg dx ((h x).mp (c (g.deg dx)))
  rw [a d,map_zero]

theorem Vanishes.of_exact₀ {f : A.Hom B} {g : B.Hom C} (h : Exact f g)
    (a : A.Vanishes k) (c : C.Vanishes k) : B.Vanishes k :=
  .of_exact h (by simpa) (by simpa)

theorem GE.of_exact (h : Exact f g)
    (a : A.GE (k-i)) (c : C.GE (k+j)) : B.GE k :=
  fun _ e => .of_exact h (a (by omega)) (c (by omega))

theorem GE.of_exact₀ {f : A.Hom B} {g : B.Hom C} (h : Exact f g)
    (a : A.GE k) (c : C.GE k) : B.GE k :=
  .of_exact h (by simpa) (by simpa)

theorem LE.of_exact (h : Exact f g)
    (a : A.LE (k-i)) (c : C.LE (k+j)) : B.LE k :=
  fun _ e => .of_exact h (a (by omega)) (c (by omega))

theorem LE.of_exact₀ {f : A.Hom B} {g : B.Hom C} (h : Exact f g)
    (a : A.LE k) (c : C.LE k) : B.LE k :=
  .of_exact h (by simpa) (by simpa)

theorem injective_sliceMap_of_exact (h : Exact f g) (a : A.Vanishes (k-i)) (l e) :
    Injective (g.sliceMap k l e) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x,dx⟩ h0
  obtain ⟨y,dy,rfl⟩ := f.lift_deg (mem_slice.mp dx) ((h x).mp (congrArg Subtype.val h0))
  exact Subtype.ext (show f y = 0 by rw [a dy,map_zero])

theorem surjective_sliceMap_of_exact (h : Exact f g) (c : C.Vanishes (k+j)) (l e) :
    Surjective (f.sliceMap l k e) := by
  rintro ⟨x,dx⟩
  have dx := mem_slice.mp dx
  obtain ⟨x,d,rfl⟩ := f.lift_deg dx ((h x).mp (c (g.deg dx)))
  exact ⟨⟨x,d.cast (by omega)⟩,Subtype.ext rfl⟩

end

variable {i' j' k' l m n : ℤ} {f : A.Hom B i} {g : B.Hom C j} {h : C.Hom A k}
  {f' : A'.Hom B' i'} {g' : B'.Hom C' j'} {h' : C'.Hom A' k'}

/-- Invariance of exactness under isomorphism, provided the squares commute. -/
theorem exact_equiv (u : A.Hom A' l) (v : B.Hom B' m) (w : C.Hom C' n)
    (e : ∀ x, f' (u x) = v (f x)) (d : ∀ x, g' (v x) = w (g x))
    (a : Surjective u) (b : Bijective v) (c : Injective w) :
    Exact f g ↔ Exact f' g' := by
  unfold Exact
  rw [b.2.forall]
  apply forall_congr'
  intro x
  rw [d,show w (g x) = 0 ↔ g x = 0 by rw [← map_zero w,c.eq_iff]]
  apply iff_congr Iff.rfl
  rw [Set.mem_range,Set.mem_range,a.exists]
  simp only [e,b.1.eq_iff]

/-- A periodic long exact sequence. -/
structure LES (f : A.Hom B i) (g : B.Hom C j) (h : C.Hom A k) : Prop where
  left : Exact h f
  middle : Exact f g
  right : Exact g h

namespace LES

variable (s : LES f g h)
include s

theorem rotate : LES g h f := ⟨s.middle,s.right,s.left⟩

theorem tw_left (n : ℤ) : LES (tw n f) g h :=
  ⟨exact_tw_right s.left _,exact_tw_left s.middle _,s.right⟩

theorem tw_middle (n : ℤ) : LES f (tw n g) h := (s.rotate.tw_left n).rotate.rotate

theorem tw_right (n : ℤ) : LES f g (tw n h) := (s.rotate.rotate.tw_left n).rotate

theorem bijective_iff : Bijective f ↔ ∀ x : C, x = 0 := by
  rw [Bijective,injective_iff_map_eq_zero f]
  constructor
  · rintro ⟨a,b⟩ x
    obtain ⟨x',rfl⟩ := (s.right x).mp (a _ (s.left.apply_apply_eq_zero _))
    obtain ⟨x,rfl⟩ := b x'
    exact s.middle.apply_apply_eq_zero x
  · refine fun c => ⟨fun x e => ?_,fun x => (s.middle x).mp (c _)⟩
    obtain ⟨y,rfl⟩ := (s.left x).mp e
    rw [c y,map_zero]

theorem bijective_sliceMap (r t e)
    (c : C.Vanishes (r-k)) (c' : C.Vanishes (t+j)) :
    Bijective (f.sliceMap r t e) :=
  ⟨injective_sliceMap_of_exact s.left c _ _,surjective_sliceMap_of_exact s.middle c' _ _⟩

omit s
variable (s' : LES f' g' h')
variable (u : A.Hom A' l) (v : B.Hom B' m) (w : C.Hom C' n)
    (ef : ∀ x, f' (u x) = v (f x))
    (eg : ∀ x, g' (v x) = w (g x))
    (eh : ∀ x, h' (w x) = u (h x))
include ef eg eh

theorem equiv (a : Bijective u) (b : Bijective v) (c : Bijective w) :
    LES f g h ↔ LES f' g' h' := by
  have d1 := exact_equiv w u v eh ef c.2 a b.1
  have d2 := exact_equiv u v w ef eg a.2 b c.1
  have d3 := exact_equiv v w u eg eh b.2 c a.1
  exact ⟨fun s => ⟨d1.mp s.left,d2.mp s.middle,d3.mp s.right⟩,
    fun s => ⟨d1.mpr s.left,d2.mpr s.middle,d3.mpr s.right⟩⟩

include s s'

theorem injective_middle (a : Injective u) (c : Bijective w) : Injective v := by
  rw [injective_iff_map_eq_zero]
  intro x e
  obtain ⟨x,rfl⟩ := (s.middle x).mp (c.1 (by rw [← eg,e,map_zero,map_zero]))
  obtain ⟨y,d⟩ := (s'.left (u x)).mp (by rw [ef,e])
  obtain ⟨y,rfl⟩ := c.2 y
  obtain rfl : h y = x := a ((eh y).symm.trans d)
  exact s.left.apply_apply_eq_zero y

theorem surjective_middle (a : Bijective u) (c : Surjective w) : Surjective v := by
  intro x
  obtain ⟨y,e⟩ := c (g' x)
  obtain ⟨y,rfl⟩ := (s.right y).mp (a.1 (by rw [← eh,e,s'.right.apply_apply_eq_zero,map_zero]))
  obtain ⟨z,d⟩ := (s'.middle (x - v y)).mp (by rw [map_sub,eg,e,sub_self])
  obtain ⟨z,rfl⟩ := a.2 z
  exact ⟨f z + y,by rw [map_add,← ef,d,sub_add_cancel]⟩

theorem bijective_middle (a : Bijective u) (c : Bijective w) : Bijective v :=
  ⟨s.injective_middle s' u v w ef eg eh a.1 c,
    s.surjective_middle s' u v w ef eg eh a c.2⟩

theorem bijective_left (b : Bijective v) (c : Bijective w) : Bijective u :=
  s.rotate.rotate.bijective_middle s'.rotate.rotate w u v eh ef eg c b

theorem bijective_right (a : Bijective u) (b : Bijective v) : Bijective w :=
  s.rotate.bijective_middle s'.rotate v w u eg eh ef b a

end LES

/-- Short exact sequence. -/
structure SES (f : A.Hom B) (g : B.Hom C) : Prop where
  injective : Injective f
  exact : Exact f g
  surjective : Surjective g

namespace SES

variable {f : A.Hom B} {g : B.Hom C}

theorem iff_les : SES f g ↔ LES f g (0 : C.Hom A i) := by
  constructor
  · intro s
    refine ⟨fun x => ?_,s.exact,fun x => ⟨fun _ => s.surjective x,fun _ => rfl⟩⟩
    rw [Set.mem_range,show f x = 0 ↔ x = 0 by rw [← map_zero f,s.injective.eq_iff]]
    simp [eq_comm]
  · intro s
    refine ⟨(injective_iff_map_eq_zero f).mpr ?_,s.middle,fun x => (s.right x).mp rfl⟩
    intro x h
    obtain ⟨_,rfl⟩ := (s.left _).mp h
    rfl

theorem iff_slice : SES f g ↔ ∀ i, Injective (f.slice i) ∧ Exact (f.slice i) (g.slice i) ∧
    Surjective (g.slice i) := by
  rw [forall_and,forall_and,← f.injective_iff_slice,← exact_iff_slice,← g.surjective_iff_slice]
  exact ⟨fun s => ⟨s.injective,s.exact,s.surjective⟩,fun s => ⟨s.1,s.2.1,s.2.2⟩⟩

variable (s : SES f g)
include s

theorem zero : ∀ x, g (f x) = 0 := s.exact.apply_apply_eq_zero

theorem vanishes (a : A.Vanishes i) (c : C.Vanishes i) : B.Vanishes i :=
  .of_exact₀ s.exact a c

theorem ge (a : A.GE i) (c : C.GE i) : B.GE i :=
  .of_exact₀ s.exact a c

theorem le (a : A.LE i) (c : C.LE i) : B.LE i :=
  .of_exact₀ s.exact a c

theorem ge_iff : B.GE i ↔ A.GE i ∧ C.GE i :=
  ⟨fun b => ⟨b.of_injective f s.injective,b.of_surjective g s.surjective⟩,
    fun h => s.ge h.1 h.2⟩

theorem le_iff : B.LE i ↔ A.LE i ∧ C.LE i :=
  ⟨fun b => ⟨b.of_injective f s.injective,b.of_surjective g s.surjective⟩,
    fun h => s.le h.1 h.2⟩

def lift (u : D.Hom B i) (h : ∀ x, g (u x) = 0) : D.Hom A i :=
  f.lift u s.injective fun x => (s.exact _).mp (h x)

def desc (u : B.Hom D i) (h : ∀ x, u (f x) = 0) : C.Hom D i :=
  g.desc u s.surjective fun x e => by obtain ⟨y,rfl⟩ := (s.exact _).mp e; exact h y

@[simp] theorem apply_lift (u : D.Hom B i) (h x) : f (s.lift u h x) = u x :=
  Hom.apply_lift ..

@[simp] theorem desc_apply (u : B.Hom D i) (h x) : s.desc u h (g x) = u x :=
  Hom.desc_apply ..

omit s

variable {f' : A'.Hom B'} {g' : B'.Hom C'} (s' : SES f' g')
  (u : A.Hom A' l) (v : B.Hom B' m) (w : C.Hom C' n)
  (ef : ∀ x, f' (u x) = v (f x)) (eg : ∀ x, g' (v x) = w (g x))
include ef eg

theorem equiv (a : Bijective u) (b : Bijective v) (c : Bijective w) :
    SES f g ↔ SES f' g' := by
  rw [iff_les (i:=0),iff_les (i:=0)]
  exact LES.equiv u v w ef eg (by simp) a b c

include s s'

theorem bijective_left (b : Bijective v) (c : Bijective w) : Bijective u :=
  ((iff_les (i:=0)).mp s).bijective_left ((iff_les (i:=0)).mp s') u v w ef eg (by simp) b c

theorem bijective_middle (a : Bijective u) (c : Bijective w) : Bijective v :=
  ((iff_les (i:=0)).mp s).bijective_middle ((iff_les (i:=0)).mp s') u v w ef eg (by simp) a c

theorem bijective_right (a : Bijective u) (b : Bijective v) : Bijective w :=
  ((iff_les (i:=0)).mp s).bijective_right ((iff_les (i:=0)).mp s') u v w ef eg (by simp) a b

end SES

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
