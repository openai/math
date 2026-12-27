module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.EdgeTint

/-!
# The trivialized cipher

Upon restriction to the mint open our cubic construction reduces to
the especially simple scalar category `Tone`. Its objects are the
trivial line and zero, its tensor is strict.

The coupling `Bolt`: a Tint on X which looks like a Tone after
restriction; extra predicate to track objects.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology

/-- State on or off (trivial line or zero). -/
@[ext]
structure Tone (X : QP ℚ) : Type 1 where
  lit : Prop

namespace Tone

variable {X : QP ℚ}

def top (X : QP ℚ) : Tone X := ⟨True⟩
def off (X : QP ℚ) : Tone X := ⟨False⟩

variable {A B C : Tone X}

@[simp] theorem lit_top : (top X).lit := trivial
@[simp] theorem not_lit_off : ¬ (off X).lit := id

theorem top_iff : A = top X ↔ A.lit :=
  ⟨by rintro rfl; exact trivial, fun h => Tone.ext (propext (iff_of_true h trivial))⟩

theorem off_iff : A = off X ↔ ¬ A.lit :=
  ⟨by rintro rfl; exact id, fun h => Tone.ext (propext (iff_of_false h id))⟩

theorem cases (A : Tone X) : A = top X ∨ A = off X :=
  (em A.lit).imp top_iff.mpr off_iff.mpr

@[ext]
structure Hom (A B : Tone X) where
  val : X.space.All → ℂ
  alg : ∀ x, AlgAt val x
  lights {x} : val x ≠ 0 → A.lit ∧ B.lit

open Classical in
def bit (A : Tone X) : X.space.All → ℂ := if A.lit then 1 else 0

theorem bit_lit (h : A.lit) : bit A = 1 := _root_.ite_eq_left h
theorem bit_not (h : ¬ A.lit) : bit A = 0 := _root_.ite_eq_right h

instance : Category (Tone X) where
  Hom := Hom
  id A := ⟨bit A, fun _ => by
    by_cases h : A.lit
    · rw [bit_lit h]; exact AlgAt.one
    · rw [bit_not h]; exact AlgAt.zero,
    fun {x} h => by
      by_cases m : A.lit
      · exact ⟨m,m⟩
      · exact (h (by rw [bit_not m]; rfl)).elim⟩
  comp f g :=
    ⟨f.val * g.val, fun _ => (f.alg _).mul (g.alg _), fun h =>
      ⟨(f.lights (left_ne_zero_of_mul h)).1, (g.lights (right_ne_zero_of_mul h)).2⟩⟩
  id_comp f := Hom.ext <| funext fun x => by
    change bit _ _ * f.val x = _
    by_cases h : f.val x = 0
    · simp [h]
    · simp [bit_lit (f.lights h).1]
  comp_id f := Hom.ext <| funext fun x => by
    change f.val x * bit _ _ = _
    by_cases h : f.val x = 0
    · simp [h]
    · simp [bit_lit (f.lights h).2]
  assoc f g h := Hom.ext (mul_assoc f.val g.val h.val)

theorem hom_ext {f g : A ⟶ B} (h : f.val = g.val) : f = g := Hom.ext h

@[simp] theorem id_val : (𝟙 A : A ⟶ A).val = bit A := rfl
@[simp] theorem comp_val (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).val = f.val * g.val := rfl

def null (A B : Tone X) : A ⟶ B :=
  ⟨0,fun _ => .zero, fun h => (h rfl).elim⟩

@[simp] theorem null_val : (null A B).val = 0 := rfl

theorem left_van (f : A ⟶ B) (h : ¬ A.lit) : f.val = 0 :=
  funext fun _ => by_contra fun k => h (f.lights k).1

theorem right_van (f : A ⟶ B) (h : ¬ B.lit) : f.val = 0 :=
  funext fun _ => by_contra fun k => h (f.lights k).2

/-- Extensionality in any category with raw scalar presentation. -/
theorem fit {C D I : Type*} [Category* C] [Category* D]
    (read : ∀ {a b : D}, (a ⟶ b) → I)
    (hr : ∀ {a b : D} {f g : a ⟶ b}, read f = read g → f = g)
    {F G : C ⥤ D}
    (ho : ∀ i, F.obj i = G.obj i)
    (hm : ∀ {i j} (u : i ⟶ j), read (F.map u) = read (G.map u)) :
    F = G := by
  cases F; cases G
  dsimp only at *
  cases funext ho
  rename_i a f _ _ g _ _
  cases show @f = @g from funext fun _ => funext fun _ => funext fun u => hr (hm u)
  rfl

theorem functor_ext {C : Type*} [Category* C] {F G : C ⥤ Tone X}
    (ho : ∀ i, (F.obj i).lit ↔ (G.obj i).lit)
    (hm : ∀ {i j} (u : i ⟶ j), (F.map u).val = (G.map u).val) :
    F = G :=
  fit (D := Tone X) (fun f => Hom.val f) hom_ext (fun i => Tone.ext (propext (ho i))) hm

instance : Mul (Tone X) := ⟨fun A B => ⟨A.lit ∧ B.lit⟩⟩

@[simp] theorem lit_mul : (A * B).lit ↔ A.lit ∧ B.lit := Iff.rfl

theorem bit_mul (A B : Tone X) : bit (A * B) = bit A * bit B := by
  classical
  by_cases h : A.lit <;> by_cases g : B.lit <;> simp [bit,h,g]

def tensor : Tone X × Tone X ⥤ Tone X where
  obj p := p.1 * p.2
  map f :=
    ⟨f.1.val * f.2.val, fun _ => (f.1.alg _).mul (f.2.alg _), fun h => by
      obtain ⟨k,l⟩ := f.1.lights (left_ne_zero_of_mul h)
      obtain ⟨m,n⟩ := f.2.lights (right_ne_zero_of_mul h)
      exact ⟨⟨k,m⟩, ⟨l,n⟩⟩⟩
  map_id _ := hom_ext (bit_mul _ _).symm
  map_comp _ _ := hom_ext (mul_mul_mul_comm ..)

@[simp] theorem tensor_val {A B : Tone X × Tone X} (f : A ⟶ B) :
    (tensor.map f).val = f.1.val * f.2.val := rfl

structure Short (A B C : Tone X) (f : X.space.All → ℂ) : Prop where
  iff : A.lit ↔ B.lit
  not : ¬ C.lit
  nonzero : A.lit → ∀ x, f x ≠ 0

variable {r : X.space.All → ℂ}

theorem Short.right (h : Short A B C r) (t : Tone X) :
    Short (A*t) (B*t) (C*t) (r * t.bit) where
  iff := and_congr_left' h.iff
  not := fun k => h.not k.1
  nonzero k := by rw [bit_lit k.2,mul_one]; exact h.nonzero k.1

theorem Short.left (h : Short A B C r) (t : Tone X) :
    Short (t*A) (t*B) (t*C) (t.bit * r) where
  iff := and_congr_right' h.iff
  not := fun k => h.not k.2
  nonzero k := by rw [bit_lit k.1,one_mul]; exact h.nonzero k.2

end Tone

variable {X U : QP ℚ}

/-- Tint trivial along e, with specified Tone. -/
@[ext]
structure Bolt (e : U ⟶ X) (P : Fabric X → Prop) where
  base : Tint X
  tag : Tone U
  good : P base.fabric
  mem y : e.hom.allApp y ∈ base.D ↔ tag.lit
  trivial (y) {v} : tag.lit →
    (base.Valid v (e.hom.allApp y) ↔ AlgAt v (e.hom.allApp y))
  blank (y) {v} : ¬ tag.lit → base.Valid v (e.hom.allApp y) →
    v =ᶠ[𝓝 (e.hom.allApp y)] 0

namespace Bolt

variable {e : U ⟶ X} {P : Fabric X → Prop}

instance : Category (Bolt e P) where
  Hom A B := A.base ⟶ B.base
  id _ := 𝟙 _
  comp f g := f ≫ g
  id_comp := fun f => Category.id_comp f
  comp_id := fun f => Category.comp_id f
  assoc := fun f g h => Category.assoc f g h

variable {A B C : Bolt e P}

@[instance_reducible] def showBase : Bolt e P ⥤ Tint X where
  obj := base
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Raw scalar. -/
def read (f : A ⟶ B) := (showBase.map f).val

theorem hom_ext {f g : A ⟶ B} (h : read f = read g) : f = g := Tint.hom_ext h

@[simp] theorem read_id : read (𝟙 A) = mask A.base.D := rfl

@[simp] theorem read_comp (f : A ⟶ B) (g : B ⟶ C) :
    read (f ≫ g) = read f * read g := rfl

theorem functor_ext {C : Type*} [Category* C] {F G : C ⥤ Bolt e P}
    (ho : ∀ i, F.obj i = G.obj i)
    (hm : ∀ {i j} (u : i ⟶ j), read (F.map u) = read (G.map u)) :
    F = G :=
  Tone.fit (fun f => read f) hom_ext ho hm

theorem lights (f : A ⟶ B) {y} (h : read f (e.hom.allApp y) ≠ 0) :
    A.tag.lit ∧ B.tag.lit :=
  let m := by_contra fun k => h ((showBase.map f).van k)
  ⟨(A.mem y).mp ((showBase.map f).sub m), (B.mem y).mp m⟩

theorem alg (f : A ⟶ B) (y) : AlgAt (read f ∘ e.hom.allApp) y := by
  by_cases h : A.tag.lit ∧ B.tag.lit
  · have hv := (showBase.map f).valid ((A.trivial y h.1).mpr AlgAt.one)
    rw [mul_one] at hv
    exact ((B.trivial y h.2).mp hv).comp e.hom
  · have z : read f ∘ e.hom.allApp = 0 :=
      funext fun _ => by_contra fun k => h (lights f k)
    rw [z]; exact AlgAt.zero

@[instance_reducible] def rest : Bolt e P ⥤ Tone U where
  obj := tag
  map f := ⟨read f ∘ e.hom.allApp, alg f, lights f⟩
  map_id A := Tone.hom_ext <| funext fun y => by
    change mask _ _ = Tone.bit _ _
    classical
    by_cases h : A.tag.lit
    · simp [Tone.bit,h,(A.mem y).mpr h]
    · simp [Tone.bit,h,mask_out ((A.mem y).not.mpr h)]
  map_comp _ _ := Tone.hom_ext <| funext fun _ => rfl

structure Short (A B C : Bolt e P) (r s : X.space.All → ℂ) : Prop where
  short : Tint.Short A.base B.base C.base r s
  lit : Tone.Short A.tag B.tag C.tag (r ∘ e.hom.allApp)

/-- A closed shade whose gauge is trivialized over U,
support full or disjoint there. -/
@[instance_reducible] def ofShade
    (s : Scale X) (D : Set X.space.All)
    (hg : P (Tint.shade s D).fabric)
    (lit : Prop)
    (closed : IsClosed D)
    (reg : ∀ y, s.Reg 1 (e.hom.allApp y))
    (full : lit → D = Set.univ)
    (blank : ¬ lit → ∀ y, e.hom.allApp y ∉ D) :
    Bolt e P where
  base := Tint.shade s D
  tag := ⟨lit⟩
  good := hg
  mem y := by
    change _ ∈ D ↔ lit
    by_cases h : lit
    · simp [full h,h]
    · simp [h, blank h y]
  trivial y _ h := by
    rw [full h, Tint.shade_full]
    constructor
    · intro k
      simpa using (reg y).ratio one_ne_zero k
    · intro k
      have hy := s.fabric.smul k (reg y)
      rw [smul_eq_mul, mul_one] at hy
      exact hy
  blank y _ h :=
    (Tint.shade_zero (closed.isOpen_compl.mem_nhds (blank h _))).mp

end Bolt


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
