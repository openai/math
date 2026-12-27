module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RawOps

/-!
# Biproducts over fibers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

variable {X Y : Type} (f : Y → X) (S : Y → DG)

/-- Graded product over one fiber. -/
abbrev fan (x : X) : DG := DG.prodAll fun j : {y // f y = x} ↦ S j

/-- Finite fibers. -/
abbrev FinFiber : Prop := ∀ x, {y | f y = x}.Finite

namespace fan

variable {x x' : X}

def ins (y) : (S y).Hom (fan f S (f y)) :=
  DG.prodAll.single (fun j : {z // f z = f y} ↦ S j) ⟨y,rfl⟩

variable {f S}

/-- Coordinate with explicit point and fiber witness. -/
def coord (y) (h : f y = x) : (fan f S x).Hom (S y) :=
  DG.prodAll.eval (fun j : {z // f z = x} ↦ S j) ⟨y,h⟩

theorem coord_apply (y) (h : f y = x) (a : fan f S x) :
    coord y h a = a ⟨y,h⟩ := rfl

@[simp] theorem coord_ins_same (y a) : coord y rfl (ins f S y a) = a :=
  by rw [coord_apply, ins, DG.prodAll.single_same]

theorem coord_ins_ne {y z : Y} (ne : z ≠ y) (h : f z = f y) (a) :
    coord z h (ins f S y a) = 0 :=
  by rw [coord_apply, ins, DG.prodAll.single_ne (fun e ↦ ne (congrArg Subtype.val e))]

theorem ins_injective (y) : Function.Injective (ins f S y) :=
  Function.LeftInverse.injective (coord_ins_same y)

theorem ext {a b : fan f S x} (h : ∀ y e, coord y e a = coord y e b) : a = b :=
  DG.prodAll.ext (fun _ ↦ h _ _)

theorem coord_along (e : x = x') (y) (h : f y = x') (a) :
    coord y h (alongDG (fan f S) e a) = coord y (h.trans e.symm) a := by
  cases e; rfl

-- Finite sum induction as in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Plate/DGProducts.lean` (pi.sum_single).
theorem single_ind (hf : FinFiber f) (P : ∀ x, fan f S x → Prop)
    (zero : ∀ x, P x 0) (add : ∀ x a b, P x a → P x b → P x (a+b))
    (single : ∀ y a, P (f y) (ins f S y a)) :
    ∀ x t, P x t := by
  intro x t
  let : Fintype {y // f y = x} := (hf x).fintype
  have e : ∑ j, DG.prodAll.single _ j (t j) = t := by
    ext i
    rw [DG.prodAll.sum_apply, Finset.sum_eq_single i]
    · exact DG.prodAll.single_same ..
    · exact fun _ _ ne ↦ DG.prodAll.single_ne ne.symm _
    · simp
  rw [← e]
  refine Finset.sum_induction _ _ (add x) (zero x) ?_
  rintro ⟨y,rfl⟩ _
  exact single y _

theorem exists_coords (hf : FinFiber f) (a : ∀ y, f y = x → S y) :
    ∃ t : fan f S x, ∀ y h, coord y h t = a y h :=
  letI : Finite {y // f y = x} := hf x
  ⟨⟨fun j ↦ a j j.property, DG.joint_finite _⟩, fun _ _ ↦ rfl⟩

theorem vanishes {i} (h : ∀ y, f y = x → (S y).Vanishes i) :
    (fan f S x).Vanishes i :=
  DG.prodAll.vanishes fun j ↦ h j j.property

theorem vanishes_iff {i} : (fan f S x).Vanishes i ↔ ∀ y, f y = x → (S y).Vanishes i := by
  refine ⟨?_, vanishes⟩
  rintro h y rfl a d
  exact ins_injective (f := f) (S := S) y (by rw [h ((ins f S y).deg₀ d), map_zero])

theorem empty (h : ∀ y, f y ≠ x) (a : fan f S x) : a = 0 :=
  ext fun y e ↦ (h y e).elim

variable {T : X → DG} (hf : FinFiber f) (u : ∀ y, S y →+ T (f y))

def merge (x) : fan f S x →+ T x :=
  letI : Fintype {y // f y = x} := (hf x).fintype
  .mk' (fun a ↦ ∑ j : {y // f y = x}, alongDG T j.property (u j (a j))) (by
    intros; simp [Finset.sum_add_distrib])

@[simp] theorem merge_ins (y a) :
    merge hf u _ (ins f S y a) = u y a := by
  let : Fintype {z // f z = f y} := (hf _).fintype
  change ∑ j : {z // f z = f y}, alongDG T j.property (u j (ins f S y a j)) = _
  rw [Finset.sum_eq_single ⟨y,rfl⟩]
  · simp [ins]
  · intro _ _ ne
    rw [ins, DG.prodAll.single_ne ne, map_zero, map_zero]
  · simp

theorem merge_deg {k} (h : ∀ y, (S y).OfDeg (T (f y)) k (u y)) (x) :
    (fan f S x).OfDeg (T x) k (merge hf u x) := by
  intro i a d
  unfold merge
  apply DG.deg_sum
  exact fun j _ ↦ DG.Hom.deg₀ _ (h j ((DG.prodAll.deg_iff _).mp d j))

def mergeHom {k} (m : ∀ y, (S y).Hom (T (f y)) k) (x) :
    (fan f S x).Hom (T x) k where
  toAddMonoidHom := merge hf (fun y ↦ (m y).toAddMonoidHom) x
  map_deg := merge_deg hf _ (fun y ↦ (m y).map_deg) x
  d_map := by
    let v := fun y ↦ (m y).toAddMonoidHom
    refine single_ind hf (fun x a ↦ (T x).d (merge hf v x a) =
      tw k (merge hf v x ((fan f S x).d a))) ?_ ?_ ?_ x
    · simp
    · intros; simp [*]
    · intro y a
      rw [DG.Hom.d_apply₀, merge_ins, merge_ins]
      exact (m y).d_map a

@[simp] theorem mergeHom_ins {k} (m : ∀ y, (S y).Hom (T (f y)) k) (y a) :
    mergeHom hf m _ (ins f S y a) = m y a :=
  merge_ins ..

end fan
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
