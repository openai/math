module

public import OAI.NumberTheory.BSD.Base
public import OAI.NumberTheory.BSD.C11.Tors
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

@[expose] public section
set_option autoImplicit false
noncomputable section
open Function OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
namespace OAI.NumberTheory.BSD.C11.D


/-- Site set. One copy of the torsion tuples on the axes ι per summand. -/
abbrev Site (ι S : Type) := S × (ι → Tors)

variable {C : Stage} {V : C.Obj} {ι S : Type}

/--
Action by site-functions and translations of the torsion tuple, on one
carrier V. The scalar system on the whole category is used to ensure that
constant functions act on every cut.
-/
structure Display (V : C.Obj) (ι S : Type) where
  scal : C.Scalars Kalg
  ρ : (Site ι S → Kalg) →+* V.End
  constant (c : Kalg) : ρ (fun _ => c) = scal.map V c
  shift : (ι → Tors) → V.End
  shift_zero : shift 0 = 1
  shift_add (b c : ι → Tors) : shift (b + c) = shift b * shift c
  shift_mul (b : ι → Tors) (f : Site ι S → Kalg) :
    shift b * ρ f = ρ (fun p => f (p.1, p.2 + b)) * shift b

namespace Display

variable (g : Display V ι S)

/-- Project to a set of summands. -/
def proj (I : Set S) : V.End :=
  g.ρ (fun p => I.indicator (fun _ => 1) p.1)

/-- A sum of summands as a cut on V. -/
def sector (I : Set S) : V.Cut := (g.proj I).range

@[simp]
lemma shift_neg_mul (b : ι → Tors) : g.shift (-b) * g.shift b = 1 := by
  rw [← g.shift_add, neg_add_cancel, g.shift_zero]

@[simp]
lemma shift_mul_neg (b : ι → Tors) : g.shift b * g.shift (-b) = 1 := by
  rw [← g.shift_add, add_neg_cancel, g.shift_zero]

lemma shift_bijective (b : ι → Tors) : Bijective (g.shift b) :=
  ⟨LeftInverse.injective (g := g.shift (-b))
      (fun v => DFunLike.congr_fun (g.shift_neg_mul b) v),
    fun v => ⟨g.shift (-b) v, DFunLike.congr_fun (g.shift_mul_neg b) v⟩⟩

lemma proj_mul_proj (I J : Set S) : g.proj I * g.proj J = g.proj (I ∩ J) := by
  unfold proj
  rw [← map_mul]
  congr 1
  funext p
  by_cases h : p.1 ∈ I <;> by_cases j : p.1 ∈ J <;> simp [h, j]

lemma shift_mul_proj (b : ι → Tors) (I : Set S) :
    g.shift b * g.proj I = g.proj I * g.shift b :=
  g.shift_mul b _

lemma rho_mul_proj (f : Site ι S → Kalg) (I : Set S) :
    g.ρ f * g.proj I = g.proj I * g.ρ f := by
  unfold proj; rw [← map_mul, ← map_mul, mul_comm]

lemma mem_sector {v : V} {I : Set S} : v ∈ g.sector I ↔ g.proj I v = v := by
  rw [sector, Hom.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    change (g.proj I * g.proj I) x = _
    rw [g.proj_mul_proj, Set.inter_self]
  · exact fun h => ⟨v,h⟩

end Display
end OAI.NumberTheory.BSD.C11.D
