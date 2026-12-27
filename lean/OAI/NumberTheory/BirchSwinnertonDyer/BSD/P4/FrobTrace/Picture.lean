module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Killed

/-!
# Geometry signature and the receiving pin

We will use two axes `x,y`. `Tile` fixes a place sector at x over p;
`Picture` adds two seams, oriented y over x, with positive (resp.
negative) times. They are drawn so on the pin there is
incidence E ⊆ G (divisor G contains E).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace

open P2 P3 SharedCat
open scoped SharedCat.Cut
abbrev I := Fin 2
abbrev x : I := 0
abbrev y : I := 1

lemma xy : x ≠ y := by decide
lemma yx : y ≠ x := xy.symm

/-- The sensor edge cut, always oriented y over x. -/
abbrev edge (ℓ : Nat.Primes) (E : Cut Seam) : Cut (STw ℓ I) :=
  LegTwist.edgeCut y x E

/-- The sensor pin cut. -/
abbrev root (ℓ : Nat.Primes) : Cut Pole →+o Cut (STw ℓ I) :=
  STw.ordPin ℓ x

structure Tile (p : Nat.Primes) where
  sector : TopologicalSpace.Clopens (PhasePlace p)
  inhabited : ∃ q : Phase p, q.place ∈ sector

variable {p : Nat.Primes}

namespace Tile

variable (U : Tile p)

def Contact (u v : TimeAxis) : Prop :=
  ∃ q : Phase p, q.place ∈ U.sector ∧ u • q = v • q

lemma contact_self (u) : U.Contact u u :=
  let ⟨q,hq⟩ := U.inhabited
  ⟨q,hq,rfl⟩

def pin (a : Cut ℝ) : Cut Pole :=
  ⟨a.val • Pole.sector (.finite p) U.sector,
    smul_nonneg a.property (Pole.sector_nonneg _ _)⟩

abbrev point : Cut Pole := U.pin 1

lemma pin_le (a : Cut ℝ) : U.pin a ≤ WKey.duration (.finite p) a :=
  smul_le_smul_of_nonneg_left (Pole.sector_le _ _) a.property

lemma pin_on (a : Cut ℝ) {q : PhasePlace p} (hq : q ∈ U.sector) :
    (U.pin a).val (PlaceOver.lab q) = a.val := by
  simp [pin,Pole.sector_lab,hq]

/-- Nonzero values occur only on our sector. -/
lemma pin_ne {a : Cut ℝ} {z} (h : (U.pin a).val z ≠ 0) :
    ∃ q ∈ U.sector, PlaceOver.lab q = z := by
  induction z using PlaceOver.lab_cases (.finite p) with
  | onLab q =>
    refine ⟨q,?_,rfl⟩
    by_contra hn
    exact h (by simp [pin,Pole.sector_lab,hn])
  | off z hn => exact (h (by simp [pin,Pole.sector_off _ _ hn])).elim

lemma point_ne : U.point.val ≠ 0 := by
  obtain ⟨q,hq⟩ := U.inhabited
  have e := U.pin_on 1 hq
  intro h
  rw [show (U.pin 1).val = 0 from h] at e
  exact zero_ne_one e

/-- Pay any cost by a sector pin plus a cost away from this sector. -/
lemma split (d : Cut Pole) :
    ∃ (e : Cut Pole) (a : Cut ℝ), d ≤ e + U.pin a ∧ apart e.val U.point.val := by
  obtain ⟨m,hm⟩ := d.val.finite_range.bddAbove
  let a : Cut ℝ := ⟨m ⊔ 0,le_sup_right⟩
  refine ⟨⟨(d.val - (U.pin a).val) ⊔ 0,le_sup_right⟩,a,?_,?_⟩
  · exact (sub_le_iff_le_add.mp (le_sup_left (a := d.val - (U.pin a).val) (b := 0)) :)
  intro z
  refine or_iff_not_imp_right.mpr ?_
  intro h
  obtain ⟨q,hq,rfl⟩ := U.pin_ne h
  simp [U.pin_on a hq]
  exact (hm (Set.mem_range_self _)).trans le_sup_left

end Tile

/-- Incidence, including at p (also available on characteristic-zero
model by detection). -/
def Through (U : Tile p) (E G : Cut Seam) : Prop :=
  ∀ {ℓ : Nat.Primes} {R : Realization} [R.World] (S : Sense R ℓ I),
    S.Killed [edge ℓ E, root ℓ U.point] (edge ℓ G)

/-- The two seams and receiving sector pin. -/
structure Picture (p : Nat.Primes) where
  U : Tile p
  E : Cut Seam
  G : Cut Seam
  e_compact : E.val.Compact
  g_compact : G.val.Compact
  e_sign : ∀ u : TimeAxis, 0 < E.val u → 0 < u.t
  g_sign : ∀ u : TimeAxis, 0 < G.val u → u.t < 0
  mass : E.val ≠ 0
  through : Through U E G

/-- Group element over the chosen place. -/
def path (h : GalAbs ℚ) (w : WeilGroup p) : GalAbs ℚ :=
  h * (ratPlace p).loc (WeilGroup.gal w) * h⁻¹

/-- A contact between the A and B seams stamps a specific degree. -/
def Stamp (K : Set (GalAbs ℚ)) (h : GalAbs ℚ) (U : Tile p)
    (A B : Cut Seam) (d : ℤ) : Prop :=
  ∀ u v : TimeAxis, 0 < A.val u → 0 < B.val v → U.Contact u v →
    ∃ (k : GalAbs ℚ) (i : WeilGroup p), k ∈ K ∧ i.deg = d ∧
      v.g⁻¹ * u.g = k * path h i * k⁻¹

/-- Colored by H; stamp is f at cross-contact (0 on the same seam). -/
structure Good (Z : Picture p) (H : OpenSubgroup (GalAbs ℚ)) (K : Set GQ)
    (h : GalAbs ℚ) (f : ℤ) : Prop where
  colorE : ∀ u : TimeAxis, 0 < Z.E.val u → u.g ∈ H
  colorG : ∀ u : TimeAxis, 0 < Z.G.val u → u.g ∈ H
  stampE : Stamp K h Z.U Z.E Z.E 0
  stampG : Stamp K h Z.U Z.G Z.G 0
  cross : Stamp K h Z.U Z.E Z.G f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace
