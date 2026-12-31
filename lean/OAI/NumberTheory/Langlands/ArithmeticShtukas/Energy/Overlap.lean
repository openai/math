module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Lens.Laws
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Display.Showroom
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Surface
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! On panels, cone-energy depends Lipschitzly on range; pay grade overlap. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open scoped Ac
open CategoryTheory Limits

variable {A : Ac.{0}} [Abel A] [Measured A] {C : TriCat.{0}}
  {L : AF A C.ac} {X Y Z : A} {B T : C}

local notation "L*" f:max => Mor.untri (AF.map L f)
local notation "ℓ" => len A

omit [Measured A] in
theorem under (p : Board X) {f : Mor X Z} {g : Mor Y Z}
    (le : f.range ≤ g.range) (t : C.unpack (L Z) ⟶ B) :
    Under ((L* f) ≫ t) ((L* g) ≫ t) := by
  obtain ⟨e, rfl⟩ := p.factor f g le
  rw [AF.map_seq, Mor.untri_seq, Category.assoc]
  exact ⟨_, rfl⟩

namespace Lens

variable (ω : Lens) {P : Price C} {w : C → ℝ} (hc : P.Capped w 1)
  {k : ℝ} (r : Display P L k)
include hc r

local notation "Φ" => ω.E P w

/-- Range distance pays. Precompose both panel arrows to trim to the intersection;
price the two cone changes by cost; identify cones after adjoining shifted sources. -/
theorem range (p : Board X) (q : Board Y)
    (f : Mor X Z) (g : Mor Y Z) (t : C.unpack (L Z) ⟶ B) :
    Φ ((L* f) ≫ t) ≤ Φ ((L* g) ≫ t) + 4 * k * (ℓ).sbDist f.range g.range := by
  obtain ⟨a, ra, ma⟩ := p.trim f g.range
  obtain ⟨b, rb, mb⟩ := q.trim g f.range
  rw [inf_comm] at rb mb
  have eq := ra.trans rb.symm
  have h := ω.shear hc (under p eq.le t) (under q eq.ge t)
  simp only [AF.map_seq, Mor.untri_seq, Category.assoc] at h
  have d : (ℓ).sbDist f.range g.range = (ℓ X - (ℓ).rk a) + (ℓ Y - (ℓ).rk b) := by
    rw [ma, mb, Length.sbDist, Length.rk, Length.rk]
    linarith only [(ℓ).modular f.range g.range]
  rw [d]
  linarith only [h, (abs_le.mp (ω.pre hc (L* a) ((L* f) ≫ t))).2,
    (abs_le.mp (ω.pre hc (L* b) ((L* g) ≫ t))).1, r.cost a, r.cost b]

variable (p : Board X) (h : C.unpack (L X) ⟶ T)

variable (P w) in
def level (U : Sb X) := Φ ((L* (p.cover U).choose) ≫ h)

local notation "F" => ω.level P w p h

section Ends
omit [Measured A] r
private theorem lvl (U : Sb X) {u : Mor X X} (hu : u.range = U) :
    F U = Φ ((L* u) ≫ h) := by
  have eq := (p.cover U).choose_spec.trans hu.symm
  exact ω.shear hc (under p eq.le h) (under p eq.ge h)

theorem base : F ⊥ = 0 := by
  rw [ω.lvl hc p h ⊥ (Mor.range_zero ..), AF.map_zero, Mor.untri_zero, zero_comp, zero]

theorem top : F ⊤ = Φ h := by
  rw [ω.lvl hc p h ⊤ (Mor.range_aid _), AF.map_aid, Mor.untri_aid, Category.id_comp]

end Ends

/-- Energy increase over one tread of a filtration.

* U ≤ V in a panel X. The level F V is energy of h precomposed with an endomorphism
  presenting V.
* m projects h to a local test on coefficient arrow d out of X.
  We track how closely d on V overlaps the marked arrow (c ≫ f).
* Pay using the triangle step: after postcomposing by m we get a test at d,
  thus can estimate by comparison; strip error paid by gain = length of V/U. -/
theorem overlap (q : Board Y)
    {U V : Sb X} (a : Mor X Y) (d : Mor X Z) (c : Mor Y Y) (f : Mor Y Z)
    (mono : V ⊓ a.ker = U)
    (clean : U ≤ (d - (a ≫ₐ f)).ker)
    (t : C.unpack (L Z) ⟶ B)
    (low : P.Low (1 / 8) B) (m : T ⟶ B) (sq : h ≫ m = (L* d) ≫ t) :
    let R := a.push V
    let excess := (ℓ).sb R - (ℓ).sb (R ⊓ c.range)
    let flaw := (ℓ).sb ((d - (a ≫ₐ f)).push V)
    let gain := (ℓ).sb V - (ℓ).sb U
    F V - F U ≤ Φ ((L* (c ≫ₐ f)) ≫ t) +
      4 * k * ((ℓ).sb c.range - gain + 2 * (excess + flaw)) +
      3 * ω.ε^2 * (8 * (k * gain)) := by
  obtain ⟨u, rfl⟩ := p.cover U
  obtain ⟨v, rfl⟩ := p.cover V
  obtain ⟨le, kill, rk, gap⟩ := grade u v a d c f mono clean
  have sq' (e : Mor X X) : ((L* e) ≫ h) ≫ m = (L* (e ≫ₐ d)) ≫ t := by
    rw [AF.map_seq, Mor.untri_seq, Category.assoc, Category.assoc, sq]
  have g := ω.step hc (under p le h) (p := m)
    (by rw [sq', kill, AF.map_zero, Mor.untri_zero, zero_comp])
  rw [add_assoc, sq'] at g
  dsimp only
  rw [sub_le_iff_le_add', ω.lvl hc p h _ (u := u) rfl, ω.lvl hc p h _ (u := v) rfl]
  refine g.trans (add_le_add le_rfl (add_le_add ?_ ?_))
  · exact (ω.range hc r p q ..).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left gap (mul_nonneg (by norm_num) r.nn)))
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (r.strip _ _ low ω.low ω.width ω.high).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rk r.nn) (by norm_num))

end Lens
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
