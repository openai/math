module

public import OAI.NumberTheory.Langlands.Keep
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Bearings
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Crimson
public import OAI.NumberTheory.Langlands.Chinaware
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Cast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
Absolute term estimates securing Bearings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Jetstream
open scoped Ac

private lemma documented {I : Type} {s : PIT.Station I} {M : Machine I} {p : Lamps M}
    (f : Foundation s p) {z A μ} (w : s.F.White z) (h : Band.Foot s z A μ) :
    Mark s z A μ ∧ Auth s A (fun i => Office.file M i (A i)) := by
  refine ⟨⟨w,h.width,h.allowed, ?_, ?_,h.trim⟩, ?_⟩
  · exact h.badge.mono fun _ u => ⟨u.1,u.2.1.1⟩
  · exact h.badge.mono fun _ u => u.2.2
  · exact f.wealth.file (h.width.le.mono fun _ => w.nonneg.trans)

private lemma cool {I : Type} {s : PIT.Station I} {c : I → ℝ} {μ : I → Marker}
    {L : I → Type*} [∀ i, Lattice (L i)] [∀ i, Ranked (L i)]
    {A B : ∀ i, L i} (h : s.Melts c μ A B) :
    Tendsto (fun i => (c i / s.unit μ i) * rdist (A i) (B i)) s.U.f (nhds 0) := by
  simpa only [rdist, mul_add, div_mul_eq_mul_div, add_zero] using h.1.add h.2


variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι} {n : ℕ}

namespace Arena.Trail

theorem crestA_deg (k : a.Trail) (i : I) (P : Plate k.office.lamp) (A : Tokens) :
    k.crestA i P (deg A) = (k.twins i).fleet.priceA (a.j.level i) (deg A)
      (fun j => P.signed ⟨i,j⟩ A (Office.file k.engine ⟨i,j⟩ A)) := by
  simp only [crestA, Plate.fund_deg, undeg_deg]

variable [VelocityKit.{0}] [AddCommGroup D]

theorem bearings (k : a.Trail) (m : a.Estate) (v : a.Vitrified) (b : a.Burnished) :
    k.Bearings where
  open_ := k.opening
  foot := m.foot k
  units := m.unit_foot k
  good := .of_forall fun i => ((m.ep k).aboard.furnished i).toGood
  roast {z d} _ := by
    obtain ⟨n,r⟩ := (v.right k).roasty d
    exact ⟨n, fun _ _ u _ _ => r true u⟩
  files live := documented (m.ep k).aboard.toFoundation
    (m.key.basic.heading.bright live).1
  track live h op side := by
    have w := (m.key.basic.heading.bright live).1
    obtain ⟨u,r⟩ := documented m.key.aboard.toFoundation w h
    have r' := (documented (m.ep k).aboard.toFoundation w (m.foot k h)).2
    simp only [crest_deg, crestA_deg]
    exact cool (b k u op live r r' side)

end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
