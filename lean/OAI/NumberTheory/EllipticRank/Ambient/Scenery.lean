module

public import OAI.NumberTheory.RankCircuits.Square.Station
public import OAI.NumberTheory.EllipticRank.Gate.Theater

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField
open scoped Classical

/-- Ordinary data, before making the marker list and script. This
configuration fixes the stock lane type (including padding), arithmetic
pressure, retained places and reduction duration. -/
structure Scenery extends StationField where
  kit : Square.Kit K
  L : Type
  [finite : Finite L]
  [nonempty : Nonempty L]
  primes : Finset Nat.Primes
  q : Nat.Primes
  q_mem : q ∈ primes
  pad : ℕ
  [pad_pos : NeZero pad]
  bar : ℝ
  K0 : ℝ
  dial : Gate.Dial
  stock : Housing.Stock dial.d
  fits : Housing.Fits dial.toEnv stock
  lane_fit : (Nat.card (Fin pad × (L × Arch K)) : ℝ) ≤ dial.s⁻¹
  pad_fit : pad ≤ dial.I.G
  prime_fit : primes.card ≤ dial.I.l
  depth_fit : 0 ≤ bar ∧ 2 * bar ≤ dial.I.B
  scene : Scene
  costs : Config.Costs scene K
  desk : DeskTheory.Proof.Kit costs
  chart : Wind.Chart scene (Housing.Axis dial.d)

attribute [instance] Scenery.finite Scenery.nonempty Scenery.pad_pos

namespace Scenery
variable (s : Scenery)

abbrev Rows := s.L × Arch s.K
abbrev Pad := Fin s.pad

@[implicit_reducible] def stage : Gate.Stage where
  toDial := s.dial
  stock := s.stock
  fits := s.fits
  D := s.Pad × s.Rows
  card := s.lane_fit
  ratio := s.pad
  ratio_ge := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s.pad)
  ratio_le := by exact_mod_cast s.pad_fit

def retain : Finset (FinPlace s.K) := s.primes.sigma fun _ => Finset.univ

@[simp] theorem retain_card :
    s.retain.card = s.primes.card * Module.finrank ℚ s.K := by
  simp [retain, FinEmb, Embeddings.card]

@[simp] theorem mem_retain (x : FinPlace s.K) :
    x ∈ s.retain ↔ x.1 ∈ s.primes := by simp [retain]

@[implicit_reducible] def theater : Gate.Theater where
  toStage := s.stage
  K := s.K
  scene := s.scene
  C := s.costs
  kit := s.desk
  frame := s.chart
  retain := s.retain
  wt_le := by
    simp only [retain_card, Nat.cast_mul, DeskTheory.wt]
    rw [mul_assoc, mul_inv_cancel₀, mul_one]
    · exact_mod_cast s.prime_fit
    · exact_mod_cast Module.finrank_pos (R := ℚ) (M := s.K) |>.ne'

def emb {p} (hp : p ∈ s.primes) :
    FinEmb s.K p ↪ s.retain where
  toFun v := ⟨⟨p, v⟩, (s.mem_retain _).mpr hp⟩
  inj' := fun _ _ h => sigma_mk_injective (congr_arg Subtype.val h)

def group (p : Nat.Primes) : Finset s.retain :=
  if hp : p ∈ s.primes then Finset.univ.map (s.emb hp) else ∅

theorem group_eq {p} (hp : p ∈ s.primes) :
    s.group p = Finset.univ.map (s.emb hp) := dite_eq_left hp

theorem group_mass {p} (hp : p ∈ s.primes) :
    ∑ _v ∈ s.group p, DeskTheory.wt s.K = 1 := by
  simp [group_eq _ hp, DeskTheory.wt, FinEmb, Embeddings.card, Module.finrank_pos.ne']

theorem group_disjoint {p q} (hp : p ∈ s.primes) (hq : q ∈ s.primes) (h : p ≠ q) :
    Disjoint (s.group p) (s.group q) := by
  rw [s.group_eq hp, s.group_eq hq, Finset.disjoint_left]
  rintro v hp' hq'
  obtain ⟨x,_,e⟩ := Finset.mem_map.mp hp'
  obtain ⟨y,_,f⟩ := Finset.mem_map.mp hq'
  exact h (congrArg (fun z : s.retain => z.val.fst) (e.trans f.symm))

end Scenery
end OAI.NumberTheory.EllipticRank.Casting
