module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Piers
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Probe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Context
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Swap beacon

Along an ultrafilter, a finite collection of hook tests whose shadows detect a pin edge
from the left and the right, with the cost inequality for swapping a pin for a small
fee coin. Only the pin region is needed; tail charges later via translation.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

open Script Twist Filter
open scoped Ac

structure Beacon (P : Type) (A : Anch) where
  I : Type
  u : UFrame I
  coin : I → Pin
  fee : I → Pin → ℝ
  head : I → Finset (P × A)
  tail : I → Finset (P × A)

namespace Beacon

variable {P : Type} {A : Anch}
variable (k : Beacon P A)

def δ (n : k.I) := Pin.width (k.coin n)

open Classical in
def hooks (n : k.I) := k.head n ∪ k.tail n

abbrev Hook (n : k.I) := ↥(k.hooks n)

theorem mem_hooks {n : k.I} {x} :
    x ∈ k.hooks n ↔ x ∈ k.head n ∨ x ∈ k.tail n := by
  classical
  exact Finset.mem_union

variable [AddCommGroup P] [Lattice P] (b : Piers P)

structure Valid : Prop where
  pos : ∀ n, 0 < k.δ n
  fee_nonneg : ∀ n g, 0 ≤ k.fee n g
  tendsto_fee : ∀ g, 0 < Pin.width g →
    Tendsto (fun n => k.fee n g / k.δ n) k.u.f (nhds (Pin.width g))
  nonneg : ∀ n (d : k.Hook n), 0 ≤ d.val.1
  disjoint : ∀ n (d : k.Hook n) g, 0 ≤ g → d.val.1 ⊓ b.pin g = 0
  head_large : ∀ n, ∀ x ∈ k.head n, k.δ n ≤ b.mass x.1
  tail_large : ∀ n, ∀ x ∈ k.tail n, A.width x.2 ≤ -k.δ n
  head_many : ∀ R : ℝ, ∀ᶠ n in k.u.f, ∃ h : (k.head n).Nonempty,
    A.width ((k.head n).inf' h Prod.snd) ≤ -R
  tail_many : ∀ R : ℝ, ∀ᶠ n in k.u.f, ∃ h : (k.tail n).Nonempty,
    R ≤ b.mass ((k.tail n).sup' h Prod.fst)

def pole (n : k.I) (g : Pin) : Node (k.Hook n) → P
  | .root => b.pin (k.coin n ⊔ g)
  | .coin => b.pin (k.coin n)
  | .mark => b.pin g
  | .hook d => b.pin (k.coin n ⊔ g) - d.val.1

def shore (n : k.I) (g : Pin) : Node (k.Hook n) → WPin A
  | .root => (k.coin n ⊔ g, ⊤)
  | .coin => (k.coin n, ⊤)
  | .mark => (g, ⊤)
  | .hook d => (k.coin n ⊔ g, d.val.2)

omit [AddCommGroup P] [Lattice P] in
theorem shore_le (n : k.I) (g : Pin) (i) :
    k.shore n g i ≤ k.shore n g .root := by
  cases i
  · exact le_rfl
  · exact ⟨le_sup_left, le_top⟩
  · exact ⟨le_sup_right, le_top⟩
  · exact ⟨le_rfl, le_top⟩

theorem Valid.pole_le [IsOrderedAddMonoid P]
    {b} (v : k.Valid b) (n : k.I) (g : Pin) (i) :
    k.pole b n g i ≤ k.pole b n g .root := by
  cases i
  · exact le_rfl
  · exact b.mono_pin le_sup_left
  · exact b.mono_pin le_sup_right
  · exact sub_le_self _ (v.nonneg ..)

variable {C : Ac.{0}} [Abel C] [Tensor C]

/-- Test a pair of wires. -/
def probe (y : Raw C P) (z : Raw C (WPin A)) (n : k.I) (g : Pin) :
    Probe (k.Hook n) (Sb (y.Y ⊗ₒ z.Y)) :=
  fun i j => (y.w (k.pole b n g i)).tensor (z.w (k.shore n g j))

/-- Fee covers both corner charges together modulo all hooks. -/
def Test [Measured C] (y : Raw C P) (z : Raw C (WPin A)) (n : k.I) (g : Pin) :=
  (k.probe b y z n g).cost ≤ k.fee n g

end Beacon
end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join

