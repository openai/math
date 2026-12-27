module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Boarding

/-!
# Placing a slot on a cube
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I J : Type}

open BSDSpec.Timepiece.Comb Trio Ramp Filter
open scoped Topology
open SharedCat.FM

namespace Drama

variable [R.World] (A : Drama R z c p n) {K : Type}

/-- A pair slot coming from a tight branch. -/
structure Needle (charts : K → Fob p) where
  a : Bool ↪ Axis z
  k : Bool → K
  r : ℝ
  slot : Slot (A.frame charts a k) r
  m : ℕ → Prof p
  tight : Tight m r
  ink : (A.carrier charts a k).Match
    (fun Q => A.ice (AxBlock.of a) false true (charts (k false)) (charts (k true)) m
      (pairState R (charts ∘ k) Q))
    slot

variable [Fintype I] [LinearOrder I]

/-- A needle placed in a cube (that pair or triple), one leaf distinguished. -/
structure Rider (charts : K → Fob p) (D : Block z I) (w : I → Wet R p)
    extends A.Needle charts where
  e : Bool ↪ I
  small : Trio.Small e
  sub : (AxBlock.of a).Sub e D
  wet i : w (e i) = (charts (k i)).wet R
  leaf : Bool

namespace Rider

variable {A} {charts : K → Fob p} {D : Block z I} {w : I → Wet R p}
variable (u : A.Rider charts D w)

def root := u.e (!u.leaf)
def tip := u.e u.leaf

abbrev chart := charts ∘ u.k
abbrev pair := A.frame charts u.a u.k

omit [Fintype I] [LinearOrder I] in
theorem ne : u.root ≠ u.tip := u.e.injective.ne (by cases u.leaf <;> decide)

def arm : Bough w u.root :=
  ⟨u.tip, u.ne, u.chart (!u.leaf), u.chart u.leaf, u.wet _, u.wet _, u.r⟩

def run (a : ℝ) := onAxes u.e (u.slot.write u.leaf a)
def strip (a : ℝ) := onAxes u.e (u.pair.strip u.leaf a (a + u.r))

abbrev kernel : (A.album D w).Folio :=
  A.pageIce D w (u.e false) (u.e true) (u.chart false) (u.chart true) u.m

def base (b : Cell I) := start u.pair.geo.c (b ∘ u.e) u.leaf

variable {v : Series I (W R c n)} {b : Cell I}

theorem fit (a) (hv : v.Above b) (hz : (u.run a).act v = 0) (d) :
    A.load D w b d v ∈ u.kernel b d := by
  let x := paints R u.chart
  have eq : x = w ∘ u.e := funext fun i => (u.wet i).symm
  apply (A.load_mem_pageIce u.sub u.small eq (by decide) rfl rfl u.tight v b d).mpr
  intro k _
  have hslice : (u.slot.write u.leaf a).act (Series.slice u.e k v) = 0 := by
    rw [← LM.slice_act_onAxes, ← run, hz, map_zero]
  exact write_fit
    (fun box => A.ice _ false true (u.chart false) (u.chart true) u.m (State.canvas x box))
    u.ink (above_slice u.e hv _) hslice _

omit [Fintype I] [LinearOrder I] in
theorem above (hv : v.Above b) : ((u.run (u.base b)).act v).Above b :=
  above_act_onAxes u.e hv fun _ hy => write_above u.ink u.leaf hy

omit [Fintype I] [LinearOrder I] in
theorem strip_eq (a) :
    u.strip a = diagonal (fun j => (u.pair.track u.leaf).part (j u.tip) a (a+u.r)) :=
  LM.onAxes_diagonal ..

omit [Fintype I] [LinearOrder I] in
theorem part_base (k : ℤ) :
    (u.pair.track u.leaf).part k (u.base b) (u.base b + u.r) =
      A.part (D.k u.tip) (w u.tip) k (b u.tip) (b u.tip + u.r / (u.chart u.leaf).kappa R) := by
  have eq : u.base b / (charts (u.k u.leaf)).kappa R = b (u.e u.leaf) :=
    mul_div_cancel_right₀ _ ((charts (u.k u.leaf)).kappa_pos R).ne'
  unfold pair tip
  rw [frame_track, rail_part, add_div, eq, u.sub.eq, u.wet]
  rfl

theorem hits (h : (u.strip (u.base b)).act v = v) (d) :
    A.load D w b d v ∈ A.foot D (parcel b d) u.arm := by
  rw [foot, mem_imageSubobject]
  refine ⟨A.load D w b d v, ?_⟩
  apply A.parcel_ext D w
  intro j hj
  rw [← ap_comp, pane_read, ap_comp, A.read_load D w v hj]
  have : (u.strip (u.base b)).act v j = v j := by rw [h]
  rw [strip_eq, LM.act_diagonal, part_base] at this
  exact this

def tape : Tape (A.album D w) where
  run := u.run
  strip := u.strip
  common _ _ := by rw [run, run, ← map_mul, Slot.common]
  range _ := by rw [strip, run, pair, ← map_mul, Slot.range]
  fix _ := by rw [run, strip, pair, ← map_mul, Slot.fix]
  base := u.base
  above := u.above
  kernel := u.kernel
  band b d := A.foot D (parcel b d) u.arm
  fit := u.fit
  hits := u.hits

theorem packed : A.Packed u.tape u.arm := by
  refine ⟨fun _ _ => rfl, ?_⟩
  change ∃ m, Tight m u.r ∧ ∀ b d,
    u.kernel b d = A.ice D (u.e (!u.leaf)) (u.e u.leaf) (u.chart (!u.leaf))
      (u.chart u.leaf) m (State.canvas w (parcel b d))
  cases u.leaf
  · exact ⟨_, u.tight.reverse, fun b d => A.ice_reverse D (u.e false) (u.e true) _ _ _
      (Eventually.of_forall (fun l σ => by simp))⟩
  · exact ⟨_, u.tight, fun _ _ => rfl⟩

end Rider
end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
