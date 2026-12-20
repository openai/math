module
public import OAI.NumberTheory.EllipticRank.Low.Result
public import OAI.NumberTheory.EllipticRank.Low.Advance

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square

private theorem pl (z : Params) : z.G.Light z.primes := inferInstance
instance Scope.light {z : Params} (r : Scope z) : r.L.Light z.primes := pl r.drop

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

theorem den_le : z.den ≤ a.top :=
  (z.den_le 0).trans (a.bounded.v_le 0)

abbrev reel : Reel :=
  ⟨z.G,r.L,r.le,z.sigX,z.C,⟨z.w,a.top,z.den,a.den_le⟩⟩

def swift (n : ℕ) {w} (U : z.C.Zone w) :=
  Quick (r := a.reel) a.compiler.cold.toCompiler (a.compiler.cold.stamp (r := a.reel) n) U

structure Funded (n : ℕ) : Prop where
  den : a.swift n z.den
  top : a.swift n a.top
  v (x) : a.swift n (z.v x)
  menu (i) : a.swift n (a.menu i)
  vx (x y A) : a.swift n (z.vx x y A).graph.zone
  ev (s x) : a.swift n (z.ev s x).graph.zone
  br (s A) : a.swift n (z.br s A).graph.zone
  res (s t) : a.swift n (z.res s t).graph.zone
  rad (s t) : a.swift n (z.rad s t).graph.zone
  mm (s x y A) : a.swift n (z.MM s x y A)

theorem cash : ∃ n, a.Funded n := by
  suffices ∀ᶠ n in Filter.atTop, a.Funded n from this.exists
  let c : Cold a.reel.C := a.compiler.cold
  filter_upwards [c.single z.den, c.single a.top, c.future z.v,
    c.future a.menu a.legal_menu,
    c.future3 (a := Knobs.prod z.w z.w) (fun x y A => (z.vx x y A).graph.zone),
    c.future2 (a := Knobs.prod z.w z.w) (fun s x => (z.ev s x).graph.zone),
    c.future2 (a := Knobs.prod z.w z.w) (fun s A => (z.br s A).graph.zone),
    c.future2 (a := Knobs.prod z.w z.w) (fun s t => (z.res s t).graph.zone),
    c.future2 (a := Knobs.prod z.w z.w) (fun s t => (z.rad s t).graph.zone),
    c.future4 z.MM] with n
  exact Funded.mk

def grant : ℕ := a.cash.choose
theorem funds : a.Funded a.grant := a.cash.choose_spec

theorem width : r.L.Mod (a.reel.tape.dim / z.unit).val := by
  have eq : a.reel.tape.dim / z.unit = z.G.res a.W := by
    rw [show a.reel.tape.dim = _ from a.bounded.dimension, mul_div_cancel_left₀ _ a.pos.ne']
  rw [eq]
  rtrop [r.le, a.mod]

theorem duration : ∃ n : ℕˢ, 0 < n ∧ 1 ≺ₐ[r.L.v] (n : ℝˢ) ∧ z.G.Mod n ∧
    (n : ℝˢ) ≼ a.compiler.cold.A := by
  refine ⟨hnceil (min z.G.v a.compiler.cold.A),?_⟩
  generalize hx : min z.G.v a.compiler.cold.A = x
  have x0 : 0 ≤ x := by trop [a.compiler.cold.pos]
  have b : x ≤ (hnceil x : ℝˢ) ∧ (hnceil x : ℝˢ) ≤ x + 1 := by
    standardize with x0; exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one x0).le⟩
  have y : 1 ≺ₐ[r.L.v] z.G.v := by trop [a.strict]
  have z : 1 ≺ₐ[r.L.v] x := by trop [a.room,a.compiler.cold.pos]
  have w : 0 < (hnceil x : ℝˢ) := by trop
  have w' : 0 < hnceil x := by standardize with w; exact_mod_cast w
  refine ⟨w',?_,?_,?_⟩ <;> trop [a.strict,a.room,a.compiler.cold.pos]

abbrev shoot : Shoot (r := a.reel) a.compiler.cold where
  low := a.low
  thin := a.thin
  n := a.duration.choose
  npos := a.duration.choose_spec.1
  long := a.duration.choose_spec.2.1
  mod := a.duration.choose_spec.2.2.1
  short := a.duration.choose_spec.2.2.2
  start := a.compiler.cold.stamp (r := a.reel) a.grant
  nonneg := mul_nonneg a.compiler.cold.pos.le (Nat.cast_nonneg _)
  start_ok := by unfold Cold.stamp; rw [← std_natCast]; trop
  num := a.funds.top
  den := a.funds.den
  unit := z.unit
  pos := a.pos
  width := a.width

theorem fix_B : a.shoot.tune.Fix z.B r.drop.B := a.shoot.tune.fix_res (by rtrop [r.bigger])

include a in theorem moderate : r.L.Mod z.Q.δ.val := by
  have h : z.Q.δ.val ≺ₐ[z.h.v] 1 := a.discount
  trop [r.bigger]

abbrev b : Booth where
  G := z.G
  L := r.L
  le := r.le
  K := z.sigX
  P := hPrimes
  labels := z.primes
  light := inferInstanceAs (r.drop.G.Light r.drop.primes)
  D := 2 * z.B
  d := 2 * r.drop.B
  approx := a.shoot.tune.fix2.mul a.fix_B
  Q := z.Q
  pair := a.compiler
  tape := a.reel.tape
  floor := letI := a.pages; z.ht_den
  discount := a.moderate
  shoot := a.shoot

theorem discount_low : a.b.gauge.δ.val ≺ₐ[z.h.v] 1 := by
  have h : z.Q.δ.val ≺ₐ[z.h.v] 1 := a.discount
  change (max (r.L.res z.Q.δ.val) (r.L.res r.L.v)⁻¹).val ≺ₐ[z.h.v] 1
  rtrop [r.bigger,a.moderate]

end Ask
