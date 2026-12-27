module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Long.Lines
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Travel

/-! Long-probe volume (direction `true` or `false`), convergence
and expansion at full rank. Costs decrease by probe-wire movement;
bounded below by comparison with a wire, moving all columns to zero.
Changing the vertical offset of the probe doesn't change the limit. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Flat H H.Row Filter Topology
open scoped Classical

open scoped _root_.Matrix Kronecker
variable {I J K L A B C D : Type} {lam : ℝ}
variable {s : Finset Base} {p q : Base}
variable {R : Rack I} {S : Rack J}

open Long

namespace Rack

variable (R)

/-- Move columns together to a single point. Code unchanged. -/
@[instance_reducible] def gather (p : Base) : Rack I :=
  ⟨R.box.push (fun _ => p),R.code⟩

theorem gather_on (p) : (R.gather p).On {p} :=
  R.box.on_support.map (by intro x _; exact Finset.mem_singleton_self _)

theorem travel_gather (p) :
    ∃ r, Nonempty (Travel R.box.fmt (R.gather p).box.fmt r) := by
  have t := Travel.push R.box R.box.on_support id (fun _ => p)
  rw [Format.map_id] at t
  exact ⟨_,⟨t⟩⟩

theorem wire [Zero K] [One K] [Finite A] [DecidableEq A] (p q) :
    (leg p A).tensor (1 : Matrix A A K) q = Ten.wire K q p A := by
  rw [Ten.wire,tensor,leg,pad_full]
  apply congrArg (Box.tensor _)
  funext i
  simp [Matrix.one_apply]

end Rack
namespace Price

variable (P : Price Base lam)

theorem right_fixed [Fintype I] [Finite J] (A : Type) [Finite A]
    (R : Rack I) (S : Rack J) (m : Matrix I J ℂ) :
    ∃ c : ℝ, ∀ (X : Matrix A I ℂ) q,
      P (S.tensor (X*m) q) ≤ P (R.tensor X q) + c := by
  obtain ⟨r,⟨t⟩⟩ := R.travel_gather 0
  obtain ⟨s,⟨u⟩⟩ := S.travel_gather 0
  let e := lam * Real.log m.opNorm
  refine ⟨r + e + s,fun X q => ?_⟩
  have h₁ : P ((R.gather 0).tensor X q) ≤ P (R.tensor X q) + r :=
    P.travel (t.prodLeft (Format.leg q A)) (fun z => R.pad X z.1 z.2)
  have h₃ : P (S.tensor (X*m) q) ≤ P ((S.gather 0).tensor (X*m) q) + s :=
    P.travel (u.symm.prodLeft (Format.leg q A)) (fun z => S.pad (X*m) z.1 z.2)
  have h₂ : P ((S.gather 0).tensor (X*m) q) ≤ P ((R.gather 0).tensor X q) + e := by
    simp only [Rack.tensor_scene]
    exact (P.right_pass _ (.at_point (R.gather_on 0) (S.gather_on 0) m) X).trans
      (add_le_add le_rfl (fee_le_log ..))
  apply h₃.trans
  rw [WithBot.coe_add, ← add_assoc,WithBot.coe_add, ← add_assoc]
  exact add_le_add (h₂.trans (add_le_add h₁ le_rfl)) le_rfl

end Price

namespace Long

/-- Wire tariff (temperature width per log multiplicity). -/
def tariff (lam h : ℝ) := h + lam/2

theorem tariff_top (lam) : Tendsto (tariff lam) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_id

/-- Full row rank. -/
def Full [Fintype I] (X : Matrix A I ℂ) : Prop :=
  ∃ Y : Matrix I A ℂ, X * Y = 1

namespace Full
variable [Fintype I] {X : Matrix A I ℂ}

theorem iff [DecidableEq A] : Full X ↔ ∃ Y : Matrix I A ℂ, X * Y = 1 := by
  rw [Full]
  congr! 8

theorem ne_zero [Nonempty A] (h : Full X) : X ≠ 0 := by
  rintro rfl
  obtain ⟨Y,e⟩ := h
  simpa using congrFun (congrFun e Classical.ofNonempty) Classical.ofNonempty

theorem nz [Finite A] [Nonempty A] (h : Full X) (R : Rack I) (p) :
    (R.tensor X p).NZ := (R.tensor_nz ..).mpr h.ne_zero

theorem one [DecidableEq I] : Full (1 : Matrix I I ℂ) :=
  iff.mpr ⟨1,Matrix.one_mul _⟩

theorem mul [Fintype J] {Y : Matrix I J ℂ} (h : Full X) (g : Full Y) :
    Full (X * Y) := by
  obtain ⟨Z,e⟩ := h
  obtain ⟨W,f⟩ := g
  exact ⟨W*Z,by rw [Matrix.mul_assoc,← Matrix.mul_assoc Y,f,Matrix.one_mul,e]⟩

end Full
end Long

namespace Price

variable (P : Price Base lam) [Finite A]

/-- Probe at signed horizontal level `h`, vertical offset `y`. -/
def probe (d : Bool) (y : ℝ) (R : Rack I) (X : Matrix A I ℂ) (h : ℝ) : ℝ :=
  P.real (R.tensor X (hub d h y)) - tariff lam h * Real.log (Nat.card A)

/-- Per-row volume. -/
def long (d : Bool) (R : Rack I) (X : Matrix A I ℂ) : ℝ :=
  limUnder atTop (P.probe d 0 R X)

/-- Total volume. -/
def mass (d : Bool) (R : Rack I) (X : Matrix A I ℂ) : ℝ :=
  (Nat.card A) * P.long d R X

theorem long_true (R : Rack I) (X : Matrix A I ℂ) :
    P.long true R X = P.vol R X := rfl

theorem mass_true (R : Rack I) (X : Matrix A I ℂ) :
    P.mass true R X = P.total R X := rfl

theorem mass_false (R : Rack I) (X : Matrix A I ℂ) :
    P.mass false R X = P.opp R X := rfl

theorem probe_move (d y w) (R : Rack I) (X : Matrix A I ℂ) (h z) :
    P.probe d y R X h ≤ P.probe d w R X z +
      (dist (hub d h y) (hub d z w) - h + z) * Real.log (Nat.card A) := by
  have e : P.real (R.tensor X (hub d h y)) ≤
      P.real (R.tensor X (hub d z w)) +
      dist (hub d z w) (hub d h y) * Real.log (Nat.card A) :=
    P.real_move_leg R.box _ _ _
  unfold probe tariff
  rw [dist_comm] at e
  linarith

theorem probe_antitone (d y) (R : Rack I) (X : Matrix A I ℂ) :
    Antitone (P.probe d y R X) := by
  intro z h hz
  exact (P.probe_move d y y R X h z).trans_eq (by
    rw [hub_dist, abs_of_nonneg (sub_nonneg.mpr hz)]
    ring)

theorem impl_antitone_cost (R : Rack I) (X : Matrix A I ℂ) :
    Antitone (P.cost R X) :=
  P.probe_antitone true 0 R X

@[simp] theorem probe_empty [IsEmpty A]
    (d y) (R : Rack I) (X : Matrix A I ℂ) (h) :
    P.probe d y R X h = 0 := by
  have hx : X = 0 := Matrix.ext fun i => isEmptyElim i
  rw [probe,P.real_eq_zero (by simp [hx])]
  simp

namespace Sharp

variable {P} [Fintype I] (hp : P.Sharp)
include hp

theorem probe_limit (d y) (R : Rack I) {X : Matrix A I ℂ} (hx : Full X) :
    ∃ a, Tendsto (P.probe d y R X) atTop (𝓝 a) := by
  refine ⟨_,tendsto_atTop_ciInf (P.probe_antitone ..) ?_⟩
  cases isEmpty_or_nonempty A
  · exact ⟨0,by rintro _ ⟨h,rfl⟩; simp⟩
  obtain ⟨m,e⟩ := hx
  obtain ⟨c,hc⟩ := P.right_fixed A R (.leg (hub d 0 y) A) m
  refine ⟨-c,?_⟩
  rintro _ ⟨h,rfl⟩
  have g := hc X (hub d h y)
  rw [e, Rack.wire,hp.wire,hub_dist,sub_zero] at g
  replace g := g.trans (add_le_add (P.le_coe_real _) le_rfl)
  rw [← WithBot.coe_add,WithBot.coe_le_coe] at g
  have hn : 0 ≤ Real.log (Nat.card A) :=
    Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=A)))
  unfold probe tariff
  linarith [mul_le_mul_of_nonneg_right (le_abs_self h) hn]

theorem tendsto_probe (d y) (R : Rack I) {X : Matrix A I ℂ} (hx : Full X) :
    Tendsto (P.probe d y R X) atTop (𝓝 (P.long d R X)) := by
  have le {y w a b}
      (ha : Tendsto (P.probe d y R X) atTop (𝓝 a))
      (hb : Tendsto (P.probe d w R X) atTop (𝓝 b)) :
      a ≤ b := by
    apply ge_of_tendsto hb
    refine Eventually.of_forall fun z => ?_
    have e := le_of_tendsto_of_tendsto' ha
      (((hub_buse d z w y).add_const z).mul_const (Real.log (Nat.card A))
        |>.const_add (P.probe d w R X z))
      (fun h => P.probe_move d y w R X h z)
    simpa using e
  obtain ⟨a,ha⟩ := hp.probe_limit d y R hx
  obtain ⟨b,hb⟩ := hp.probe_limit d 0 R hx
  rw [long,hb.limUnder_eq,← le_antisymm (le ha hb) (le hb ha)]
  exact ha

theorem long_le (d y) (R : Rack I) {X : Matrix A I ℂ} (hx : Full X) (h) :
    P.long d R X ≤ P.probe d y R X h :=
  le_of_tendsto (hp.tendsto_probe d y R hx)
    ((eventually_ge_atTop h).mono fun _ h => P.probe_antitone d y R X h)

theorem impl_tendsto_cost [DecidableEq A]
    (R : Rack I) (X : Matrix A I ℂ) (hx : ∃ m : Matrix I A ℂ, X * m = 1) :
    Tendsto (P.cost R X) atTop (𝓝 (P.vol R X)) :=
  hp.tendsto_probe true 0 R (Full.iff.mpr hx)

end Sharp

theorem probe_eq [Fintype I] (d y) (R : Rack I) {X : Matrix A I ℂ} (hx : Full X) (h) :
    P (R.tensor X (hub d h y)) =
      fee (tariff lam h) (Nat.card A) + P.probe d y R X h := by
  cases isEmpty_or_nonempty A
  · have hx : X = 0 := Matrix.ext fun i => isEmptyElim i
    simp [hx]
  rw [probe,fee_of_pos _ (by exact_mod_cast (Nat.card_pos (α:=A))),
    ← WithBot.coe_add,← P.coe_real (hx.nz R (hub d h y))]
  ring_nf

variable {P}

theorem Sharp.expansion (hp : P.Sharp) [Fintype I] (d y) (R : Rack I)
    {X : Matrix A I ℂ} (hx : Full X) :
    Expansion (tariff lam) (fun h => P (R.tensor X (hub d h y)))
      (Nat.card A) (P.mass d R X) :=
  .of_price (tariff_top _) (Nat.cast_nonneg _) (hp.tendsto_probe d y R hx)
    (Eventually.of_forall (P.probe_eq d y R hx))

theorem Sharp.probe_leg (hp : P.Sharp) [DecidableEq A] (d y h) (hh : 0 ≤ h) :
    P.probe d y (.leg (coord 0 y) A) (1 : Matrix A A ℂ) h = 0 := by
  rw [← hub_zero d,probe,Rack.wire,hp.real_wire,hub_dist,sub_zero,abs_of_nonneg hh,
    tariff, sub_self]

theorem Sharp.long_leg (hp : P.Sharp) [DecidableEq A] (d y) :
    P.long d (.leg (coord 0 y) A) (1 : Matrix A A ℂ) = 0 := by
  let := Fintype.ofFinite A
  exact tendsto_nhds_unique_of_eventuallyEq
    (hp.tendsto_probe d y _ .one) tendsto_const_nhds
    ((eventually_ge_atTop 0).mono (fun h => hp.probe_leg d y h))

theorem Sharp.mass_leg (hp : P.Sharp) [DecidableEq A] (d y) :
    P.mass d (.leg (coord 0 y) A) (1 : Matrix A A ℂ) = 0 := by
  rw [mass,hp.long_leg,mul_zero]

end Price
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
