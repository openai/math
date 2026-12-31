module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.DialWeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Basis

/-!
# Physical reel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Drawer
open scoped SG _root_.Topology NNReal
open BX

namespace Physical

variable {T : PlaceTower} {p : Nat.Primes} {A B : Lab finiteKit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

abbrev counts (u : Basis) := OrdFrame.counts u.U u.free
abbrev K (u : Basis) (w : PosReal) (n : ℕ) := Fin ((counts u).count w n)

lemma tendsto (u : Basis) (w : PosReal) :
    Tendsto (fun n => Nat.card (K u w n) / u.single.R n) u.U.f (𝓝 w.val) :=
  ((counts u).tends w).congr fun n => by rw [Nat.card_fin]; rfl

def tuned (u : Basis) (w : PosReal) : DialWeight u.single where
  α n := w.val / (Nat.card (K u w n) / u.single.R n)
  nonneg n := div_nonneg w.2.le (div_nonneg (by positivity) (u.single.R_pos n).le)
  tendsto := by
    rw [← div_self w.2.ne']
    exact tendsto_const_nhds.div (tendsto u w) w.2.ne'

lemma eff (u : Basis) (w) :
    ∀ᶠ n in u.U.f, (tuned u w).weight n * DialWeight.count 1 n * Nat.card (K u w n) = w.val := by
  filter_upwards [(tendsto u w).eventually (lt_mem_nhds w.2)] with n hn
  rw [← div_mul_cancel₀ w.val hn.ne']


  change _ = (tuned u w).α n * _
  rw [← DialWeight.primary, mul_assoc _ (u.single.R n), mul_div_cancel₀ _ (u.single.R_pos n).ne']

variable {u : Basis} (d : DialWeight u.single)

@[instance_reducible] def crown : Crown u.U u.single.proto where
  home := rfl
  belt := (d.drum 1).phys

lemma on : (crown d).On := d.on _ ((d.drum 1).phys_calibrated)

abbrev Reel (p : Nat.Primes) (A : Lab finiteKit) :=
  (j : Lantern p) → j.Image A

namespace Reel

def photo (u : Basis) (w : PosReal) (x : Reel p A) : Photo p (u.atlas w A) :=
  fun j s => echo (K u w j.n) (x j s)

def fever (p : Nat.Primes) (A : Lab finiteKit) (z : ℝ) : Reel p A :=
  fun j s => j.ear.r.heat (reds (j.m+z) s)

lemma photo_fever (u : Basis) (w z) :
    photo u w (fever p A z) = Photo.fever p (u.atlas w A) z :=
  funext fun _ => funext fun _ => echo_heat ..

variable {x y : Reel p A}

lemma soft (hx : ∀ᶠ j in sky u.U p, Bright (x j)) (w) : (photo u w x).Soft u.U :=
  hx.mono fun _ h _ => (h _).echo _

variable {f : lanternFilter p}


def Travel (f : lanternFilter p) (x y : Reel p A) (r : ℝ) :=
  ∀ᶠ j in f, ∀ s, ∃ v,
    (s = none → v = r) ∧
    j.ear.r.Curve (fun _ => 1) (x j s) (y j s) v ∧
    j.ear.r.Curve (fun _ => 1) (y j s) (x j s) v

lemma Travel.meter {r} (hf : f ≤ sky u.U p) (h : Travel f x y r) (w) :
    Metered (crown d) f (photo u w x) (photo u w y) (w.val * r) := by
  unfold Travel at h
  let v (j : Lantern p) s := Classical.epsilon fun v =>
    (s = none → v = r) ∧
    j.ear.r.Curve (fun _ => 1) (x j s) (y j s) v ∧
    j.ear.r.Curve (fun _ => 1) (y j s) (x j s) v
  refine ⟨fun j s => Nat.card (K u w j.n) * v j s,h.mono ?_,?_⟩
  · intro j hj s
    exact ⟨(Classical.epsilon_spec (hj s)).2.1.echo _,(Classical.epsilon_spec (hj s)).2.2.echo _⟩
  rw [← one_mul w.val]
  refine (((d.tends.mul (tendsto u w)).mul_const r).comp ((sky_n _ p).mono_left hf)).congr' ?_
  filter_upwards [h] with j hj
  have e : v j none = r := (Classical.epsilon_spec (hj none)).1 rfl


  simp only [Function.comp_apply,crown,Drum.phys,DialWeight.drum]
  rw [phys_sum,e,spool_rate (d.nonneg_weight _), u.single.proto_R]
  field_simp [(u.single.R_pos _).ne']

end Reel
end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
