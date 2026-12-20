module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Gain

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

@[internal] def ones : Weights := ★(fun _ => 1)
@[simp] theorem ones_apply (i) : ones i = 1 := by standardize; rfl

namespace Deck
variable (d : Deck E)

/-- Base variable (divided by K). -/
def Y (r : Reads) (s : Bit) := cool.on (d.base r s)
@[legal] theorem legal_Y : Legal d.Y := by unfold Y; legal
theorem Y_beam (r s) :
    d.bay.Beam (d.Y r s) (d.Y r (rev s)) :=
  cool.beam (d.base_wave ..).beam

/-- Singleton. -/
def X (u : Pairing) (s : Bit) := cool.on (d.x u s)
@[legal] theorem legal_X : Legal d.X := by unfold X; legal
theorem X_beam (u s) :
    d.bay.Beam (d.X u s) (d.X u (rev s)) :=
  cool.beam (d.x_wave ..).beam

/-- Variance rescore of singleton. -/
def Wind (u : Pairing) (s : Bit) := dry.on (d.a u variance s)
@[legal] theorem legal_Wind : Legal d.Wind := by unfold Wind; legal
theorem Wind_beam (u s) :
    d.bay.Beam (d.Wind u s) (d.Wind u (rev s)) :=
  dry.beam (d.a_wave ..).beam

/-- Linear program sum through prefix (coefficients intended Valid). -/
def run (b : Bit) (v : Weights) (s : Bit) (j : ℕˢ) := cool.on (d.path b (linear v) s j)
@[legal] theorem legal_run : Legal d.run := by unfold run; legal
theorem run_beam (b v s j) :
    d.bay.Beam (d.run b v s j) (d.run b v (rev s) j) :=
  cool.beam (d.path_wave ..).beam

/-- Empirical mean of singletons. -/
def M (b s : Bit) := (pool*cool).on (d.path b (linear ones) s N)
@[legal] theorem legal_M : Legal d.M := by unfold M; legal
theorem M_beam (b s) :
    d.bay.Beam (d.M b s) (d.M b (rev s)) :=
  (pool*cool).beam (d.path_wave ..).beam

/-- Mean of Wind on one bank: empirical variance proxy. -/
def Vane (b s : Bit) := (pool*dry).on (d.path b spread s N)
@[legal] theorem legal_Vane : Legal d.Vane := by unfold Vane; legal
theorem Vane_beam (b s) :
    d.bay.Beam (d.Vane b s) (d.Vane b (rev s)) :=
  (pool*dry).beam (d.path_wave ..).beam

theorem bank_avg (f : Bank → G.R) (l : Legal f) :
    ravg f = pool.cash G * Scale.sum f := by
  rw [ravg,rexpect_unif l,div_eq_inv_mul]; congr 1; xrtrop

variable {d} {Z : E.Ray}

theorem Plays.avg (p : d.Plays) (b q s) (g : Gain) (z : d.bay.Cal Z) :
    ((pool*g).on (d.path b q s N)).pair Z =ₐ[peak G]
      ravg (fun i => (g.on (d.atom b q s i)).pair Z) := by
  have score := (g.fold (p.fold b q s)).score smallCard
    (fun i => g.span (d.atom_wave b q s i).beam.span)
  rw [Gain.mul_on,Gain.pair,bank_avg _ (by legal)]
  have low : pool.cash G ≼ₐ[peak G] 1 := by rtrop
  xtrop only [score.eq z,low]

theorem Plays.V_pair (p : d.Plays) (b s) (z : d.bay.Cal Z) :
    (d.Vane b s).pair Z =ₐ[peak G] ravg (fun i => (d.Wind (ipair b i) s).pair Z) := by
  simpa [Vane,atom,Wind] using p.avg b spread s dry z

variable (d)

theorem a_zero (u s) : d.a u (entr 0) s = 0 := by
  unfold a
  set R := d.x _ _
  pilot E; intro w; stage (R w) (R w)
  intros; simp [dial,effect,val_entr (x:=0) (by xtrop +cash)]

theorem a_one (u s) : d.a u (entr 1) s = d.x u s := by
  have v := val_entr (x:=1) (by xtrop +cash)
  unfold a
  rw [show side (entr 1) s = s by simp [side,v]]
  pilot E; intro w; stage (d.x u s w) (d.x u s w)
  intros; simp [dial,effect,v]

variable {d}

theorem Plays.M_pair (p : d.Plays) (b s) (z : d.bay.Cal Z) :
    (d.M b s).pair Z =ₐ[peak G] ravg (fun i => (d.X (ipair b i) s).pair Z) := by
  simpa [M,atom,a_one,X] using p.avg b (linear ones) s cool z

def square (x : ℝˢ) := min |x| clip ^ 2

def wallop (G : Scale) [Deep G] (s : Bit) : Curve G where
  run x := dry.val * effect variance s (K*x)
  mono := fun _ _ h => mul_le_mul_of_nonneg_left
    (effect_mono _ _ (mul_le_mul_of_nonneg_left h (by trop))) dry.nn
  mod := by
    intro x m; trop [effect_mod variance s (p:=G.v) (by trop) (x:=K*x) (by trop)]
  legal := by legal

theorem wallop_eq (s x) :
    wallop G s x = sign s * square x + 2*clip*x := by
  have k : 0 < K := by trop
  simp only [wallop,effect,ite_true,weigh,dry_val,square,abs_mul,abs_of_pos k]
  rw [mul_comm clip,← mul_min_of_nonneg _ _ k.le]
  field_simp

/-- Variance atom indeed given by normalized rescore. -/
theorem wind (d : Deck E) (u s) :
    d.Wind u s = (d.X u s).bend (wallop G s) := by
  unfold Wind X a
  rw [side_variance]
  pilot E; intro w; stage (d.x u s w) (d.x u s w)
  intros; simp [wallop,dial,curve,mul_inv_cancel_left₀ (show K ≠ 0 by trop)]

abbrev punch (G : Scale) [Deep G] := G.res' (2*clip) (by trop)
attribute [scoped trop_unfold] punch

theorem wind_energy (d : Deck E) (u s) :
    (d.Wind u s).energy ≤
      G.res' (2*clip^4) (by trop) + 2*(punch G)^2*(d.X u s).energy := by
  rw [d.wind]
  unfold punch
  pilot E; intro w; stage (d.X u s w) (d.X u s w)
  intro x; intros; rw [wallop_eq]
  have : (sign s * square x)^2 ≤ clip^4 := by
    rcases signs s with rfl|rfl <;> simp only [sign_plus,sign_minus,square] <;> xtrop
  linarith [sq_nonneg (sign s * square x - 2*clip*x)]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
