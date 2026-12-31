module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Flare
import OAI.NumberTheory.Langlands.BlochKato.SR.Crown.Seeds
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings

/-!
# Residual heat bill

Anchor seat heat budget in the sky for a single marker, level 1.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

lemma orient_h {κ : Type} {E : κ → Type} (G : Grove E) (o : Bool) (a) :
    ((G.orient o).d a).h = side (G.d a) o := by cases o <;> rfl

namespace Arena.Stable
variable {A : Arena T} (h : A.Stable)
include h

lemma gain_nonneg (o) (x : A.g.X a) {r s} (hrs : r ≤ s) :
    0 ≤ A.gain o x r s := by
  have l := h.lip o x x s r
  rw [dist_self,zero_pow (by decide),zero_add,Real.sqrt_sq (sub_nonneg.mpr hrs),abs_le] at l
  unfold Arena.gain; linarith

lemma heat_one (o) {x : A.g.X a} (hx : x ∈ (side (A.g.d a) o).dom) {j} (hj : j ≤ A.s.K) :
    stakeW A.s.C j * A.gain o x (5*j) (5*j+1) ≤
      side (A.g.d a) o (A.warm a x 1) - side (A.g.d a) o x := by
  rw [←orient_h] at hx ⊢
  refine le_trans ?_ (h.heat o x 1 hx zero_le_one)
  exact Finset.single_le_sum (f := fun j => stakeW A.s.C j * A.gain o x (5*j) (5*j+1))
    (fun j _ => mul_nonneg (stakeW.pos A.s.cpos j).le
      (h.gain_nonneg o x (by linarith))) (Finset.mem_range.mpr (by omega))

end Arena.Stable

namespace Sky
variable {Y : Sky T}
namespace Ignited
variable (h : Y.Ignited)
include h

lemma run : T.Running := (h.arena 0).toRunning

private lemma piton (o) (e : Entries n ↪ a.ι) (p) {s} (hs : 0 < s) :
    (Y.A p).Collects
      (fun i => (Y.A p).toVenue.axis o i (Y.pipes o e s p i))
      ((Y.A p).axis o (Y.pipes o e s p)) s := by
  have b := ((h.prices p).axis (.inl ((Y.A p).pipedWarm o e hs.le))).1.limited
  rw [Real.sqrt_sq hs.le] at b
  exact (h.capital p).horiz o b

lemma tends_flare (o) (e : Entries n ↪ a.ι) {x u} (l : Y.Z.Sees u x) {s} (hs : 0 < s) :
    Tendsto (fun p => (Y.A p).axis o (Y.pipes o e s p) (u p)) Y.U.f
      (𝓝 (Y.flare o e s x)) := by
  refine ((h.flare o e hs).tends x).congr_dist ?_
  have d := Crown.Sees.dist_tends (Y.Z.sees_rep x) l
  rw [dist_self] at d
  have g := d.const_mul s
  rw [mul_zero] at g
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) g
  rw [Real.dist_eq]; exact (h.piton o e p hs).lip ..

variable {o : Bool} {b : T.R} (k : Join a (T.spotlight o 1) b)

private lemma socket_axis (p i y t) :
    (Y.A p).toVenue.axis o i (Y.pipes o k.right T.d p i) (T.ins i k y (ballQ t)) / T.d =
      (Y.A p).stakeJ o i y t := by
  unfold Venue.stakeJ Venue.axis
  rw [(h.arena p).temp]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  let g := T.mark i z
  let t₀ := Y.pipes o k.right T.d p i g
  let pack := T.pack i k
  have ht : t₀.Good := ((h.prices p).axis (.inl
    ((Y.A p).pipedWarm o k.right h.run.d_pos.le))).1.good i g
  have eq : (Y.A p).stake o a i g = Tone.pull pack t₀ := by
    have add (x : T.plus i a) :
        (T.socket i k.right ((Y.A p).pipe o i g)).read (pack x) =
          x.2 + (Y.A p).pipe o i g x.1.1 := by
      obtain ⟨x,rfl⟩ := pack.symm.toEquiv.surjective x
      rw [show pack (pack.symm.toEquiv x) = x from pack.toEquiv.apply_symm_apply x]
      exact add_comm ..
    funext x y
    unfold Venue.stake Tone.pull
    unfold t₀ pipes Venue.piped Screen.chandelier Screen.fire Tone.single
    rw [add,add,(h.arena p).temp]
  have := (h.run.sound o i).cone
  beta_reduce
  rw [eq]; exact ((h.run.axis o i false _ (h.arena p).good).1.J_pull pack _ ht z).symm

private lemma stake_axis (p) (x) (t s) :
    (Y.A p).J o x t - (Y.A p).J o x s =
      ( (Y.A p).axis o (Y.pipes o k.right T.d p) ((Y.A p).g.split k x t)
        - (Y.A p).axis o (Y.pipes o k.right T.d p) ((Y.A p).g.split k x s)) / T.d := by
  have b := h.arena p
  refine tendsto_nhds_unique_of_eventuallyEq (b.stakeJ o x x t s)
    (((h.piton _ _ p h.run.d_pos).tends _ _ (b.ins k x _) (b.ins k x _)).div_const _) ?_
  refine Eventually.of_forall fun i => ?_
  beta_reduce
  rw [sub_div,h.socket_axis,h.socket_axis]

private lemma gain (r s) {x u} (v : Y.Z.Sees u x) :
    Tendsto (fun p => (Y.A p).gain o (u p) r s) Y.U.f
      (𝓝 (s-r + (Y.zenith o k.right).busemann (Y.g.split k x s) (Y.g.split k x r))) := by
  rw [(h.zenith k h.run.d_pos).buse, ←sub_div]
  have t (r) := h.tends_flare o k.right (h.crown.ins k (ballQ r) v) h.run.d_pos
  refine ((((t s).sub (t r)).div_const _).const_add _).congr (fun p => ?_)
  rw [Arena.gain,add_sub_assoc,h.stake_axis k]
  rfl

end Ignited

variable (Y)

/-- Residual bill, at a sky point. -/
def cinder (o) (x : Y.g.X a) :=
  side (Y.g.d a) o (Y.heat.warm a x 1) - side (Y.g.d a) o x

namespace Ignited
variable {Y} (h : Y.Ignited) {o : Bool} {b : T.R} {x : Y.g.X a}
include h

lemma cpos : 0 < Y.C := by rw [← h.w 0]; exact (Y.A 0).s.cpos

lemma cinder_nonneg (hx : x ∈ (side (Y.g.d a) o).dom) : 0 ≤ Y.cinder o x :=
  sub_nonneg.mpr ((h.hot.raises _ o zero_le_one x hx).2)

lemma residual (k : Join a (T.spotlight o 1) b)
    (hx : x ∈ (side (Y.g.d a) o).dom) (j : ℕ) :
    stakeW Y.C j * (1 + (Y.zenith o k.right).busemann
      (Y.g.split k x (5*j+1)) (Y.g.split k x (5*j))) ≤ Y.cinder o x := by
  have := h.rich
  obtain ⟨u,v,l,t⟩ := h.crown.toSeed.lift o hx
  have g := h.gain k (5*j) (5*j+1) v
  rw [add_sub_cancel_left] at g
  refine le_sub_iff_add_le.mpr (h.crown.toSeed.upper (h.warm a zero_le_one v) o
    ((g.const_mul _).add t) ?_).2
  filter_upwards [l,h.K.eventually (eventually_ge_atTop j)] with p hp jp
  refine ⟨((h.arena p).hot.raises _ o zero_le_one _ hp).1,?_⟩
  rw [←h.w p]
  exact le_sub_iff_add_le.mp ((h.arena p).heat_one _ hp jp)

omit h in
private lemma dropper {X : Type} [MetricSpace X] [CAT0 X] (ξ : Tits X)
    (f : ℝ → X) (d : ∀ {x y}, x ≤ y → dist (f x) (f y) = y-x)
    {s t} (hst : s ≤ t) :
    ξ.busemann (f (t+1)) (f t) ≤ ξ.busemann (f (s+1)) (f s) := by
  have p : 1 ≤ t+1-s := by linarith
  let u := 1/(t+1-s)
  have q : 0 < t+1-s := by linarith
  have up : 0 ≤ u := by unfold u; positivity
  have um : u ≤ 1 := (div_le_one q).mpr p
  have a (x) (xs : s ≤ x) (xt : x ≤ t+1) {v} (vp : 0 ≤ v) (vm : v ≤ 1)
      (e : v * (t+1-s) = x-s) :
      ξ.busemann (f s) (f x) ≤ v * ξ.busemann (f s) (f (t+1)) := by
    have z : f x = interp (f s) (f (t+1)) v := by
      refine eq_interp vp vm ?_ ?_
      · rw [dist_comm,d xs,d (xs.trans xt),e]
      · rw [d xt,d (xs.trans xt),sub_mul,e]; linarith
    rw [z]
    simpa using ξ.busemann_interp_le (f s) (f s) (f (t+1)) vp vm
  have e : u * (t+1-s) = 1 := div_mul_cancel₀ _ q.ne'
  have b := a (s+1) (by linarith) (by linarith) up um (by linarith)
  have c := a t hst (by linarith) (sub_nonneg.mpr um) (by linarith) (by linarith)
  linarith [ξ.busemann_add (f s) (f (t+1)) (f t),ξ.busemann_comm (f s) (f (s+1))]

lemma spot_mass (l) : Y.g.mass (T.spotlight o l) = 1 := by
  rw [Grove.mass,h.toStable.forest.slots, div_eq_mul_inv,mul_comm]
  simpa only [grain,speed,one_div] using T.entries_grain

lemma split_dist {l} (k : Join a (T.spotlight o l) b) {s t} (hst : s ≤ t) :
    dist (Y.g.split k x s) (Y.g.split k x t) = t-s := by
  apply (sq_eq_sq₀ dist_nonneg (by linarith)).mp
  rw [h.crown.ready.toLaw.split_dist, h.spot_mass, dist_self]
  ring

lemma residual_at (k : Join a (T.spotlight o 1) b)
    (hx : x ∈ (side (Y.g.d a) o).dom) {j : ℕ} {r} (hr : 5*(j:ℝ) ≤ r) :
    stakeW Y.C j * (1 + (Y.zenith o k.right).busemann
      (Y.g.split k x (r+1)) (Y.g.split k x r)) ≤ Y.cinder o x := by
  refine le_trans ?_ (h.residual k hx j)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (dropper _ _ (h.split_dist k) hr))
    (stakeW.pos h.cpos j).le

end Ignited
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
