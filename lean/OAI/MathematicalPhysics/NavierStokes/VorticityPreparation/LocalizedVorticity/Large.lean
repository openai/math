module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Moving.EstimatesRequired
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PassiveMotionAndEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lift
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Play
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Contract
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Sort
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Traversal
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ActiveActivate
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.HeatAndShearStrokes
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Statement
import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Compose
import OAI.Analysis.VectorCalculus.Pullback

/-!
# Switches, cables and large slides

From an uncut flight certificate to a one-cut cable, including
support control throughout; application to the long-slide API.

## The switching certificate

For trajectories through a score we require a gain bound and reachability.
Before completion, compatibility of label tails with physical guard estimates.
We only require these against tiny velocity perturbations; this is enough
since there is very little active signal.

Concatenation and yaw at the end of a score.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Moving

open scoped FastNormed FastVector
open scoped StrokePay PocketPay Coin

section

open Dark Block.Cert

def Flight (p : Cell) (S : MotionSchedule) (u : ℝ → VF) : Prop :=
  ∃ (e : Env) (v : ℝ → VF), Env.Allowed p S.I e ∧ StillAir p S e v S.I ∧
    Advects p.L e.ν v u S.I

/-- How to read exterior values from a (guarded) state in current labels. -/
def Safe (p : Cell) (R : ℝ) (c : R3) (f g : VF) : Prop :=
  ∀ x, R < perDist p.L 0 x →
    ∃ y, buffer p ≤ perDist p.L c y ∧ ‖g x‖ ≤ p.V ^ 20 * ‖f y‖

def cost (p : Cell) (w : Word) := (p.V ^ 3) ^ w.len

/-- A physical score playing a word with prescribed label frames at the
ends. A chart is represented by its action (pullback of vorticity). -/
structure Plays (p : Cell) (R : ℝ) (w : Word) (start stop : VF → VF)
    (S : MotionSchedule) : Prop extends Block.Steady p S where
  gain {t e v} : t ∈ S.I → Env.Allowed p S.I e → StillAir p S e v (Icc S.a t) →
    Gain p.L e.ν v S.a t (cost p w)
  reach {u} : Flight p S u → w.Reach p (start (u S.a)) (stop (u S.b))
  guard {u c d t} : Flight p S u → w.Guide p c d → t ∈ S.I →
    ∃ (w' : Word) (z : R3) (f : VF), w'.len ≤ w.len ∧ w'.Guide p c z ∧
      w'.Reach p (start (u S.a)) f ∧ Safe p R z f (u t)

variable {p : Cell} {S T : MotionSchedule} {R : ℝ}
    {start stop last : VF → VF} {w q : Word}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Dark.StillAir.restrict
    {e v I J}
    (h : StillAir p S e v I) (hi : J ⊆ I) (he : EqOn S.H T.H J) :
    StillAir p T e v J :=
  have hs {t} (ht : t ∈ J) : S.drift e t = T.drift e t := by
    simp only [MotionSchedule.drift, Pi.add_apply, he ht]
  { reg := h.reg.mono hi
    sol t ht := h.sol t (hi ht)
    value t ht := hs ht ▸ h.value t (hi ht)
    deriv s has t hat := hs hat ▸ h.deriv s (hi has) t (hi hat) }

theorem Flight.restrict {u} (h : Flight p S u)
    (ha : S.a ≤ T.a) (hb : T.b ≤ S.b) (he : EqOn S.H T.H T.I) :
    Flight p T u := by
  obtain ⟨e, v, ae, vh, hu⟩ := h
  have hi := Icc_subset_Icc ha hb
  exact ⟨_, _, ae.mono hi, vh.restrict hi he, hu.mono hi⟩

theorem cost_seq : cost p (w.seq q) = cost p w * cost p q := pow_add ..

variable [PocketCash p]

theorem one_le_cost : 1 ≤ cost p w := one_le_pow₀ (by pay)

theorem le_cost_seq : cost p w ≤ cost p (w.seq q) := by
  rw [cost_seq]
  exact le_mul_of_one_le_right (zero_le_one.trans one_le_cost) one_le_cost

theorem Plays.yaw {Y}
    (h : Plays p R w start stop S)
    (hy : ∀ f, Yaws p Y (stop f) (last f)) :
    Plays p R (w.seq (.yaw Y)) start last S where
  toSteady := h.toSteady
  gain ht he hv := (h.gain ht he hv).mono le_cost_seq
  reach hu := ⟨_, h.reach hu, hy _⟩
  guard := by
    rintro u c d t hu ⟨_, h₁, -⟩ ht
    obtain ⟨_, _, _, hle, hg⟩ := h.guard hu h₁ ht
    exact ⟨_, _, _, hle.trans (Nat.le_add_right ..), hg⟩

theorem Plays.seq
    (h : Plays p R w start stop S) (k : Plays p R q stop last T) (link : S.b = T.a) :
    Plays p R (w.seq q) start last (S.seq T) := by
  have L := h.toSteady.left k.toSteady link
  have U := Block.Steady.right link
  have ha := h.le.trans_eq link
  have hb := link.trans_le k.le
  refine ⟨h.toSteady.seq k.toSteady link, ?_, ?_, ?_⟩
  · intro t e v ht he hv
    have heL := he.mono (Icc_subset_Icc le_rfl hb)
    rcases le_total t S.b with ht' | ht'
    · exact (h.gain ⟨ht.1, ht'⟩ heL (hv.restrict Subset.rfl
        (L.mono (Icc_subset_Icc le_rfl ht')))).mono le_cost_seq
    · rw [cost_seq]
      have Lg := h.gain ⟨h.le, le_rfl⟩ heL (hv.restrict (Icc_subset_Icc le_rfl ht') L)
      rw [link] at Lg ht'
      exact Lg.join (k.gain ⟨ht', ht.2⟩ (he.mono (Icc_subset_Icc ha le_rfl))
        (hv.restrict (Icc_subset_Icc ha le_rfl)
          (U.mono (Icc_subset_Icc le_rfl ht.2)))) (eqOn_refl ..) (eqOn_refl ..)
  · intro u hu
    have lf := h.reach (hu.restrict le_rfl hb L)
    rw [link] at lf
    exact ⟨_, lf, k.reach (hu.restrict ha le_rfl U)⟩
  · rintro u c d t hu ⟨m, h₁, h₂⟩ ht
    have lf : Flight p S u := hu.restrict le_rfl hb L
    rcases le_total t S.b with ht' | ht'
    · obtain ⟨_, _, _, hle, hg⟩ := h.guard lf h₁ ⟨ht.1, ht'⟩
      exact ⟨_, _, _, hle.trans (Nat.le_add_right ..), hg⟩
    · obtain ⟨q', z, f, hle, h₂', hr, hs⟩ :=
        k.guard (hu.restrict ha le_rfl U) h₂ ⟨link.ge.trans ht', ht.2⟩
      rw [← link] at hr
      exact ⟨w.seq q', z, f, Nat.add_le_add_left hle _, ⟨_, h₁, h₂'⟩, ⟨_, h.reach lf, hr⟩, hs⟩

end

/-!
## A shear piece plays the diffusion letter

Only need good noise statistics on the active aperture. Frame changes
always play the yaw letter.
-/

section

open Lens LocalizedVorticity.Passive Block.Cert

structure Laws (p : Cell) : Prop where
  passive : Law (loss p) (p.V ^ 20)
  dark : Dark.Law p

open Analysis.AsymptoticField in
theorem laws [Passive.Theory] [Dark.Theory] [Scale] {p} (h : StrokeScale p) :
    Ev i, Laws (p i) := by
  filter_upwards [h.passive (by norm_num : (-0.00001 : ℝ) < 0) 20, Dark.Theory.eventual p h]
    with i hp hd using ⟨hp, hd⟩

variable {p : Cell} [PocketCash p]

structure Chart (p : Cell) (F : Motion) (t : ℝ) : Prop where
  per : F.Per p.L
  fwd (x) : ‖F.D t x‖ ≤ p.V ^ 10
  back (x) : ‖F.B t x‖ ≤ p.V ^ 10

namespace Chart
variable {F G : Motion} {s t : ℝ}

theorem refl : Chart p .refl t where
  per := by intro t i x; simp
  fwd x := by rw [Motion.D_refl, norm_one]; pay
  back x := by rw [Motion.B_refl, norm_one]; pay

omit [PocketCash p] in
theorem read (h : Chart p F t) (f : VF) (x : R3) :
    ‖f (F t x)‖ ≤ p.V ^ 10 * ‖pullVec (F t) f x‖ := by
  refine (F.norm_of_pullVec t f x).trans ?_
  exact mul_le_mul_of_nonneg_right (h.fwd x) (norm_nonneg _)

theorem yaws {Y : R3 → R3} (h : Chart p F s) (g : Chart p G t)
    (he : F s = G t ∘ Y) (f : VF) :
    Yaws p Y (pullVec (F s) f) (pullVec (G t) f) := by
  have eq (x) : G t (Y x) = F s x := (congrFun he x).symm
  constructor
  · intro y
    obtain ⟨x, hx⟩ := (F.bijective s).surjective (G t y)
    exact ⟨x, (G.bijective t).injective ((eq x).trans hx)⟩
  · intro x i
    apply (G.bijective t).injective
    rw [eq, h.per.perShift, g.per.perShift, eq]
  · intro x
    rw [Motion.pullVec_apply, eq]
    refine (ContinuousLinearMap.le_opNorm ..).trans ?_
    rw [norm_ofRealMat]
    pay [g.back (Y x), h.read f x]
  · intro x hx
    have dy : HasFDerivAt Y (ContinuousLinearMap.id ℝ _) x :=
      (((hasFDerivAt_id x).sub_const x).const_add _).congr_of_eventuallyEq hx
    have ds : F.D s x = G.D t (Y x) := by
      rw [Motion.D, he]
      exact ((G.diff t _).hasFDerivAt.comp x dy).fderiv
    rw [Motion.pullVec_apply, Motion.pullVec_apply, eq, ← Motion.inverse_D,
      ← Motion.inverse_D, ds]

theorem safe {R c} (h : Chart p F t) (f : VF)
    (reach : MapsTo (F t) (closedBall c (buffer p)) (closedBall 0 R)) :
    Safe p R c (pullVec (F t) f) f := by
  intro x hx
  obtain ⟨y, rfl⟩ := (F.bijective t).surjective x
  refine ⟨y, ?_, (h.read f y).trans (by pay)⟩
  refine h.per.perDist_transfer (by pay) t (u := 0) (fun x hk => ?_) le_rfl
  exact (show dist (F t x) 0 ≤ R from reach (ball_subset_closedBall hk)).trans_lt hx

end Chart

variable {S : Stroke} {P R : ℝ} {U A : Set R3}

theorem chart (h : S.Framed p .shear P U) {t} (ht : t ∈ S.score.I) :
    Chart p S.F t := by
  obtain ⟨_, v⟩ := (h.frame t ht).view
  exact ⟨h.per, fun x => (v.rough x).norm_le.trans (by pay [h.cost.1, h.cost.2]),
    fun x => (v.rough_inv x).norm_le.trans (by pay [h.cost.1, h.cost.2])⟩

def restrict (S : Stroke) (t : ℝ) : Stroke := { S with b := t }

omit [PocketCash p] in
theorem framed_restrict (h : S.Framed p .shear P U) {t} (ht : t ∈ S.score.I) :
    (restrict S t).Framed p .shear P U where
  length := ⟨sub_nonneg.mpr ht.1, (sub_le_sub_right ht.2 _).trans h.length.2⟩
  per := h.per
  cost := h.cost
  frame _ hr := h.frame _ ⟨hr.1, hr.2.trans ht.2⟩

private theorem waits (l : Laws p) (h : S.Framed p .shear P U)
    (alt : U = A ∨ Dark.Patch S p A)
    {u} (hu : Flight p S.score u) :
    ShearBounds p A (pullVec (S.F S.a) (u S.a)) (pullVec (S.F S.b) (u S.b)) := by
  obtain ⟨e, v, he, hv, hu⟩ := hu
  let c := fun t => (p.V : ℂ) ^ 2 * e.ν t
  obtain ⟨hn, hs⟩ : S.Noise p .shear A ∧ S.Sharp p .shear A v c := by
    rcases alt with rfl | hp
    · exact ⟨l.dark.noise h, l.dark.sharp h he hv⟩
    exact ⟨l.dark.patch_noise h hp, l.dark.patch_sharp h hp he hv⟩
  have hν : viscosity p.V c = e.ν := by
    have : (p.V : ℂ) ≠ 0 := by exact_mod_cast (by pay : p.V ≠ 0)
    funext t
    simp [viscosity, c, this]
  have eu : Evolves p.L p.V S.F v c S.a S.b (fun t => pullVec (S.F t) (u t)) :=
    ⟨u, hu.reg, by rw [hν]; exact hu.pde, fun _ _ => rfl⟩
  exact Stroke.shear_bounds l.passive hn hs eu

theorem plays_wait (l : Laws p) (h : S.Framed p .shear P U)
    (alt : U = A ∨ Dark.Patch S p A)
    (reach : ∀ t ∈ S.score.I, MapsTo (S.F t) A (closedBall 0 R))
    (ha : S.F.velocity S.a = 0) (hb : S.F.velocity S.b = 0) :
    Plays p R (.wait A) (pullVec (S.F S.a)) (pullVec (S.F S.b)) S.score where
  toSteady := l.dark.steady h ha hb
  gain := by
    intro t e v ht he hv
    rw [cost, Word.len, pow_one]
    exact l.dark.gain (framed_restrict h ht) (he.mono (Icc_subset_Icc le_rfl ht.2))
      (hv.restrict Subset.rfl (eqOn_refl ..))
  reach hu := waits l h alt hu
  guard := by
    intro u c d t hu hg ht
    obtain ⟨rfl, hA⟩ := hg
    have hu' : Flight p (restrict S t).score u := hu.restrict le_rfl ht.2 (eqOn_refl ..)
    refine ⟨.wait A, c, _, le_rfl, ⟨rfl, hA⟩, waits l (framed_restrict h ht) ?_ hu',
      (chart h ht).safe _ fun _ hx => reach t ht (hA hx)⟩
    exact alt.imp_right fun hp _ hq => hp _ ⟨hq.1, hq.2.trans ht.2⟩

end

/-!
## Dark activation and cutting

Uncut active chamber on a short word. One cut at the end; guarantee on
reachability through the uncut chamber.
-/

section

open Lens

open LargeSlide (Valid)

abbrev output (p : Cell) := p.N ^ (0.3 : ℝ)

variable {ι : Type}

variable [Fintype ι]

structure Delivery (p : Cell) (w : Word) (M : Cable ι ι) (c : ι → R3)
    (e : Env) (v : Wire ι) : Prop where
  ink : (M.out e v).ink = v.ink
  packet (i) : IsPacket (output p) ((M.out e v).f i)
  accuracy (i) {Z δ} :
    IsPacket p.regRad Z →
    (∀ x, JetBoundAt 2 1 1 Z x (p.E ^ (0.01 : ℝ))) →
    p.E ^ (-2.975 : ℝ) ≤ δ → SupLe (v.f i - Z) δ →
    SupLe ((M.out e v).f i - Z) (p.N * δ)
  reach {f} : WellField p.L f → w.Reach p f
    (probe p.toRoom M.score e (p.packWire c v).total f M.score.b)

structure Spec (p : Cell) (r : Rig) (w : Word) (c d : ι → R3) (a b : ℝ)
    (M : Cable ι ι) : Prop where
  left : M.score.a = a
  right : M.score.b = b
  works : M.Works p r.pay r.work p.groupBudget (p.port ∘ c) (p.port ∘ d) (Valid p)
  delivery {e v} : Env.Allowed p M.score.I e → Valid p v → Delivery p w M c e v

def block (p : Cell) (S : MotionSchedule) (w : Word) : Block := ⟨S, w.Reach p⟩

/-- Pocket resources for activation. -/
structure License (p : Cell) (R : ℝ) : Prop where
  laws : Laws p
  cut : PocketCut p R

open Analysis.AsymptoticField in
theorem license [Scale] [Passive.Theory] [Dark.Theory] [PocketCutAPI]
    {p r R a g s b} (h : PocketScale p r R a g s b) :
    Ev i, License (p i) (R i) := by
  filter_upwards [laws h.toStrokeScale, pocketCut h] with i l c
  exact ⟨l, c⟩

variable {p : Cell} {r : Rig} {R : ℝ} {w : Word}

attribute [local trop_rule] Cell.regRad.eq_def

namespace License

variable (l : License p R)

include l in
private theorem fits {z : R3} (hz : ‖z‖ ≤ 2 * R) :
    p.Fits z (p.N ^ (0.66 : ℝ)) :=
  have := l.cut.cash
  ⟨by pay, by pay, by pay [l.cut.facts, hz]⟩

variable {z y : R3} {f g : VF}

include l in
theorem tail (len : w.len ≤ 32) (hz : ‖z‖ ≤ 2 * R)
    (hf : IsPacket p.regRad f) (hm : Rich p 0 (p.pack z f))
    (hw : w.Guide p z y) (hg : w.Reach p (p.pack z f) g) :
    ∀ x, p.h * (output p / 2) ≤ perDist p.L y x →
      ‖g x‖ ≤ p.tailFee * p.V ^ (-100 : ℝ) := by
  have := l.cut.cash
  have ht : Thin p 0 (p.pack z f) z := by
    intro x hx
    push_cast at hx
    rw [((l.fits hz).mono _).pack_eq_zero hf.supp (by pay [hx]), norm_zero]
    · pay [vault_bounds (p := p) (by decide : 0 ≤ 32)]
    · pay
  have kt : 0 + w.len ≤ 32 := by omega
  intro x hx
  refine (hg.thin kt hm hw ht x (le_trans ?_ hx)).trans ?_
  · pay [show ((0 + w.len : ℕ) : ℝ) ≤ 32 by exact_mod_cast kt]
  · pay [vault_bounds (p := p) kt]

include l in
private theorem extract (len : w.len ≤ 32) (hz : ‖z‖ ≤ 2 * R)
    (hf : IsPacket p.regRad f) (hm : Rich p 0 (p.pack z f))
    (hw : w.Guide p z y) (hg : w.Reach p (p.pack z f) g) (hs : Sol g)
    {Z δ} (hp : IsPacket p.regRad Z)
    (hj : ∀ x, JetBoundAt 2 1 1 Z x (p.E ^ (0.01 : ℝ)))
    (hδ : p.E ^ (-2.975 : ℝ) ≤ δ) (ha : SupLe (f - Z) δ) :
    SupLe ((p.port y).extract (output p) g - Z) (p.N * δ) := by
  have := l.cut.cash
  have acc : Accurate p Z δ 0 (p.pack z f) z := by
    intro x hx
    rw [(l.fits hz).pack_point (hf.supp.mono (by pay)) (by simpa using hx),
      pow_zero, one_mul]
    exact ha x
  have kt : 0 + w.len ≤ 32 := by omega
  refine (Port.sup_extract_sub (p.port y) (R := output p) (g := Z) (A := 4 ^ (0 + w.len) * δ)
    (by pay) hs.cont
    (fun x hx => hg.accurate kt hm hw hp.smooth hj hδ acc x ?_) ?_).mono ?_
  · pay [hx, show ((0 + w.len : ℕ) : ℝ) ≤ 32 by exact_mod_cast kt]
  · intro x hx
    rw [hp.supp (by pay [hx]), norm_zero]
    exact mul_nonneg (by positivity) (by pay [hδ])
  · have hb := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) kt
    pay [hb, hδ, extractCost_le, extractCost_one]

variable {c d : ι → R3} {S : MotionSchedule} {e : Env} {v : Wire ι}

include l in
private theorem launch (hc : Seated p R c) (hv : Valid p v) :
    Dark.Ready p (p.packWire c v) ∧
      ∀ i, Rich p 0 (p.pack (c i) (v.f i)) := by
  have := l.cut.cash
  have b := l.cut.ready hc hv.1 (by pay) (by pay) (A := univ) (subset_univ _)
  refine ⟨⟨b.well, fun i => (b.bound i).mono (by pay), ?_⟩, fun i => ?_⟩
  · refine (SupLe.sum (C := fun _ => p.V ^ (-800 : ℝ)) (fun i _ =>
      ((b.bound i).smul (v.c i)).mono (by pay [hv.2 i]))).mono ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    pay [hc.card]
  · rw [← Cell.packWire_f]
    exact (b.bound i).mono (by rw [vault, pow_zero]; pay)

include l
variable [KernelTheory] [Chamber.ViscousTheory]

/-- Activate. Guardedness throughout, and endpoint outputs. -/
private theorem activate
    (hp : Plays p r.work w id id S) (len : w.len ≤ 32)
    (dur : S.b - S.a ∈ Icc (p.V ^ (-5 : ℝ)) 1)
    (guides : ∀ i, w.Guide p (c i) (d i))
    (hc : Seated p R c) (hd : Seated p R d)
    (he : Env.Allowed p S.I e) (hv : Valid p v) :
    Block.Success p r.work (block p S w) e (p.packWire c v) ∧
    GoesTo p.toRoom (p.received S e c v) id (p.port ∘ d) (output p) (p.expTail 0.0091) ∧
    Delivery p w (p.cut S c d id (output p)) c e v := by
  have := l.cut.cash
  obtain ⟨b, rich⟩ := l.launch hc hv
  have robust : Dark.Robust p S e := by
    intro t ht v air
    refine (hp.gain ht he air).mono
      ((pow_le_pow_right₀ (by pay : 1 ≤ p.V ^ 3) len).trans (by pay))
  have play := l.laws.dark.activate hp.toSteady dur he robust b
  let ride := probe p.toRoom S e (p.packWire c v).total
  have fly {f} (hf : WellField p.L f) : Flight p S (ride f) :=
    ⟨_, _, he, play.still, (play.session.test hf).toAdvects⟩
  have arrive {f} (hf : WellField p.L f) : w.Reach p f (ride f S.b) := by
    simpa only [id_eq, ride, probe_start] using hp.reach (fly hf)
  have hit i : w.Reach p (p.pack (c i) (v.f i)) (p.received S e c v i) := by
    rw [← Cell.packWire_f]
    exact arrive (b.well i)
  have sol i : Sol (p.received S e c v i) :=
    (play.session.exit_well i).toSol
  refine ⟨⟨play.session, fun _ => play.thru, play.gain, ?_, fun hf => arrive hf⟩, ?_, ?_⟩
  · intro i t ht x hx
    obtain ⟨w', z, g, short, wire, step, safe⟩ := hp.guard (fly (b.well i)) (guides i) ht
    simp only [id_eq, ride, probe_start, Cell.packWire_f] at step
    obtain ⟨y, far, hi⟩ := safe x hx
    have fee := l.tail (short.trans len) (hc.inside i) (hv.1.packet i)
      (rich i) wire step y (by pay [far])
    exact hi.trans (by pay [fee])
  · intro i x hx hi
    refine (l.tail len (hc.inside i) (hv.1.packet i) (rich i) (guides i)
      (hit i) x (le_perDist_of_box hx (by pay [l.cut.facts, hd.inside i]) (hi i rfl))).trans ?_
    pay
  · constructor
    · funext b i
      exact Cell.cut_ink ..
    · intro i
      rw [Cell.cut_f, id_eq]
      exact Port.extract_isPacket _ (by pay) (sol i)
    · intro i Z δ hz hj hδ ha
      rw [Cell.cut_f, id_eq]
      exact l.extract len (hc.inside i) (hv.1.packet i) (rich i)
        (guides i) (hit i) (sol i) hz hj hδ ha
    · intro f hf
      exact arrive hf

theorem build
    (hp : Plays p r.work w id id S)
    (paid : S.Performs r.pay)
    (len : w.len ≤ 32)
    (dur : S.b - S.a ∈ Icc (p.V ^ (-5 : ℝ)) 1)
    (hc : Seated p R c) (hd : Seated p R d)
    (guides : ∀ i, w.Guide p (c i) (d i)) :
    ∃ M, Spec p r w c d S.a S.b M := by
  have := l.cut.cash
  refine ⟨p.cut S c d id (output p), rfl, rfl, ?_, fun he hv =>
    (l.activate hp len dur guides hc hd he hv).2.2⟩
  have works :=
    l.cut.works (D := Valid p) (block p S w) hc
      (l.cut.destination (parent := id) (ρ := output p) hd ⟨by pay, by pay⟩)
      paid (ρ := p.regRad) (M := SlotMove.cost p) (by pay) (by pay) (fun _ hv => hv.1)
      (fun _ _ he hv =>
        have act := l.activate hp len dur guides hc hd he hv
        ⟨act.1, act.2.1⟩)
  simpa only [block] using works

end License
end

/-! ## A two-piece shear -/
open Lens

def Speaks (p : Cell) (r : Rig) (w : Word) (a b : ℝ) : Prop :=
  ∃ S : MotionSchedule, S.a = a ∧ S.b = b ∧ S.Performs r.pay ∧ Plays p r.work w id id S

def cross (r : Rig) (Y : R3 → R3) : Word :=
  let A := closedBall 0 r.aperture
  ((Word.wait A).seq (.yaw Y)).seq (.wait A)

variable {p : Cell} [PocketCash p] {r : Rig} {a b R pitch : ℝ} {F : Motion}

theorem pull_id : (pullVec id : VF → VF) = id := funext pullVec_id

theorem half (l : Laws p) (seat : r.aperture ≤ r.seat)
    (h : Carry.Half p r a b F) :
    Plays p r.work (.wait (closedBall 0 r.aperture))
      (pullVec (F a)) (pullVec (F b)) (Stroke.score ⟨a, b, F⟩) := by
  have k := plays_wait l h.framed (.inr h.patch)
    (fun t ht _ hx => h.reach t ht (closedBall_subset_closedBall seat hx)) h.zero h.end_zero
  let S : Stroke := ⟨a, b, F⟩
  rw [show S.F S.a = F a from rfl, show S.F S.b = F b from rfl] at k
  exact k

theorem speaks_cross (l : Laws p) (seat : r.aperture ≤ r.seat)
    {Y} (h : Carry.Runs p r R pitch Y)
    (len : b - a ∈ Icc (Carry.price p r R)⁻¹ 1) :
    Speaks p r (cross r Y) a b := by
  obtain ⟨F, G, t⟩ := h.carry len
  have f := half l seat t.left
  have g := half l seat t.right
  rw [t.starts, pull_id] at f
  rw [t.ends, pull_id] at g
  have u := chart t.left.framed ⟨f.le, le_rfl⟩
  have v := chart t.right.framed ⟨le_rfl, g.le⟩
  refine ⟨_, rfl, rfl, ?_, (f.yaw (u.yaws v (t.switch _))).seq g rfl⟩
  simp only [MotionSchedule.seq, Stroke.score, t.velocity, ite_self]
  exact t.performs

/-! ## The addressed long slide -/

private theorem sample_height {m : ℕ} {ι : Type} {tag : ι → ℤ} {t : ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (he : ∀ x y, tag x % m = tag y % m → t x = t y)
    (hb : ∀ x, |t x| ≤ B) :
    ∃ d : ℤ → ℝ, Function.Periodic d m ∧ (∀ k, |d k| ≤ B) ∧ ∀ x, d (tag x) = t x := by
  have h (k : ℤ) : ∃ z, |z| ≤ B ∧ ∀ x, tag x % m = k → z = t x := by
    by_cases hx : ∃ x, tag x % m = k
    · obtain ⟨x, hx⟩ := hx
      exact ⟨_, hb x, fun y hy => he _ _ (hx.trans hy.symm)⟩
    · exact ⟨0, by simpa, fun x h => (hx ⟨x, h⟩).elim⟩
  choose d bound eq using h
  exact ⟨fun k => d (k % m), fun k => congrArg d (Int.add_emod_right ..), fun _ => bound _,
    fun x => eq _ x rfl⟩

structure Space (p : Cell) (r : Rig) (R : ℝ) : Prop where
  room : 4 * R ≤ r.aperture ∧ r.aperture ≤ r.seat ∧
    1 ≤ R ∧ 1 ≤ r.speed ∧ r.speed ≤ p.E ^ (1e-30 : ℝ)

private theorem spelling {ι : Type} {c d : ι → R3} {a b : ℝ}
    (l : Laws p) (h : Carry.Ordinary p r R) (s : Space p r R)
    (e : LargeSlide.Addressed p c d) (hc : ∀ i, ‖c i‖ ≤ 2 * R) (hd : ∀ i, ‖d i‖ ≤ 2 * R)
    (len : b - a ∈ Icc (p.tick r) 1) :
    ∃ w : Word, Speaks p r w a b ∧ w.len ≤ 32 ∧ ∀ i, w.Guide p (c i) (d i) := by
  obtain ⟨i, j, m, tag, ne, pos, mhi, atTag, same, rep⟩ := e
  have m1 : 1 ≤ (m : ℝ) := by exact_mod_cast pos
  obtain ⟨D, per, size, eq⟩ := sample_height (B := 4 * R) (by pay [s.room]) rep fun k =>
    (abs_sub ..).trans ((add_le_add
      ((PiLp.norm_apply_le ..).trans (hd k))
      ((PiLp.norm_apply_le ..).trans (hc k))).trans (by linarith))
  obtain ⟨f, hf, hj, hb, sample, -⟩ :=
    TinyProfile.sampled (a := 1 / 4) pos ⟨by norm_num, le_rfl⟩ per size
  obtain ⟨O, o, u, v⟩ := align (Ne.symm ne)
  let g := 128 * p.N * p.h * m
  have pat : Carry.Pattern p r R g O f := by
    refine ⟨⟨?_, ?_⟩, o, hf, fun k x => ((hj k x).shrink ?_).weaken ?_, hb⟩ <;>
      pay [s.room, m1, mhi]
  obtain ⟨Y, run, print⟩ := h pat
  refine ⟨_, speaks_cross l s.room.2.1 run
    ⟨by pay [len.1, s.room], len.2⟩, by show 3 ≤ 32; decide, ?_⟩
  have Fits (x : R3) (hx : ‖x‖ ≤ 2 * R) : closedBall x (buffer p) ⊆ closedBall 0 r.aperture :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; pay [hx, s.room])
  intro k
  refine ⟨d k, ⟨c k, ⟨rfl, Fits _ (hc k)⟩, fun x hx => ?_⟩, rfl, Fits _ (hd k)⟩
  rw [print x (mem_closedBall_zero_iff.mp (Fits _ (hc k) hx)) trivial, u, v,
    sample (tag k) _ ?_, eq]
  · ext t
    rcases eq_or_ne t j with rfl | hne
    · simp; ring
    · simp [hne, same k t hne]
  · rw [show (tag k : ℝ) / m = c k i / g by
      rw [atTag]; unfold g
      field_simp [(by pay : p.h ≠ 0), (by pay : p.N ≠ 0)],
      ← sub_div, abs_div, abs_of_pos (by pay [m1] : 0 < g)]
    have hi : |x i - c k i| ≤ buffer p :=
      (PiLp.norm_apply_le (x - c k) i).trans ((dist_eq_norm ..).symm.trans_le hx)
    pay [hi, m1]

omit [PocketCash p] in
private theorem build [KernelTheory] [Chamber.ViscousTheory]
    (h : Carry.Ordinary p r R) (s : Space p r R) (l : License p R) :
    LargeSlide.Builder p r R := by
  have := l.cut.cash
  intro reg good ι _ c d e hc hd a b len
  obtain ⟨w, ⟨S, rfl, rfl, paid, plays⟩, short, guides⟩ :=
    spelling l.laws h s e hc.inside hd.inside len
  obtain ⟨M, m⟩ := l.build plays paid short ⟨by pay [len.1, s.room], len.2⟩ hc hd guides
  refine ⟨M, m.left, m.right, m.works, ?_⟩
  intro env v he hv
  have del := m.delivery he hv
  refine ⟨del.ink, del.packet, ?_⟩
  intro i t δ ht hδ ha
  rw [Routed.vertical_zero_map]
  have pk : IsPacket p.regRad reg.profile := good.toIsPacket.mono (by unfold Cell.regRad; pay)
  refine (del.accuracy i (pk.smul t) (fun x => ?_) (by pay [hδ]) ha).mono (by pay [hδ])
  exact ((good.jets x trivial).const_smul t).weaken (by pay [ht])

open Analysis.AsymptoticField

theorem large [KernelTheory] [Chamber.ViscousTheory]
    [Passive.Theory] [Dark.Theory] [PocketCutAPI] :
    LargeSlide.API := by
  obtain ⟨C, c, ord⟩ := Carry.ordinary
  refine ⟨C, c, ?_⟩
  intro _ p r R a g s b h hg
  have gap : a ≤ g := (le_mul_of_one_le_left h.width.le c).trans hg
  obtain ⟨z, hz, m⟩ := h.margin
  filter_upwards [ord h hg, license h, h.within, h.seat, h.radius, h.speed,
    h.toRigScale.numbers, m, (scalePower_tendsto hz).eventually (Filter.eventually_ge_atTop 2)]
    with i ho hl hw hs hr hv hn hm hz
  refine build ho ⟨?_, ?_, hr.1, hv.1, ?_⟩ hl <;>
    pay [hw, hs, hr.1, hv.1, hv.2, hn.facts, hz.trans hm, scalePower_mono gap i]

end VorticityPreparation.LocalizedVorticity.Moving

end

end OAI.MathematicalPhysics.NavierStokes
