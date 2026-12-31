module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Tri
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Three-layer compact flow

Quantitative comparison of ODEs around a fixed compact solution arc,
including joint time jets. Smooth slow layer versus high-frequency
top with finite regularity; no derivative loss. Used in IV Hp1 in
the passive sky windows.

For fields converging in C^k along a fixed solution segment,
compare k-jets of flows by k-jets of field differences on its
halo. We need one extra derivative of **one** field only,
thanks to the nonlinear variation-of-constants formula.
Flows include both time variables throughout.

We use ordinary C^k dependence to obtain lives and jet bounds,
then this sharper estimate for adjacent layers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

noncomputable section

section
namespace Iris.Transport
open Ultra.Extensions

open Ultra Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section Arc

structure Arc (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : Set (ℝ × E)
  v : ℝ × E → E
  a : ℝ
  x : E
  b : ℝ
  good : (ode D v).Good
  lives : (ode D v).Lives a x b

variable {D D' : Hy (Set (ℝ × E))} {v w : Hy (ℝ × E → E)}
  {A : Arc E} {k : ℕ}

abbrev Arc.pos (A : Arc E) := (ode A.D A.v).flow A.a A.x
abbrev Arc.T (A : Arc E) := uIcc A.a A.b
abbrev Arc.start (A : Arc E) := (A.a, A.x, A.b)

def Arc.Around (A : Arc E) (q : Hy (ℝ × E)) : Prop :=
  ∃ t ∈ A.T, Near (𝓝 (t, A.pos t)) q

structure Follows (A : Arc E) (k : ℕ) (D : Hy (Set (ℝ × E))) (v : Hy (ℝ × E → E)) : Prop where
  good : Ev (ode D v).Good
  dom : ∀ q : Hy (ℝ × E), A.Around q → Ev (q ∈ D)
  tends : ∀ t ∈ A.T, TendsCAt k uf @v A.v (t, A.pos t)

structure Lands (k : ℕ) (D : Hy (Set (ℝ × E))) (v : Hy (ℝ × E → E))
    (p : Hy (ℝ × E × ℝ)) (x : E) : Prop where
  lives : Ev (p ∈ (ode D v).flowSet)
  near : Near (𝓝 x) ((ode D v).flowMap p)
  jet (b : Budget) : JetAt b k 1 (ode D v).flowMap p

variable {p : Hy (ℝ × E × ℝ)}

omit [CompleteSpace E] in
lemma Arc.first (A : Arc E) {s : ℝ} (hs : s ∈ A.T) : (ode A.D A.v).Lives A.a A.x s :=
  A.good.uIcc_life A.lives hs

omit [CompleteSpace E] in
lemma Arc.init (A : Arc E) : A.pos A.a = A.x := Evolution.flow_self ..

lemma Follows.subsegment (h : Follows A k D v) (hk : 1 ≤ k)
    {s t : ℝ} (hs : s ∈ A.T) (ht : t ∈ A.T)
    (hp : Near (𝓝 (s, A.pos s, t)) p) : Lands k D v p (A.pos t) := by
  have he (u) (hu : u ∈ uIcc s t) :
      (ode A.D A.v).flow s (A.pos s) u = A.pos u :=
    A.good.flow_flow (A.first hs) (A.first (uIcc_subset_uIcc hs ht hu))
  obtain ⟨hj, hl⟩ := A.good.tendsCAt_flowMap
    ((A.good.lives_flow (A.first hs)).mpr (A.first ht)) h.good
    (k := k) (by exact_mod_cast hk) (by simp)
    (fun u hu => by
      rw [he u hu]
      exact (eventually_prod_near (fun q => q ∈ D)).mpr fun q hq =>
        h.dom q ⟨u, uIcc_subset_uIcc hs ht hu, hq⟩)
    (fun u hu => by rw [he u hu]; exact h.tends u (uIcc_subset_uIcc hs ht hu))
  have H := hj.nearJet hp
  rw [← he t right_mem_uIcc]
  refine ⟨hp.index_pair.ev hl, H.near, fun b => ?_⟩
  exact JetAt.of_bound (.const _) (H.cd.and (H.jnorm.ev (ge_mem_nhds (lt_add_one _))))

lemma Follows.segment (h : Follows A k D v) (hk : 1 ≤ k)
    (hp : Near (𝓝 A.start) p) : Lands k D v p (A.pos A.b) :=
  h.subsegment hk left_mem_uIcc right_mem_uIcc (by rw [A.init]; exact hp)

lemma near_uIcc {a b : ℝ} {s t u : Hy ℝ} (hs : Near (𝓝 a) s) (ht : Near (𝓝 b) t)
    (hu : Ev (u ∈ uIcc s t)) : ∃ c ∈ uIcc a b, Near (𝓝 c) u := by
  have hlo := hs.min ht
  have hhi := hs.max ht
  have hm : Ev (u ∈ Icc (min a b - 1) (max a b + 1)) := by
    filter_upwards [hu, hlo.ev (le_mem_nhds (sub_one_lt _)), hhi.ev (ge_mem_nhds (lt_add_one _))]
      with i hu h₁ h₂
    exact ⟨le_trans h₁ hu.1, le_trans hu.2 h₂⟩
  obtain ⟨c, _, hc⟩ := isCompact_Icc.exists_near hm
  exact ⟨c, ⟨hlo.le hc hu.left, hc.le hhi hu.right⟩, hc⟩

lemma Follows.smooth (h : Follows A k D v) (hk : 1 ≤ k) (hp : Near (𝓝 A.start) p)
    (hs : ∀ q : Hy (ℝ × E), A.Around q → Ev (ContDiffAt ℝ ∞ v q)) :
    Ev (ContDiffAt ℝ ∞ (ode D v).flowMap p) := by
  have hc : Ev (∀ u ∈ uIcc p.1 p.2.2,
      ContDiffAt ℝ ∞ v (u, (ode D v).flow p.1 p.2.1 u)) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨c, hc, hcu⟩ := near_uIcc hp.fst hp.snd.snd hu
    have hl : Lands k D v (p.1, p.2.1, u) (A.pos c) :=
      h.subsegment hk left_mem_uIcc hc (by
        rw [A.init]
        exact hp.fst.prodMk (hp.snd.fst.prodMk hcu))
    exact hs _ ⟨c, hc, hcu.prodMk hl.near⟩
  filter_upwards [hc, h.good, (h.segment hk hp).lives] with i hc hg hl
  exact hg.contDiffAt_flowMap hl (by simp) (by simp) hc

end Arc

/-! ## Nonlinear variation of constants (Alekseev)

We splice two flows at varying times in the segment, then integrate
the velocity of the spliced endpoint over the unit interval. -/

open MeasureTheory

local notation "X" => ℝ × E × ℝ
local notation "Y" => X × ℝ

def len (q : Y) := q.1.2.2 - q.1.1

def time (q : Y) := q.1.1 + q.2 * len q

def fstLeg (q : Y) : X := (q.1.1, q.1.2.1, time q)

section Formula

variable {D D' : Set (ℝ × E)} {v w : ℝ × E → E}

def node (P : Evolution E) (q : Y) := (time q, P.flowMap (fstLeg q))

def sndLeg (P : Evolution E) (q : Y) : X := ((node P q).1, (node P q).2, q.1.2.2)

def rate (D D' : Set (ℝ × E)) (v w : ℝ × E → E) (q : Y) : E :=
  len q • fderiv ℝ (ode D' w).flowMap (sndLeg (ode D v) q)
    (0, (v - w) (node (ode D v) q), 0)

local notation "P" => ode D v
local notation "Q" => ode D' w

omit [CompleteSpace E] in
lemma velocity (hg : (P).Good) {s u : ℝ} {x : E} (hl : (P).Lives s x u) (t : ℝ) :
    HasDerivAt (fun r => (r, (P).flow s x r, t)) (1, v (u, (P).flow s x u), 0) u :=
  (hasDerivAt_id' u).prodMk ((hg.hasDerivAt hl).prodMk (hasDerivAt_const u t))

omit [CompleteSpace E] in
lemma cocycle (hg : (Q).Good) {s t : ℝ} {x : E} (hl : (Q).Lives s x t)
    (hd : DifferentiableAt ℝ (Q).flowMap (s, x, t)) :
    fderiv ℝ (Q).flowMap (s, x, t) (1, w (s, x), 0) = 0 := by
  have hs := hg.uIcc_life hl left_mem_uIcc
  let f := fun r => (r, (Q).flow s x r, t)
  have df : HasDerivAt f (1, w (s, x), 0) s :=
    by simpa only [Evolution.flow_self, f] using velocity hg hs t
  have hdf := hd.hasFDerivAt
  have hdf' : HasFDerivAt (Q).flowMap (fderiv ℝ (Q).flowMap (s, x, t)) (f s) := by
    simpa only [f, Evolution.flow_self]
  apply HasDerivAt.unique (hdf'.comp_hasDerivAt s df)
  exact (hasDerivAt_const s ((Q).flow s x t)).congr_of_eventuallyEq
    (eventually_of_mem ((hg.isOpen_life _ _).mem_nhds hs) fun _ hr => hg.flow_flow hr hl)

omit [CompleteSpace E] in
lemma variation (hg : (P).Good) (hg' : (Q).Good) {s t u : ℝ} {x : E}
    (hl : (P).Lives s x u) (hl' : (Q).Lives u ((P).flow s x u) t)
    (hd : DifferentiableAt ℝ (Q).flowMap (u, (P).flow s x u, t)) :
    HasDerivAt (fun r => (Q).flow r ((P).flow s x r) t)
      (fderiv ℝ (Q).flowMap (u, (P).flow s x u, t) (0, (v-w) (u, (P).flow s x u), 0)) u := by
  have he : ((0, (v-w) (u, (P).flow s x u), 0) : X) =
      (1, v (u, (P).flow s x u), 0) - (1, w (u, (P).flow s x u), 0) := by simp
  rw [he, map_sub, cocycle hg' hl' hd, sub_zero]
  exact hd.hasFDerivAt.comp_hasDerivAt u (velocity hg hl t)

structure OK (D D' : Set (ℝ × E)) (v w : ℝ × E → E) (q : Y) : Prop where
  first : fstLeg q ∈ (ode D v).flowSet
  second : sndLeg (ode D v) q ∈ (ode D' w).flowSet
  diff : DifferentiableAt ℝ (ode D' w).flowMap (sndLeg (ode D v) q)
  cont : ContinuousAt (rate D D' v w) q

lemma formula (hg : (P).Good) (hg' : (Q).Good) {p : X}
    (h : ∀ z ∈ Icc (0 : ℝ) 1, OK D D' v w (p, z)) :
    (∫ z in Icc (0 : ℝ) 1, rate D D' v w (p, z)) = ((P).flowMap - (Q).flowMap) p := by
  let f z := (Q).flowMap (sndLeg P (p, z))
  have hd (z) (hz : z ∈ uIcc (0 : ℝ) 1) : HasDerivAt f (rate D D' v w (p, z)) z := by
    rw [uIcc_of_le zero_le_one] at hz
    have htime : HasDerivAt (fun y => time (p, y)) (len (p, z)) z := by
      simpa only [one_mul] using! ((hasDerivAt_id' z).mul_const (len (p, z))).const_add p.1
    exact (variation hg hg' (h z hz).first (h z hz).second (h z hz).diff).scomp z htime
  have hc : ContinuousOn (fun z => rate D D' v w (p, z)) (Icc 0 1) := fun z hz =>
    ((h z hz).cont.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)]
  simp [f, sndLeg, node, fstLeg, time, len, Evolution.flowMap, Evolution.flow_self]

end Formula

variable {A : Arc E} {k : ℕ} {D D' : Hy (Set (ℝ × E))} {v w : Hy (ℝ × E → E)}
  {p : Hy (ℝ × E × ℝ)} {z : Hy ℝ} {b : Budget} {M : Hy ℝ}

local notation "P" => ode D v
local notation "Q" => ode D' w

lemma via (hk : 1 ≤ k) (hf : Follows A k D v) (hg : Follows A (k+1) D' w)
    (hp : Near (𝓝 A.start) p) (hz : Ev (z ∈ Icc (0 : ℝ) 1)) :
    (∃ x, Lands k D v (fstLeg (p, z)) x) ∧ A.Around (node P (p, z)) ∧
    Lands (k+1) D' w (sndLeg P (p, z)) (A.pos A.b) := by
  obtain ⟨z₀, hz₀, hz⟩ := isCompact_Icc.exists_near hz
  let t := A.a + z₀ * (A.b - A.a)
  have ht : t ∈ A.T := by
    rw [Arc.T, ← segment_eq_uIcc, segment_eq_image']
    exact ⟨_, hz₀, rfl⟩
  have hn : Near (𝓝 t) (time (p, z)) := hp.fst.add (hz.mul (hp.snd.snd.sub hp.fst))
  have hf' : Lands k D v (fstLeg (p, z)) (A.pos t) :=
    hf.subsegment hk left_mem_uIcc ht (by rw [A.init]; exact hp.fst.prodMk (hp.snd.fst.prodMk hn))
  exact ⟨⟨_, hf'⟩, ⟨t, ht, hn.prodMk hf'.near⟩,
    hg.subsegment (Nat.succ_pos _) ht right_mem_uIcc (hn.prodMk (hf'.near.prodMk hp.snd.snd))⟩

lemma jet_rate (hk : 1 ≤ k) (hf : Follows A k D v) (hg : Follows A (k+1) D' w)
    (h : ∀ q : Hy (ℝ × E), A.Around q → JetAt b k M (v-w) q)
    (hp : Near (𝓝 A.start) p) (hz : Ev (z ∈ Icc (0 : ℝ) 1)) :
    JetAt b k M (rate D D' v w) (p, z) := by
  obtain ⟨⟨_, hf⟩, hn, hg⟩ := via hk hf hg hp hz
  obtain ⟨z₀, _, hz⟩ := isCompact_Icc.exists_near hz
  have hid : JetAt b k 1 (fun q => q) (p, z) := .of_near contDiffAt_id (hp.prodMk hz)
  have hpow : b.PowClosed k := .const k
  have hl : JetAt b k 1 len (p, z) := hid.fst.snd.snd.sub hid.fst.fst
  have ht : JetAt b k 1 time (p, z) :=
    hid.fst.fst.add (by simpa only [one_mul] using hid.snd.mul hl hpow)
  have hfst : JetAt b k 1 fstLeg (p, z) :=
    hid.fst.fst.prodMk (hid.fst.snd.fst.prodMk ht)
  have hnode : JetAt b k 1 (node P) (p, z) :=
    ht.prodMk (hfst.comp_left (hf.jet b) hpow)
  have hsnd : JetAt b k 1 (sndLeg P) (p, z) :=
    hnode.fst.prodMk (hnode.snd.prodMk hid.fst.snd.snd)
  have hd := hsnd.comp_left (hg.jet b).fderiv hpow
  have hv : JetAt b k M (fun q => ((0, (v-w) (node P q), 0) : X)) (p, z) :=
    .prodMk .zero ((hnode.comp_left (h _ hn) hpow).prodMk .zero)
  simpa only [one_mul] using! hl.smul (hd.clm_apply hv hpow) hpow

theorem Follows.compare (hk : 1 ≤ k) (hf : Follows A k D v)
    (hg : Follows A (k+1) D' w)
    (h : ∀ q : Hy (ℝ × E), A.Around q → JetAt b k M (v-w) q)
    (hp : Near (𝓝 A.start) p) :
    JetAt b k M ((P).flowMap - (Q).flowMap) p := by
  have hint : JetAt b k M (fun p' => ∫ z in Icc (0 : ℝ) 1, rate D D' v w (p', z)) p := by
    simpa using JetAt.setIntegral_compact (μ := volume) (f := fun p' z => rate D D' v w (p', z))
      (.of_forall (fun [_] => isCompact_Icc)) (fun _ hz => jet_rate hk hf hg h hp hz)
  refine hint.congr (Pigment.Tri.germ hp fun p' hp' => ?_)
  have ho : Ev (∀ z ∈ Icc (0 : ℝ) 1, OK D D' v w (p', z)) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨⟨_, hf'⟩, _, hg'⟩ := via hk hf hg hp' hz
    filter_upwards [hf'.lives, hg'.lives, (hg'.jet b).cd,
      (jet_rate hk hf hg h hp' hz).cd] with i hl hl' hd hc
    exact ⟨hl, hl', hd.differentiableAt (by simp), hc.continuousAt⟩
  filter_upwards [hf.good, hg.good, ho] with i hf hg ho
  exact (formula hf hg ho).symm

end Iris.Transport
end

/-! ## Putting the three layers together -/

namespace Pigment.Tri

open Ultra Filter Set Iris.Transport Layer
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ : Laser.Scale} {δ : Hy ℝ} {k : ℕ}
  {A : Arc E} {D : Triple (Set (ℝ × E))} {v : Triple (ℝ × E → E)}

structure Route (A : Arc E) (σ : Laser.Scale) (δ : Hy ℝ) (k : ℕ)
    (D : Triple (Set (ℝ × E))) (v : Triple (ℝ × E → E)) : Prop where
  hδ : δ ≺[σ.sub] 1
  base : Ev (v lo = A.v)
  good : ∀ i, Ev (ode (D i) (v i)).Good
  dom : ∀ q : Hy (ℝ × E), A.Around q → ∀ i, Ev (q ∈ D i)
  atTube : ∀ q : Hy (ℝ × E), A.Around q → At σ δ k v q

namespace Route
open Ultra.NearJet.Extensions
open scoped Ultra.Grow
variable (r : Route A σ δ k D v)
include r

lemma low (m : ℕ) : Follows A m (D lo) (v lo) := by
  refine ⟨r.good _, fun _ h => r.dom _ h _, fun t ht => .of_nearJet ?_⟩
  have cd : ContDiffAt ℝ m A.v (t, A.pos t) := by
    apply ev_const.mp
    filter_upwards [((r.atTube _ ⟨t, ht, .const _⟩).base m).cd, r.base] with i h e
    exact e ▸ h
  intro q hq
  exact (cd.nearJet hq).congr (r.base.mono (fun h => .of_eq h.symm)) .rfl

lemma middle (m : ℕ) : Follows A m (D mid) (v mid) := by
  refine ⟨r.good _, fun _ h => r.dom _ h _, fun t ht => .of_nearJet fun q hq => ?_⟩
  have h := r.atTube q ⟨t, ht, hq⟩
  apply (((r.low m).tends t ht).nearJet hq).trans (h.mid.jet m).cd
  rw [near_zero_iff]
  ugrow [r.hδ, (h.slow m).bound]

lemma high : Follows A k (D hi) (v hi) := by
  refine ⟨r.good _, fun _ h => r.dom _ h _, fun t ht => .of_nearJet fun q hq => ?_⟩
  have h := r.atTube q ⟨t, ht, hq⟩
  apply (((r.middle k).tends t ht).nearJet hq).trans (h.jet hi).cd
  rw [near_zero_iff]
  ugrow [σ.K_sub, (h.fast 1).bound]

lemma follows : ∀ i, Follows A k (D i) (v i)
  | lo => r.low k
  | mid => r.middle k
  | hi => r.high

lemma triple [CompleteSpace E] (hk : 1 ≤ k) {p : Hy (ℝ × E × ℝ)}
    (hp : Near (𝓝 A.start) p) :
    At σ δ k (fun i => (ode (D i) (v i)).flowMap) p := by
  apply At.mk' (by ugrow [r.hδ])
  · intro m
    exact (((r.low (m+1)).segment (Nat.succ_pos _) hp).jet _).of_le
      (.of_forall (Nat.le_succ m))
  · intro m
    exact ((r.middle (m+1)).compare (Nat.succ_pos _) (r.low _)
      (fun _ h => (r.atTube _ h).slow _) hp).of_le (.of_forall (Nat.le_succ m))
  · exact fun n => r.high.compare hk (r.middle _) (fun _ h => (r.atTube _ h).fast n) hp
  · exact (r.middle k).smooth hk hp (fun _ h => (r.atTube _ h).smooth)

end Route

public theorem travel [CompleteSpace E]
    (hδ : δ ≺[σ.sub] 1) (hk : 0 < k)
    (D : Triple (Set (ℝ × E))) (v : Triple (ℝ × E → E))
    {D₀ : Set (ℝ × E)} {v₀ : ℝ × E → E}
    {a : ℝ} {x : E} {b : ℝ} (hl : (ode D₀ v₀).Lives a x b)
    (h₀ : Ev (D .lo = D₀ ∧ v .lo = v₀))
    (hg : ∀ i, Ev (ode (D i) (v i)).Good)
    (h : ∀ t ∈ uIcc a b, ∀ p : Hy (ℝ × E),
      Near (𝓝 (t, (ode D₀ v₀).flow a x t)) p →
      (∀ i, Ev (p ∈ D i)) ∧ At σ δ k v p)
    {p : Hy (ℝ × E × ℝ)} (hp : Near (𝓝 (a, x, b)) p) :
    (∀ i, Ev (p ∈ (ode (D i) (v i)).flowSet) ∧
      Near (𝓝 ((ode D₀ v₀).flow a x b)) ((ode (D i) (v i)).flowMap p)) ∧
      At σ δ k (fun i => (ode (D i) (v i)).flowMap) p := by
  have good : (ode D₀ v₀).Good := by
    apply ev_const.mp
    filter_upwards [hg lo, h₀] with i hg h₀
    rwa [h₀.1, h₀.2] at hg
  let A : Arc E := ⟨D₀, v₀, a, x, b, good, hl⟩
  have r : Route A σ δ k D v :=
    ⟨hδ, h₀.right, hg,
      by rintro q ⟨t, ht, hq⟩; exact (h t ht q hq).1,
      by rintro q ⟨t, ht, hq⟩; exact (h t ht q hq).2⟩
  refine ⟨fun i => ?_, r.triple hk hp⟩
  have l := (r.follows i).segment hk hp
  exact ⟨l.lives, l.near⟩

end Pigment.Tri

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
