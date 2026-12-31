module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitDials
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RectanglePersist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout.Fire
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Tools for response and probes

For PRS VI.D. First the finite WP arguments that will be used to extend
from an ancient solution; then transition to ancient estimates and limits.

# Finite continuation

Between an ancient window and a finite observation region.
Restoration uses ordinary hyperbolic persistence: the emission
already exists through the finite window at a lower regularity,
with high data in the overlap.

For solving around this restored emission, first use ordinary
high-regularity Cauchy theory on a finite slab. Uniqueness takes care
of matching on the overlap, and finite propagation against the
*baseline* retains support through the finite window. The solver lemma is also stated
with a scale parameter for applications to secants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
open _root_.Set _root_.Filter EAlg Micro Ha WJ
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Ground

variable {T U : Set ℝ} {k m : ℕ}
variable {S : Speaker} {d e : Delta}
variable {ι : Type} {l : Filter ι}

/-! ## Finite WP formulation -/

theorem sliced {u : Ten ℝ} (h : Reduced.Good u) : Sliced (Reduced.psym u)⁻¹ :=
  ⟨h.goodA.1.inv, by rw [h.goodA.1.inv_inv, h.goodA.2]; norm_num⟩

/-- Reduced wave system, with no clipping. Use an inhomogeneous term
common between baseline and play on the whole torus. -/
def tympan : PDE.Wave Reduced.Param (Ten ℝ) where
  dom := {z | Reduced.Good z.2}
  g z := (Reduced.psym z.2)⁻¹
  F z := Reduced.form.rhs (z.1.1, z.1.2, z.2)
  open_dom := Reduced.isOpen_good.preimage continuous_snd
  smooth_g := by
    intro z hz
    change Reduced.Good z.2 at hz
    exact ((Reduced.psym_cd contDiffAt_snd hz).matrix_inv hz.goodA.1.det_ne).contDiffWithinAt
  smooth_F := by
    intro z hz
    have hc := (Reduced.form_smoothAt (w := z.1) hz.1).2 z.2
    exact (hc.comp z (contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.prodMk contDiffAt_snd))).contDiffWithinAt
  sliced _ hz := sliced hz

def remainder (S : Speaker) := tympan.resid S.env S.u.uncurry

variable {z : V 4}

theorem rem_F (hz : Reduced.Good (S.u.uncurry z)) : remainder S z = -S.F z := by
  rw [remainder, PDE.Wave.resid, PDE.Wave.metric, tympan, hz.goodA.1.inv_inv]
  exact (neg_neg _).symm

open PDE

variable {u v : V 4 → Ten ℝ}

/-- Whole-torus Cauchy formulation. -/
structure Carrier (S : Speaker) (k : ℕ) (T : Set ℝ) (u : V 4 → Ten ℝ) : Prop where
  cd : ∀ z ∈ slab T, ContDiffAt ℝ k u z
  per : PerOn T u
  good : ∀ z ∈ slab T, (S.env z, u z) ∈ tympan.dom
  eqn : EqOn (tympan.resid S.env u) (-S.F) (slab T)

theorem Carrier.of_le (h : Carrier S k T u) (hm : m ≤ k) : Carrier S m T u :=
  { h with cd := fun z hz => (h.cd z hz).of_le (by exact_mod_cast hm) }

theorem Carrier.mono (h : Carrier S k T u) (hs : U ⊆ T) : Carrier S k U u :=
  ⟨fun z hz => h.cd z (hs hz), fun t ht => h.per t (hs ht),
   fun z hz => h.good z (hs hz), fun _ hz => h.eqn (hs hz)⟩

theorem Valid.carrier (h : S.Valid k T) : Carrier S k T S.u.uncurry := by
  refine ⟨fun _ hz => h.cd.at hz, ?_, h.good, fun _ hz => rem_F (h.good _ hz)⟩
  change (Ground.curry S.u.uncurry).Per T
  rw [curry_uncurry]
  exact h.per

@[expose] def signal (S : Speaker) (d : Delta) := (S.plus d).u.uncurry

theorem Plays.carrier (h : S.Plays k T d) (hv : S.Valid k T) : Carrier S k T (signal S d) :=
  have hc := (h.valid hv).carrier
  ⟨hc.cd, hc.per, hc.good, fun z hz => (hc.eqn hz).trans (congrArg Neg.neg (h.eqn z hz))⟩

theorem Carrier.plays (h : Carrier S k T (signal S d)) (hv : S.Valid k T)
    (hs : Supported T d) : S.Plays k T d := by
  refine ⟨hs, ?_, ?_, h.good, ?_⟩
  · rw [← sub_plus S d]
    exact Class.sub (fun _ ht _ => h.cd _ ht) hv.cd
  · have hp : (Ground.curry (S.plus d).u.uncurry).Per T := h.per
    rw [curry_uncurry] at hp
    rw [← sub_plus S d]
    exact fun t ht x j => congrArg₂ (· - ·) (hp t ht x j) (hv.per t ht x j)
  · intro z hz
    apply neg_injective
    exact (rem_F (S := S.plus d) (h.good z hz)).symm.trans (h.eqn hz)

def unpack (S : Speaker) (u : V 4 → Ten ℝ) : Delta := Ground.curry u - S.u

theorem signal_unpack (S : Speaker) (u : V 4 → Ten ℝ) :
    signal S (unpack S u) = u := by
  rw [signal, plus_u, unpack, add_sub_cancel, uncurry_curry]

theorem signal_eq (S : Speaker) :
    EqOn (signal S d) (signal S e) (slab T) ↔ EqOn d e T := by
  constructor
  · intro h t ht
    funext x
    have hx := h (x := tx t x) ht
    rw [signal, signal, uncurry_tx, uncurry_tx] at hx
    exact add_left_cancel (a := S.u t x) hx
  · intro h z hz
    exact congrArg (S.u.uncurry z + ·) (congrFun (h hz) (sp z))

theorem Carrier.cd2 (h : Carrier S k T u) (hk : 2 ≤ k) :
    ∀ z ∈ slab T, ContDiffAt ℝ 2 u z :=
  (h.of_le hk).cd

section

variable [FinitePropagation]

theorem Carrier.unique (hv : S.Valid k T) (hk : 2 ≤ k) (h : Carrier S k T u)
    (g : Carrier S k T v) (ho : IsOpen T) (hc : T.OrdConnected)
    {a : ℝ} (ha : a ∈ T)
    (h0 : slice u a = slice v a) (h1 : slice (pd 0 u) a = slice (pd 0 v) a) :
    EqOn u v (slab T) := by
  have e := tympan.slab_unique hc ha (p := S.env) (fun _ hz => hv.env_cd (r := 1) hk hz)
    (h.cd2 hk) (g.cd2 hk) h.good g.good (hv.env_per ho) h.per
    (fun _ hz => (h.eqn hz).trans (g.eqn hz).symm) h0 h1
  exact fun _ hz => (e _ hz).1

theorem Plays.unique {t a : ℝ} (hv : S.Valid k (Iio t)) (hk : 2 ≤ k)
    (h : S.Plays k (Iio t) d) (g : S.Plays k (Iio t) e) (he : EqOn d e (Iio a)) :
    EqOn d e (Iio t) := by
  obtain ⟨b, hb⟩ := exists_lt (min a t)
  have em := (signal_eq S).mpr he
  apply (signal_eq S).mp
  apply Carrier.unique hv hk (h.carrier hv) (g.carrier hv) isOpen_Iio
    ordConnected_Iio (mem_Iio.mpr (lt_min_iff.mp hb).2)
  · exact funext fun _ => em (lt_min_iff.mp hb).1
  · funext x
    have ex := (nhds_slab (z := tx b x) isOpen_Iio (lt_min_iff.mp hb).1).mono fun _ hz => em hz
    exact congrFun (grad_congr ex) 0

end

/-! ## Support propagation

Use finite speed on the closed exterior intersected with a slab.
The slab dependency witness has the past-step property above the
initial slice: if the alternative step towards `a` (from below)
applied somewhere, it would contradict compact maximization of time
at or below `a`.
-/

section
variable {g : V 4 → Mat 4 4} {a b : ℝ} {K L : Set (V 4)}

theorem force_past (hc : IsCompact K) (hs : ∀ z ∈ K, Sliced (g z))
    (h : ∀ z ∈ K, SliceStep a g K z ∨ z 0 = b)
    (hz : z ∈ K) (ht : b < z 0) :
    PastStep g K z := by
  rcases h z hz with (⟨-, hs'⟩ | ⟨he, -⟩) | he
  · exact hs'
  · exfalso
    have ct := continuous_apply (A := fun _ : Fin 4 => ℝ) 0
    have hk : IsCompact (K ∩ {y | y 0 ≤ a}) := hc.inter_right (isClosed_le ct continuous_const)
    obtain ⟨y, ⟨hy, hya⟩, hm⟩ := hk.exists_isMaxOn ⟨z, hz, he.le⟩ ct.continuousOn
    have hyb : b < y 0 := ht.trans_le (hm ⟨hz, he.le⟩)
    rcases h y hy with (⟨he', -⟩ | ⟨he', hf⟩) | he'
    · exact he'.not_ge hya
    · obtain ⟨w, hw⟩ := (hs y hy).good.exists_time
      have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, (y + t • w) 0 < a :=
        mem_nhdsWithin_of_mem_nhds
          ((ct.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
            |>.eventually (gt_mem_nhds (by simpa)))
      obtain ⟨t, hk', he'', ht'⟩ :=
        ((hf w hw.2 hw.1).and (hh.and (eventually_mem_nhdsWithin))).exists
      exact (lt_add_of_pos_right (y 0) (mul_pos ht' hw.2)).not_ge (hm ⟨hk', he''.le⟩)
    · exact hyb.ne' he'
  · exact (ht.ne' he).elim

theorem depends_inter (hs : ∀ z ∈ K, Sliced (g z))
    (hd : Depends g K {z | z 0 = b}) (ht : ∀ z ∈ K, b ≤ z 0)
    (hc : IsClosed L) (hp : ∀ z ∈ K, z ∈ L → PastStep g L z) :
    Depends g (K ∩ L) {z | z 0 = b} := by
  intro z hz
  obtain ⟨M, hm, he, hmk, a, h⟩ := hd z hz.1
  refine ⟨M ∩ L, hm.inter_right hc, ⟨he, hz.2⟩, inter_subset_inter_left L hmk, b, ?_⟩
  intro y hy
  rcases (ht y (hmk hy.1)).eq_or_lt with he | he
  · exact .inr he.symm
  have hp' := force_past hm (fun _ hx => hs _ (hmk hx)) h hy.1 he
  exact .inl (.inl ⟨he, hp'.inter (hp y (hmk hy.1) hy.2)⟩)

end

variable {a b c : ℝ}

theorem wall_slice (hv : Carrier S k T u) (hk : 2 ≤ k) (ha : a ∈ T) :
    Continuous (slice (WJ.j1 u) a) := by
  have hm : Continuous (fun x : V 3 => tx a x) :=
    (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)
  rw [continuous_iff_continuousAt]
  intro x
  have h := j1_cd (hv.cd2 hk (tx a x) ha) (show 1 + 1 ≤ _ by decide)
  exact h.continuousAt.comp hm.continuousAt

theorem initial_wall (hv : S.Valid k T) (hk : 2 ≤ k) (h : Carrier S k T (signal S d))
    (ha : a ∈ T) (ho : IsOpen U) (hau : a ∈ U) (hd : Supported U d)
    (hz : z ∈ Shop.region hall.inner) (he : z 0 = a) :
    S.u.uncurry z = signal S d z ∧ grad S.u.uncurry z = grad (signal S d) z := by
  have e : EqOn (slice (WJ.j1 S.u.uncurry) a) (slice (WJ.j1 (signal S d)) a)
      (outer 0.12) := by
    intro x hx
    apply j1_congr
    rw [signal, plus_uncurry]
    filter_upwards [hd.eventually (z := tx a x) ho hau (by rwa [sp_tx])] with y hy
    simp only [Pi.add_apply, hy, Pi.zero_apply, add_zero]
  have eg := e.closure (wall_slice hv.carrier hk ha) (wall_slice h hk ha) hz
  rw [← he, slice_sp, slice_sp] at eg
  exact Prod.mk.inj eg

theorem Valid.wall [FinitePropagation] [PanelAPI] (hv : S.Valid k T) (hk : 2 ≤ k)
    (ho : IsOpen T) (hs : Icc a b ⊆ T) (hab : a ≤ b) :
    Depends (tympan.metric S.env S.u.uncurry)
      (slab (Icc a b) ∩ Shop.region hall.inner) {z | z 0 = a} := by
  have hg : ∀ z ∈ slab (Icc a b), Sliced (tympan.metric S.env S.u.uncurry z) :=
    fun _ hz => sliced (hv.good _ (hs hz))
  apply depends_inter hg _ (fun _ hz => hz.1) hv.past.isClosed
    (fun _ hz hy => hv.past.step _ hy (hs hz))
  apply Depends.slab ordConnected_Icc (left_mem_Icc.mpr hab) _ hg
  · intro t ht x j
    have hp := hv.env_per ho t (hs ht) x j
    have hu := hv.carrier.per t (hs ht) x j
    exact congrArg tympan.g (Prod.ext hp hu)
  · intro z hz
    have ht := tympan.smooth_g.contDiffAt
      (tympan.open_dom.mem_nhds (hv.carrier.good z (hs hz)))
    have hm := (hv.env_cd (r := 1) hk (hs hz)).continuousAt
    have hu := (hv.carrier.cd z (hs hz)).continuousAt
    exact (ht.continuousAt.comp (f := fun z => (S.env z, S.u.uncurry z))
      (hm.prodMk_nhds hu)).continuousWithinAt

theorem Carrier.propagate [FinitePropagation] [PanelAPI] (hv : S.Valid k (Iio c)) (hk : 2 ≤ k)
    (h : Carrier S k (Iio c) (signal S d)) (hd : Supported (Iio b) d) :
    Supported (Iio c) d := by
  intro t ht x hx
  obtain ⟨a, ha⟩ := exists_lt (min b t)
  obtain ⟨hab, hat⟩ := lt_min_iff.mp ha
  have hs : Icc a t ⊆ Iio c := fun _ hy => hy.2.trans_lt ht
  have dep := hv.wall hk isOpen_Iio hs hat.le
  have g := hv.carrier
  have e := tympan.unique dep
    (fun _ hz => hv.env_cd (r := 1) hk (hs hz.1))
    (fun _ hz => g.cd2 hk _ (hs hz.1)) (fun _ hz => h.cd2 hk _ (hs hz.1))
    (fun _ hz => g.good _ (hs hz.1)) (fun _ hz => h.good _ (hs hz.1))
    (fun _ hz => (g.eqn (hs hz.1)).trans (h.eqn (hs hz.1)).symm)
    (fun _ hz => initial_wall hv hk h (hat.trans ht) isOpen_Iio hab hd hz.1.2 hz.2)
  have hx' : tx t x ∈ Shop.region hall.inner := by
    change sp _ ∈ closure (outer 0.12)
    simpa only [sp_tx] using subset_closure hx
  have eq := (e _ ⟨right_mem_Icc.mpr hat.le, hx'⟩).1
  rw [signal, uncurry_tx, uncurry_tx] at eq
  exact add_left_cancel (a := S.u t x) (eq.symm.trans (add_zero _).symm)

/-! ## Convergence notation -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convergence through order k on T (slab). -/
@[expose] def Drift (k : ℕ) (T : Set ℝ) (l : Filter ι)
    (f : ι → V 4 → E) (x : V 4 → E) : Prop :=
  TendsCOn k l f x (slab T)

/-- `Drift`, on Ground families. -/
@[expose] def Hearken (k : ℕ) (T : Set ℝ) (l : Filter ι)
    (f : ι → Ground E) (x : Ground E) : Prop :=
  Drift k T l (fun i => (f i).uncurry) x.uncurry

namespace Drift

variable {f g : ι → V 4 → E} {x y : V 4 → E}

theorem of_le (h : Drift k T l f x) (hm : m ≤ k) : Drift m T l f x :=
  fun z hz => (h z hz).of_le (by exact_mod_cast hm)

theorem mono (h : Drift k T l f x) (s : U ⊆ T) : Drift k U l f x :=
  fun z hz => h z (s hz)

theorem congr (h : Drift k T l f x) (ho : IsOpen T)
    (he : ∀ᶠ i in l, EqOn (f i) (g i) (slab T))
    (he' : EqOn x y (slab T)) :
    Drift k T l g y :=
  fun _ hz => (h _ hz).congr ((he.prod_mk (nhds_slab ho hz)).mono fun _ e => e.1 e.2)
    ((nhds_slab ho hz).mono fun _ hx => he' hx)

theorem const (hc : ∀ z ∈ slab T, ContDiffAt ℝ k x z) :
    Drift k T l (fun _ => x) x :=
  fun z hz => (hc z hz).tendsCAt

theorem zero : Drift k T l (fun _ => (0 : V 4 → E)) 0 :=
  const (fun _ _ => contDiffAt_const)

theorem add (h : Drift k T l f x) (g' : Drift k T l g y) : Drift k T l (f + g) (x + y) :=
  fun z hz => (h z hz).add (g' z hz)

theorem sub (h : Drift k T l f x) (g' : Drift k T l g y) : Drift k T l (f - g) (x - y) :=
  fun z hz => (h z hz).sub (g' z hz)

theorem sub_same (h : Drift k T l f x) (g' : Drift k T l g x) : Drift k T l (f - g) 0 :=
  sub_self x ▸ h.sub g'

theorem of_sub (h : Drift k T l (f - g) 0) (g' : Drift k T l g x) : Drift k T l f x := by
  simpa using h.add g'

end Drift

namespace Hearken

variable {f g : ι → Ground E} {x y : Ground E}

theorem drift (h : Hearken k T l f x) : Drift k T l (fun i => (f i).uncurry) x.uncurry := h
theorem of_le (h : Hearken k T l f x) (hm : m ≤ k) : Hearken m T l f x := h.drift.of_le hm
theorem mono (h : Hearken k T l f x) (s : U ⊆ T) : Hearken k U l f x := h.drift.mono s

theorem reindex {κ : Type} {l' : Filter κ} {p : κ → ι}
    (h : Hearken k T l f x) (hp : Tendsto p l' l) :
    Hearken k T l' (f ∘ p) x :=
  fun z hz => (h z hz).reindex hp

theorem congr (h : Hearken k T l f x) (ho : IsOpen T)
    (he : ∀ᶠ i in l, EqOn (f i) (g i) T) (he' : EqOn x y T) :
    Hearken k T l g y :=
  h.drift.congr ho (he.mono fun _ e _ hz => congrFun (e hz) _)
    (fun _ hz => congrFun (he' hz) _)

theorem const (hc : x.Class k T) : Hearken k T l (fun _ => x) x :=
  Drift.const fun _ hz => hc.at hz

end Hearken

end

theorem Converge.signal {A : ι → Speaker} {f : ι → Delta} (h : Converge k l A S T) :
    Drift k T l (fun i => signal (A i) (f i)) (signal S d) ↔ Hearken k T l f d := by
  let b (i) := (A i).u.uncurry
  let v (i) := (f i).uncurry
  change Drift k T l (b + v) (S.u.uncurry + d.uncurry) ↔ Drift k T l v d.uncurry
  have hb : Drift k T l b S.u.uncurry := h.u
  exact ⟨fun g => by simpa using g.sub hb, hb.add⟩

/-! ## Persistence at a longer window

Upgrade low-order carriers to high regularity given smooth data,
meaning smooth to a sufficiently high finite order.
-/

theorem cd_line {n : ℕ∞ω} (a : ℝ) : ContDiff ℝ n (fun x : V 3 => tx a x) :=
  (txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem Carrier.data (h : Carrier S k T u) (ha : a ∈ T) (hm : m+1 ≤ k) :
    ContDiff ℝ m (slice u a) ∧ ContDiff ℝ m (slice (pd 0 u) a) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    have hu := (h.of_le (Nat.le_of_succ_le hm)).cd (tx a x) ha
    exact hu.comp x (cd_line a).contDiffAt
  · rw [contDiff_iff_contDiffAt]
    intro x
    have hu := (h.cd (tx a x) ha).pd 0 (m := m) (by exact_mod_cast hm)
    exact hu.comp x (cd_line a).contDiffAt

theorem Valid.env_ok (h : S.Valid k T) (hm : m+1 ≤ k) :
    ContDiffOn ℝ m S.env (slab T) :=
  fun _ hz => (h.env_cd hm hz).contDiffWithinAt

theorem Valid.target_ok (h : S.Valid k T) (hm : m+2 ≤ k) :
    ContDiffOn ℝ m (-S.F) (slab T) :=
  fun _ hz => (h.F_cd hm hz).neg.contDiffWithinAt

theorem Carrier.endure [Persist] (hv : S.Valid k (Iio c)) (h : Carrier S 12 (Iio c) u)
    (hs : Carrier S k (Iio b) u) (hm : m + 14 ≤ k) :
    Carrier S m (Iio c) u := by
  refine { h with cd := fun z hz => ?_ }
  obtain ⟨a, ha⟩ := exists_lt (min b (z 0))
  obtain ⟨a', ha'⟩ := exists_lt a
  have haz := (lt_min_iff.mp ha).2
  have hv' := hv.mono (Ioo_subset_Iio_self (a := a'))
  have h' := h.mono (Ioo_subset_Iio_self (a := a'))
  have data := hs.data (lt_min_iff.mp ha).1 (show (m + 12)+1 ≤ k by omega)
  have hp := hv'.env_ok (show (m+12)+1 ≤ k by omega)
  have hr := (hv'.target_ok (m := m+12) hm).congr h'.eqn
  rw [Nat.cast_add, Nat.cast_ofNat] at data hp hr
  have cd : ContDiffOn ℝ 12 u (slab (Ioo a' c)) := fun z hz => (h'.cd z hz).contDiffWithinAt
  have hup := Persist.wave tympan ⟨ha', haz.trans hz⟩ (n := m)
    (WithTop.coe_le_coe.mpr le_top)
    (hv'.env_per isOpen_Ioo) h'.per cd h'.good hp data.1 data.2 hr
  exact hup.contDiffAt (nhds_slab isOpen_Ioo ⟨ha'.trans haz, hz⟩)

theorem Plays.endure [Persist] (hv : S.Valid k (Iio c)) (h : S.Plays 12 (Iio c) d)
    (cd : d.Class k (Iio b)) (hm : m + 14 ≤ k) :
    S.Plays m (Iio c) d := by
  have hc := h.carrier (hv.of_le (by omega))
  have hs : Carrier S k (Iio (min b c)) (signal S d) :=
    let s := Iio_subset_Iio (min_le_right b c)
    have cd' := (hv.cd.mono s).add (cd.mono (Iio_subset_Iio (min_le_left b c)))
    { hc.mono s with cd := fun _ hz => cd'.at hz }
  exact (hc.endure hv hs hm).plays (hv.of_le (by omega)) h.supp

/-! ## Gluing -/

theorem Carrier.congr (h : Carrier S k T u) (ho : IsOpen T) (e : EqOn u v (slab T)) :
    Carrier S k T v := by
  have germ (z) (hz : z ∈ slab T) : v =ᶠ[𝓝 z] u :=
    (nhds_slab ho hz).mono fun _ hz => (e hz).symm
  refine ⟨fun z hz => (h.cd z hz).congr_of_eventuallyEq (germ z hz), ?_,
    fun z hz => e hz ▸ h.good z hz, ?_⟩
  · intro t ht
    have eq : slice u t = slice v t := funext fun _ => e ht
    rw [← eq]
    exact h.per t ht
  · intro z hz
    rw [← h.eqn hz, PDE.Wave.resid, PDE.Wave.resid, PDE.Wave.metric, PDE.Wave.metric,
      grad_congr (germ z hz), wavePrincipal_congr _ (germ z hz), e hz]

theorem Carrier.union (h : Carrier S k T u) (g : Carrier S k U u) :
    Carrier S k (T ∪ U) u :=
  ⟨fun z hz => Or.elim hz (h.cd z) (g.cd z),
   fun t ht => Or.elim ht (h.per t) (g.per t),
   fun z hz => Or.elim hz (h.good z) (g.good z),
   fun _ hz => Or.elim hz (fun hz => h.eqn hz) (fun hz => g.eqn hz)⟩

theorem glue [FinitePropagation] [PanelAPI] (hv : S.Valid k (Iio c)) (hk : 2 ≤ k)
    (hab : a < b) (hbc : b ≤ c)
    (h : S.Plays k (Iio b) d)
    (g : Carrier S k (Ioo a c) u)
    (he : EqOn u (signal S d) (slab (Ioo a b))) :
    ∃ e, S.Plays k (Iio c) e ∧ EqOn e d (Iio b) := by
  let v (z : V 4) := if z 0 < b then signal S d z else u z
  have e1 : EqOn (signal S d) v (slab (Iio b)) := fun _ hz => (ite_eq_left hz).symm
  have e2 : EqOn u v (slab (Ioo a c)) := by
    intro z hz
    unfold v
    split_ifs with ht
    · exact he ⟨hz.1, ht⟩
    · rfl
  have hc := (h.carrier (hv.mono (Iio_subset_Iio hbc))).congr isOpen_Iio e1
  have hs : Iio c ⊆ Iio b ∪ Ioo a c := by
    intro t ht
    exact (lt_or_ge t b).imp id fun hb => ⟨hab.trans_le hb, ht⟩
  have hg := (hc.union (g.congr isOpen_Ioo e2)).mono hs
  rw [← signal_unpack S v] at e1 hg
  have eq := (signal_eq S).mp e1
  have hd : Supported (Iio b) (unpack S v) := by
    intro t ht
    rw [← eq ht]
    exact h.supp t ht
  exact ⟨_, hg.plays hv (hg.propagate hv hk hd), eq.symm⟩

/-! ## Running the finite solver -/

section

variable {A : ι → Speaker} {t : ι → ℝ}
variable {V' X : ι → (V 4 → Ten ℝ)}
variable {τ p : ℝ}

/-- Pairing a short solution with a long approximate solution. -/
structure Trial (k : ℕ) (l : Filter ι) (b c : ℝ)
    (S : Speaker) (u : V 4 → Ten ℝ) (A : ι → Speaker) (X V' : ι → (V 4 → Ten ℝ))
    (t : ι → ℝ) : Prop where
  order : b < c
  step : ∃ C, ∀ᶠ i in l, t i ≠ 0 ∧ |t i| ≤ C
  conv : Converge k l A S (Iio c)
  valid : ∀ᶠ i in l, (A i).Valid k (Iio c)
  ref : Carrier S k (Iio c) u
  short : ∀ᶠ i in l, Carrier (A i) k (Iio b) (X i)
  candidate : Drift k (Iio c) l V' u
  nice : ∀ᶠ i in l, PerOn (Iio c) (V' i) ∧
    ∀ z ∈ slab (Iio c), DifferentiableAt ℝ (V' i) z
  error : Drift (k - 2) (Iio c) l
    (fun i => (t i)⁻¹ • (-(A i).F - tympan.resid (A i).env (V' i))) 0
  matchIn : Drift k (Iio b) l (fun i => (t i)⁻¹ • (X i - V' i)) 0

variable (h : Trial k l b c S u A X V' t)
include h

theorem Trial.velocity (hm : m+1 ≤ k) :
    Drift m (Iio b) l (fun i => (t i)⁻¹ • (pd 0 (X i) - pd 0 (V' i))) 0 := by
  have g : Drift m (Iio b) l (fun i => pd 0 ((t i)⁻¹ • (X i - V' i))) 0 := by
    intro z hz
    have hp := tends_pd (h.matchIn z hz) hm 0
    rw [show pd 0 (0 : V 4 → Ten ℝ) = 0 from funext fun _ => pd_zero] at hp
    exact hp
  apply g.congr isOpen_Iio _ (eqOn_refl ..)
  filter_upwards [h.short, h.nice] with i hs hn z hz
  have hx := ((hs.of_le (show 1 ≤ k by omega)).cd z hz).differentiableAt (by decide)
  have hv := hn.2 z (lt_trans hz h.order)
  rw [pd_const_smul, pd_sub hx hv]
  rfl

omit h in
theorem Drift.toSlice {f g : ι → V 4 → Ten ℝ}
    (hf : Drift (m+10) T l (fun i => (t i)⁻¹ • (f i - g i)) 0) (hτ : τ ∈ T) :
    TendsCOn (↑m+10) l (fun i => (t i)⁻¹ • (slice (f i) τ - slice (g i) τ)) 0 univ := by
  intro x _
  have ht := hf (tx τ x) hτ
  rw [Nat.cast_add, Nat.cast_ofNat] at ht
  exact (cd_line τ).contDiffAt.tendsCAt.andThen ht

theorem Trial.patch [WaveSmoothAPI] [FinitePropagation] (hm : m+12 ≤ k) (h10 : 10 ≤ m)
    (hab : a < b) (hbp : b ≤ p) (hpc : p < c) :
    ∃ V₂ : ι → V 4 → Ten ℝ,
      Drift m (Ioo a p) l (fun i => (t i)⁻¹ • (V₂ i - V' i)) 0 ∧
      ∀ᶠ i in l, Carrier (A i) m (Ioo a p) (V₂ i) ∧
        EqOn (V₂ i) (X i) (slab (Ioo a b)) := by
  obtain ⟨τ, hτ⟩ := nonempty_Ioo.mpr hab
  have ht : τ ∈ Ioo a p := ⟨hτ.1, hτ.2.trans_le hbp⟩
  have hs : Icc a p ⊆ Iio c := fun _ hz => hz.2.trans_lt hpc
  have cast : ((m + 10 : ℕ) : ℕ∞ω) = m+10 := by push_cast; rfl
  have hp : TendsCOn (↑m+10) l (fun i => (A i).env) S.env (slab (Iio c)) :=
    fun _ hz => cast ▸ h.conv.env (by omega) hz
  obtain ⟨C, ht'⟩ := h.step
  have hd := (h.matchIn.of_le (show m+10 ≤ k by omega)).toSlice (mem_Iio.mpr hτ.2)
  have he := (h.velocity (show m+10+1 ≤ k by omega)).toSlice (mem_Iio.mpr hτ.2)
  have hv : TendsCOn (↑m+10) l V' u (slab (Iio c)) :=
    fun z hz => cast ▸ h.candidate.of_le (by omega) z hz
  have hr := h.error.of_le (show m+10 ≤ k-2 by omega)
  unfold Drift at hr
  rw [cast] at hr
  obtain ⟨V₂, h₂, e⟩ := WaveSmoothAPI.solve tympan (n := m) (by exact_mod_cast h10)
    (WithTop.coe_le_coe.mpr le_top) (.inr rfl) isOpen_Iio hs ht hp hv h.ref.good ht' hd he hr (by
      filter_upwards [h.valid, h.short, h.nice] with i hv hX hn
      have pf : PerOn (Iio c) (A i).F := hv.F_per isOpen_Iio
      have dat := hX.data (mem_Iio.mpr hτ.2) (show m+1 ≤ k by omega)
      exact ⟨hv.env_per isOpen_Iio, hn.1, pf.neg, hX.per _ hτ.2,
        hX.per.pd isOpen_Iio 0 _ hτ.2, hv.env_ok (by omega), hv.target_ok (by omega), dat⟩)
  refine ⟨_, h₂, ?_⟩
  filter_upwards [e, h.valid, h.short] with i e hv hX
  obtain ⟨per, cd, good, e0, e1, eqn⟩ := e
  have g : Carrier (A i) m (Ioo a p) (V₂ i) :=
    ⟨fun _ hz => cd.contDiffAt (nhds_slab isOpen_Ioo hz), per, good, eqn⟩
  have vab : (A i).Valid m (Ioo a b) :=
    (hv.of_le (by omega)).mono fun _ hz => hz.2.trans h.order
  exact ⟨g, Carrier.unique vab (by omega) (g.mono (Ioo_subset_Ioo_right hbp))
    ((hX.of_le (by omega)).mono Ioo_subset_Iio_self) isOpen_Ioo ordConnected_Ioo hτ e0 e1⟩

variable [WaveSmoothAPI] [FinitePropagation]

theorem Trial.far (hm : m+12 ≤ k) (h10 : 10 ≤ m)
    (hf : ∀ᶠ i in l, Carrier (A i) m (Iio c) (X i)) :
    Drift m (Iio c) l (fun i => (t i)⁻¹ • (X i - V' i)) 0 := by
  intro z hz
  obtain ⟨a, ha⟩ := exists_lt (min b (z 0))
  obtain ⟨p, hp, hpc⟩ := exists_between (max_lt h.order hz)
  have hab := (lt_min_iff.mp ha).1
  have hbp := (max_lt_iff.mp hp).1
  obtain ⟨τ, ht⟩ := nonempty_Ioo.mpr hab
  have ht' : τ ∈ Ioo a p := ⟨ht.1, ht.2.trans hbp⟩
  have hs : Ioo a p ⊆ Iio c := fun _ hx => hx.2.trans hpc
  obtain ⟨V₂, d, e⟩ := h.patch hm h10 hab hbp.le hpc
  refine (d.congr isOpen_Ioo ?_ (eqOn_refl ..)) z
    ⟨(lt_min_iff.mp ha).2, (max_lt_iff.mp hp).2⟩
  filter_upwards [e, hf, h.valid] with i e hX hv
  have vap := (hv.of_le (show m ≤ k by omega)).mono hs
  have eq := Carrier.unique vap (by omega) e.1 (hX.mono hs) isOpen_Ioo
    ordConnected_Ioo ht' (funext fun _ => e.2 ht) (funext fun x =>
      congrFun (grad_congr ((nhds_slab (z := tx τ x) isOpen_Ioo ht).mono
        fun _ hx => e.2 hx)) 0)
  intro y hy
  exact congrArg (fun x => (t i)⁻¹ • (x - V' i y)) (eq hy)

end

/-! ## Finite continuation -/

/-- Full reference play and convergence of the baseline through the long
window; plays converging on a shorter window. -/
structure Window (k : ℕ) (l : Filter ι) (b c : ℝ) (S : Speaker) (d : Delta)
    (A : ι → Speaker) (f : ι → Delta) : Prop where
  order : b < c
  ref : S.Valid k (Iio c)
  play : S.Plays k (Iio c) d
  valid : ∀ᶠ i in l, (A i).Valid k (Iio c)
  plays : ∀ᶠ i in l, (A i).Plays k (Iio b) (f i)
  conv : Converge k l A S (Iio c)
  hear : Hearken k (Iio b) l f d

variable {A : ι → Speaker} {f : ι → Delta}

namespace Window

theorem frozen_residual (h : Window k l b c S d A f) (hk : 2 ≤ k) :
    Drift (k-2) (Iio c) l (fun i => tympan.resid (A i).env (signal S d)) (-S.F) := by
  let V' := fun i => ({ A i with u := (S.plus d).u } : Speaker)
  have hc := h.play.carrier h.ref
  have hm : Converge k l V' (S.plus d) (Iio c) :=
    ⟨fun z hz => (hc.cd z hz).tendsCAt, h.conv.p⟩
  have hd : Drift (k-2) (Iio c) l (fun i => -(V' i).F) (-(S.plus d).F) :=
    fun _ hz => (hm.F (by omega) hz (h.play.good _ hz)).neg
  refine hd.congr isOpen_Iio (.of_forall fun i z hz => ?_)
    (fun z hz => congrArg Neg.neg (h.play.eqn z hz))
  exact (rem_F (S := V' i) (h.play.good z hz)).symm

theorem trial (h : Window k l b c S d A f) (hk : 2 ≤ k) :
    Trial k l b c S (signal S d) A (fun i => signal (A i) (f i))
      (fun _ => signal S d) (fun _ => 1) := by
  have hc := h.play.carrier h.ref
  have hs := Iio_subset_Iio h.order.le
  have hd : Drift k (Iio c) l (fun _ => signal S d) (signal S d) := Drift.const hc.cd
  refine ⟨h.order, ⟨1, .of_forall fun _ => ⟨one_ne_zero, abs_one.le⟩⟩,
    h.conv, h.valid, hc, ?_, hd, .of_forall fun _ => ⟨hc.per,
      fun z hz => (hc.cd2 hk z hz).differentiableAt (by decide)⟩, ?_, ?_⟩
  · filter_upwards [h.valid, h.plays] with i hv hg
    exact hg.carrier (hv.mono hs)
  · have hf : Drift (k-2) (Iio c) l (fun i => -(A i).F) (-S.F) :=
      fun z hz => (h.conv.F (by omega) hz (h.ref.good z hz)).neg
    simp only [inv_one, one_smul]
    exact hf.sub_same (h.frozen_residual hk)
  · simp only [inv_one, one_smul]
    exact ((h.conv.mono hs).signal.mpr h.hear).sub_same (hd.mono hs)

variable [WaveSmoothAPI] [FinitePropagation]

/-- Local existence around the reference. -/
theorem extendsTo [PanelAPI] (h : Window k l b c S d A f)
    (hm : m+12 ≤ k) (h10 : 10 ≤ m) {p : ℝ} (hbp : b ≤ p) (hpc : p < c) :
    ∀ᶠ i in l, ∃ g, (A i).Plays m (Iio p) g ∧ EqOn g (f i) (Iio b) := by
  obtain ⟨a, ha⟩ := exists_lt b
  obtain ⟨_, -, e⟩ := (h.trial (by omega)).patch hm h10 ha hbp hpc
  filter_upwards [e, h.valid, h.plays] with i e hv hg
  have hmk : m ≤ k := by omega
  exact glue ((hv.of_le hmk).mono (Iio_subset_Iio hpc.le)) (by omega) ha hbp
    (hg.of_le hmk) e.1 e.2

/-- Convergence for existing continuations. -/
theorem far (h : Window k l b c S d A f)
    (hm : m+12 ≤ k) (h10 : 10 ≤ m)
    (hf : ∀ᶠ i in l, (A i).Plays m (Iio c) (f i)) :
    Hearken m (Iio c) l f d := by
  have hmk : m ≤ k := by omega
  have ht := h.trial (by omega)
  have hp := ht.far hm h10 (by
    filter_upwards [hf, h.valid] with i hp hv
    exact hp.carrier (hv.of_le hmk))
  simp only [inv_one, one_smul] at hp
  exact (h.conv.of_le hmk).signal.mp (Drift.of_sub hp (ht.candidate.of_le hmk))

end Window

theorem Plays.congr (hv : S.Valid k T) (h : S.Plays k T d)
    (ho : IsOpen T) (he : EqOn d e T) :
    S.Plays k T e := by
  apply ((h.carrier hv).congr ho ((signal_eq S).mpr he)).plays hv
  intro t ht
  rw [← he ht]
  exact h.supp _ ht

theorem Window.congr (h : Window k l b c S d A f) {g : ι → Delta}
    (he : ∀ᶠ i in l, EqOn (f i) (g i) (Iio b)) :
    Window k l b c S d A g := by
  refine ⟨h.order, h.ref, h.play, h.valid, ?_, h.conv,
    h.hear.congr isOpen_Iio he (eqOn_refl ..)⟩
  filter_upwards [h.valid, h.plays, he] with i hv hp e
  exact hp.congr (hv.mono (Iio_subset_Iio h.order.le)) isOpen_Iio e

end

/-!
# Price and gain

Tools for the response and probe constructions. Weighted bounds,
shifts between the terminal window and the laboratory frame;
compactness.
-/

open _root_.Set _root_.Filter EAlg Micro Ha WJ
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Ground Snout

variable {k l n : ℕ} {a b c A B C P β : ℝ}
variable {T U : Set ℝ} {z : V 4}
variable {w : ℤ → ℝ} {ι : Type} {L : Filter ι} {S : Speaker}

/-- The ancient window with a little room beyond the reading seam. -/
abbrev slot (a : ℝ) := Iio (a + 2)

theorem slot_sub {x : ℝ} : x - a ∈ arena ↔ x ∈ slot a := by
  change x - a < 2 ↔ x < a + 2
  rw [sub_lt_iff_lt_add', add_comm]

theorem slot_add (a : ℝ) : MapsTo (· + a) arena (slot a) := by
  intro x hx
  rw [← slot_sub, add_sub_cancel_right]
  exact hx

theorem slot_back (a : ℝ) : MapsTo (· + -a) (slot a) arena :=
  fun _ hx => slot_sub.mpr hx

theorem slot_mem (a : ℝ) : a ∈ slot a := lt_add_of_pos_right a (show (0:ℝ) < 2 by norm_num)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u v : Ground E}

/-- Laboratory-frame price. -/
structure Cost (k : ℕ) (a P : ℝ) (w : ℤ → ℝ) (u : Ground E) (A : ℝ) : Prop where
  cap : ∀ z : V 4, z 0 ∈ slot a → jnorm k u.uncurry z ≤ A
  slabs : ∀ i < 0, ∀ z : V 4, z 0 - a ∈ slab P i → jnorm k u.uncurry z ≤ A * w i

theorem jnorm_advance (k : ℕ) (u : Ground E) (a : ℝ) (z : V 4) :
    jnorm k (u.advance a).uncurry z = jnorm k u.uncurry (z + tx a 0) := by
  rw [advance_uncurry, jnorm_comp_add_right]

theorem Cost.price (h : Cost k a P w u A) : Price k P w (u.advance a) A := by
  constructor
  · intro z hz
    rw [jnorm_advance]
    exact h.cap _ (slot_add a hz)
  · intro i hi z hz
    rw [jnorm_advance]
    exact h.slabs i hi _ (by simpa)

theorem Cost.of_price (h : Price k P w (u.advance a) A) : Cost k a P w u A := by
  constructor
  · intro z hz
    have e := h.global (z - tx a 0) (slot_sub.mpr hz)
    rwa [jnorm_advance, sub_add_cancel] at e
  · intro i hi z hz
    have e := h.slabs i hi (z - tx a 0) hz
    rwa [jnorm_advance, sub_add_cancel] at e

namespace Cost

theorem weaken (h : Cost k a P w u A) (hw : Weight w) (he : A ≤ B) : Cost k a P w u B :=
  of_price (h.price.mono_price hw he)

theorem of_le (h : Cost k a P w u A) (he : l ≤ k) : Cost l a P w u A :=
  of_price (h.price.of_le he)

theorem eval (h : Cost k a P w u A) (hz : z 0 ∈ slot a) :
    ‖u.uncurry z‖ ≤ A := by
  rw [← jnorm_zero]
  exact (h.of_le k.zero_le).cap z hz

theorem nonneg (h : Cost k a P w u A) : 0 ≤ A := h.price.nonneg

theorem zero : Cost k a P w (0 : Ground E) 0 := of_price Price.zero

theorem zero_eq (h : Cost k a P w u 0) : EqOn u 0 (slot a) := by
  intro t ht
  funext x
  have he := h.eval (z := tx t x) ht
  rw [uncurry_tx] at he
  exact norm_le_zero_iff.mp he

theorem congr (h : Cost k a P w u A) (hp : 0 < P) (he : EqOn u v (slot a)) :
    Cost k a P w v A := by
  have e (z : V 4) (hz : z 0 ∈ slot a) : jnorm k v.uncurry z = jnorm k u.uncurry z :=
    jnorm_congr ((nhds_slab isOpen_Iio hz).mono fun _ hx => congrFun (he hx).symm _)
  refine ⟨fun z hz => (e z hz).le.trans (h.cap _ hz), fun i hi z hz => ?_⟩
  rw [e z (slot_sub.mp (slab_arena hp hi hz))]
  exact h.slabs i hi z hz

theorem smul (h : Cost k a P w u A) (hc : u.Class k (slot a))
    (hp : 0 < P) (d : ℝ) : Cost k a P w (d • u) (‖d‖ * A) :=
  of_price (h.price.smul (hc.advance (slot_add _)) hp d)

end Cost

theorem seam (hp : 0 < P) : Tendsto (fun j : ℤ => (j:ℝ) * P) atBot atBot := by
  apply Tendsto.atBot_mul_const hp
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [eventually_le_atBot ⌊b⌋] with j hj
  exact (Int.cast_le.mpr hj).trans (Int.floor_le _)

variable {f : ι → Ground E}

theorem Fade.singleton (h : Fade k β f) (i : ι) : Fade k β (fun _ : Unit => f i) :=
  let ⟨_, _, g⟩ := h
  ⟨_, _, fun _ => g i⟩

abbrev pulse (P β : ℝ) (i : ℤ) := Real.exp (β * (i * P))

theorem Fade.small (h : Fade k β f) (hp : 0 < P) (hb : 0 < β) (ha : 0 < A) :
    ∀ᶠ a in atBot, ∀ i, Cost k a P (pulse P β) (f i) A := by
  obtain ⟨s, c, hc⟩ := h
  have ht : Tendsto (fun x => c * Real.exp (β * x)) atBot (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot hb)).const_mul c)
  obtain ⟨t, hg⟩ := eventually_atBot.mp (ht.eventually (gt_mem_nhds ha))
  filter_upwards [eventually_le_atBot (s-2), eventually_le_atBot (t-2),
    eventually_le_atBot (t-P)] with a hs ht ht' i
  have hs' (z : V 4) (hz : z 0 ∈ slot a) : z 0 ≤ s :=
    (le_of_lt hz).trans (le_sub_iff_add_le.mp hs)
  refine ⟨fun z hz => (hc i z (hs' z hz)).trans
    (le_of_lt (hg _ ((le_of_lt hz).trans (le_sub_iff_add_le.mp ht)))), ?_⟩
  intro j hj z hz
  refine (hc i z (hs' z (slot_sub.mp (slab_arena hp hj hz)))).trans ?_
  have hright := hz.2
  push_cast at hright
  have hz' : z 0 - j * P ≤ t := by linarith only [hright, ht']
  have he := mul_le_mul_of_nonneg_right (le_of_lt (hg _ hz'))
    (Real.exp_nonneg (β * (j * P)))
  rwa [mul_assoc, ← Real.exp_add, ← mul_add, sub_add_cancel] at he

theorem Cost.tail {j : ℤ} (h : Cost k a P w u A) (hp : 0 < P) (hb : 0 ≤ β)
    (hc : 0 ≤ C) (hw : ∀ i < 0, i ≤ j → w i ≤ C * pulse P β i)
    (hz : z 0 ≤ min a (j * P + a)) :
    jnorm k u.uncurry z ≤ (A * C * Real.exp (-(β * a))) * Real.exp (β * z 0) := by
  obtain ⟨hz, hz'⟩ := le_min_iff.mp hz
  obtain ⟨i, hi, hz⟩ := exists_slab hp (sub_nonpos.mpr hz)
  have hij : (i:ℝ) ≤ j := le_of_mul_le_mul_right (hz.1.trans (sub_le_iff_le_add.mpr hz')) hp
  rw [mul_assoc (A * C), ← Real.exp_add, neg_add_eq_sub, ← mul_sub, mul_assoc]
  refine (h.slabs i hi z hz).trans (mul_le_mul_of_nonneg_left
    ((hw i hi (Int.cast_le.mp hij)).trans ?_) h.nonneg)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.1 hb)) hc

theorem Fade.of_cost (hp : 0 < P) (hb : 0 ≤ β) (hc : 0 ≤ C)
    (hw : ∀ᶠ i in atBot, w i ≤ C * pulse P β i)
    (h : ∀ i, Cost k a P w (f i) A) : Fade k β f :=
  let ⟨_, hw⟩ := eventually_atBot.mp hw
  ⟨_, _, fun i _ hz => (h i).tail hp hb hc (fun j _ => hw j) hz⟩

/-! ## Toward the past

The moving-window convergence required in the application.
No lower estimate on the weights is needed.
-/

theorem past_time {t : ι → ℝ} (ht : Tendsto t L atBot) (z : V 4) :
    Tendsto (fun y : ι × V 4 => y.2 0 + t y.1) (L ×ˢ 𝓝 z) atBot :=
  (((continuous_apply _).tendsto z).comp tendsto_snd).add_atBot (ht.comp tendsto_fst)

theorem moving {t : ι → ℝ} {w' : ι → ℤ → ℝ} (hp : 0 < P) (hb : 0 < β)
    (hw : ∀ i j, j ≤ 0 → w' i j ≤ pulse P β j)
    (hf : ∀ᶠ i in L, (f i).Class k (slot a) ∧ Cost k a P (w' i) (f i) A)
    (ht : Tendsto t L atBot) :
    Hearken k univ L (fun i => (f i).advance (t i)) 0 := by
  intro z _
  have ht' := past_time ht z
  apply TendsCAt.of_tendsto_jnorm
  · filter_upwards [tendsto_fst.eventually hf,
      ht'.eventually (eventually_lt_atBot (a+2))] with y h hy
    rw [advance_uncurry]
    exact (h.1.at (z := y.2 + tx _ _) hy).comp (f := fun x => x + tx (t y.1) 0) _
      (contDiffAt_id.add contDiffAt_const)
  · have he : Tendsto (fun y : ι × V 4 =>
        A * 1 * Real.exp (-(β*a)) * Real.exp (β * (y.2 0 + t y.1))) (L ×ˢ 𝓝 z) (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (ht'.const_mul_atBot hb)).const_mul
        (A * 1 * Real.exp (-(β*a)))
    refine squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) ?_ he
    filter_upwards [tendsto_fst.eventually hf, ht'.eventually (eventually_le_atBot a)]
      with y h hy
    rw [jnorm_advance]
    apply h.2.tail (j := 0) hp hb.le zero_le_one (by simpa using fun i (_:i<0) hi => hw _ i hi)
    simpa using hy

/-! ## Continuity tools -/

namespace Hearken

theorem cd (h : Hearken k T L f u) : u.Class k T :=
  fun _ ht _ => (h _ ht).contDiffAt

theorem eval (h : Hearken k T L f u) (hz : z 0 ∈ T) :
    Tendsto (fun i => (f i).uncurry z) L (𝓝 (u.uncurry z)) :=
  (h z hz).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)

theorem value (h : Hearken k T L f u) {t : ℝ} (ht : t ∈ T) (x : V 3) :
    Tendsto (fun i => f i t x) L (𝓝 (u t x)) := by
  simpa only [uncurry_tx] using h.eval (z := tx t x) ht

variable {g : ι → Ground E}

theorem add (h : Hearken k T L f u) (hg : Hearken k T L g v) :
    Hearken k T L (fun i => f i + g i) (u + v) :=
  h.drift.add hg.drift

theorem sub (h : Hearken k T L f u) (hg : Hearken k T L g v) :
    Hearken k T L (fun i => f i - g i) (u - v) :=
  h.drift.sub hg.drift

theorem sub_same (h : Hearken k T L f u) (hg : Hearken k T L g u) :
    Hearken k T L (fun i => f i - g i) 0 :=
  h.drift.sub_same hg.drift

theorem of_sub (h : Hearken k T L (fun i => f i - g i) 0) (hg : Hearken k T L g u) :
    Hearken k T L f u :=
  Drift.of_sub h.drift hg.drift

theorem smul (h : Hearken k T L f u) {d : ι → ℝ} (hd : Tendsto d L (𝓝 c)) :
    Hearken k T L (fun i => d i • f i) (c • u) :=
  fun z hz => (tendsCAt_const hd).smul (h z hz)

theorem congr_rhs (h : Hearken k T L f u) (ho : IsOpen T) (he : EqOn u v T) :
    Hearken k T L f v :=
  h.congr ho (.of_forall fun _ _ _ => rfl) he

theorem congr_lhs (h : Hearken k T L f u) (ho : IsOpen T)
    (he : ∀ᶠ i in L, EqOn (f i) (g i) T) :
    Hearken k T L g u :=
  h.congr ho he (fun _ _ => rfl)

theorem mono_left (h : Hearken k T L f u) {M : Filter ι} (he : M ≤ L) :
    Hearken k T M f u :=
  h.reindex (tendsto_id.mono_left he)

theorem unique [L.NeBot] (h : Hearken k T L f u) (hg : Hearken l T L f v) :
    EqOn u v T :=
  fun _ ht => funext fun x => tendsto_nhds_unique (h.value ht x) (hg.value ht x)

theorem of_bound {b : ι → ℝ} (hb : Tendsto b L (𝓝 0)) (ho : IsOpen T)
    (hf : ∀ᶠ i in L, (f i).Class k T ∧
      ∀ z : V 4, z 0 ∈ T → jnorm k (f i).uncurry z ≤ b i) :
    Hearken k T L f 0 := by
  intro z hz
  have he := hf.prod_mk (nhds_slab ho hz)
  apply TendsCAt.of_tendsto_jnorm
  · exact he.mono fun _ h => h.1.1.at h.2
  · exact squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..)
      (he.mono fun _ h => h.1.2 _ h.2) (hb.comp tendsto_fst)

theorem of_ultrafilter [L.NeBot]
    (h : ∀ p : Ultrafilter ι, (p:Filter ι) ≤ L → Hearken k T p f u) :
    Hearken k T L f u :=
  fun z hz => TendsCAt.of_ultrafilter fun p hp => h p hp z hz

theorem local_ascoli [FiniteDimensional ℝ E] {p : Ultrafilter ι}
    (hf : ∀ z : V 4, z 0 ∈ T → ∃ B : ℝ,
      ∀ᶠ y in (p:Filter ι) ×ˢ 𝓝 z,
        ContDiffAt ℝ (k+1 : ℕ) (f y.1).uncurry y.2 ∧ jnorm (k+1) (f y.1).uncurry y.2 ≤ B) :
    ∃ u, Hearken k T p f u := by
  let g (z : V 4) := (p:Filter ι).limUnder fun i => (f i).uncurry z
  refine ⟨Ground.curry g, fun z hz => ?_⟩
  rw [uncurry_curry]
  obtain ⟨B,h⟩ := hf z hz
  apply TendsCAt.ascoli (B := B)
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem ascoli [FiniteDimensional ℝ E] {p : Ultrafilter ι}
    (ho : IsOpen T)
    (hf : ∀ᶠ i in (p:Filter ι), (f i).Class (k+1) T ∧
      ∀ z : V 4, z 0 ∈ T → jnorm (k+1) (f i).uncurry z ≤ A) :
    ∃ u, Hearken k T p f u := by
  refine local_ascoli fun z hz => ⟨A, ?_⟩
  filter_upwards [hf.prod_mk (nhds_slab ho hz)] with y h
  exact ⟨h.1.1.at h.2, h.1.2 _ h.2⟩

variable [L.NeBot]

theorem per (h : Hearken k T L f u) (hp : ∀ᶠ i in L, (f i).Per T) : u.Per T :=
  fun _ ht x j => tendsto_nhds_unique_of_eventuallyEq (h.value ht _) (h.value ht _)
    (hp.mono fun _ g => g _ ht x j)

theorem supported (h : Hearken k T L f u) (hs : ∀ᶠ i in L, Supported T (f i)) :
    Supported T u :=
  fun _ ht x hx => tendsto_nhds_unique_of_eventuallyEq (h.value ht _) tendsto_const_nhds
    (hs.mono fun _ g => g _ ht x hx)

theorem cost {w' : ι → ℤ → ℝ} (h : Hearken k (slot a) L f u) (hp : 0 < P)
    (hf : ∀ᶠ i in L, Cost k a P (w' i) (f i) A)
    (hw : ∀ j, Tendsto (fun i => w' i j) L (𝓝 (w j))) :
    Cost k a P w u A := by
  have hj (z) (hz : z 0 ∈ slot a) :
      Tendsto (fun i => jnorm k (f i).uncurry z) L (𝓝 (jnorm k u.uncurry z)) :=
    by
      have hg := (h z hz).tendsto_jnorm (k := k) le_rfl
      have hu : Tendsto (fun i => (i,z)) L (L ×ˢ 𝓝 z) := tendsto_id.prodMk tendsto_const_nhds
      have ht := hg.comp hu
      exact ht
  exact ⟨fun z hz => le_of_tendsto (hj z hz) (hf.mono fun _ g => g.cap z hz),
    fun j hneg z hz => le_of_tendsto_of_tendsto
      (hj z (slot_sub.mp (slab_arena hp hneg hz))) ((hw j).const_mul A)
      (hf.mono fun _ g => g.slabs j hneg z hz)⟩

end Hearken
end

/-! ## Readings -/

variable {d e : Delta} {f : ι → Delta}
variable {F : Submodule ℝ (Phase (Ten ℝ))} {m : Cold.Mic F n}

theorem dt_eq_pd {x : V 3} (h : ContDiffAt ℝ 1 d.uncurry (tx a x)) :
    d.dt a x = pd 0 d.uncurry (tx a x) := by
  have hp := hasDerivAt_tx_left (h.differentiableAt (by decide))
  simp only [uncurry_tx] at hp
  exact hp.deriv

theorem Hearken.velocity (h : Hearken k T L f d) (hk : 1 ≤ k) (ht : a ∈ T) (x : V 3) :
    Tendsto (fun i => (f i).dt a x) L (𝓝 (d.dt a x)) := by
  have hm := h.of_le hk (tx a x) ht
  rw [dt_eq_pd hm.contDiffAt]
  have hp := tends_pd hm (r := 0) le_rfl 0
  have hi : Tendsto (fun i => (i, tx a x)) L (L ×ˢ 𝓝 (tx a x)) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine (hp.tendsto.comp hi).congr' ?_
  filter_upwards [hi.eventually (hm.eventually_contDiffAt le_rfl (by decide))]
    with i hi using (dt_eq_pd hi).symm

theorem Hearken.hear (h : Hearken k T L f d) (hk : 1 ≤ k) (m : Cold.Mic F n) (ht : a ∈ T) :
    Tendsto (fun i => hear m a (f i)) L (𝓝 (hear m a d)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  obtain ⟨b, x, l, e⟩ := m.point j
  simp only [Speaker.hear, e]
  cases b
  · exact tendsto_pi_nhds.mp (h.velocity hk ht x) l
  · exact tendsto_pi_nhds.mp (h.value ht x) l

theorem Cost.norm_hear (h : Cost k a P w d A) (hk : 1 ≤ k) (hc : d.Class k (slot a))
    (m : Cold.Mic F n) : ‖hear m a d‖ ≤ A := by
  refine (pi_norm_le_iff_of_nonneg h.nonneg).mpr fun j => ?_
  obtain ⟨b, x, l, e⟩ := m.point j
  rw [hear, e]
  refine (norm_le_pi_norm _ l).trans ?_
  have hz : tx a x 0 ∈ slot a := slot_mem a
  cases b
  · change ‖d.dt a x‖ ≤ _
    rw [dt_eq_pd ((hc.of_le hk).at hz), pd]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [Pi.norm_single, norm_one, mul_one]
    exact (fderiv_le_jnorm hk).trans (h.cap _ hz)
  · change ‖d a x‖ ≤ _
    rw [← uncurry_tx d]
    exact h.eval hz

/-! ## Snout in laboratory frame -/

/-- Press and parameters. -/
structure Booth (k : ℕ) (a P : ℝ) (S : Speaker) (w : ℤ → ℝ) (m : Cold.Mic F n)
    (R C : ℝ) : Prop where
  period : 0 < P
  weight : Weight w
  radius : 0 < R
  cost : 0 < C
  level : 600000 ≤ k
  valid : S.Valid k (slot a)
  press : Press k P (S.advance a) w m.read R C

/-- Within the booth. -/
structure PlaysAt (k : ℕ) (a P : ℝ) (S : Speaker) (w : ℤ → ℝ) (d : Delta) (R : ℝ) :
    Prop where
  plays : S.Plays k (slot a) d
  cost : Cost k a P w d R

variable {R : ℝ}

theorem PlaysAt.weaken (h : PlaysAt k a P S w d A) (hl : l ≤ k) (hw : Weight w) (hab : A ≤ B) :
    PlaysAt l a P S w d B :=
  ⟨h.plays.of_le hl, (h.cost.of_le hl).weaken hw hab⟩

namespace Booth

variable (h : Booth k a P S w m R C)
include h

theorem solve (y : V n) (hy : ‖y‖ ≤ R) :
    ∃ d, PlaysAt (k-100) a P S w d (C * ‖y‖) ∧ hear m a d = y := by
  obtain ⟨d, hd, he, hp⟩ := h.press.solve y hy
  have eq : (d.advance (-a)).advance a = d := by
    rw [Ground.advance_advance, add_neg_cancel, advance_zero_time]
  refine ⟨_, ⟨?_, Cost.of_price (eq.symm ▸ hp)⟩, ?_⟩
  · simpa only [advance_advance, neg_add_cancel, advance_zero] using hd.advance (slot_back a)
  · rwa [← hear_shift, eq]

theorem estimate (hd : PlaysAt k a P S w d R) (he : PlaysAt k a P S w e R) :
    Cost (k-100) a P w (d-e) (C * ‖hear m a d - hear m a e‖) := by
  have h1 : 1 ≤ k := le_trans (by decide) h.level
  rw [← hear_sub m (hd.plays.cd.of_le h1) (he.plays.cd.of_le h1) (slot_mem a), ← hear_shift]
  exact Cost.of_price (h.press.estimate (hd.plays.advance (slot_add _))
    (he.plays.advance (slot_add _)) hd.cost.price he.cost.price)

theorem unique (hd : PlaysAt k a P S w d R) (he : PlaysAt k a P S w e R)
    (eq : hear m a d = hear m a e) :
    EqOn d e (slot a) := by
  have hp := h.estimate hd he
  rw [eq, sub_self, norm_zero, mul_zero] at hp
  exact fun _ ht => sub_eq_zero.mp (hp.zero_eq ht)

theorem zero (hd : PlaysAt k a P S w d R) (eq : hear m a d = 0) :
    EqOn d 0 (slot a) :=
  h.unique hd ⟨plays_zero h.valid, Cost.zero.weaken h.weight h.radius.le⟩
    (eq.trans (hear_zero m a).symm)

theorem silent (hd : PlaysAt k a P S w d R)
    {u : Ground (Ix → ℝ)} (hc : u.Class 100 (slot a))
    (hp : u.Per (slot a)) (hs : Supported (slot a) u) (hu : Cost 100 a P w u A)
    (he : ∀ z : V 4, z 0 ∈ slot a →
      (Reduced.cw ((S.plus d).state z)).resid (WJ.j2 u.uncurry z) = 0) :
    EqOn u 0 (slot a) := by
  have hv := h.press.silent (hd.plays.advance (slot_add _)) hd.cost.price
    (hc.advance (slot_add _)) (fun _ ht => hp _ (slot_add _ ht)) (hs.advance (slot_add _))
    hu.price (by
      intro z hz
      rw [cb_lc, Function.comp_apply, ← plus_advance, advance_state,
        advance_uncurry, j2_shift]
      exact he _ (slot_add _ hz))
  intro t ht
  have eq : u (t-a+a) = 0 := hv (slot_sub.mpr ht)
  rwa [sub_add_cancel] at eq

theorem weaken {R' C' : ℝ} (hr : 0 < R') (hr' : R' ≤ R) (hc : C ≤ C') :
    Booth k a P S w m R' C' :=
  { h with radius := hr, cost := h.cost.trans_le hc, press := h.press.weaken h.weight hr' hc }

end Booth

theorem slot_eventually (hp : 0 < P) (c : ℝ) :
    ∀ᶠ j : ℤ in atBot, slot (j*P) ⊆ Iio c :=
  ((seam hp).eventually (eventually_le_atBot (c-2))).mono
    fun _ hj => Iio_subset_Iio (le_sub_iff_add_le.mp hj)

variable {W : Speaker} {H : ℕ}

theorem Station.P_pos (h : W.Station k P β) : 0 < P :=
  zero_lt_one.trans_le h.period_ge

theorem booth_still [PreparedAPI] (hw : W.Station H P β)
    (m : Cold.Mic (W.Fast P β) n) (hr : W.rank P β = n)
    (hs : S.Baseline H c) (ha : S.Asym H P W)
    (hk : 600000 ≤ k) (hk' : k ≤ H) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ᶠ j : ℤ in atBot,
      Booth k (j*P) P S (pulse P β) m R C := by
  obtain ⟨R,C,hR,hC,h⟩ := PreparedAPI.still m hw hs ha hr hk hk'
  refine ⟨_, _, hR, hC, ?_⟩
  filter_upwards [slot_eventually hw.P_pos c, h] with j hj hp
  exact ⟨hw.P_pos, weight_constant hw.P_pos.le hw.pos.le,
    hR, hC, hk, (hs.valid.of_le hk').mono hj, hp⟩

theorem booth_swap [PreparedAPI]
    {W : unitInterval → Speaker} {β : unitInterval → ℝ}
    {A : ℕ → Speaker} {σ : ℕ → ℤ → unitInterval}
    (hw : Score H P W β) (hs : Swap H P c W S A σ)
    (m : Cold.Mic ((W 0).Fast P (β 0)) n) (hr : (W 0).rank P (β 0) = n)
    (hk : 600000 ≤ k) (hk' : k ≤ H) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ᶠ j : ℤ in atBot, ∀ᶠ i in atTop,
      Booth k (j*P) P (A i) (meter P β σ i j) m R C := by
  obtain ⟨R, C, hR, hC, h⟩ := PreparedAPI.prepare m hw hs hr hk hk'
  refine ⟨_, _, hR, hC, ?_⟩
  have hp := (hw.station 0).P_pos
  filter_upwards [slot_eventually hp c, h] with j hj hi
  exact hi.mono fun i g => ⟨hp, weight_meter _ _ _ hw, hR, hC, hk,
    ((hs.new i).valid.of_le hk').mono hj, g⟩

/-! ## Tail verification and normalized translates -/

theorem in_compact {X : Type} [TopologicalSpace X] {p : Ultrafilter ι} {g : ι → X}
    {K : Set X} (hc : IsCompact K) (h : Tendsto g p (𝓟 K)) :
    ∃ x ∈ K, Tendsto g p (𝓝 x) :=
  isCompact_iff_ultrafilter_le_nhds.mp hc (p.map g) h

theorem on_product {X : Type} [TopologicalSpace X] {K : Set X}
    (hc : IsCompact K) (q : ι → X → Prop)
    (h : ∀ {κ : Type} (p : Ultrafilter κ) (g : κ → ι) (x : κ → X),
      Tendsto g p L → ∀ y ∈ K, Tendsto x p (𝓝 y) →
      ∀ᶠ i in (p : Filter κ), q (g i) (x i)) :
    ∀ᶠ i in L, ∀ x ∈ K, q i x := by
  suffices ∀ᶠ i in L ×ˢ 𝓟 K, q i.1 i.2 from eventually_prod_principal_iff.mp this
  apply mem_iff_ultrafilter.mpr
  intro p hp
  obtain ⟨x, hx, ht⟩ := in_compact hc (tendsto_snd.mono_left hp)
  exact h p Prod.fst Prod.snd (tendsto_fst.mono_left hp) x hx ht

@[expose] def box (a b : ℝ) : Set (V 4) := (txCLE 3) '' (Icc a b ×ˢ cube)

theorem compact_box : IsCompact (box a b) :=
  (isCompact_Icc.prod (isCompact_closedBall ..)).image (txCLE 3).continuous

theorem mem_box : z ∈ box a b ↔ z 0 ∈ Icc a b ∧ sp z ∈ cube :=
  ⟨by rintro ⟨⟨t,x⟩,ht,rfl⟩; simpa only [txCLE_apply, tx_zero, sp_tx, mem_prod] using ht,
   fun h => ⟨(_, _), h, tx_sp _⟩⟩

theorem grid_copy (z : V 4) : ∃ m, sp (z + tx 0 (grid m)) ∈ cube := by
  obtain ⟨m, hm⟩ := exists_grid_cube (sp z)
  refine ⟨m, ?_⟩
  rwa [sp_add_tx]

/-- Certify an estimate uniformly in the remote past by compactness
modulo echo translations and grid copies. -/
theorem tail_test (hp : 0 < P) (q : ι → V 4 → Prop)
    (copy : ∀ i (z : V 4), z 0 < c → ∀ m, q i (z + tx 0 (grid m)) → q i z)
    (test : ∀ {κ : Type} (p : Ultrafilter κ) (g : κ → ι) (j : κ → ℤ) (z : κ → V 4) x,
      Tendsto g p L → Tendsto j p atBot → Tendsto z p (𝓝 x) →
      ∀ᶠ i in (p : Filter κ), q (g i) (z i + tx (j i * P) 0)) :
    ∃ a, ∀ᶠ i in L, ∀ z : V 4, z 0 ≤ a → q i z := by
  have he : ∀ᶠ i in L ×ˢ (atBot : Filter ℤ),
      ∀ z ∈ box 0 P, q i.1 (z + tx (i.2 * P) 0) :=
    on_product compact_box _ (fun p _ z h x _ hz => test p _ _ z x h.fst h.snd hz)
  obtain ⟨_, ha, _, hb, h⟩ := eventually_prod_iff.mp he
  obtain ⟨j₀, hj⟩ := eventually_atBot.mp hb
  refine ⟨min 0 (min (c-1) (j₀*P)), ha.mono ?_⟩
  intro i hi z hz
  simp only [le_min_iff] at hz
  obtain ⟨m, hm⟩ := grid_copy z
  obtain ⟨j, _, hz'⟩ := exists_slab hp hz.1
  have hj' : j ≤ j₀ := Int.cast_le.mp (le_of_mul_le_mul_right (hz'.1.trans hz.2.2) hp)
  refine copy i z (lt_of_le_of_lt hz.2.1 (sub_lt_self _ one_pos)) m ?_
  rw [← sub_add_cancel (z + tx 0 _) (tx (j*P) 0)]
  refine h hi (hj _ hj') _ (mem_box.mpr ⟨?_,?_⟩)
  · simp only [Pi.sub_apply, Pi.add_apply, tx_zero, add_zero]
    have e := hz'.2
    push_cast at e
    exact ⟨sub_nonneg.mpr hz'.1, by linarith only [e]⟩
  · rw [sub_eq_add_neg, ← tx_neg, sp_add_tx, neg_zero, add_zero]
    exact hm

theorem grid_eq {E : Type} {u : Ground E} (h : u.Per T) (hz : z 0 ∈ T) (m) :
    u.uncurry (z + tx 0 (grid m)) = u.uncurry z := by
  rw [uncurry, Pi.add_apply, tx_zero, add_zero, sp_add_tx]
  exact h _ hz _ m

/-- Uniform collar for the old baseline. -/
theorem Asym.collar (ha : S.Asym k P W) (hs : S.Baseline k c) (hw : W.Station k P β) :
    ∃ R > 0, ∀ᶠ j : ℤ in atBot,
      ∀ z : V 4, z 0 ∈ slot (j*P) → ∀ y, ‖y‖ ≤ R → Reduced.Good (S.u.uncurry z + y) := by
  let q (y) (z : V 4) := Reduced.Good (S.u.uncurry z + y)
  have he : ∃ a, ∀ᶠ y in 𝓝 0, ∀ z, z 0 ≤ a → q y z := by
    apply tail_test (c := c) hw.P_pos q
    · intro y z hz m
      unfold q
      rw [grid_eq hs.valid.per hz]
      exact id
    · intro κ p g j z x hg hj hz
      have ht : Tendsto (fun i => S.u.uncurry (z i + tx (j i * P) 0)) p (𝓝 (W.u.uncurry x)) := by
        have hu := ((Converge.u ha) x trivial).tendsto.comp (hj.prodMk hz)
        simpa only [Function.comp_def, advance_u, advance_uncurry] using hu
      have ht' := ht.add hg
      rw [add_zero] at ht'
      exact ht'.eventually (Reduced.isOpen_good.eventually_mem (hw.valid.good x trivial))
  obtain ⟨a, he⟩ := he
  obtain ⟨R, hR, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  exact ⟨R, hR, (slot_eventually hw.P_pos a).mono fun _ hj z hz y hy =>
    h (by simpa using hy) z (le_of_lt (hj hz))⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}

abbrev Faint (k : ℕ) (β : ℝ) (u : Ground E) := Fade k β (fun _ : Unit => u)

theorem faint_iff :
    Faint k β u ↔ ∃ a B : ℝ, ∀ z : V 4, z 0 ≤ a →
      jnorm k u.uncurry z ≤ B * Real.exp (β * z 0) :=
  ⟨fun ⟨a,b,h⟩ => ⟨a,b,h ()⟩, fun ⟨a,b,h⟩ => ⟨a,b,fun _ => h⟩⟩

/-- Translates normalized by the exponential. -/
@[expose] def rewind (u : Ground E) (P β : ℝ) (j : ℤ) :=
  (pulse P β j)⁻¹ • u.advance (j * P)

/-- Precompactness along ancient translates, after rescaling. -/
@[expose] def Warp (k : ℕ) (P β : ℝ) (u : Ground E) :=
  ∀ ⦃κ : Type⦄ (p : Ultrafilter κ) (j : κ → ℤ), Tendsto j p atBot →
    ∃ v, Hearken k univ p (fun i => rewind u P β (j i)) v

theorem rewind_jet (β B : ℝ) (j : ℤ) (hc : ContDiffAt ℝ k u.uncurry (z + tx (j * P) 0)) :
    ContDiffAt ℝ k (rewind u P β j).uncurry z ∧
    (jnorm k (rewind u P β j).uncurry z ≤ B * Real.exp (β * z 0) ↔
      jnorm k u.uncurry (z + tx (j * P) 0) ≤ B * Real.exp (β * (z 0 + j * P))) := by
  have hu : ContDiffAt ℝ k (u.advance (j * P)).uncurry z := by
    rw [advance_uncurry]
    exact hc.comp (f := fun z => z + tx _ _) z (contDiffAt_id.add contDiffAt_const)
  have hp : 0 < pulse P β j := Real.exp_pos _
  refine ⟨hu.const_smul _, ?_⟩
  rw [show (rewind u P β j).uncurry = (pulse P β j)⁻¹ • (u.advance (j*P)).uncurry from rfl,
    jnorm_const_smul _ hu, jnorm_advance, norm_inv, Real.norm_of_nonneg hp.le,
    inv_mul_le_iff₀ hp, mul_comm (pulse P β j), mul_assoc,
    mul_add, Real.exp_add]

theorem Faint.warp [FiniteDimensional ℝ E]
    (h : Faint (k+1) β u) (hc : u.Class (k+1) (Iio c)) (hp : 0 < P) :
    Warp k P β u := by
  obtain ⟨a,B,h⟩ := faint_iff.mp h
  intro κ p j hj
  refine Hearken.local_ascoli fun z _ => ?_
  let g (x : V 4) := B * Real.exp (β * x 0)
  have hg : Continuous g := continuous_const.mul (continuous_const.mul (continuous_apply 0)).rexp
  have ht := past_time ((seam hp).comp hj) z
  refine ⟨g z + 1, ?_⟩
  filter_upwards [ht.eventually (eventually_lt_atBot c), ht.eventually (eventually_le_atBot a),
    tendsto_snd.eventually ((hg.tendsto z).eventually (gt_mem_nhds (lt_add_one _)))]
    with y hc' ha hy
  obtain ⟨he, hw⟩ := rewind_jet (P := P) (z := y.2) β B (j y.1) (hc.at hc')
  exact ⟨he, (hw.mpr (h _ ha)).trans (le_of_lt hy)⟩

theorem grid_jet (h : u.Per T) (ho : IsOpen T) (hz : z 0 ∈ T) (m) (k : ℕ) :
    jnorm k u.uncurry (z + tx 0 (grid m)) = jnorm k u.uncurry z := by
  rw [← jnorm_comp_add_right]
  apply jnorm_congr
  filter_upwards [nhds_slab ho hz] with w hw using grid_eq h hw m

theorem Warp.faint (h : Warp k P β u)
    (hc : u.Class k (Iio c)) (hu : u.Per (Iio c)) (hp : 0 < P) :
    Faint k β u := by
  rw [faint_iff]
  let q (B : ℝ) (z : V 4) := jnorm k u.uncurry z ≤ B * Real.exp (β * z 0)
  suffices ∃ a, ∀ᶠ B in atTop, ∀ z, z 0 ≤ a → q B z by
    obtain ⟨a,h⟩ := this
    exact ⟨a,h.exists⟩
  apply tail_test (c := c) hp q
  · intro B z hz m
    unfold q
    rw [grid_jet hu isOpen_Iio hz, Pi.add_apply, tx_zero, add_zero]
    exact id
  · intro κ p B j z x hB hj hz
    obtain ⟨v, hv⟩ := h p j hj
    let b := jnorm k v.uncurry x
    have hjn := ((hv x trivial).tendsto_jnorm (k := k) le_rfl).comp
      (tendsto_id.prodMk hz)
    have hz0 := tendsto_pi_nhds.mp hz 0
    have hb := hB.atTop_mul_pos (Real.exp_pos _) (hz0.const_mul β).rexp
    filter_upwards [hjn.eventually (gt_mem_nhds (lt_add_one b)), hb.eventually_ge_atTop (b+1),
      (hz0.add_atBot ((seam hp).comp hj)).eventually (eventually_lt_atBot c)]
      with i hi hi' hc'
    exact (rewind_jet β (B i) (j i) (hc.at hc')).2.mp ((le_of_lt hi).trans hi')

theorem Faint.through (h : Faint k β u) (hc : u.Class k (Iio c)) (hu : u.Per (Iio c))
    (hb : b < c) :
    ∃ B, ∀ z : V 4, z 0 ≤ b → jnorm k u.uncurry z ≤ B * Real.exp (β * z 0) := by
  obtain ⟨a,B,h⟩ := faint_iff.mp h
  let g (z : V 4) := jnorm k u.uncurry z / Real.exp (β * z 0)
  have hg : ContinuousOn g (box a b) := by
    intro z hz
    have he := hc.at (z := z) ((mem_box.mp hz).1.2.trans_lt hb)
    exact (he.continuousAt_jnorm.div
      (continuousAt_const.mul (continuous_apply _).continuousAt).rexp
      (Real.exp_pos _).ne').continuousWithinAt
  obtain ⟨A,hA⟩ := (compact_box.image_of_continuousOn hg).bddAbove
  refine ⟨max A B, fun z hz => (div_le_iff₀ (Real.exp_pos _)).mp ?_⟩
  rcases le_total (z 0) a with hza | hza
  · exact le_max_of_le_right ((div_le_iff₀ (Real.exp_pos _)).mpr (h z hza))
  · obtain ⟨m, hm⟩ := grid_copy z
    have e : (z + tx 0 (grid m)) 0 = z 0 := add_zero _
    have h := hA (mem_image_of_mem g (mem_box.mpr ⟨e.symm ▸ And.intro hza hz, hm⟩))
    unfold g at h
    rw [grid_jet hu isOpen_Iio (hz.trans_lt hb), e] at h
    exact le_max_of_le_left h

theorem Faint.dies (h : Faint k β u) (hc : u.Class k (Iio c)) (hb : 0 < β) :
    Hearken k univ atBot u.advance 0 := by
  obtain ⟨a, ha, he⟩ := ((eventually_le_atBot (c-2)).and
    (Fade.small h zero_lt_one hb zero_lt_one)).exists
  have hd := hc.mono (Iio_subset_Iio (le_sub_iff_add_le.mp ha))
  exact moving zero_lt_one hb (fun _ _ _ => le_rfl)
    (.of_forall fun _ => ⟨hd, he ()⟩) tendsto_id

end

/-! ## Passing to limits -/

theorem value_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {f : ι → V 4 → E} {u : V 4 → E} (h : TendsCAt r L f u z) :
    Tendsto (fun i => f i z) L (𝓝 (u z)) :=
  h.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)

theorem Converge.plays [L.NeBot] {A : ι → Speaker}
    (h : Converge k L A S T) (hs : S.Valid k T) (hk : 2 ≤ k)
    (hd : Hearken k T L f d)
    (hg : ∀ z : V 4, z 0 ∈ T → Reduced.Good ((S.plus d).u.uncurry z))
    (hf : ∀ᶠ i in L, (A i).Plays k T (f i)) :
    S.Plays k T d := by
  refine ⟨hd.supported (hf.mono fun _ g => g.supp), hd.cd,
    hd.per (hf.mono fun _ g => g.per), hg, fun z hz => ?_⟩
  have ha := value_limit (h.F (r := 0) hk hz (hs.good z hz))
  have hb := value_limit ((h.plus hd).F (r := 0) hk hz (hg z hz))
  exact tendsto_nhds_unique_of_eventuallyEq hb ha (hf.mono fun _ g => g.eqn z hz)

theorem Asym.plus (h : S.Asym k P W) (hd : Faint k β d)
    (hc : d.Class k (Iio c)) (hp : 0 < P) (hb : 0 < β) :
    (S.plus d).Asym k P W := by
  have e := Converge.plus h ((hd.dies hc hb).reindex (seam hp))
  rw [plus_zero] at e
  exact e

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {ch : Chords X Y} {D : X → Delta} {Vv : Y → Delta}

theorem Disk.listen (h : S.Disk k c β D) (x : X) :
    Hearken k (Iio c) (𝓝 x) D (D x) :=
  h.cont x

theorem Album.listen (h : S.Album k c β ch D Vv) (y : Y) :
    Hearken k (Iio c) (𝓝 y) Vv (Vv y) :=
  h.cont y

theorem Album.notes (h : S.Album k c β ch D Vv) (hk : 1 ≤ k)
    (m : Cold.Mic F n) (ha : a < c) :
    Notes ch (fun x => hear m a (D x)) (fun y => hear m a (Vv y)) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun x => (h.disk.listen x).hear hk m ha),
    continuous_iff_continuousAt.mpr (fun y => (h.listen y).hear hk m ha), fun y => ?_⟩
  have hd (x : X) := (h.disk.listen x).cd.of_le hk
  rw [← hear_sub m (hd _) (hd _) ha, hear_congr m (h.slope y) isOpen_Iio ha,
    hear_smul m ((h.listen y).cd.of_le hk) _ ha]

/-! ## Secant compactness on finite windows

If strong norms blow up, divide by the size of a bad jet. These
normalized secants must vanish on an ancient window, hence, by
the finite WP theory at the normalized scale, throughout.
-/

@[expose] def wavelet (a : ℝ) (u v : Delta) : Delta := a⁻¹ • (v - u)

/-- Two families converging to the same play. -/
structure PairTest (k : ℕ) (L : Filter ι) (c : ℝ)
    (S : Speaker) (d : Delta) (A : ι → Speaker) (f g : ι → Delta) : Prop where
  ref : S.Valid k (Iio c)
  play : S.Plays k (Iio c) d
  plays : ∀ᶠ i in L, (A i).Valid k (Iio c) ∧
    (A i).Plays k (Iio c) (f i) ∧ (A i).Plays k (Iio c) (g i)
  conv : Converge k L A S (Iio c)
  left : Hearken k (Iio c) L f d
  right : Hearken k (Iio c) L g d

theorem wavelet_mul (x y : ℝ) (u v : Delta) :
    wavelet (x*y) u v = y⁻¹ • wavelet x u v := by rw [wavelet, mul_inv_rev, mul_smul]; rfl

theorem jet_smul (h : d.Class k T) (a : ℝ) (hz : z 0 ∈ T) :
    jnorm k (a • d).uncurry z = |a| * jnorm k d.uncurry z :=
  jnorm_const_smul a (h.at hz)

theorem Hearken.small {x : ι → V 4} (h : Hearken k T L f 0)
    (hx : Tendsto x L (𝓝 z)) (hz : z 0 ∈ T) :
    Tendsto (fun i => jnorm k (f i).uncurry (x i)) L (𝓝 0) := by
  have he := ((h z hz).tendsto_jnorm (k := k) le_rfl).comp (tendsto_id.prodMk hx)
  rw [← jnorm_zero_fun (k := k) (x := z) (F := Ten ℝ)]
  exact he

theorem scale_test (q : ι → ℝ)
    (test : ∀ M ≤ L, [M.NeBot] → ¬Tendsto q M atTop) :
    ∃ B, ∀ᶠ i in L, q i ≤ B := by
  by_contra! h
  have : (L ⊓ comap q atTop).NeBot := by
    refine inf_neBot_iff.mpr ?_
    rintro S hS U ⟨_,hA,ha⟩
    obtain ⟨b,hb⟩ := mem_atTop_sets.mp hA
    obtain ⟨i,hi,hs⟩ := ((h b).and_eventually hS).exists
    exact ⟨i,hs,ha (hb _ hi.le)⟩
  exact test _ inf_le_left (tendsto_iff_comap.mpr inf_le_right)

namespace PairTest

variable {A : ι → Speaker} {g : ι → Delta} {t : ι → ℝ}

theorem reindex (h : PairTest k L c S d A f g) {κ : Type} {M : Filter κ}
    {p : κ → ι} (hp : Tendsto p M L) :
    PairTest k M c S d (A ∘ p) (f ∘ p) (g ∘ p) :=
  ⟨h.ref, h.play, hp.eventually h.plays, h.conv.reindex hp,
   h.left.reindex hp, h.right.reindex hp⟩

variable [PDE.WaveSmoothAPI] [PDE.FinitePropagation]

theorem far (h : PairTest k L c S d A f g)
    (hl : l+12 ≤ k) (h10 : 10 ≤ l) (hb : b < c)
    (ht : ∃ B, ∀ᶠ i in L, t i ≠ 0 ∧ |t i| ≤ B)
    (hne : Hearken k (Iio b) L (fun i => wavelet (t i) (f i) (g i)) 0) :
    Hearken l (Iio c) L (fun i => wavelet (t i) (f i) (g i)) 0 := by
  let X i := signal (A i) (g i)
  let Y i := signal (A i) (f i)
  have hx : ∀ᶠ i in L, Carrier (A i) k (Iio c) (X i) :=
    h.plays.mono fun _ p => p.2.2.carrier p.1
  have hy : ∀ᶠ i in L, Carrier (A i) k (Iio c) (Y i) :=
    h.plays.mono fun _ p => p.2.1.carrier p.1
  have e : (fun i => (t i)⁻¹ • (X i - Y i)) =
      (fun i => (wavelet (t i) (f i) (g i)).uncurry) := by
    simp only [X, Y, signal, plus_uncurry, add_sub_add_left_eq_sub]; rfl
  have H : Trial k L b c S (signal S d) A X Y t := by
    refine ⟨hb, ht, h.conv, h.plays.mono (fun _ p => p.1), h.play.carrier h.ref,
      hx.mono (fun _ p => p.mono (Iio_subset_Iio hb.le)), h.conv.signal.mpr h.left,
      hy.mono (fun _ p => ⟨p.per, fun z hz =>
        (p.cd2 (by omega) z hz).differentiableAt (by decide)⟩), ?_, e.symm ▸ hne.drift⟩
    refine Drift.zero.congr isOpen_Iio ?_ (eqOn_refl ..)
    filter_upwards [hy] with i p z hz
    rw [Pi.smul_apply, Pi.sub_apply, p.eqn hz, sub_self, smul_zero]
    rfl
  have r := H.far hl h10 (hx.mono fun _ p => p.of_le (by omega))
  rw [e] at r
  exact r

omit [PDE.WaveSmoothAPI] [PDE.FinitePropagation] in
theorem regular (h : PairTest k L c S d A f g) (t : ι → ℝ) :
    ∀ᶠ i in L, (wavelet (t i) (f i) (g i)).Class k (Iio c) :=
  h.plays.mono fun _ p => (p.2.2.cd.sub p.2.1.cd).smul _

theorem no_blowup [L.NeBot] (h : PairTest k L c S d A f g)
    (hl : l+12 ≤ k) (h10 : 10 ≤ l) (hb : b < c)
    (hne : ∀ᶠ i in L, t i ≠ 0 ∧ ∀ z : V 4, z 0 < b →
      jnorm k (wavelet (t i) (f i) (g i)).uncurry z ≤ B)
    {x : ι → V 4} (hx : Tendsto x L (𝓝 z)) (hz : z 0 < c) :
    ¬ Tendsto (fun i => jnorm l (wavelet (t i) (f i) (g i)).uncurry (x i)) L atTop := by
  let v i := wavelet (t i) (f i) (g i)
  let q i := jnorm l (v i).uncurry (x i)
  let τ i := t i * q i
  intro (huge : Tendsto q L atTop)
  have hl' : l ≤ k := by omega
  have hb' := Iio_subset_Iio hb.le
  have hcd : ∀ᶠ i in L, (v i).Class k (Iio c) := h.regular _
  have hpos : ∀ᶠ i in L, 0 < q i := huge.eventually (eventually_gt_atTop _)
  have he := hx.eventually (nhds_slab isOpen_Iio hz)
  have ht : ∀ᶠ i in L, τ i ≠ 0 ∧ |τ i| ≤ 1 := by
    have hsmall := ((h.right.sub_same h.left).of_le hl').small hx hz
    filter_upwards [hne, hpos, he, hcd, hsmall.eventually (gt_mem_nhds zero_lt_one)]
      with i hi hq hx hc hs
    refine ⟨mul_ne_zero hi.1 hq.ne', ?_⟩
    rw [show g i - f i = t i • v i from (smul_inv_smul₀ hi.1 _).symm,
      jet_smul (hc.of_le hl') _ hx] at hs
    unfold τ
    rw [abs_mul, abs_of_pos hq]
    exact le_of_lt hs
  have hn : Hearken k (Iio b) L (fun i => wavelet (τ i) (f i) (g i)) 0 := by
    have hn : Tendsto (fun i => |(q i)⁻¹| * B) L (𝓝 0) := by
      simpa using huge.inv_tendsto_atTop.abs.mul_const B
    refine Hearken.of_bound hn isOpen_Iio ?_
    simp only [τ, wavelet_mul]
    filter_upwards [hne, hcd] with i hi hc
    refine ⟨(hc.mono hb').smul _, fun z hz => ?_⟩
    rw [jet_smul hc _ (hb' hz)]
    exact mul_le_mul_of_nonneg_left (hi.2 _ hz) (abs_nonneg _)
  have hs := (h.far hl h10 hb ⟨1, ht⟩ hn).small hx hz
  obtain ⟨i,hq,hx,hc,hi⟩ := (hpos.and (he.and (hcd.and
    (hs.eventually (gt_mem_nhds zero_lt_one))))).exists
  have r : |(q i)⁻¹| * q i < 1 := by
    rwa [← jet_smul (hc.of_le hl') _ hx, ← wavelet_mul]
  rwa [abs_of_pos (inv_pos.mpr hq), inv_mul_cancel₀ hq.ne', lt_self_iff_false] at r

theorem compact {p : Ultrafilter ι} (h : PairTest k p c S d A f g)
    (hl : l+13 ≤ k) (h10 : 10 ≤ l) (hb : b < c)
    (hne : ∀ᶠ i in (p:Filter ι), t i ≠ 0 ∧ ∀ z : V 4, z 0 < b →
      jnorm k (wavelet (t i) (f i) (g i)).uncurry z ≤ B) :
    ∃ v, Hearken l (Iio c) p (fun i => wavelet (t i) (f i) (g i)) v := by
  apply Hearken.local_ascoli
  intro z hz
  let q (y : ι × V 4) := jnorm (l+1) (wavelet (t y.1) (f y.1) (g y.1)).uncurry y.2
  have bd : ∃ A, ∀ᶠ y in (p:Filter ι) ×ˢ 𝓝 z, q y ≤ A := by
    apply scale_test q
    intro M hM _
    have h1 := tendsto_fst.mono_left hM
    exact (h.reindex h1).no_blowup (t := t ∘ Prod.fst)
      hl (by omega) hb (h1.eventually hne) (tendsto_snd.mono_left hM) hz
  obtain ⟨A,hA⟩ := bd
  refine ⟨A,?_⟩
  filter_upwards [hA, (h.regular t).prod_mk (nhds_slab isOpen_Iio hz)] with y he hy
  exact ⟨(hy.1.of_le (by omega)).at hy.2, he⟩

end PairTest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker
