module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.SpoolDefinition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Ambient
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.FoldEstimatesAndAlignment
import OAI.Analysis.AsymptoticField.SpatialIntegral.Embedding
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import Mathlib.Algebra.Order.Round
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Band
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.CircularChartInSharpNorm

/-!
# Loading in spools

* Loading on a periodic region; near-internality by a minimum-distance
  argument, using support to treat extension across the outer boundary.
* Along good folds: bandwidth and conormal control under loading.
* Application to passage between spools, and loading at the root.
* A couple of bounds useful already at the root.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SmoothRepresentative
open SpatialIntegral
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation

open Analysis.AsymptoticField Asymptotic.Wind Set Filter
open scoped FastCol Topology

variable [Scale]

namespace Asymptotic.Wind.Fold

/-- No ambiguity on overlaps. -/
def Fits (F : AsymptoticVector3 → AsymptoticVector3) (s : Set AsymptoticVector3)
    {Y : Type*} (f : AsymptoticVector3 → Y) : Prop :=
  ∀ ⦃p q⦄, p ∈ s → q ∈ s → Same (F p) (F q) → f p = f q

lemma disc_small {v : AsymptoticVector3} {r} {z : 𝓡} (pos : 0 < r) (hv : ‖v‖ ≤ r) (hz : ‖z‖ < 1) :
    ‖z • v‖ < r := by
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left pos hz)

section

variable {F : AsymptoticVector3 → AsymptoticVector3} {s : Set AsymptoticVector3}
  {p q : AsymptoticVector3} {Y Y' : Type*} [Zero Y] [Zero Y']
  {f : AsymptoticVector3 → Y}

lemma load_zero (hp : p ∉ Sat F s) : load F s f p = 0 :=
  dite_eq_right hp

lemma Fits.load_same (hf : Fits F s f) (hp : p ∈ s) (h : Same (F p) q) :
    load F s f q = f p := by
  have hx : ∃ x ∈ s, Same (F x) q := ⟨p, hp, h⟩
  rw [load, dite_eq_left hx]
  exact hf hx.choose_spec.1 hp (hx.choose_spec.2.trans h.symm)

lemma load_ne_zero (hne : load F s f p ≠ 0) :
    ∃ x ∈ s, Same (F x) p ∧ f x ≠ 0 := by
  unfold load at hne
  split at hne
  next h => exact ⟨_, h.choose_spec.1, h.choose_spec.2, hne⟩
  next => exact (hne rfl).elim

lemma load_map (M : Y → Y') (h : M 0 = 0) :
    load F s (fun x => M (f x)) p = M (load F s f p) := by
  unfold load
  split
  · rfl
  · exact h.symm

/-- Periodicity doesn't require fits: choice uses only the predicate on the fiber. -/
lemma repeats_load (F : AsymptoticVector3 → AsymptoticVector3)
    (s : Set AsymptoticVector3) (f : AsymptoticVector3 → Y) : Repeats (load F s f) := by
  classical
  intro n hn p
  have h : Same p (shift n p) := ⟨n, hn, rfl⟩
  let get (P : AsymptoticVector3 → Prop) := if hP : ∃ x, P x then f hP.choose else 0
  exact congrArg get (show (fun x => x ∈ s ∧ Same (F x) (shift n p)) =
    fun x => x ∈ s ∧ Same (F x) p from funext fun _ =>
      propext (and_congr_right fun _ => ⟨(·.trans h.symm), (·.trans h)⟩))

variable {D S : Set AsymptoticVector3}

lemma sat_mono (F : AsymptoticVector3 → AsymptoticVector3) (h : S ⊆ D) : Sat F S ⊆ Sat F D :=
  fun _ ⟨x, hx, he⟩ => ⟨x, h hx, he⟩

lemma load_zero_off (hs : Function.support f ∩ D ⊆ S) (hp : p ∉ Sat F S) :
    load F D f p = 0 := by
  by_contra hn
  obtain ⟨x, hx, he, hf⟩ := load_ne_zero hn
  exact hp ⟨x, hs ⟨hf, hx⟩, he⟩

end

section

variable {F : AsymptoticVector3 → AsymptoticVector3}
  {s : Set AsymptoticVector3} {Y : Type*} [NormedAddCommGroup Y]

lemma load_bound {f : AsymptoticVector3 → Y} {A : ℝ}
    (ha : 0 ≤ A) (hb : ∀ x ∈ s, f x ≠ 0 → ‖f x‖ ≤ A) (p) :
    ‖load F s f p‖ ≤ A := by
  unfold load
  split
  next h =>
    by_cases hy : f h.choose = 0
    · rwa [hy, norm_zero]
    exact hb _ h.choose_spec.1 hy
  rwa [norm_zero]

lemma load_disc [NormedSpace 𝓡 Y] [IsUltrametricDist Y] {f : 𝓡 → AsymptoticVector3 → Y}
    (h : ∀ q, Disc (fun z => f z q)) (p) :
    Disc (fun z => load F s (f z) p) := by
  unfold load
  split
  · exact h _
  · exact Disc.const _

end

/-!
## Periodic loading principle

For the minimum-distance argument we need an NI distance to any
periodic class. We build this with the **internal** max norm: raw
representatives achieve the minimum by rounding longitudinally,
and this descends even though rounding itself has tie discontinuities.
-/

private def costs (p x : AsymptoticVector3) : Set 𝓡 :=
  {a | ∃ y, Same x y ∧ a = cmag (y - p)}

private def errorVec (u : Fin 3 → ℝ) (n : ℤ) :=
  u - (n : ℝ) • Pi.single 2 1

omit [Scale] in
private lemma round_vec (u : Fin 3 → ℝ) (n : ℤ) :
    ‖errorVec u (round (u 2))‖ ≤ ‖errorVec u n‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    le_trans ?_ (norm_le_pi_norm _ i)
  by_cases h : i = 2
  · subst i
    simpa [errorVec] using round_le (u 2) n
  · simp [errorVec, h]

private lemma represents_least (p x : AsymptoticVector3)
    {u : RepresentativeSequence (Fin 3 → ℝ)} (hu : Represents u (p - x)) :
    ∃ c, IsLeast (costs p x) c ∧ Represents (fun i => ‖errorVec (u i) (round (u i 2))‖) c := by
  have rep {m} {M} (hm : RepInt M m) :
      Represents (fun i => ‖errorVec (u i) (M i)‖) (cmag (shift m x - p)) := by
    rw [← cmag_neg, neg_sub, shift_asymptoticUnitVec, sub_add_eq_sub_sub]
    exact (hu.sub (hm.smul (represents_asymptoticUnitVec _))).cmag
  have hz : Represents (fun i => u i 2) ((p - x) 2) := hu 2
  obtain ⟨n, hn, _⟩ := (hz.add (represents_fixed ((1 : ℝ) / 2))).floor
  have rn : RepInt (fun i => round (u i 2)) n := by
    simpa only [round_eq] using hn
  refine ⟨_, ⟨⟨_, ⟨n, rn.mem, rfl⟩, rfl⟩, ?_⟩, rep rn⟩
  rintro _ ⟨_, ⟨_, ⟨_, hm⟩, rfl⟩, rfl⟩
  exact (rep rn).le (rep hm) (Eventually.of_forall fun _ => round_vec ..)

/-- Periodic loading principle. The fold is only required to be NI
here. The periodic image of a `KSet` must cover a neighborhood
of any point where the loaded field is nonzero. Thus to evaluate the
loaded field at any query point, we may find a closest point of that
image; an interior minimizing point must equal the query itself. -/
lemma ni_periodic_load
    {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] [Zero Y]
    {S K : Set AsymptoticVector3} {q : AsymptoticVector3 → AsymptoticVector3}
    {T : Set X} {f : X → AsymptoticVector3 → Y}
    (hq : NearlyInternalOn q S) (ni : NearlyInternalOn (Function.uncurry f) (T ×ˢ S))
    (hf : ∀ t ∈ T, Fits q S (f t)) (hK : KSet K) (hs : K ⊆ S)
    (inside : ∀ t ∈ T, ∀ x ∈ S, f t x ≠ 0 → ∀ y, Same (q x) y → Sat q K ∈ 𝓝 y) :
    NearlyInternalOn (fun a : X × AsymptoticVector3 => load q S (f a.1) a.2) (T ×ˢ univ) := by
  have ex p x : ∃ c, IsLeast (costs p x) c :=
    let ⟨_, h, _⟩ := represents_least p x (represents_reprSeq _)
    ⟨_, h⟩
  choose D h using ex
  have nd : NearlyInternal (Function.uncurry D) := by
    refine ⟨fun _ v => ‖errorVec (v.1 - v.2) (round ((v.1 - v.2) 2))‖, ?_⟩
    rintro v ⟨p, x⟩ _ ⟨hp, hx⟩
    obtain ⟨_, k, r⟩ := represents_least p x (hp.sub hx)
    rw [k.unique (h p x)] at r
    exact r
  refine KSet.ni_push hK Same nd h (q := fun _ => q)
    (hq.comp NearlyInternalOn.id.snd (fun _ h => hs h.2))
    (ni.mono (prod_mono Subset.rfl hs)) (g := fun t => load q S (f t))
    (fun _ ht _ hx _ e => ((hf _ ht).load_same (hs hx) e).symm) ?_
  intro t ht y hy
  obtain ⟨_, hx, e, k⟩ := load_ne_zero hy
  exact inside _ ht _ hx k _ e

/-! ## Loading along good folds -/

/-- Setting of the loading lemmas: a good fold, and a source
label domain with packed image. Support lies in a buffered core `S`.
The number `k` controls the bandwidth scaling. -/
structure Setting (F : Fold) (Z : Set 𝓡) (D S : Set AsymptoticVector3) (k : ℝ) : Prop where
  good : F.Good Z
  sub : S ⊆ D
  thick ⦃x y : AsymptoticVector3⦄ : x ∈ S → ‖y - x‖ < 1 → y ∈ S
  box ⦃x⦄ : x ∈ S → x 2 ∈ Fold.box Z
  hor_le ⦃x⦄ : x ∈ S → ‖PlanarIsometry.hor x‖ ≤ 1
  pos : 0 < k
  width ⦃x⦄ : x ∈ S → k ≤ ‖F.h (x 2)‖
  packed : ∃ K, KSet K ∧ K ⊆ D ∧ Sat F D ⊆ Sat F K

variable {F : Fold} {Z : Set 𝓡}

section

variable {D S : Set AsymptoticVector3} {x y p q : AsymptoticVector3} {k : ℝ}

lemma shift_add_vec (n : 𝓡) (x v : AsymptoticVector3) :
    shift n (x + v) = shift n x + v :=
  add_right_comm _ _ _

namespace Setting

variable (h : F.Setting Z D S k)
include h

private lemma sat_near (hp : p ∈ Sat F S) (hv : ‖q - p‖ < k) : q ∈ Sat F S := by
  obtain ⟨x, hx, n, hn, e⟩ := hp
  have hc : ‖F x + (q - p) - F x‖ < k := by rwa [add_sub_cancel_left]
  obtain ⟨z, hz, _, ez⟩ :=
    h.good.fill (h.box hx) (h.hor_le hx) (hc.trans_le (h.width hx))
  exact ⟨z, h.thick hx hz, n, hn, by rw [ez, shift_add_vec, e, add_sub_cancel]⟩

private lemma clopen : IsClopen (Sat F S) := clopen_of_stable h.pos fun _ _ => h.sat_near

lemma off_load {Y : Type*} [Zero Y] {f : AsymptoticVector3 → Y}
    (hs : Function.support f ∩ D ⊆ S) (hp : p ∉ Sat F S) :
    load F D f =ᶠ[𝓝 p] (fun _ => 0) :=
  (h.clopen.compl.isOpen.eventually_mem hp).mono fun _ => load_zero_off hs

variable {Y : Type} [Zero Y]
variable {X : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-- Joint near-internality for packed loading, by minimizing internal
distance to the folded image. -/
lemma ni_load {T : Set X} {f : X → AsymptoticVector3 → Y}
    (hni : NearlyInternalOn (fun q : X × AsymptoticVector3 => f q.1 q.2) (T ×ˢ D))
    (hf : ∀ x ∈ T, Fits F D (f x))
    (hs : ∀ x ∈ T, Function.support (f x) ∩ D ⊆ S) :
    NearlyInternalOn (fun q : X × AsymptoticVector3 => load F D (f q.1) q.2) (T ×ˢ univ) := by
  obtain ⟨K, hK, hsub, hcov⟩ := h.packed
  refine ni_periodic_load (h.good.reg.ni.mono (subset_univ _)) hni hf hK hsub ?_
  intro t ht x hx hn y e
  have k : y ∈ Sat F S := ⟨x, hs t ht ⟨hn, hx⟩, e⟩
  exact mem_of_superset (h.clopen.isOpen.mem_nhds k) ((sat_mono F h.sub).trans hcov)

/-- Single-sample version. -/
lemma ni_single {f : AsymptoticVector3 → Y}
    (hni : NearlyInternalOn f D) (hf : Fits F D f) (hs : Function.support f ∩ D ⊆ S) :
    NearlyInternal (load F D f) :=
  (h.ni_load (T := (univ : Set AsymptoticVector3)) (f := fun _ => f)
    (hni.comp NearlyInternalOn.id.snd (fun _ h => h.2)) (fun _ _ => hf) (fun _ _ => hs)).comp
    (NearlyInternalOn.id.prod NearlyInternalOn.id) (fun _ _ => ⟨trivial, trivial⟩)

end Setting

end

/-!
## Loading: bandwidth and conormal control

Along a disc in a saturated core, the inverse branch of the fold
exists analytically on the whole disc, with bandwidth cost coming
only from inverse transverse width. This holds for any good fold
with uniform lower bound on the width.

For leafwise-disc control the main task is to show a leaf shift
preserves membership and non-membership of the saturated core, by
lifting to a small tight translation in the source.
-/

open Metric

namespace Setting

open LaunchDepth

variable {D S : Set AsymptoticVector3} {k : ℝ} (h : F.Setting Z D S k)
  {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [ModelVectorSpace Y Y₀] {f : AsymptoticVector3 → Y} {A r r' : ℝ}

include h

lemma region (hr : 0 < r) (hr1 : r ≤ 1) : DiscRegion 𝓡 S {v | ‖v‖ ≤ r} where
  nhds := by
    simpa only [closedBall, dist_zero_right] using closedBall_mem_nhds (0 : AsymptoticVector3) hr
  add_smul := by
    intro x v hx hv t ht
    apply h.thick hx
    rw [add_sub_cancel_left]
    exact (disc_small hr hv ht).trans_le hr1

/-- The band limit after loading only loses a factor of the inverse width:
inside the saturated core lift test lines analytically (`fill_disc`);
outside the core, even the test line misses the support. -/
lemma band (hf : Fits F D f) (hni : NearlyInternalOn f D) (hs : Function.support f ∩ D ⊆ S)
    (hA : 0 ≤ A) (hb : ∀ x ∈ S, ‖f x‖ ≤ A)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hline : ∀ x ∈ S, ∀ v : AsymptoticVector3, ‖v‖ ≤ r → Disc (fun t : 𝓡 => f (x + t • v)))
    (hr' : 0 < r') (hle : r' ≤ r * k) :
    Band r' (load F D f) A := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine ⟨hr', (repeats_load F D f).periodic_asymptoticUnitVec, h.ni_single hni hf hs, ?_, ?_⟩
  · intro p v hv
    by_cases hp : p ∈ Sat F S
    · obtain ⟨x, hx, n, hn, rfl⟩ := hp
      have hw := (hv.trans hle).trans (mul_le_mul_of_nonneg_left (h.width hx) hr.le)
      have wp := h.pos.trans_le (h.width hx)
      obtain ⟨u, du, hu⟩ := h.good.fill_disc (h.box hx) (h.hor_le hx) hr1
        ((Disc.const (F x)).add (Disc.id.smul (Disc.const v))) fun t ht => by
          rw [add_sub_cancel_left]
          exact disc_small (mul_pos hr wp) hw ht
      have umem t ht := h.thick hx ((hu t ht).1.trans_le hr1)
      have bw := (du.sub (Disc.const x)).bdisc (fun t ht => (hu t ht).1.le)
      have reg := h.region hr hr1
      have dm : DiscMap 𝓡 S {v | ‖v‖ ≤ r} f A :=
        fun _ hy _ hv => (hline _ hy _ hv).bdisc fun _ ht => hb _ (reg.add_smul hy hv ht)
      refine (dm.bdisc_apply (x := x) reg bw ?_).disc.congr fun t ht => ?_
      · rw [add_sub_cancel]
        exact umem _ (by simp)
      · rw [add_sub_cancel]
        exact (hf.load_same (h.sub (umem t ht))
          ⟨n, hn, by rw [(hu t ht).2.2, shift_add_vec]⟩).symm
    · have hvk := (hv.trans hle).trans (mul_le_of_le_one_left h.pos.le hr1)
      refine (Disc.const 0).congr fun t ht => (load_zero_off hs (fun hs =>
        hp (h.sat_near hs (um_symm_lt ?_)))).symm
      rw [add_sub_cancel_left]
      exact disc_small h.pos hvk ht
  · exact load_bound hA fun _ hx hn => hb _ (hs ⟨hn, hx⟩)

end Setting

/-! ### Leaf control -/

variable {D S : Set AsymptoticVector3} {k : ℝ} {d τ : 𝓡}

/-- Small strand displacement. -/
structure Drift (d : 𝓡) (v : AsymptoticVector3 → AsymptoticVector3) : Prop where
  small x : ‖v x‖ < 1
  axial x : v x 2 = d
  bijective : Function.Bijective (fun x => x + v x)

lemma Drift.leaf (T : Leaf) (hd : ‖d‖ < 1) : Drift d (T.disp d) :=
  ⟨fun x => (T.small d hd x).trans_lt hd, T.axial d hd,
    (um_perturb hd (T.lip d hd)).2⟩

lemma fly_shift {T : Leaf} (hp : T.Periodic) (ht : ‖τ‖ < 1)
    {n : 𝓡} (hn : n ∈ cInt) (x : AsymptoticVector3) :
    T.fly τ (shift n x) = shift n (T.fly τ x) := by
  unfold Leaf.fly
  rw [hp τ ht n hn x, shift_add_vec]

namespace Setting

variable (h : F.Setting Z D S k)
  {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
  (hv : ∀ x ∈ S, ∀ d, ‖d‖ < ‖F.g (x 2)‖⁻¹ → Drift d (v d))

include h hv

private lemma drift_surj (ht : ‖τ‖ < 1) (y) (hy : y ∈ S) :
    ∃ x ∈ S, x + v (F.delta (x 2) τ) x = y := by
  -- Undo the longitude, then solve for transverse coordinates.
  let d := -F.delta (y 2) (-τ)
  have hm : ‖-τ‖ < 1 := (norm_neg _).trans_lt ht
  have hd : ‖d‖ < ‖F.g (y 2)‖⁻¹ :=
    (norm_neg _).trans_lt (h.good.delta_near (h.box hy) hm)
  have n := hv y hy d hd
  obtain ⟨x, hx⟩ := n.bijective.2 y
  change x + v d x = y at hx
  have hs := h.thick hy (y := x) (by
    rw [norm_sub_rev, ← hx, add_sub_cancel_left]
    exact n.small x)
  have ez : x 2 + d = y 2 :=
    calc x 2 + d = (x + v d x) 2 := by rw [Pi.add_apply, n.axial]
         _ = y 2 := congrFun hx 2
  have ex : x 2 = y 2 + F.delta (y 2) (-τ) := by
    rw [← sub_eq_iff_eq_add, sub_eq_add_neg]
    exact ez
  have eqn : F.f (x 2 + d) - F.f (x 2) = τ := by
    rw [ez, ex, h.good.f_delta (h.box hy) hm, ← sub_eq_add_neg, sub_sub_cancel]
  have ed := h.good.delta_fix (h.box hs)
    (hd.trans_le (h.good.radius_small (h.box hy)))
  rw [eqn] at ed
  exact ⟨x, hs, by rw [ed, hx]⟩

variable {U : Leaf} (hp : U.Periodic)
  (he : ∀ τ, ‖τ‖ < 1 → ∀ x ∈ S, U.fly τ (F x) = F (x + v (F.delta (x 2) τ) x))

include hp he

private lemma sat_of_fly (ht : ‖τ‖ < 1) {p : AsymptoticVector3}
    (hf : U.fly τ p ∈ Sat F S) : p ∈ Sat F S := by
  obtain ⟨y, hy, n, hn, ef⟩ := hf
  obtain ⟨x, hx, rfl⟩ := h.drift_surj hv ht y hy
  refine ⟨x, hx, n, hn, ?_⟩
  have bi : Function.Bijective (U.fly τ) := (Drift.leaf U ht).bijective
  apply bi.1
  rw [fly_shift hp ht hn, he τ ht x hx, ef]

/-- Leafwise analytic lifting. The target leaf shift lifts on the
core to a drift whose displacement along the strand is chosen
by longitude inversion. By smallness this keeps us in the core;
the argument above shows this also works backwards. Thus off the
saturated core no support can be encountered by the leaf test. -/
lemma leaf {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y]
    {f : AsymptoticVector3 → Y} (hf : Fits F D f) (hs : Function.support f ∩ D ⊆ S)
    (hd : ∀ x ∈ S, Disc (fun τ => f (x + v (F.delta (x 2) τ) x))) :
    U.On (load F D f) := by
  intro p
  by_cases hsat : p ∈ Sat F S
  · obtain ⟨x, hx, n, hn, rfl⟩ := hsat
    refine (hd x hx).congr fun τ ht => ?_
    have hdrift := hv x hx _ (h.good.delta_near (h.box hx) ht)
    have hm : x + v (F.delta (x 2) τ) x ∈ S := h.thick hx (by
      rw [add_sub_cancel_left]; exact hdrift.small x)
    rw [fly_shift hp ht hn, he τ ht x hx]
    exact (hf.load_same (h.sub hm) ⟨n, hn, rfl⟩).symm
  · exact (Disc.const 0).congr fun τ ht =>
      (load_zero_off hs (fun hp' => hsat (h.sat_of_fly hv hp he ht hp'))).symm

end Setting

end Asymptotic.Wind.Fold

private lemma small_strip : strip 0.4 ⊆ strip (1 / 2) := strip_mono (by norm_num)

/-! ## Passage -/

namespace LaunchDepth

lemma InTube.cd {r} {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] {f : AsymptoticVector3 → X}
    (hf : InTube f r) (v) : InTube (dirDerivWithin univ v f) r :=
  .of_zero fun _ h => (dirDerivWithin_congr_near (hf.eventually_zero h) v).trans
    (dirDerivWithin_const ..)

lemma Band.repeats {Y : Type} {Y₀ : ℕ → Type}
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {r A : ℝ} {f : AsymptoticVector3 → Y} (hf : Band r f A) : Repeats f := by
  intro n hn x
  rw [shift_asymptoticUnitVec]
  exact hf.periodic_int hn x

/-- Sharp buffer around the loaded support; no need for internality. -/
private def halo : Set AsymptoticVector3 := {x | ∃ y ∈ tube (3 / 4), ‖x - y‖ < 1}

private lemma halo_sub : halo ⊆ tube (4 / 5) := by
  rintro x ⟨y, hy, hd⟩
  have gap : ‖(4 : 𝓡) / 5 - 3 / 4‖ = 1 := by
    rw [show (4 : 𝓡) / 5 - 3 / 4 = 1 / 20 by norm_num, norm_div, norm_one, norm_ofNat_col, div_one]
  exact strip_near hy hd (by norm_num) gap.ge

private lemma halo_mem {x} (hx : x ∈ tube (3 / 4)) : x ∈ halo :=
  ⟨x, hx, by rw [sub_self, norm_zero]; exact zero_lt_one⟩

namespace Pass

lemma h_apply (p : Pass) (z : 𝓡) : p.E.h z = p.h := rfl

lemma f_apply (p : Pass) (z : 𝓡) : p.E.f z = p.m * z := rfl

lemma norm_h (p : Pass) : ‖p.h‖ = p.factor⁻¹ := (inv_inv _).symm

lemma norm_squeeze (p : Pass) : ‖p.squeeze‖ = p.factor⁻¹ ^ 2 := by
  rw [squeeze, norm_pow, norm_h]

lemma g_apply (p : Pass) (z : 𝓡) : p.E.g z = p.m := by
  rw [Fold.g, dirDerivWithin, fderivWithin_univ]
  exact ((hasDerivAt_id' z).const_mul p.m).deriv.trans (mul_one _)

variable {e : EvalParams} {p : Pass}

section

variable {x y : AsymptoticVector3} {n : 𝓡}
  {Y : Type*} [Zero Y] {f : AsymptoticVector3 → Y}

namespace OK

variable (h : p.OK e)
include h

lemma good : p.E.Good univ := h.law.good h.fits

lemma same (hx : x ∈ tube 1) (hy : y ∈ tube 1) :
    Same (p.E x) (p.E y) ↔ Same x y :=
  h.law.same h.fits hx hy

lemma image : MapsTo p.E (tube 1) (tube 0.4) :=
  h.law.image h.fits h.steps

lemma factor_pos : 0 < p.factor := zero_lt_one.trans_le h.ge

omit h in
private theorem box : (0 : 𝓡) ∈ Fold.box univ := Fold.subset_box _ trivial

lemma h_pos : 0 < p.h := h.good.h_pos 0 box

lemma m_pos : 0 < p.m := (h.good.g_pos 0 box).trans_eq (p.g_apply 0)

lemma norm_m : ‖p.m‖ = p.factor ^ 2 := by
  have e := h.good.match_norm 0 box
  rw [h_apply, g_apply, norm_h, inv_pow, inv_mul_eq_one₀] at e
  · exact e.symm
  · exact pow_ne_zero _ h.factor_pos.ne'

lemma slim : ‖p.h‖ ≤ 1 := p.norm_h.trans_le (inv_le_one_of_one_le₀ h.ge)

lemma squeeze_le : ‖p.squeeze‖ ≤ 1 := by
  rw [squeeze, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h.slim

omit h in
private lemma widen : tube (17 / 20) ⊆ tube 1 := strip_mono (by norm_num)

omit [Zero Y] in
lemma fits_load (hf : Repeats f) : Fold.Fits p.E (tube (17 / 20)) f :=
  fun _ _ hx hy e => hf.on_same ((h.same (widen hx) (widen hy)).mp e)

lemma load_same (hf : Repeats f) (hx : x ∈ tube (17 / 20)) (he : Same (p.E x) y) :
    p.load f y = f x :=
  (h.fits_load hf).load_same hx he

lemma load_at (hf : Repeats f) (hx : x ∈ tube (17 / 20)) : p.load f (p.E x) = f x :=
  h.load_same hf hx (.refl _)

lemma sat_tube (hx : x ∈ Fold.Sat p.E (tube (17 / 20))) : x ∈ tube (1 / 2) := by
  obtain ⟨_, hy, he⟩ := hx
  exact small_strip (he.strip_mem (h.image (widen hy)))

lemma load_inTube {Z : Type} [Zero Z] (f : AsymptoticVector3 → Z) : InTube (p.load f) (1 / 2) := by
  intro x hx
  apply h.sat_tube
  by_contra hn
  exact hx (Fold.load_zero hn)

private lemma shift_core (hn : n ∈ cInt) (z : 𝓡) :
    Same (p.E (mk3 0 z)) (p.E (shift n (mk3 0 z))) :=
  let h0 : mk3 0 z ∈ tube 1 :=
    let q : |(0 : 𝓡)| ≤ 1 := by rw [abs_zero]; exact zero_le_one
    ⟨q, q⟩
  let hs : Same (mk3 0 z) (shift n (mk3 0 z)) := ⟨n, hn, rfl⟩
  (h.same h0 (hs.strip_mem h0)).mpr hs

lemma c_periodic (hn : n ∈ cInt) : Function.Periodic p.E.c n := by
  intro z
  have e := (h.shift_core hn z).same_hor
  rw [Fold.hor_apply, Fold.hor_apply, hor_shift, shift_z, mk3_two, h_apply, h_apply] at e
  exact add_left_cancel e

lemma E_shift (hn : n ∈ cInt) (x : AsymptoticVector3) :
    p.E (shift n x) = shift (p.m * n) (p.E x) := by
  apply ext_hor
  · rw [Fold.hor_apply, hor_shift, hor_shift, Fold.hor_apply,
      h_apply, h_apply, shift_z, h.c_periodic hn]
  · rw [shift_z, Fold.apply_z, Fold.apply_z, f_apply, f_apply, shift_z, mul_add]

end OK
end

namespace OK

variable (h : p.OK e)
include h

private lemma setting :
    p.E.Setting univ (tube (17 / 20)) halo p.factor⁻¹ where
  good := h.good
  sub := halo_sub.trans (tube_mono (by norm_num))
  thick := by
    rintro x y ⟨q, hq, hx⟩ hd
    exact ⟨q, hq, um_trans_lt hd hx⟩
  box _ _ := Fold.subset_box _ trivial
  hor_le _ hx :=
    hor_of_strip (by rw [norm_div, norm_ofNat_col, norm_ofNat_col, div_one]) (halo_sub hx)
  pos := inv_pos.mpr h.factor_pos
  width _ _ := p.norm_h.ge
  packed := by
    refine ⟨_, kSet_window (17 / 20) 0 1, fun _ hx => hx.1, ?_⟩
    rintro x ⟨y, hy, he⟩
    obtain ⟨q, hq, hw, n, hn, e⟩ := window_rep hy
    rw [← shift_asymptoticUnitVec] at e
    exact ⟨q, ⟨hq, hw⟩, ((h.same (widen hq) (widen hy)).mpr ⟨n, hn, e.symm⟩).trans he⟩

private lemma delta (z : 𝓡) {τ : 𝓡} (ht : ‖τ‖ < 1) : p.E.delta z τ = p.m⁻¹ * τ := by
  rw [eq_inv_mul_iff_mul_eq₀ h.m_pos.ne']
  have eqn := h.good.f_delta (z := z) (Fold.subset_box _ trivial) ht
  rw [Pass.f_apply, Pass.f_apply, mul_add] at eqn
  exact add_left_cancel eqn

lemma ni_load {X Y : Type} {X₀ Y₀ : ℕ → Type}
    [Model X X₀] [Model Y Y₀] [Zero Y]
    {S : Set X} {f : X → AsymptoticVector3 → Y}
    (hni : NearlyInternalOn (fun q : X × AsymptoticVector3 => f q.1 q.2) (S ×ˢ univ))
    (hr : ∀ x ∈ S, Repeats (f x))
    (hs : ∀ x ∈ S, InTube (f x) (3 / 4)) :
    NearlyInternalOn (fun q : X × AsymptoticVector3 => p.load (f q.1) q.2) (S ×ˢ univ) :=
  h.setting.ni_load (hni.mono (prod_mono_right (subset_univ _)))
    (fun x hx => h.fits_load (hr x hx)) (fun x hx _ h => halo_mem (hs x hx h.1))

/-- Band-limiting survives passage with the natural width cost. -/
lemma band {Y : Type} {Y₀ : ℕ → Type}
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {r A : ℝ} {f : AsymptoticVector3 → Y}
    (hr : r ≤ 1) (hf : Band r f A) (hs : InTube f (3 / 4)) :
    Band (r * p.factor⁻¹) (p.load f) A :=
  h.setting.band (h.fits_load hf.repeats) (hf.ni.mono (subset_univ _))
    (fun _ h => halo_mem (hs h.1)) ((norm_nonneg _).trans (hf.bound 0)) (fun x _ => hf.bound x)
    hf.pos hr (fun x _ _ hv => hf.line x hv) (mul_pos hf.pos h.setting.pos) le_rfl

/-- Off the slightly buffered image, the load vanishes locally. -/
lemma off {Y : Type} [Zero Y] {f : AsymptoticVector3 → Y} (hs : InTube f (3 / 4))
    {x} (hx : x ∉ Fold.Sat p.E (tube (4 / 5))) :
    p.load f =ᶠ[𝓝 x] (fun _ => 0) :=
  h.setting.off_load (fun _ h => halo_mem (hs h.1)) (fun h => hx (Fold.sat_mono _ halo_sub h))

/-- Leaf test: the source disc condition can be given at
  scaled width only. -/
lemma leaf {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y]
    {f : AsymptoticVector3 → Y} (hr : Repeats f) (hs : InTube f (3 / 4))
    {T U : Leaf} (hU : U.Periodic) (hp : p.E.Push (strip 0.9) T U)
    (hd : ∀ x, Disc (fun t => f (T.fly (p.m⁻¹ * t) x))) :
    U.On (p.load f) := by
  have hv x (hx : x ∈ halo) d (hd : ‖d‖ < ‖p.E.g (x 2)‖⁻¹) :=
    Fold.Drift.leaf T (hd.trans_le (h.good.radius_small (h.setting.box hx)))
  refine h.setting.leaf hv hU ?_ (h.fits_load hr) (fun _ h => halo_mem (hs h.1)) ?_
  · intro τ ht x hx
    have hz := h.setting.box hx
    have eqn := hp x (tube_mono (by norm_num) (halo_sub hx)) _ (h.good.delta_near hz ht)
    rw [h.good.f_delta hz ht, add_sub_cancel_left] at eqn
    exact eqn
  · intro x hx
    exact (hd x).congr fun t ht => by rw [h.delta _ ht]; rfl

end OK
end Pass
end LaunchDepth

/-!
## Loading an initial spool along the root fold

Helper for Paper II §RT. Use the final root fold on a buffered
cylinder. The core in which we work can be chosen arbitrarily,
provided it is preserved by shifts of norm less than 1 (e.g.,
the open halo of a smaller cylinder). It need not be an internal
set. The data are supported in the core.
-/

namespace Asymptotic.Wind.Root

open LaunchDepth

/-- The chosen support region with sharp buffer. -/
structure Core (W : ℝ) (S : Set AsymptoticVector3) : Prop where
  sub : S ⊆ cylinder W
  mem {x y : AsymptoticVector3} : x ∈ S → ‖y - x‖ < 1 → y ∈ S

namespace Law

variable {R : Root} {W H D : ℝ} {S : Set AsymptoticVector3} (h : R.Law W H D)
include h

lemma final_unique {x y} (hx : x ∈ cylinder W) (hy : y ∈ cylinder W)
    (he : Same (R.final x) (R.final y)) : x = y := by
  have n : R.n ∈ R.nodes := ⟨h.n_pos, le_rfl⟩
  apply (R.ambient R.n).injective
  rw [h.placed n x hx, h.placed n y hy]
  exact congrArg _ (ring_repeats.on_same he)

lemma fits_load {Y : Type*} (f : AsymptoticVector3 → Y) : Fold.Fits R.final (cylinder W) f :=
  fun _ _ hx hy e => congrArg _ (h.final_unique hx hy e)

lemma load_inTube {Z : Type} [Zero Z] (f : AsymptoticVector3 → Z) :
    InTube (Fold.load R.final (cylinder W) f) (1 / 2) := by
  intro y hy
  have hne : Fold.load R.final (cylinder W) f y ≠ 0 := hy
  obtain ⟨x, hx, he, _⟩ := Fold.load_ne_zero hne
  exact small_strip (he.strip_mem (h.image hx))

private lemma good_final : R.final.Good Z := h.good ⟨h.n_pos, le_rfl⟩

private lemma max_pos : 0 < H * D :=
  let hz : (0 : 𝓡) ∈ Z := by constructor <;> norm_num
  zero_lt_one.trans_le
    ((h.good_final.fast _ (Fold.subset_box _ hz)).trans (h.g_range _ hz).2)

private lemma width {z} (hz : z ∈ Z) : (H * D)⁻¹ ≤ ‖R.final.h z‖ := by
  have hb := Fold.subset_box _ hz
  rw [← one_div, div_le_iff₀ h.max_pos, ← h.good_final.match_norm _ hb]
  apply mul_le_mul _ (h.g_range _ hz).2 (norm_nonneg _) (norm_nonneg _)
  rw [sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (h.good_final.h_small hb)

private lemma setting (hs : Core W S) : R.final.Setting Z (cylinder W) S (H * D)⁻¹ where
  good := h.good_final
  sub := hs.sub
  thick _ _ := hs.mem
  box _ hx := Fold.subset_box _ (hs.sub hx).2
  hor_le _ hx := hor_of_strip (norm_fixed_le _) (hs.sub hx).1
  pos := inv_pos.mpr h.max_pos
  width _ hx := h.width (hs.sub hx).2
  packed := ⟨cylinder W, kSet_window _ _ _, Subset.rfl, Subset.rfl⟩

omit h in
private lemma stride_drift (T : Leaf) {d B : 𝓡} (hd : ‖d‖ < 1) (hb : ‖B * d‖ < 1) :
    Fold.Drift d (fun x => mk3 (hor (T.disp (B * d) x)) d) where
  small x := by
    rw [norm_mk3]
    exact max_lt ((norm_hor_le _).trans_lt ((T.small _ hb x).trans_lt hb)) hd
  axial _ := rfl
  bijective := by
    refine (um_perturb hb (fun x y => ?_)).2
    rw [← mk3_sub, sub_self, norm_mk3, norm_zero, ← map_sub, max_eq_left (norm_nonneg _)]
    exact (norm_hor_le _).trans (T.lip _ hb x y)

variable (hS : Core W S)
include hS

private lemma drift
    (T : Leaf) {B : 𝓡} (hb : ‖B‖ ≤ H)
    (x) (hx : x ∈ S) (d) (hd : ‖d‖ < ‖R.final.g (x 2)‖⁻¹) :
    Fold.Drift d (fun x => mk3 (hor (T.disp (B * d) x)) d) := by
  have hz := (h.setting hS).box hx
  refine stride_drift T (hd.trans_le (h.good_final.radius_small hz)) ?_
  have hp := zero_lt_one.trans_le (h.good_final.fast _ hz)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hb.trans (h.g_range _ (hS.sub hx).2).1)
    (norm_nonneg _)).trans_lt ((lt_inv_mul_iff₀ hp).mp (by rwa [mul_one]))

/-- Local vanishing off the saturated core. -/
lemma off_load {Y : Type} [Zero Y] {f : AsymptoticVector3 → Y}
    (hs : Function.support f ∩ cylinder W ⊆ S)
    {x} (hx : x ∉ Fold.Sat R.final S) :
    Fold.load R.final (cylinder W) f =ᶠ[𝓝 x] (fun _ => 0) :=
  (h.setting hS).off_load hs hx

/-- Leaf test. Choose `U` from `push`. -/
lemma leaf_load {T U : Leaf} {B : 𝓡} (hb : ‖B‖ ≤ H) (hp : U.Periodic)
    (hU : ∀ τ, ‖τ‖ < 1 → ∀ p ∈ cylinder W,
      U.fly τ (R.final p) = R.final (R.final.follow T B τ p))
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y]
    {f : AsymptoticVector3 → Y} (hs : Function.support f ∩ cylinder W ⊆ S)
    (hf : ∀ x ∈ S, Disc (fun τ => f (R.final.follow T B τ x))) :
    U.On (Fold.load R.final (cylinder W) f) :=
  (h.setting hS).leaf (h.drift hS T hb) hp
    (fun τ ht x hx => hU τ ht x (hS.sub hx)) (h.fits_load _) hs hf

/-- Bandwidth estimate, paying crude H*D instead of its square root here. -/
lemma band_load {Y : Type} {Y₀ : ℕ → Type}
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {r r' A : ℝ} {f : AsymptoticVector3 → Y}
    (hni : NearlyInternalOn f (cylinder W)) (hs : Function.support f ∩ cylinder W ⊆ S)
    (hA : 0 ≤ A) (hb : ∀ x ∈ S, ‖f x‖ ≤ A)
    (hr : 0 < r) (hr1 : r ≤ 1) (hr' : 0 < r') (hle : r' * (H * D) ≤ r)
    (hf : ∀ x ∈ S, ∀ v : AsymptoticVector3, ‖v‖ ≤ r → Disc (fun z : 𝓡 => f (x + z • v))) :
    Band r' (Fold.load R.final (cylinder W) f) A :=
  (h.setting hS).band (h.fits_load _) hni hs hA hb hr hr1 hf hr'
    (by rw [← div_eq_mul_inv]; exact (le_div_iff₀ h.max_pos).mpr hle)

end Law
end Asymptotic.Wind.Root

/-! ## Preliminary bounds -/

namespace LaunchDepth.Spool

variable {e : EvalParams} {δ M : ℝ}

lemma Fit.smallCurl {s : Spool} (h : Fit e δ s) : s.w.SmallCurl e :=
  fun b p => (h.curl b p).trans (by trop [e.one_lt, h.pos, h.small])

namespace Pad

variable {f g : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

lemma const {g : AsymptoticVector3 → AsymptoticVector3}
    (hb : Band e.R⁻¹ g M) (hs : InTube g (1 / 2)) :
    Pad e M (fun _ => g) :=
  ⟨fun _ => hb, fun _ => hs, fun _ => Disc.const _⟩

lemma freeze (hf : Pad e M f) : Pad e M (fun _ => f 0) :=
  .const (hf.band (by simp)) (hf.tube (by simp))

lemma sub (hf : Pad e M f) (hg : Pad e M g) : Pad e M (fun z q => f z q - g z q) where
  band hz := (hf.band hz).sub (hg.band hz)
  tube hz := InTube.of_zero fun q hq => by
    rw [(hf.tube hz).eq_zero hq, (hg.tube hz).eq_zero hq, sub_zero]
  disc q := (hf.disc q).sub (hg.disc q)

end Pad

/-- Starting the weak estimate, with no divergence term. -/
lemma Plot.negative {f : 𝓡 → Spool} (hp : Plot f)
    (hf : ∀ z, ‖z‖ < 1 → (f z).Fit e δ) (cheap : e.L⁻¹ ^ 48 * δ ^ 2 ≤ M) (b) :
    Negative e M (fun z => (f z).w.N b - (f 0).w.N b) := by
  have d : Pad e M (fun z => (f z).w.N b) := {
    band := fun h => ((hf _ h).state.bN b).rebind fun q =>
      ((hf _ h).N b q).trans cheap
    tube := fun h => (hf _ h).supp_N b
    disc := fun q => (hp.1 b q).snd }
  have zero : Pad e M (fun _ _ => 0) := by simpa using d.sub d
  refine ⟨_, _, _, d.sub d.freeze, zero, zero, ?_⟩
  intros
  rw [dirDerivWithin_const, dirDerivWithin_const, add_zero, add_zero]
  rfl

end LaunchDepth.Spool
end VorticityPreparation

end

end OAI.MathematicalPhysics.NavierStokes
