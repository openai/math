module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Continue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.ReductionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.GalerkinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Est
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Wave continuation

Maximal C^10 solutions of first-order symmetrizable hyperbolic systems.
We use the perturbation theory about a regular solution. By changing speed
(even vanishing or negative speeds are allowed at the first-order level)
we get two consequences:

1. Short-time solution from admissible data, also in a family (giving
   continuation when approaching admissible data).
2. Startup from a limit solution existing for t ≥ τ: if the inputs
   converge on t ≥ τ, the solutions in a family exist up to arbitrarily
   large standard times and converge on compacts for t > τ.
   This avoids requiring control on an open interval extending back
   past the Cauchy surface.

We also use the regularity theorem to upgrade these maximal solutions, then
apply the a priori bound for waves and obtain the continuation criterion at
first derivative level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.First

set_option autoImplicit false

noncomputable section
open Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed

open SmoothBranching.Extensions Ultra.NearJet.Extensions

open Ultra

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- We use pointwise germs to include closed time edges in constructions. -/
structure Sol (S : VarSymSystem P E) (p : V 4 → P) (J : Set ℝ) (u : V 4 → E) : Prop where
  per : PerOn J u
  cd : ∀ y ∈ slab J, ContDiffAt ℝ 10 u y
  dom : ∀ y ∈ slab J, (p y, u y) ∈ S.dom
  resid : ∀ y ∈ slab J, S.resid p u y = 0

/-- Solution on an open interval with regular parameters. -/
structure Path (S : VarSymSystem P E) (p : V 4 → P) (J : Set ℝ) (u : V 4 → E) : Prop
    extends Sol S p J u where
  isOpen : IsOpen J
  connected : J.OrdConnected
  params : ∀ y ∈ slab J, ContDiffAt ℝ 1 p y

/-- Unpointed maximality: any other path within ambient interval meeting it
is a restriction. -/
structure MaxPath (S : VarSymSystem P E) (p : V 4 → P) (I J : Set ℝ) (u : V 4 → E) : Prop
    extends Path S p J u where
  subset : J ⊆ I
  contains {J' v t} (hv : Path S p J' v) (hsub : J' ⊆ I)
    (ht : t ∈ J ∩ J') (he : slice u t = slice v t) :
    J' ⊆ J ∧ EqOn u v (slab J')

section Glue

variable {S : VarSymSystem P E} {p : V 4 → P} {I J K : Set ℝ}
  {u v : V 4 → E}

lemma Sol.mono (hu : Sol S p J u) (h : K ⊆ J) : Sol S p K u :=
  ⟨hu.per.mono h, fun y hy => hu.cd y (h hy), fun y hy => hu.dom y (h hy),
    fun y hy => hu.resid y (h hy)⟩

private lemma resid_congr {y : V 4} (he : u =ᶠ[𝓝 y] v) :
    S.resid p u y = S.resid p v y := by
  simp only [VarSymSystem.resid, pd, he.fderiv_eq, he.eq_of_nhds]

variable [FiniteDimensional ℝ E]

lemma Path.unq (hu : Path S p J u) (hv : Path S p K v) {τ : ℝ}
    (hτ : τ ∈ J ∩ K) (he : slice u τ = slice v τ) :
    EqOn u v (slab (J ∩ K)) := by
  exact S.periodic_unique (hu.isOpen.inter hv.isOpen)
    (hu.connected.inter hv.connected).isPreconnected
    (fun _ hx => hu.params _ hx.1)
    (fun _ hx => (hu.cd _ hx.1).of_le (by decide))
    (fun _ hx => (hv.cd _ hx.2).of_le (by decide))
    (hu.per.mono inter_subset_left) (hv.per.mono inter_subset_right)
    (fun _ hx => hu.dom _ hx.1) (fun _ hx => hu.resid _ hx.1) (fun _ hx => hv.resid _ hx.2) hτ he

private lemma maxMark (hu : Path S p J u) (hJI : J ⊆ I) {τ : ℝ} (hτ : τ ∈ J) :
    ∃ K v, Path S p K v ∧ K ⊆ I ∧ τ ∈ K ∧ slice v τ = slice u τ ∧
      ∀ L w, Path S p L w → L ⊆ I → τ ∈ L → slice w τ = slice u τ → L ⊆ K := by
  let Q L w := Path S p L w ∧ L ⊆ I ∧ τ ∈ L ∧ slice w τ = slice u τ
  have hu' : Q J u := ⟨hu, hJI, hτ, rfl⟩
  let K := {t | ∃ L w, Q L w ∧ t ∈ L}
  choose! L w hw hm using show ∀ t ∈ K, ∃ L w, Q L w ∧ t ∈ L from fun _ ht => ht
  have sub {L w} (h : Q L w) : L ⊆ K := fun _ ht => ⟨L, w, h, ht⟩
  let v (y : V 4) := w (y 0) y
  have eqn {M z} (h : Q M z) : EqOn v z (slab M) := by
    intro y hy
    have ht := sub h hy
    obtain ⟨hw, -, hτ, he⟩ := hw _ ht
    exact hw.unq h.1 ⟨hτ, h.2.2.1⟩ (he.trans h.2.2.2.symm) ⟨hm _ ht, hy⟩
  have near y (hy : y ∈ slab K) : v =ᶠ[𝓝 y] w (y 0) :=
    (eqn (hw _ hy)).eventuallyEq_of_mem
      ((isOpen_slab (hw _ hy).1.isOpen).mem_nhds (hm _ hy))
  refine ⟨K, v, ?_, (fun _ ht => (hw _ ht).2.1 (hm _ ht)), sub hu' hτ,
    eqOn_slab_iff.mp (eqn hu') τ hτ, fun _ _ h1 h2 h3 h4 => sub ⟨h1, h2, h3, h4⟩⟩
  refine {
    per := fun t ht => ((hw t ht).1.per.congr (eqn (hw _ ht))) t (hm _ ht)
    cd := fun y hy =>
      ((hw _ hy).1.cd y (hm _ hy)).congr_of_eventuallyEq (near _ hy)
    dom := fun y hy => (hw _ hy).1.dom y (hm _ hy)
    resid := fun y hy => (resid_congr (near _ hy)).trans ((hw _ hy).1.resid y (hm _ hy))
    isOpen := isOpen_iff_mem_nhds.mpr fun t ht =>
      mem_of_superset ((hw t ht).1.isOpen.mem_nhds (hm t ht)) (sub (hw _ ht))
    connected := ⟨fun _ hx _ hy z hz => ?_⟩
    params := fun y hy => (hw _ hy).1.params y (hm _ hy) }
  rcases le_total z τ with h|h
  · exact sub (hw _ hx) ((hw _ hx).1.connected.out (hm _ hx) (hw _ hx).2.2.1 ⟨hz.1, h⟩)
  · exact sub (hw _ hy) ((hw _ hy).1.connected.out (hw _ hy).2.2.1 (hm _ hy) ⟨h, hz.2⟩)

private lemma Path.maximum (hu : Path S p J u) (hJI : J ⊆ I) {τ : ℝ} (hτ : τ ∈ J) :
    ∃ K v, MaxPath S p I K v ∧ τ ∈ K ∧ slice v τ = slice u τ := by
  obtain ⟨K, v, hv, hvI, hτ', he, hmax⟩ := maxMark hu hJI hτ
  refine ⟨K, v, ⟨hv, hvI, ?_⟩, hτ', he⟩
  intro L w t hw hsub ht e
  obtain ⟨M, z, hz, hzI, ht', e', hmax'⟩ := maxMark hv hvI ht.1
  have hτ'' := hmax' _ _ hv hvI ht.1 rfl hτ'
  have hMK := hmax _ _ hz hzI hτ''
    ((eqOn_slab_iff.mp (hz.unq hv ⟨ht', ht.1⟩ e') τ ⟨hτ'', hτ'⟩).trans he)
  have hLK := (hmax' _ _ hw hsub ht.2 e.symm).trans hMK
  exact ⟨hLK, fun _ hy => hv.unq hw ht e ⟨hLK hy, hy⟩⟩

end Glue

noncomputable section Speed

private def speed (S : VarSymSystem P E) : VarSymSystem (ℝ × P) E where
  dom := (fun z => (z.1.2, z.2)) ⁻¹' S.dom
  A i z := z.1.1 • S.A i (z.1.2, z.2)
  F z := z.1.1 • S.F (z.1.2, z.2)
  B z := S.B (z.1.2, z.2)
  open_dom := S.open_dom.preimage (continuous_fst.snd.prodMk continuous_snd)
  smooth_A i := contDiffOn_fst.fst.smul
    ((S.smooth_A i).comp (contDiffOn_fst.snd.prodMk contDiffOn_snd) (mapsTo_preimage ..))
  smooth_F := contDiffOn_fst.fst.smul
    (S.smooth_F.comp (contDiffOn_fst.snd.prodMk contDiffOn_snd) (mapsTo_preimage ..))
  smooth_B :=
    S.smooth_B.comp (contDiffOn_fst.snd.prodMk contDiffOn_snd) (mapsTo_preimage ..)
  energy _ hz := S.energy _ hz
  sym i z hz a b := by
    simp only [smul_apply, map_smul]
    rw [S.sym i _ hz a b]

private def play (a : ℝ → ℝ) (y : V 4) : V 4 :=
  tx (a (y 0)) (sp y)

private def track (a a' : ℝ → ℝ) (p : V 4 → P) (y : V 4) : ℝ × P :=
  (a' (y 0), p (play a y))

private lemma play_tx (a : ℝ → ℝ) (t : ℝ) (x : V 3) :
    play a (tx t x) = tx (a t) x := by simp [play]

private lemma slice_play {α : Type} (a : ℝ → ℝ) (f : V 4 → α) (t : ℝ) :
    slice (f ∘ play a) t = slice f (a t) :=
  funext fun x => congrArg f (play_tx a t x)

private lemma per_play {α : Type} {a : ℝ → ℝ} {f : V 4 → α} {J K : Set ℝ}
    (hf : PerOn J f) (ha : MapsTo a K J) :
    PerOn K (f ∘ play a) := by
  intro t ht
  rw [slice_play]
  exact hf _ (ha ht)

variable {S : VarSymSystem P E} {p : V 4 → P} {J K : Set ℝ}
  {u v : V 4 → E} {a a' : ℝ → ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private lemma per_track (hp : PerOn J p) (ha : MapsTo a K J) :
    PerOn K (track a a' p) :=
  PerOn.prodMk (f := fun y => a' (y 0)) (fun _ _ _ _ => rfl) (per_play hp ha)

private lemma cd_play {n : ℕ∞ω} {y : V 4} (ha : ContDiffAt ℝ n a (y 0)) :
    ContDiffAt ℝ n (play a) y :=
  (ha.comp y (contDiff_apply ..).contDiffAt).tx contDiff_sp.contDiffAt

private lemma resid_play {y : V 4} (ha : ContDiffAt ℝ 1 a (y 0))
    (ha' : HasDerivAt a (a' (y 0)) (y 0)) (hu : DifferentiableAt ℝ u (play a y)) :
    (speed S).resid (track a a' p) (u ∘ play a) y =
      a' (y 0) • S.resid p u (play a y) := by
  obtain ⟨t,x,rfl⟩ : ∃ t x, tx t x = y := ⟨_,_,tx_sp y⟩
  have hv := hu.comp _ ((cd_play ha).differentiableAt one_ne_zero)
  rw [play_tx] at hu
  have hd : pd 0 (u ∘ play a) (tx t x) = a' t • pd 0 u (tx (a t) x) := by
    refine (hasDerivAt_tx_left hv).unique ?_
    simp only [Function.comp_apply, play_tx]
    exact (hasDerivAt_tx_left hu).scomp (h := a) t ha'
  have hs (i : Fin 3) :
      pd i.succ (u ∘ play a) (tx t x) = pd i.succ u (tx (a t) x) := by
    rw [← pd_tx_right hv, ← pd_tx_right hu]
    simp only [Function.comp_apply, play_tx]
  simp only [VarSymSystem.resid, speed, track, hd, hs, smul_sub, Finset.smul_sum, smul_apply,
    Function.comp_apply, play_tx, tx_zero]

private lemma Sol.play' (hu : Sol S p J u) (hmap : MapsTo a K J)
    (ha : ∀ t ∈ K, ContDiffAt ℝ 10 a t)
    (ha' : ∀ t ∈ K, HasDerivAt a (a' t) t) :
    Sol (speed S) (track a a' p) K (u ∘ play a) where
  per := per_play hu.per hmap
  cd y hy := (hu.cd (play a y) (hmap hy)).comp _ (cd_play (ha _ hy))
  dom y hy := hu.dom (play a y) (hmap hy)
  resid y hy := by
    rw [resid_play ((ha _ hy).of_le (by decide)) (ha' _ hy)
      ((hu.cd _ (hmap hy)).differentiableAt (by decide)), hu.resid _ (hmap hy), smul_zero]

/-- Undo a clock change on an invertible branch. -/
private lemma Sol.unplay {b : ℝ → ℝ} (hv : Sol (speed S) (track a a' p) K v)
    (hmap : MapsTo b J K) (hb : ∀ t ∈ J, ContDiffAt ℝ 10 b t)
    (ha : ContDiff ℝ 1 a) (ha' : ∀ t, HasDerivAt a (a' t) t)
    (hne : ∀ t ∈ J, a' (b t) ≠ 0) (hr : ∀ t ∈ J, a (b t) = t)
    (hl : ∀ t ∈ J, ∀ᶠ s in 𝓝 (b t), b (a s) = s) :
    Sol S p J (v ∘ play b) := by
  have cd y (hy : y ∈ slab J) :=
    (hv.cd (play b y) (hmap hy)).comp _ (cd_play (hb _ hy))
  have he y (hy : y ∈ slab J) : play a (play b y) = y := by
    simp only [play, tx_zero, sp_tx, hr _ hy, tx_sp]
  refine ⟨per_play hv.per hmap, cd, fun y hy => ?_, fun y hy => ?_⟩
  · have h : (p (play a (play b y)), v (play b y)) ∈ S.dom :=
      hv.dom (play b y) (hmap hy)
    rwa [he y hy] at h
  · have hvl : ((v ∘ play b) ∘ play a) =ᶠ[𝓝 (play b y)] v := by
      have ht : Tendsto (fun z : V 4 => z 0) (𝓝 (play b y)) (𝓝 (b (y 0))) :=
        (continuous_apply _).continuousAt
      filter_upwards [ht.eventually (hl _ hy)] with z hz
      simp only [Function.comp_apply, play, tx_zero, sp_tx, hz, tx_sp]
    have hu : DifferentiableAt ℝ (v ∘ play b) (play a (play b y)) := by
      rw [he y hy]; exact (cd y hy).differentiableAt (by decide)
    have h := resid_play (S := S) (p := p) ha.contDiffAt (ha' _) hu
    rw [resid_congr hvl, hv.resid _ (hmap hy), he y hy] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (hne _ hy)

end Speed

section Perturb
open Ultra.Extensions

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]
  {S : VarSymSystem P E}

private lemma perturb {k : ℕ} (hk : 10 ≤ k) {I : Set ℝ} (hI : IsOpen I)
    {a b : ℝ} (hsub : Icc a b ⊆ I) (hz : 0 ∈ Ioo a b)
    {p₀ : V 4 → P} {u₀ : V 4 → E}
    (hp₀ : PerOn I p₀) (hu₀ : Sol S p₀ I u₀)
    (hc₀ : ContDiffOn ℝ (k + 10 : ℕ) u₀ (slab I))
    {p : Hy (V 4 → P)} {d : Hy (V 3 → E)}
    (hp : TendsCOn (k + 10 : ℕ) uf @p p₀ (slab I))
    (hd : TendsCOn (k + 10 : ℕ) uf @d (slice u₀ 0) univ)
    (hper : Ev (PerOn I p)) (hde : Ev (IsPeriodic d)) :
    ∃ u : Hy (V 4 → E), TendsCOn k uf @u u₀ (slab (Ioo a b)) ∧
      Ev (Sol S p (Ioo a b) u ∧ slice u 0 = d) := by
  rw [Nat.cast_add, Nat.cast_ofNat] at hp hd hc₀
  have hg : TendsCOn (k + 10) uf (fun _ _ => 0) (S.resid p₀ u₀) (slab I) :=
    fun _ hx => contDiffAt_const.tendsCAt.congr (.of_forall fun _ => rfl)
      (((isOpen_slab hI).eventually_mem hx).mono fun _ hy => (hu₀.resid _ hy).symm)
  obtain ⟨u, htu, hu⟩ := VarSymAPI.solve S (k := k) (by omega) hI hsub hz hp₀ hu₀.per hc₀
    hu₀.dom hp hd hg ((hper.and hde).mono fun h => ⟨h.1, h.2, .const _⟩)
  refine ⟨u inferInstance, htu, ?_⟩
  filter_upwards [hu] with i hi
  obtain ⟨hp, hc, hd, he, hr, -⟩ := hi
  exact ⟨⟨hp, fun y hy => (hc.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hy)).of_le
    (by exact_mod_cast hk), hd, fun _ hy => hr hy⟩, he⟩

private lemma short {I : Set ℝ} (hI : IsOpen I)
    {p : V 4 → P} (hp : PerOn I p) (hc : ContDiffOn ℝ 20 p (slab I))
    {b : ℝ} (hb : b ∈ I) {t δ : Hy ℝ} (ht : Near (𝓝 b) t) (hδ : Near (𝓝 0) δ)
    (hpos : Ev (0 < δ))
    {d₀ : V 3 → E} {d : Hy (V 3 → E)}
    (hper₀ : IsPeriodic d₀) (hdom : ∀ x, (p (tx b x), d₀ x) ∈ S.dom)
    (hper : Ev (IsPeriodic d)) (hd : TendsCOn 20 uf @d d₀ univ) :
    Ev (∃ J u, Path S p J u ∧ J ⊆ I ∧ t ∈ J ∧ t + δ ∈ J ∧ slice u t = d) := by
  let K := Ioo (-3 : ℝ) 3
  let a : Hy (ℝ → ℝ) := fun s => t + δ * s
  let a₀ (s : ℝ) := b + 0 * s
  have ha₀ s : a₀ s = b := by simp [a₀]
  have hmap₀ : MapsTo a₀ K I := fun s _ => by rw [ha₀]; exact hb
  have hmap : Ev (MapsTo a K I) := by
    change Ev (∀ s ∈ K, a s ∈ I)
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
    obtain ⟨s₀, -, hs⟩ := isCompact_Icc.exists_near (hs.mono fun h => Ioo_subset_Icc_self h)
    have : Near (𝓝 (a₀ s₀)) (a s) := ht.add (hδ.mul hs)
    rw [ha₀] at this
    exact this.open hI hb
  let q := track a₀ (fun _ => 0) p
  have htq : TendsCOn (20 : ℕ) uf (fun _ => track a (fun _ => δ) p) q (slab K) := by
    intro y hy
    refine .of_nearJet fun z hz => ?_
    have hz' := NearJet.id (n := 20) hz
    have hp' : NearJet 20 (play a) (play a₀) z y :=
      (((NearJet.const ht hz).add ((NearJet.const hδ hz).mul (hz'.apply 0))).prodMk
        (hz'.clm (spCLM 3))).post (g := txCLE 3) (txCLE 3).contDiff.contDiffAt
    exact (NearJet.const hδ hz).prodMk (hp'.post
      (hc.contDiffAt ((isOpen_slab hI).mem_nhds (hmap₀ hy))))
  let v (y : V 4) := d₀ (sp y)
  have he (s : ℝ) : slice v s = d₀ := funext fun x => congrArg d₀ (sp_tx s x)
  have cd : ContDiff ℝ 20 d₀ :=
    contDiff_iff_contDiffAt.mpr fun x => (hd x trivial).contDiffAt
  have cv : ContDiff ℝ 20 v := cd.comp contDiff_sp
  have hv : Sol (speed S) q K v := by
    refine ⟨fun t _ => (he t).symm ▸ hper₀, fun _ _ => (cv.of_le (by decide)).contDiffAt, ?_, ?_⟩
    · intro y _
      change (p (tx (a₀ _) (sp y)), d₀ (sp y)) ∈ S.dom
      rw [ha₀]; exact hdom _
    · intro y _
      simp [VarSymSystem.resid, speed, q, track, v, pd_fun_comp (cd.differentiable (by decide) _)
        (differentiable_sp _), pd_sp, sp_single_zero]
  obtain ⟨u, -, hu⟩ := perturb (k := 10) le_rfl isOpen_Ioo
    (Icc_subset_Ioo (by norm_num : (-3 : ℝ) < -2) (by norm_num : (2 : ℝ) < 3))
    (by norm_num) (per_track hp hmap₀) hv cv.contDiffOn htq (by rw [he]; exact hd)
    (hmap.mono fun h => per_track hp h) hper
  filter_upwards [hu, hmap, hpos] with i hu hm hp
  let c (r : ℝ) := (r - t) / δ
  have hr (r) : a (c r) = r := by
    simp [a, c, mul_div_cancel₀ _ hp.ne']
  have hl (s) : c (a s) = s := by simp [a, c, hp.ne']
  let J := Ioo (a (-2)) (a 2)
  have ha : StrictMono a := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h hp) _
  have hall (r) : c r ∈ Ioo (-2) 2 ↔ r ∈ J := by
    rw [mem_Ioo, ← ha.lt_iff_lt, ← ha.lt_iff_lt (a := c r), hr]
    rfl
  have hJ : J ⊆ I := fun r h => by
    rw [← hr r]
    exact hm ((Ioo_subset_Ioo (by norm_num) (by norm_num)) ((hall r).mpr h))
  have hz : c t = 0 := by simp [c]
  refine ⟨J, u ∘ play c, ⟨?_, isOpen_Ioo, ordConnected_Ioo,
    fun _ hy => (hc.contDiffAt ((isOpen_slab hI).mem_nhds (hJ hy))).of_le (by decide)⟩,
    hJ, (hall _).mp (by rw [hz]; norm_num), (hall _).mp ?_, ?_⟩
  · refine hu.1.unplay (fun r => (hall r).mpr) ?_ ?_ ?_ (fun _ _ => hp.ne')
      (fun r _ => hr r) (fun _ _ => .of_forall hl)
    · exact fun _ _ => ((contDiff_id.sub contDiff_const).div_const _).contDiffAt
    · exact contDiff_const.add (contDiff_const.mul contDiff_id)
    · intro s
      exact (hasDerivAt_const_mul δ).const_add t
  · norm_num [c, hp.ne']
  · rw [slice_play, hz, hu.2]

variable {I : Set ℝ} {p : V 4 → P}

lemma exists_maxPath (hI : IsOpen I) (hp : PerOn I p)
    (hc : ContDiffOn ℝ 20 p (slab I))
    {τ : ℝ} (hτ : τ ∈ I) {d : V 3 → E} (hper : IsPeriodic d)
    (hd : ContDiff ℝ 20 d) (hdom : ∀ x, (p (tx τ x), d x) ∈ S.dom) :
    ∃ J u, MaxPath S p I J u ∧ τ ∈ J ∧ slice u τ = d := by
  obtain ⟨δ, hδ⟩ := exists_near (𝓝[>] (0 : ℝ))
  obtain ⟨_, J, u, hu, hsub, ht, -, he⟩ := (short hI hp hc hτ (.const _) hδ.of_within
    hδ.mem_of_within hper hdom (.of_forall hper) (fun _ _ => hd.contDiffAt.tendsCAt)).exists
  obtain ⟨_, _, hm, hτ, he'⟩ := hu.maximum hsub ht
  exact ⟨_, _, hm, hτ, he'.trans he⟩

/-- If the time slices converge in C20 along a net approaching b from the left,
with admissible limit state, b belongs to the maximal interval. -/
lemma MaxPath.restart {J : Set ℝ} {u : V 4 → E} (hu : MaxPath S p I J u)
    (hI : IsOpen I) (hp : PerOn I p) (hc : ContDiffOn ℝ 20 p (slab I))
    {b : ℝ} (hb : b ∈ I) {t : Hy ℝ} (ht : Near (𝓝 b) t) (hm : Ev (t ∈ J ∧ t < b))
    {d : V 3 → E} (hd : TendsCOn 20 uf (fun _ => slice u t) d univ)
    (hdom : ∀ x, (p (tx b x), d x) ∈ S.dom) : b ∈ J := by
  have hδ : Near (𝓝 0) (b - t) := by simpa only [sub_self] using (Near.const b).sub ht
  have hper : IsPeriodic d := by
    intro x i
    exact ((hd _ trivial).near (.const _)).eq_of_eq ((hd _ trivial).near (.const _))
      (hm.mono fun h => hu.per _ h.1 x i)
  obtain ⟨_, hm, K, v, hv, hsub, hK, hbK, he⟩ := (hm.and
    (short hI hp hc hb ht hδ (hm.mono fun h => sub_pos.mpr h.2)
      hper hdom (hm.mono fun h => hu.per _ h.1) hd)).exists
  rw [add_sub_cancel] at hbK
  exact (hu.contains hv hsub ⟨hm.1, hK⟩ he.symm).1 hbK

end Perturb

section Startup

private def clock (τ s : ℝ) := τ + s^2
private def slope (s : ℝ) := 2 * s
private def root (τ t : ℝ) := Real.sqrt (t - τ)

private lemma clock_cd {n : ℕ∞ω} {τ : ℝ} : ContDiff ℝ n (clock τ) :=
  contDiff_const.add (contDiff_id.pow 2)

private lemma slope_cd {n : ℕ∞ω} : ContDiff ℝ n slope :=
  contDiff_const.mul contDiff_id

private lemma clock_der {τ : ℝ} (s : ℝ) : HasDerivAt (clock τ) (slope s) s := by
  have hd : HasDerivAt (fun x => x^2) (slope s) s := by simpa [slope] using hasDerivAt_pow 2 s
  exact hd.const_add τ

private lemma clock_zero (τ : ℝ) : clock τ 0 = τ := by simp [clock]

private lemma clock_ge (τ s : ℝ) : τ ≤ clock τ s := le_add_of_nonneg_right (sq_nonneg s)

private lemma clock_root {τ t : ℝ} (h : τ ≤ t) : clock τ (root τ t) = t := by
  rw [clock, root, Real.sq_sqrt (sub_nonneg.mpr h), add_sub_cancel]

private lemma root_clock (τ : ℝ) {s : ℝ} (h : 0 ≤ s) : root τ (clock τ s) = s := by
  rw [root, clock, add_sub_cancel_left, Real.sqrt_sq h]

private lemma root_pos {τ t : ℝ} (h : τ < t) : 0 < root τ t :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

private lemma root_cd {τ t : ℝ} {n : ℕ∞ω} (h : τ < t) : ContDiffAt ℝ n (root τ) t :=
  (contDiffAt_id.sub contDiffAt_const).sqrt (sub_pos.mpr h).ne'

variable {S : VarSymSystem P E} {τ : ℝ}

/-- If a warped solution exists up to clock time b, the original maximal
solution reaches all times below τ+b². First uniqueness near τ, then
undo the clock at positive times. -/
private lemma matchWarp [FiniteDimensional ℝ E]
    {I J : Set ℝ} {u v : V 4 → E} {p : V 4 → P} (hI : Ici τ ⊆ I)
    (hp : ∀ y ∈ slab (Ici τ), ContDiffAt ℝ 1 p y)
    (hu : MaxPath S p I J u) (hτ : τ ∈ J)
    {b : ℝ} (hb : 0 < b)
    (hv : Sol (speed S) (track (clock τ) slope p) (Ioo (-b) b) v)
    (he : slice v 0 = slice u τ) :
    Ioo τ (clock τ b) ⊆ J ∧
      EqOn u (v ∘ play (root τ)) (slab (Ioo τ (clock τ b))) := by
  let L := Ioo (-b) b
  have hL : 0 ∈ L := ⟨neg_neg_of_pos hb, hb⟩
  have hJ := clock_cd (n := 1) (τ := τ) |>.continuous.continuousAt (x := 0)
  obtain ⟨a, c, hz, hac⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds hL)
      (hJ (hu.isOpen.mem_nhds (by rwa [clock_zero]))))
  have params y : ContDiffAt ℝ 1 (track (clock τ) slope p) y :=
    ((slope_cd.comp (contDiff_apply ..)).contDiffAt (x := y)).prodMk
      ((hp (play _ y) (clock_ge _ _)).comp y (cd_play clock_cd.contDiffAt))
  have hv' : Path (speed S) (track (clock τ) slope p) L v :=
    ⟨hv, isOpen_Ioo, ordConnected_Ioo, fun y _ => params y⟩
  have hu' : Path (speed S) (track (clock τ) slope p) (Ioo a c) (u ∘ play (clock τ)) :=
    ⟨hu.toSol.play' (fun _ h => (hac h).2) (fun _ _ => clock_cd.contDiffAt) (fun s _ => clock_der s),
      isOpen_Ioo, ordConnected_Ioo, fun y _ => params y⟩
  obtain ⟨s, hs, hc⟩ := exists_between hz.2
  have hs' : s ∈ Ioo a c := ⟨hz.1.trans hs, hc⟩
  have he' := eqOn_slab_iff.mp (hu'.unq hv' ⟨hz, hL⟩ (by rw [he, slice_play, clock_zero]))
    s ⟨hs', (hac hs').1⟩
  rw [slice_play] at he'
  have mono : StrictMonoOn (clock τ) (Ici 0) :=
    fun _ hs _ _ h => add_lt_add_right (pow_lt_pow_left₀ h hs (by decide)) _
  let K := Ioo τ (clock τ b)
  have hk : clock τ s ∈ K :=
    ⟨(clock_zero τ).ge.trans_lt (mono self_mem_Ici hs.le hs), mono hs.le hb.le (hac hs').1.2⟩
  have map : MapsTo (root τ) K L := by
    intro t ht
    refine ⟨hL.1.trans (root_pos ht.1), ?_⟩
    rw [← mono.lt_iff_lt (root_pos ht.1).le hb.le, clock_root ht.1.le]
    exact ht.2
  refine hu.contains (J' := K) ?_ (fun _ h => hI h.1.le) ⟨(hac hs').2, hk⟩
    (by rw [he', slice_play, root_clock _ hs.le])
  refine ⟨?_, isOpen_Ioo, ordConnected_Ioo, fun _ h => hp _ h.1.le⟩
  exact hv.unplay map (fun _ ht => root_cd ht.1) clock_cd clock_der
    (fun _ ht => mul_ne_zero (by norm_num) (root_pos ht.1).ne') (fun _ ht => clock_root ht.1.le)
    fun _ ht => (eventually_ge_nhds (root_pos ht.1)).mono fun _ => root_clock _

/-- One-sided stability. The hypothesis on parameters is convergence of jets
at varying points with time ≥ τ only (plus eventual admissibility on an
interval, which need not extend behind τ by a fixed amount). -/
lemma startup [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]
    {k : ℕ} (hk : 10 ≤ k)
    {p₀ : V 4 → P} {u₀ : V 4 → E} (hp₀ : PerOn (Ici τ) p₀)
    (hu₀ : Sol S p₀ (Ici τ) u₀)
    (hc₀ : ∀ y ∈ slab (Ici τ), ContDiffAt ℝ (k + 10 : ℕ) u₀ y)
    {I J : Hy (Set ℝ)} {u : Hy (V 4 → E)} {p : Hy (V 4 → P)}
    (hu : Ev (MaxPath S p I J u ∧ τ ∈ J ∧ Ici τ ⊆ I))
    (hper : Ev (PerOn (Ici τ) p))
    (hc : Ev (∀ y ∈ slab (Ici τ), ContDiffAt ℝ 1 p y))
    (hp : ∀ {y : Hy (V 4)} {y₀ : V 4}, Near (𝓝 y₀) y → Ev (τ ≤ y 0) →
      NearJet (k + 10) p p₀ y y₀)
    (hd : TendsCOn (k + 10 : ℕ) uf (fun _ => slice u τ) (slice u₀ τ) univ)
    {y : Hy (V 4)} {y₀ : V 4} (hy : Near (𝓝 y₀) y) (ht : τ < y₀ 0) :
    Ev (y 0 ∈ J) ∧ NearJet k u u₀ y y₀ := by
  have hq : TendsCOn (k + 10 : ℕ) uf (fun _ => track (clock τ) slope p)
      (track (clock τ) slope p₀) (slab univ) := by
    refine fun z _ => .of_nearJet fun x hx => ?_
    have hj : NearJet (k + 10) (play (clock τ)) (play (clock τ)) x z :=
      (cd_play clock_cd.contDiffAt).nearJet hx
    exact ((slope_cd.comp (contDiff_apply ..)).contDiffAt.nearJet hx).prodMk
      (hj.andThen (hp hj.near (.of_forall (clock_ge _ _))))
  have hm : MapsTo (clock τ) univ (Ici τ) := fun _ _ => clock_ge _ _
  have huv := hu₀.play' hm (fun _ _ => clock_cd.contDiffAt) (fun _ _ => clock_der _)
  obtain ⟨t, ht'⟩ := exists_gt (y₀ 0)
  let b := root τ t
  have hb := root_pos (ht.trans ht')
  have hz : 0 ∈ Ioo (-b) b := ⟨neg_neg_of_pos hb, hb⟩
  have per : Ev (IsPeriodic (slice u τ)) := hu.mono fun h => h.1.per _ h.2.1
  obtain ⟨v, htv, hv⟩ := perturb hk isOpen_univ (subset_univ _) hz (per_track hp₀ hm) huv
    (fun z _ => ((hc₀ (play _ z) (clock_ge _ _)).comp _ (cd_play clock_cd.contDiffAt)).contDiffWithinAt)
    hq (by rw [slice_play, clock_zero]; exact hd) (hper.mono fun h => per_track h hm) per
  have hy₀ : y₀ ∈ slab (Ioo τ (clock τ b)) := ⟨ht, ht'.trans_le (clock_root (ht.trans ht').le).ge⟩
  have he : Ev (y 0 ∈ J ∧ v ∘ play (root τ) =ᶠ[𝓝 y] u) := by
    filter_upwards [hu, hc, hv, hy.open (isOpen_slab isOpen_Ioo) hy₀] with i h hc hv hy
    obtain ⟨hK, he⟩ := matchWarp h.2.2 hc h.1 h.2.1 hb hv.1 hv.2
    exact ⟨hK hy, he.symm.eventuallyEq_of_mem ((isOpen_slab isOpen_Ioo).mem_nhds hy)⟩
  have hr : play (root τ) y₀ ∈ slab (Ioo (-b) b) :=
    ⟨hz.1.trans (root_pos ht), Real.sqrt_lt_sqrt (sub_nonneg.mpr ht.le)
      (sub_lt_sub_right ht' _)⟩
  refine ⟨he.mono fun h => h.1, (((cd_play (root_cd ht)).nearJet hy).post_family
    (htv _ hr)).congr (he.mono fun h => h.2) ?_⟩
  filter_upwards [(isOpen_slab isOpen_Ioo).eventually_mem hy₀] with x hx
  simp only [Function.comp_apply, play, tx_zero, sp_tx, clock_root hx.1.le, tx_sp]

end Startup

/-! ## Wave equation as a first-order system

Given a fixed symmetric reduction, `Raw` keeps track of maximality at
the reduced level where we can use the restart and startup theorems above.
`field v` recovers the wave solution. -/

def asVar (S : SymSystem P E) : VarSymSystem P E where
  dom := S.dom
  A := S.A
  F := S.F
  B _ := S.sym.choose
  open_dom := S.open_dom
  smooth_A := S.smooth_A
  smooth_F := S.smooth_F
  smooth_B := contDiffOn_const
  energy _ _ := S.sym.choose_spec.1
  sym := S.sym.choose_spec.2

def field (v : V 4 → State E) (y : V 4) : E := (v y).1

variable {W : Wave P E} (R : Reduction W)

/-- Encode a state. -/
def encode (z : (P × E) × (Fin 4 → E)) : State E :=
  (z.1.2, R.enc z)

lemma cd_encode {m : ℕ∞ω} (hm : m ≤ ∞)
    {z : (P × E) × (Fin 4 → E)} (hz : z.1 ∈ W.dom) :
    ContDiffAt ℝ m (encode R) z :=
  contDiffAt_fst.snd.prodMk
    ((R.enc_smooth.contDiffAt ((W.open_dom.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)).of_le hm)

@[expose] public def cauchyGrad (d e : V 3 → E) (x : V 3) : Fin 4 → E :=
  Fin.cases (e x) fun i => pd i d x

def init (τ : ℝ) (p : V 4 → P) (d e : V 3 → E) (x : V 3) : State E :=
  encode R ((p (tx τ x), d x), cauchyGrad d e x)

structure Raw (n : ℕ∞ω) (I : Set ℝ) (τ : ℝ)
    (p : V 4 → P) (r : V 4 → E) (d e : V 3 → E)
    (J : Set ℝ) (v : V 4 → State E) : Prop where
  data : W.PerData n I τ p r d e
  mem : τ ∈ J
  path : MaxPath (asVar R.S) (pack p r) I J v
  initial : slice v τ = init R τ p d e

private lemma per_grad {u : V 4 → E} {I : Set ℝ} (hu : PerOn I u) (hI : IsOpen I) :
    PerOn I (grad u) :=
  .pi fun i => hu.pd hI i

private lemma cd_grad {u : V 4 → E} {x : V 4} {m n : ℕ∞ω}
    (hu : ContDiffAt ℝ n u x) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (grad u) x :=
  contDiffAt_pi.mpr fun i => hu.pd i hm

namespace Raw

variable {n m : ℕ∞ω} {I : Set ℝ} {τ : ℝ} {p : V 4 → P} {r : V 4 → E} {d e : V 3 → E}

section
variable (h : W.PerData n I τ p r d e)
include h

lemma per_pack : PerOn I (pack p r) :=
  (h.per_p.prodMk (per_grad h.per_p h.isOpen)).prodMk h.per_r

lemma cd_pack (hm : m + 1 ≤ n + 10) : ContDiffOn ℝ m (pack p r) (slab I) := by
  intro y hy
  have ny := (isOpen_slab h.isOpen).mem_nhds hy
  have hp := h.cd_p.contDiffAt ny
  have le : m ≤ n + 10 := le_self_add.trans hm
  exact (((hp.of_le le).prodMk (cd_grad hp hm)).prodMk
    ((h.cd_r.contDiffAt ny).of_le le)).contDiffWithinAt

lemma per_init : IsPeriodic (init R τ p d e) := by
  have hg : IsPeriodic (cauchyGrad d e) := by
    intro x l
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h.per_e _ _
    · change pd _ d (x + latt l) = _
      have he : (fun y => d (y + latt l)) = d := funext fun y => h.per_d y _
      rw [pd, ← fderiv_comp_add_right]
      exact congrArg (fun f => pd i f x) he
  exact (((h.per_p _ h.mem).prodMk h.per_d).prodMk hg).comp _

lemma cd_init (hm : m + 1 ≤ n + 10) : ContDiff ℝ m (init R τ p d e) := by
  have le : m ≤ n + 10 := le_self_add.trans hm
  have hg : ContDiff ℝ m (cauchyGrad d e) :=
    contDiff_pi.mpr (Fin.cases (h.cd_e.of_le le) fun i => h.cd_d.pd i hm)
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hp := h.cd_p.contDiffAt ((isOpen_slab h.isOpen).mem_nhds
    (show tx τ x ∈ slab I from h.mem))
  exact (cd_encode R (le.trans <| (add_le_add_left h.top 10).trans (by decide))
    (z := ((p (tx τ x), d x), _)) (h.dom x)).comp x
      ((((hp.of_le le).comp x (contDiffAt_const.tx contDiffAt_id)).prodMk
        (h.cd_d.of_le le).contDiffAt).prodMk hg.contDiffAt)

lemma low : 40 ≤ n + 10 := h.order.trans le_self_add

lemma exists_raw [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI] :
    ∃ J v, Raw R n I τ p r d e J v := by
  have hm : 20 + 1 ≤ n + 10 := le_trans (by decide) (low h)
  obtain ⟨J, v, hv, hτ, he⟩ := exists_maxPath (S := asVar R.S) h.isOpen (per_pack h)
    (cd_pack h hm) h.mem (per_init R h) (cd_init R h hm) fun x => (R.dom ..).mpr (h.dom x)
  exact ⟨J, v, h, hτ, hv, he⟩

end

lemma interval {J : Set ℝ} (h : IsOpen J) (hc : J.OrdConnected)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    ∃ a b, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Ioo a b ⊆ J := by
  have hmin : min s t ∈ J := by rcases min_choice s t with e|e <;> rwa [e]
  have hmax : max s t ∈ J := by rcases max_choice s t with e|e <;> rwa [e]
  obtain ⟨a, ha, hlt⟩ := ((h.eventually_mem hmin).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Iio (min s t)))).exists
  obtain ⟨b, hb, hgt⟩ := ((h.eventually_mem hmax).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi (max s t)))).exists
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hlt
  obtain ⟨h3, h4⟩ := max_lt_iff.mp hgt
  exact ⟨a, b, ⟨h1, h3⟩, ⟨h2, h4⟩, Ioo_subset_Icc_self.trans (hc.out ha hb)⟩

variable {R} {J : Set ℝ} {v : V 4 → State E}
  (h : Raw R n I τ p r d e J v)
include h

lemma per : PerOn J (field v) :=
  h.path.per.comp Prod.fst

lemma dom {y} (hy : y ∈ slab J) : (p y, field v y) ∈ W.dom :=
  (R.dom ..).mp (h.path.dom y hy)

lemma slice_val : slice (field v) τ = d :=
  funext fun x => congrArg Prod.fst (congrFun h.initial x)

private lemma dec_initial (x : V 3) :
    R.dec ((p (tx τ x), field v (tx τ x)), (v (tx τ x)).2) = cauchyGrad d e x := by
  have : v (tx τ x) = _ := congrFun h.initial x
  rw [field, this]
  exact R.dec_enc _ (h.data.dom _) _

private lemma recover {y} (hy : y ∈ slab J) :
    R.dec ((p y, field v y), (v y).2) = grad (field v) y ∧
      W.resid p (field v) y = r y := by
  have hi (z : V 4) (hz : z 0 = τ) (i : Fin 3) :
      R.dec ((p z, field v z), (v z).2) i.succ = pd i.succ (field v) z := by
    obtain ⟨x, rfl⟩ : ∃ x, tx τ x = z := ⟨sp z, by rw [← hz, tx_sp]⟩
    rw [h.dec_initial, ← pd_tx_right]
    · exact congrArg (fun f => pd i f x) h.slice_val.symm
    · exact (h.path.cd _ h.mem).fst.differentiableAt (by decide)
  obtain ⟨a, b, ht, hy, hab⟩ := interval h.path.isOpen h.path.connected h.mem hy
  have hab' := hab.trans h.path.subset
  obtain ⟨hg, hr⟩ := R.recover (p := p) (r := r) (v := v) ht
    ((h.data.cd_p.of_le (le_trans (by decide) (low h.data))).mono (slab_mono hab'))
    (fun _ hz => ((h.path.cd _ (hab hz)).of_le (by decide)).contDiffWithinAt)
    (h.data.per_p.mono hab') (h.path.per.mono hab)
    (h.data.cd_r.continuousOn.mono (slab_mono hab')) (fun _ hz => h.dom (hab hz)) hi
    (fun _ hz => h.path.resid _ (hab hz))
  exact ⟨hg hy, hr hy⟩

lemma state {y} (hy : y ∈ slab J) :
    encode R ((p y, field v y), grad (field v) y) = v y := by
  rw [← (h.recover hy).1]
  exact Prod.ext rfl (R.enc_dec _ (h.dom hy) _)

lemma resid : EqOn (W.resid p (field v)) r (slab J) :=
  fun _ hy => (h.recover hy).2

lemma slice_der : slice (pd 0 (field v)) τ = e :=
  funext fun x => congrFun ((h.recover (y := tx τ x) h.mem).1.symm.trans (h.dec_initial x)) 0

lemma restart [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]
    {b : ℝ} (hb : b ∈ I) {t : Hy ℝ} (ht : Near (𝓝 b) t) (hm : Ev (t ∈ J ∧ t < b))
    {z : V 3 → State E}
    (hz : TendsCOn 20 uf
      (fun _ => slice (fun y => (field v y, grad (field v) y)) t) z univ)
    (hdom : ∀ x, (p (tx b x), (z x).1) ∈ W.dom) : b ∈ J := by
  have hk : 20 + 1 ≤ n + 10 := le_trans (by decide) (low h.data)
  refine h.path.restart h.data.isOpen (per_pack h.data) (cd_pack h.data hk) hb ht hm
    (d := fun x => encode R ((p (tx b x), (z x).1), (z x).2)) ?_
    (fun x => (R.dom ..).mpr (hdom x))
  intro x₀ _
  refine TendsCAt.of_nearJet (n := 20) fun x hx => ?_
  have hp := h.data.cd_p.contDiffAt ((isOpen_slab h.data.isOpen).mem_nhds
    (show tx b x₀ ∈ slab I from hb))
  have hp' : NearJet 20 (slice p t) (slice p b) x x₀ :=
    ((NearJet.const ht hx).prodMk (.id hx)).post
      (g := fun y => p (tx y.1 y.2))
      ((hp.of_le (le_trans (show 20 ≤ _ by decide) hk)).comp (f := fun y => tx y.1 y.2)
        (b, x₀) (contDiffAt_fst.tx contDiffAt_snd))
  have hu := TendsCAt.nearJet (n := 20) (hz _ trivial) hx
  refine (((hp'.prodMk hu.fst).prodMk hu.snd).post
    (cd_encode R (by decide) (hdom x₀))).congr ?_ .rfl
  filter_upwards [hm] with i ht
  exact .of_forall fun y => h.state (y := tx t y) ht.1

end Raw

/-- Convergence conditions for startup of the periodic wave problem.
`u₀` is the comparison solution on the closed half-space with parameters `p₀`
and target residual `r₀`. For convenience standard comparison functions are
assumed periodic at all times. -/
public structure Base (W : Wave P E) (k : ℕ) (τ : ℝ)
    (p : Hy (V 4 → P)) (r : Hy (V 4 → E)) (d e : Hy (V 3 → E))
    (p₀ : V 4 → P) (r₀ u₀ : V 4 → E) : Prop where
  per_u : PerOn univ u₀
  per_p : PerOn univ p₀
  per_r : PerOn univ r₀
  cd : ∀ y ∈ slab (Ici τ), ContDiffAt ℝ (k + 11 : ℕ) u₀ y
  dom : ∀ y ∈ slab (Ici τ), (p₀ y, u₀ y) ∈ W.dom
  resid : EqOn (W.resid p₀ u₀) r₀ (slab (Ici τ))
  param {y : Hy (V 4)} {y₀ : V 4} : Near (𝓝 y₀) y → Ev (τ ≤ y 0) →
    NearJet (k + 11) p p₀ y y₀ ∧ NearJet (k + 10) r r₀ y y₀
  slice_jet {x : Hy (V 3)} {x₀ : V 3} : Near (𝓝 x₀) x →
    NearJet (k + 10) d (slice u₀ τ) x x₀ ∧
    NearJet (k + 10) (cauchyGrad d e) (slice (grad u₀) τ) x x₀

lemma Base.later {R : Reduction W}
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]
    {k : ℕ} (hk : 10 ≤ k) {τ : ℝ}
    {p : Hy (V 4 → P)} {r : Hy (V 4 → E)} {d e : Hy (V 3 → E)}
    {p₀ : V 4 → P} {r₀ u₀ : V 4 → E}
    (h : Base W k τ p r d e p₀ r₀ u₀)
    {n : ℕ∞ω} {I J : Hy (Set ℝ)} {v : Hy (V 4 → State E)}
    (hv : Ev (Raw R n I τ p r d e J v ∧ Ici τ ⊆ I))
    {y : Hy (V 4)} {y₀ : V 4} (hy : Near (𝓝 y₀) y) (ht : τ < y₀ 0) :
    Ev (y 0 ∈ J) ∧ NearJet k (field v) u₀ y y₀ := by
  have hp₀ y (ht : y ∈ slab (Ici τ)) : ContDiffAt ℝ (k + 11 : ℕ) p₀ y :=
    (h.param (.const y) (.of_forall ht)).1.cd₀
  have hpk : PerOn (Ici τ) (pack p₀ r₀) :=
    ((h.per_p.prodMk (per_grad h.per_p isOpen_univ)).prodMk h.per_r).mono (subset_univ _)
  let v₀ y := encode R ((p₀ y, u₀ y), grad u₀ y)
  have hlow : (10 : ℕ∞ω) ≤ (k + 10 : ℕ) := by exact_mod_cast (show 10 ≤ k + 10 by omega)
  have hle : ((k + 10 : ℕ) : ℕ∞ω) ≤ (k + 11 : ℕ) := Nat.cast_le.mpr (by omega)
  have htop : ((k + 10 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have cv y (hy : y ∈ slab (Ici τ)) : ContDiffAt ℝ (k + 10 : ℕ) v₀ y :=
    (cd_encode R htop (z := ((p₀ y, u₀ y), grad u₀ y)) (h.dom y hy)).comp
      (f := fun y => ((p₀ y, u₀ y), grad u₀ y)) y
      ((((hp₀ y hy).prodMk (h.cd y hy)).of_le hle).prodMk
        (cd_grad (h.cd y hy) (by exact_mod_cast le_rfl)))
  have sol : Sol (asVar R.S) (pack p₀ r₀) (Ici τ) v₀ := by
    refine ⟨(((h.per_p.prodMk h.per_u).prodMk (per_grad h.per_u isOpen_univ)).comp _).mono
      (subset_univ _), fun _ hy => (cv _ hy).of_le hlow,
      fun _ hy => (R.dom ..).mpr (h.dom _ hy), fun y hy => ?_⟩
    refine (R.resid r₀ ((hp₀ y hy).of_le (le_trans (by decide) (hlow.trans hle)))
      ((h.cd y hy).of_le (le_trans (by decide) (hlow.trans hle))) (h.dom _ hy)).trans ?_
    rw [h.resid hy, sub_self, map_zero]
  suffices Ev (y 0 ∈ J) ∧ NearJet k v v₀ y y₀ from ⟨this.1, this.2.fst⟩
  refine startup (I := I) (p := pack p r) hk hpk sol cv
    (hv.mono fun hv => ⟨hv.1.path, hv.1.mem, hv.2⟩)
    (hv.mono fun hv => (Raw.per_pack hv.1.data).mono hv.2) ?_ ?_ ?_ hy ht
  · filter_upwards [hv] with i hv
    intro y hy
    have h := hv.1.data
    exact (Raw.cd_pack h (le_trans (by decide) (Raw.low h))).contDiffAt
      ((isOpen_slab h.isOpen).mem_nhds (hv.2 hy))
  · intro y y₀ hy hτ
    obtain ⟨hp, hr⟩ := h.param hy hτ
    exact ((hp.of_le (by omega)).prodMk (hp.grad le_rfl)).prodMk hr
  · intro x₀ _
    refine .of_nearJet fun x hx => ?_
    obtain ⟨hd, hg⟩ := h.slice_jet hx
    have hx' := (contDiff_const (c := τ) |>.tx contDiff_id).contDiffAt.nearJet
      (n := k + 10) hx
    have hp := hx'.andThen ((h.param hx'.near (.of_forall (show τ ≤ τ from le_rfl))).1.of_le
      (Nat.le_succ _))
    refine (((hp.prodMk hd).prodMk hg).post
      (cd_encode R htop (h.dom (tx τ x₀) (show τ ≤ τ from le_rfl)))).congr ?_ .rfl
    filter_upwards [hv] with i hv
    exact Eventually.of_forall fun _ => congrFun hv.1.initial.symm _

/-! ### Energy and compactness -/

open Est Gate MeasureTheory

section Energy

lemma cd_slice {t : ℝ} {u : V 4 → E} {k : ℕ∞ω}
    (h : ∀ x, ContDiffAt ℝ k u (tx t x)) :
    ContDiff ℝ k (slice u t) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (h x).comp x (contDiffAt_const.tx contDiffAt_id)

lemma integrable {f : V 3 → ℝ} (h : Continuous f) : Integrable f vol :=
  h.continuousOn.integrableOn_compact isCompact_cube

def total (Z : V 4 → V 4) (t : ℝ) := ∫ x, Z (tx t x) 0 ∂vol

lemma deriv_total {Z : V 4 → V 4} {t B : ℝ} (hp : IsPeriodic (slice Z t))
    (hc : ∀ x, ContDiffAt ℝ 1 Z (tx t x))
    (hb : ∀ x, currentDiv Z (tx t x) ≤ B * Z (tx t x) 0) :
    ∃ q ≤ B * total Z t, HasDerivAt (total Z) q t := by
  let f (i : Fin 4) (y) := Z y i
  let g i := slice (pd i (f i)) t
  have h i x : ContDiffAt ℝ 1 (f i) (tx t x) := contDiffAt_pi.mp (hc x) i
  have hd i x := (h i x).differentiableAt one_ne_zero
  have ig i : Integrable (g i) vol :=
    integrable (cd_slice fun x => (h i x).pd i (zero_add 1).le).continuous
  refine ⟨∫ x, g 0 x ∂vol, ?_, ?_⟩
  · have hz (i : Fin 3) : ∫ x, g i.succ x ∂vol = 0 := by
      have he : g i.succ = pd i (slice (f i.succ) t) :=
        funext fun x => (pd_tx_right (hd _ x) i).symm
      rw [he]
      exact integral_fderiv (hp.comp (· i.succ)) (cd_slice (h _)) (Pi.single i 1)
    calc
      _ = ∫ x, ∑ i, g i x ∂vol := by
        rw [integral_finsetSum _ (fun i _ => ig i), Fin.sum_univ_succ]
        simp only [hz, Finset.sum_const_zero, add_zero]
      _ ≤ ∫ x, B * slice (f 0) t x ∂vol :=
        integral_mono (integrable_finsetSum _ (fun i _ => ig i))
          ((integrable (cd_slice (h 0)).continuous).const_mul B) hb
      _ = _ := integral_const_mul ..
  · have he : g 0 = fun x => deriv (fun s => f 0 (tx s x)) t :=
      funext fun x => (hasDerivAt_tx_left (hd 0 x)).deriv.symm
    rw [he]
    exact hasDerivAt_setIntegral_compact (f := slice (f 0)) isCompact_cube
      (fun x _ => (h 0 x).comp (t, x) (contDiffAt_fst.tx contDiffAt_snd))

lemma bound {τ b B : ℝ} {L : Set ℝ} (hc : L.OrdConnected) (hs : L ⊆ Icc τ b) (hm : τ ∈ L)
    {f : ℝ → ℝ} (hd : ∀ t ∈ L, ∃ q ≤ B * f t, HasDerivAt f q t) :
    ∃ C, ∀ t ∈ L, f t ≤ C := by
  let g t := Real.exp (-(B*t)) * f t
  have h t (ht : t ∈ L) : DifferentiableAt ℝ g t ∧ deriv g t ≤ 0 := by
    obtain ⟨q,hq,hf⟩ := hd t ht
    have d := ((hasDerivAt_id' t).const_mul B).neg.exp.mul hf
    refine ⟨d.differentiableAt, d.deriv.le.trans ?_⟩
    dsimp
    linear_combination (Real.exp (-(B*t))) * hq
  have mono : AntitoneOn g L := antitoneOn_of_deriv_nonpos hc.convex
    (fun t ht => (h t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (h t (interior_subset ht)).2)
  have ce : Continuous fun t => Real.exp (B*t) * g τ :=
    (continuous_const.mul continuous_id').rexp.mul continuous_const
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := τ) (b := b)).bddAbove_image ce.continuousOn
  refine ⟨C, fun t ht => le_trans ?_ (hC (mem_image_of_mem _ (hs ht)))⟩
  have h0 := mono hm ht (hs ht).1
  unfold g at h0
  rw [Real.exp_neg] at h0
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp h0

lemma sob {τ b : ℝ} {L : Set ℝ} (hc : L.OrdConnected) (hs : L ⊆ Icc τ b) (hm : τ ∈ L)
    {k : ℕ} {u : V 4 → E} (hp : PerOn L (state u))
    (hu : ∀ x ∈ slab L, ContDiffAt ℝ k (state u) x)
    (h : Certificate L k u) : ∃ C, ∀ t ∈ L, HBall k (slice (state u) t) C := by
  obtain ⟨Z,A,B,hA,hpz,hz⟩ := h
  have z t (ht : t ∈ L) x := hz (tx t x) ((tx_mem_slab ..).mpr ht)
  obtain ⟨C,hC⟩ := bound hc hs hm fun t ht =>
    deriv_total (hpz t ht) (fun x => (z t ht x).1) (fun x => (z t ht x).2.2)
  refine ⟨2^k * √(A * C), fun t ht => ?_⟩
  have hd x := hu (tx t x) ((tx_mem_slab ..).mpr ht)
  refine hBall_of_pds_l2 (hp _ ht) (cd_slice hd) (Real.sqrt_nonneg _) (fun w hw => ?_)
  calc
    _ ≤ ∫ x, A * Z (tx t x) 0 ∂vol := by
      have hz0 x := contDiffAt_pi.mp (z t ht x).1 0
      refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
        ((integrable (cd_slice hz0).continuous).const_mul A) (.of_forall fun x => ?_)
      beta_reduce
      rw [D_slice w ((hd x).of_le (by exact_mod_cast hw))]
      exact (density_ge _ w hw).trans (z t ht x).2.1
    _ ≤ A * C := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hC _ ht) hA.le
    _ ≤ _ := by rw [Real.sq_sqrt']; exact le_max_left ..

lemma compact [FiniteDimensional ℝ E] {f : UIdx → V 3 → E} {C : ℝ}
    (h : ∀ᶠ i in uf, HBall 23 (f i) C) : ∃ z, TendsCOn 20 uf f z univ := by
  refine ⟨_, fun x _ => TendsCAt.ascoli (k := 20)
    (B := 3 ^ (21:ℕ) * embConst * C) ?_⟩
  refine (tendsto_fst.eventually h).mono fun p hp => ?_
  have hc := hp.cBall (k := 21) (by decide)
  exact ⟨hc.contDiffAt _ trivial, hc.bound _ trivial⟩

end Energy

lemma through {τ b : ℝ} (hle : τ ≤ b) {J : Set ℝ} (ho : IsOpen J) (hc : J.OrdConnected)
    (hm : τ ∈ J)
    (hr : ∀ s ∈ Icc τ b, ∀ t : Hy ℝ, Near (𝓝 s) t → Ev (t ∈ J ∩ Icc τ b ∧ t < s) → s ∈ J) :
    b ∈ J := by
  refine (isPreconnected_Icc.induction₂ (fun s t => s ∈ J ↔ t ∈ J) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)).mp hm
  intro s hs
  rw [eventually_iff_near]
  intro t ht
  rw [ev_iff, ev_const]
  refine ⟨ht.of_within.open ho, fun h => ?_⟩
  by_contra hn
  exact hn (hr s hs t ht.of_within
    ((h.and ht.mem_of_within).mono fun h' =>
      ⟨h', lt_of_not_ge fun he => hn (hc.out hm h'.1 ⟨hs.1, he⟩)⟩))

namespace Raw

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [GalerkinAPI]
  {R : Reduction W} {n : ℕ∞ω} {I J : Set ℝ} {τ : ℝ}
  {p : V 4 → P} {r : V 4 → E} {d e : V 3 → E} {v : V 4 → State E}
  (h : Raw R n I τ p r d e J v)

include h

lemma cd_nat {k : ℕ} (hk : k ≤ n) : ContDiffOn ℝ k v (slab J) := by
  intro y hy
  obtain ⟨a,b,ha,hb,hs⟩ := interval h.path.isOpen h.path.connected h.mem hy
  have hsi := hs.trans h.path.subset
  have ord : (k : ℕ∞ω) + 6 + 1 ≤ n + 10 := by
    rw [add_assoc]
    exact add_le_add hk (by decide)
  have hd : ContDiffOn ℝ k v (slab (Ioo a b)) := by
    refine R.S.reg ha ((per_pack h.data).mono hsi) (h.path.per.mono hs)
      (fun y hy => (h.path.cd y (hs hy)).contDiffWithinAt)
      (fun y hy => h.path.dom y (hs hy))
      ((cd_pack h.data ord).mono (slab_mono hsi)) ?_ ?_
    · rw [h.initial]
      exact cd_init _ h.data ord
    · exact contDiffOn_const.congr fun y hy => h.path.resid y (hs hy)
  exact (hd.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hb)).contDiffWithinAt

lemma cd : ContDiffOn ℝ n (field v) (slab J) := by
  obtain ⟨_,rfl⟩ := WithTop.ne_top_iff_exists.mp (h.data.top.trans_lt (by simp)).ne
  exact contDiffOn_iff_forall_nat_le.mpr fun k hk => (h.cd_nat (by exact_mod_cast hk)).fst

lemma continuation [VarSymAPI] [StressAPI] :
    W.ContinuingSol n I τ p r d e J (field v) := by
  refine ⟨h.path.isOpen, h.path.connected, h.mem, h.path.subset, h.per, h.cd,
    fun _ => h.dom, h.resid, h.slice_val, h.slice_der, ?_⟩
  intro b hb hle c hp hc hi K hK hKW hu
  have sub := h.data.ordConnected.out h.data.mem hb
  have nhd := fun y hy => (isOpen_slab h.data.isOpen).mem_nhds (x := y) hy
  have setup : Setup W 23 I J (Icc τ b) p r (field v) c K :=
    ⟨by decide, h.data.isOpen, h.path.isOpen, h.path.subset, isCompact_Icc, sub,
     h.data.per_p, h.data.per_r, hp, h.per,
     fun y hy => (h.data.cd_p.contDiffAt (nhd y hy)).of_le (le_trans (by decide) (low h.data)),
     fun y hy => (h.data.cd_r.contDiffAt (nhd y hy)).of_le (le_trans (by decide) (low h.data)),
     fun y hy => (hc.contDiffAt (nhd y hy)).of_le (by decide),
     fun _ hy => (h.cd.contDiffAt ((isOpen_slab h.path.isOpen).mem_nhds hy)).of_le
       (le_trans (by decide) h.data.order),
     fun _ => h.dom, h.resid, hK, hKW, hi, hu⟩
  obtain ⟨C,hC⟩ := sob (h.path.connected.inter ordConnected_Icc) inter_subset_right
    ⟨h.mem, left_mem_Icc.mpr hle⟩
    ((state_per h.per h.path.isOpen).mono inter_subset_left)
    (fun y hy => state_cd (setup.cd_u y hy.1) (by decide)) setup.certificate
  refine through hle h.path.isOpen h.path.connected h.mem (fun s hs t ht hm => ?_)
  have hz0 : Ev (HBall 23 (slice (Est.state (field v)) t) C) :=
    hm.mono fun h => hC _ h.1
  obtain ⟨z,hz⟩ := compact hz0
  refine h.restart (sub hs) ht (hm.mono fun h => ⟨h.1.1, h.2⟩) hz (fun x => ?_)
  have hy := (tx_mem_slab s x).mpr (sub hs)
  by_cases he : c (tx s x) = 0
  · exact (hi _ hy (he ▸ zero_ne_one)).dom _
  have ny : Near (𝓝 (tx s x)) (tx t x) :=
    ht.map_nhds ((continuous_id.tx continuous_const).continuousAt)
  have ne := (ny.map_nhds (setup.cd_c _ hy).continuousAt).ev_ne (.const _) he
  have np := ny.map_nhds (setup.cd_p _ hy).continuousAt
  have nz := (hz x trivial).near (.const _)
  exact hKW (((np.prodMk nz.fst).prodMk nz.snd).closed hK.isClosed
    ((hm.and ne).mono fun h => hu _ ((tx_mem_slab ..).mpr h.1.1) h.2))

end Raw

variable [VarSymAPI] [GalerkinAPI] [ReductionAPI] [StressAPI]

public theorem continuationAPI : ContinuationAPI where
  solve := by
    intro _ _ _ _ _ _ _ _ W _ _ _ _ _ _ _ h
    obtain ⟨R⟩ := ReductionAPI.exists_reduction W
    obtain ⟨J,v,hv⟩ := Raw.exists_raw R h
    exact ⟨_, _, hv.continuation⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.Wave.First.continuationAPI

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

public theorem Base.solve {k : ℕ} (hk : 10 ≤ k) {n : ℕ∞ω} {τ : ℝ} {I : Hy (Set ℝ)}
    {p : Hy (V 4 → P)} {r : Hy (V 4 → E)} {d e : Hy (V 3 → E)}
    {p₀ : V 4 → P} {r₀ u₀ : V 4 → E} (h : Base W k τ p r d e p₀ r₀ u₀)
    (hd : Ev (W.PerData n I τ p r d e)) (hi : Ev (Ici τ ⊆ I)) :
    ∃ (J : Hy (Set ℝ)) (u : Hy (V 4 → E)), Ev (W.ContinuingSol n I τ p r d e J u) ∧
      ∀ {y : Hy (V 4)} {y₀ : V 4}, Near (𝓝 y₀) y → τ < y₀ 0 →
        Ev (y 0 ∈ J) ∧ NearJet k u u₀ y y₀ := by
  obtain ⟨R⟩ := ReductionAPI.exists_reduction W
  obtain ⟨J,hJ⟩ := ev_exists.mp (hd.mono fun h => Raw.exists_raw R h)
  obtain ⟨v,hv⟩ := ev_exists.mp hJ
  exact ⟨J, _, hv.mono fun hv => hv.continuation, h.later hk (hv.and hi)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.First
