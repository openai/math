module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc

/-!
# Stability via WP

1. The trial hypotheses on K, including a uniform infinitesimal, use
   perturbation on a larger compact.
2. Thus, solve at finite orders. Diagonalize (overspill) on a fixed compact.
3. Do this on a compact thickening of the given one. Then normalize the
   solution by extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section
open scoped VacuumCollapse.Extensions.Matrix

open CEFE Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Stabilize
open Ultra.NearJet.Extensions

section aux
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Hy (E → F)} {x : Hy E} {g : E → F} {y : E} {n : ℕ}

lemma near_bound {a : Hy ℝ} {b : ℝ} (h : Near (𝓝 b) a) : a ≲ 1 :=
  bound_one_iff.mpr ⟨_, (h.map continuous_abs.continuousAt).tendsto
    (ge_mem_nhds (lt_add_one _))⟩

lemma bounded (h : NearJet n f g x y) : JetAt .base n 1 f x :=
  ⟨h.cd, Budget.bound_base.mpr (near_bound h.jnorm)⟩

lemma near_of_bound {a : Hy ℝ} (h : a ≲ 1) : ∃ b, Near (𝓝 b) a := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp h
  obtain ⟨b, -, hb⟩ := @isCompact_Icc ℝ _ _ _ (-C) C |>.ultrafilter_le_nhds'
    (ultra.map @a) (hC.mono abs_le.mp)
  exact ⟨b, hb⟩

noncomputable def tiny (j : ℕ) : ℝ := 1 / (j+1)

lemma tiny_pos (j : ℕ) : 0 < tiny j := by unfold tiny; positivity

lemma tiny_small {j : Hy ℕ} (hj : Near atTop j) : tiny j ≺ 1 :=
  near_zero_iff.mp (hj.map tendsto_one_div_add_atTop_nhds_zero_nat)

structure Tiny (j n : ℕ) (f : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ n f x
  bound : jnorm n f x ≤ tiny j

lemma Tiny.mono {j m : ℕ} {x : E} (h : Tiny j n g x) (hle : m ≤ n) :
    Tiny j m g x :=
  ⟨h.cd.of_le (Nat.cast_le.mpr hle), (jnorm_mono hle).trans h.bound⟩

lemma of_nearJet (j : ℕ) (h : NearJet n f g x y)
    {s : Set E} (hs : UniqueDiffOn ℝ s) (hy : y ∈ s)
    (hg : g =ᶠ[𝓝[s] y] fun _ => (0 : F)) :
    Ev (Tiny j n f x) := by
  have he : jnorm n g y = 0 := by
    rw [jnorm_congr_rel hs hy h.cd₀ contDiffAt_const hg]
    exact (FlatAt.zero).jets n
  have hb := h.jnorm.ev (ge_mem_nhds (he.trans_lt (tiny_pos j)))
  exact (h.cd.and hb).mono fun g => ⟨g.1, g.2⟩

lemma jet_tiny {j : Hy ℕ} (h : Ev (Tiny j n f x)) :
    JetAt .base n (tiny j) f x :=
  JetAt.of_bound .rfl (h.mono fun g => ⟨g.cd, g.bound⟩)

lemma jet_small {σ : Hy ℝ} (hσ : σ ≺ 1) (h : JetAt .base n σ f x) :
    Near (𝓝 0) (jnorm n f x) :=
  near_zero_iff.mpr ((Budget.bound_base.mp h.bound).trans_strict hσ)

lemma of_jet (j : ℕ) {σ : Hy ℝ} (hσ : σ ≺ 1)
    (h : JetAt .base n σ f x) : Ev (Tiny j n f x) := by
  have hb := (jet_small hσ h).ev (ge_mem_nhds (tiny_pos j))
  exact (h.cd.and hb).mono fun g => ⟨g.1, g.2⟩

lemma nearJet_tiny (hx : Near (𝓝 y) x) (hg : ContDiffAt ℝ n g y)
    {j : Hy ℕ} (hj : Near atTop j) (h : Ev (Tiny j n (f - g) x)) :
    NearJet n f g x y := by
  have he := jet_tiny h
  have hd : NearJet n (f - g) (fun _ => 0) x y :=
    .of_jnorm hx he.cd (jet_small (tiny_small hj) he)
  simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using hd.add (hg.nearJet hx)

end aux

variable {d : Drum} {P₀ : Problem} {w : V 4 → State}
  {P : Hy Problem} {b : Hy (V 3 → State)}
  {K L : Set (V 4)} {k : ℕ∞ω} {n : ℕ} {p : Hy (V 4)} {q : V 4}

section

lemma cof_near (h : PerturbAt d n P₀ w P b q) (hp : Near (𝓝[d.tube] q) p) :
    Near (𝓝 (P₀.cof w q)) (P.cof w p) :=
  (Problem.nearJet_cof (h.cd.nearJet (hp.mono nhdsWithin_le_nhds)) (h.a p hp)).near

lemma resid_near (hn : 0 < n) (h : PerturbAt d n P₀ w P b q)
    (hp : Near (𝓝[d.tube] q) p) :
    NearJet (n-1) (P.resid w) (P₀.resid w) p q := by
  have hw := h.cd.nearJet (hp.mono nhdsWithin_le_nhds)
  have hf := h.force p hp _ _ (hw.post cd_omega.contDiffAt).near
  exact Problem.nearJet_resid (hw.of_le (by omega)) ((h.a p hp).of_le (by omega))
    (hf.of_le (Nat.sub_le ..)) h.c h.α h.thread.det

lemma gap_near (h : PerturbAt d n P₀ w P b q)
    (hp : Near (𝓝[d.wall] q) p) :
    NearJet n (P.gap d w) (P₀.gap d w) p q :=
  Problem.nearJet_gap (h.cd.nearJet (hp.mono nhdsWithin_le_nhds)) (h.shadow p hp)

end

section trial

def Hyp (d : Drum) (K : Set (V 4)) (n : ℕ)
    (P₀ : Problem) (w : V 4 → State) (P : Hy Problem) (b : Hy (V 3 → State)) : Prop :=
  ∀ᶠ q in d.hood K, PerturbAt d n P₀ w P b q

lemma hood_here (hs : K ⊆ d.tube)
    {r : V 4 → Prop} (h : ∀ᶠ q in d.hood K, r q) (hq : q ∈ K) : r q :=
  mem_of_mem_nhdsWithin (hs hq) (Drum.mem_hood.mp h q hq)

lemma resid_tiny (hs : K ⊆ d.tube) (h : Hyp d K n P₀ w P b)
    (hn : 0 < n) (j : ℕ) (hp : d.Halo K p) :
    Ev (Tiny j (n-1) (P.resid w) p) := by
  obtain ⟨q, hq, hp⟩ := hp.within
  refine of_nearJet j (resid_near hn (hood_here hs h hq) hp)
    d.uniqueDiffOn_tube (hs hq) ?_
  filter_upwards [Drum.mem_hood.mp h q hq] with y hy
  exact (show PerturbAt _ _ _ _ _ _ y from hy).eqn

lemma bottom_tiny (hs : K ⊆ d.tube) (h : Hyp d K n P₀ w P b) (j : ℕ)
    {x : Hy (V 3)} (hx : d.Halo K (tx 0 x)) :
    Ev (Tiny j n (fun z => w (tx 0 z) - b z) x) := by
  obtain ⟨y, hy, hx⟩ := hx.slice
  have hb := (hood_here hs h hy).bottom y rfl x hx
  exact of_nearJet j ((hb.cd₀.nearJet hb.point).sub hb)
    uniqueDiffOn_univ (mem_univ _) (Eventually.of_forall fun _ => sub_self _)

lemma wall_halo (hp : d.Halo K p) (hw : Ev (p ∈ d.wall)) :
    ∃ q ∈ K, q ∈ d.wall ∧ Near (𝓝[d.wall] q) p := by
  obtain ⟨q, hq, hn⟩ := hp.near
  exact ⟨q, hq, d.isClosed_wall.mem_of_tendsto hn hw, tendsto_nhdsWithin_iff.mpr ⟨hn, hw⟩⟩

lemma gap_tiny (hs : K ⊆ d.tube) (h : Hyp d K n P₀ w P b)
    (j : ℕ) (hp : d.Halo K p) (hw : Ev (p ∈ d.wall)) :
    Ev (Tiny j n (P.gap d w ∘ d.retract) p) := by
  obtain ⟨q, hq, hqw, hp⟩ := wall_halo hp hw
  have hr := (Drum.contDiffAt_retract (k := n) hqw).nearJet
    (hp.mono nhdsWithin_le_nhds)
  have hpost : NearJet n (P.gap d w) (P₀.gap d w) (d.retract p) (d.retract q) :=
    (gap_near (hood_here hs h hq) hp).congr_point
      (hw.mono fun ht => (Drum.retract_eq ht).symm) (Drum.retract_eq hqw).symm
  refine of_nearJet j (hr.andThen hpost) uniqueDiffOn_univ (mem_univ _) ?_
  rw [nhdsWithin_univ]
  apply (Drum.tendsto_retract hqw).eventually (p := fun z => P₀.gap d w z = 0)
  have hh : ∀ᶠ y in 𝓝[d.tube] q, PerturbAt d n P₀ w P b y :=
    Drum.mem_hood.mp h q hq
  filter_upwards [hh.filter_mono (nhdsWithin_mono _ d.wall_subset_tube),
    self_mem_nhdsWithin] with y hy hy'
  exact hy.bc hy'

def Errors (d : Drum) (L : Set (V 4)) (n : ℕ)
    (w : V 4 → State) (P : Problem) (b : V 3 → State) (j : ℕ) : Prop :=
  (∀ p ∈ L, Tiny j (n-1) (P.resid w) p) ∧
  (∀ p ∈ L, p ∈ d.wall → Tiny j n (P.gap d w ∘ d.retract) p) ∧
  (∀ x, tx 0 x ∈ L → Tiny j n (fun y => w (tx 0 y) - b y) x)

lemma errors (hc : IsCompact K) (hs : K ⊆ d.tube)
    (hn : 0 < n) (h : Hyp d K n P₀ w P b) (j : ℕ) :
    Ev (Errors d K n w P b j) :=
  Ev.and
    (ev_forall.mpr fun _ => ev_imp.mpr fun hp =>
      resid_tiny hs h hn j (.of_mem hc hs hp))
    (Ev.and
      (ev_forall.mpr fun _ => ev_imp.mpr fun hp =>
        ev_imp.mpr (gap_tiny hs h j (.of_mem hc hs hp)))
      (ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
        bottom_tiny hs h j (.of_mem hc hs hx)))

lemma trial (hc : IsCompact K) (hs : K ⊆ d.tube) (hne : K.Nonempty)
    (hn : 0 < n) (h : Hyp d K n P₀ w P b) :
    ∃ σ : Hy ℝ, Trial d K n σ P b w := by
  obtain ⟨L, hLK, hL, hsL, h'⟩ := Drum.shrink_hood hc h
  obtain ⟨j, hj, he⟩ := overspill _ (errors hL hsL hn h')
  obtain ⟨a, ha⟩ := hne
  have H (q) (hq : q ∈ K) := hood_here hs h hq
  have mem (p : Hy (V 4)) (hp : d.Halo K p) : Ev (p ∈ L) := hp.near_hood.tendsto hLK
  refine ⟨tiny j, hc, hs, .of_forall (tiny_pos _), tiny_small hj, ?_,
    near_bound (H _ ha).α, near_bound (H _ ha).c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hp⟩ := hp.within
    exact (H _ hq).nice _ hp
  · intro p hp
    obtain ⟨q, hq, hp⟩ := hp.within
    exact bounded ((H _ hq).a _ hp)
  · intro p hp τ hτ
    obtain ⟨q, hq, hp⟩ := hp.within
    obtain ⟨τ₀, hτ⟩ := near_of_bound hτ
    exact bounded ((H _ hq).force _ hp _ _ hτ)
  · intro p hp hw
    obtain ⟨q, hq, -, hp⟩ := wall_halo hp hw
    exact bounded ((H _ hq).shadow _ hp)
  · intro p hp
    obtain ⟨q, hq, hp⟩ := hp.near
    exact bounded ((H _ hq).cd.nearJet hp)
  · intro p hp
    obtain ⟨q, hq, hp⟩ := hp.within
    exact ⟨_, (H _ hq).thread, cof_near (H _ hq) hp⟩
  · intro p hp
    exact jet_tiny ((he.and (mem _ hp)).mono fun g => g.1.1 _ g.2)
  · intro p hp hw
    exact jet_tiny ((he.and ((mem _ hp).and hw)).mono fun g => g.1.2.1 _ g.2.1 g.2.2)
  · intro x hx
    exact jet_tiny ((he.and (mem _ hx)).mono fun g => g.1.2.2 _ g.2)
  · intro x hx hr
    obtain ⟨y, hy, hx⟩ := hx.slice
    exact (H _ hy).corner y rfl x (tendsto_nhdsWithin_iff.mpr
      ⟨hx.mono nhdsWithin_le_nhds, hr⟩)

end trial

section diagonal

def Test (d : Drum) (K : Set (V 4)) (w : V 4 → State)
    (P : Problem) (b : V 3 → State) (fine : Prop)
    (n j : ℕ) (u : V 4 → State) : Prop :=
  (∀ p ∈ K, P.Sol d u p) ∧
  (∀ x, tx 0 x ∈ K → u (tx 0 x) = b x) ∧
  (fine → ∀ p ∈ K, SmoothNear u p) ∧
  (∀ p ∈ K, Tiny j n (u - w) p)

lemma test [WP] (hc : IsCompact K) (hs : K ⊆ d.tube)
    (h : Hyp d K (price n) P₀ w P b) (j : ℕ) :
    Ev (∃ u, Test d K w P b (Fine d K @P @b) n j u) := by
  rcases K.eq_empty_or_nonempty with h0|hne
  · subst K
    exact .of_forall ⟨w, fun _ h => h.elim, fun _ h => h.elim,
      fun _ _ h => h.elim, fun _ h => h.elim⟩
  obtain ⟨σ, hσ⟩ := trial hc hs hne (by unfold price; omega) h
  obtain ⟨u, hu⟩ := WP.solve hσ
  refine ev_exists.mpr ⟨u, Ev.and
    (ev_forall.mpr fun p => ev_imp.mpr fun hp => hu.sol p (.of_mem hc hs hp))
    (Ev.and (ev_forall.mpr fun x => ev_imp.mpr fun hx => hu.bottom x (.of_mem hc hs hx))
      (Ev.and ?_ ?_))⟩
  · exact ev_imp.mpr fun hf => ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      hu.smooth (ev_const.mp hf) p (.of_mem hc hs hp)
  · exact ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      of_jet j hσ.small (hu.close p (.of_mem hc hs hp))

structure Coherent (d : Drum) (K : Set (V 4)) (k : ℕ∞ω) (w : V 4 → State)
    (P : Hy Problem) (b : Hy (V 3 → State)) (u : Hy (V 4 → State)) : Prop where
  sol : Ev (∀ p ∈ K, P.Sol d u p)
  bottom : Ev (∀ x, tx 0 x ∈ K → u (tx 0 x) = b x)
  smooth : Fine d K P b → Ev (∀ p ∈ K, SmoothNear u p)
  convergence (n : ℕ) : n ≤ k →
    ∀ q ∈ K, ∀ p : Hy (V 4), Near (𝓝[K] q) p → NearJet n u w p q

noncomputable def clip (k : ℕ∞ω) : ℕ → ℕ :=
  Nat.findGreatest (fun n => ↑n ≤ k)

lemma clip_le (j : ℕ) : clip k j ≤ k :=
  Nat.findGreatest_spec (P := fun n => ↑n ≤ k) (Nat.zero_le j) (by rw [Nat.cast_zero]; exact bot_le)

lemma clip_ge {j : ℕ} (hn : n ≤ k) (hj : n ≤ j) : n ≤ clip k j :=
  Nat.le_findGreatest hj hn

def Assumption (d : Drum) (K : Set (V 4)) (k : ℕ∞ω)
    (P₀ : Problem) (w : V 4 → State) (P : Hy Problem) (b : Hy (V 3 → State)) : Prop :=
  ∀ᶠ q in d.hood K, ∀ n : ℕ, n ≤ k → PerturbAt d (price n) P₀ w P b q

lemma coherent [WP] (hc : IsCompact K) (hs : K ⊆ d.tube)
    (h : Assumption d K k P₀ w P b) :
    ∃ u : Hy (V 4 → State), Coherent d K k w P b u := by
  obtain ⟨j, hj, he⟩ := overspill (fun m => ∃ u, Test d K w P b
      (Fine d K @P @b) (clip k m) m u)
    (fun m => test hc hs (show Hyp _ _ _ P₀ _ _ _ from
      (Eventually.mono h fun _ f => f _ (clip_le m))) m)
  obtain ⟨u, hu⟩ := ev_exists.mp he
  refine ⟨u, hu.mono (fun g => g.1), hu.mono (fun g => g.2.1),
    fun hf => hu.mono (fun g => g.2.2.1 hf), ?_⟩
  intro n hn q hq p hp
  have hcd : ContDiffAt ℝ n w q :=
    (hood_here hs h hq n hn).cd.of_le (Nat.cast_le.mpr (by unfold price; omega))
  have hp' : Ev (p ∈ K) := hp.tendsto self_mem_nhdsWithin
  refine nearJet_tiny (hp.mono nhdsWithin_le_nhds) hcd hj ?_
  filter_upwards [hu, hp', near_atTop.mp hj n] with i hu hp hj
  exact (hu.2.2.2 _ hp).mono (clip_ge hn hj)

end diagonal

section wrap

def SmoothReq (P : Problem) (b : V 3 → State) (q : V 4) : Prop :=
  SmoothNear P.a q ∧ ∀ x, tx 0 x = q → SmoothNear b x

lemma fine_iff :
    Fine d K P b ↔ ∀ p : Hy (V 4), d.Halo K p → Ev (SmoothReq P b p) := by
  constructor
  · intro h p hp
    exact Ev.and (h.time p hp) (ev_forall.mpr fun x => ev_imp.mpr fun he =>
      h.bottom x (hp.congr (he.mono fun e => e.symm)))
  · intro h
    exact ⟨fun p hp => (h p hp).mono (fun g => g.1), fun x hx =>
      (h (tx 0 x) hx).mono fun g => g.2 _ rfl⟩

lemma enlarge (hc : IsCompact K)
    (h : Assumption d K k P₀ w P b) :
    ∃ L ∈ d.hood K, IsCompact L ∧ L ⊆ d.tube ∧ Assumption d L k P₀ w P b ∧
      (Fine d K P b → Fine d L P b) := by
  let A := {q | ∀ n : ℕ, n ≤ k → PerturbAt d (price n) P₀ w P b q}
  have hA : A ∈ d.hood K := h
  by_cases hf : Fine d K P b
  · obtain ⟨U, hU, he⟩ := Drum.halo_box hc (SmoothReq P b) (fine_iff.mp hf)
    obtain ⟨L, hL, hcL, hsL, h'⟩ := Drum.shrink_hood hc (inter_mem hA hU)
    obtain ⟨ha, hu⟩ := inter_mem_iff.mp h'
    refine ⟨L, hL, hcL, hsL, ha, fun _ => fine_iff.mpr fun p hp => ?_⟩
    exact (ev_imp.mp (he.all p)) (hp.near_hood.tendsto hu)
  · obtain ⟨L, hL, hcL, hsL, h'⟩ := Drum.shrink_hood hc hA
    exact ⟨L, hL, hcL, hsL, h', fun h => (hf h).elim⟩

lemma ambient (hs : K ⊆ d.tube) (hL : L ∈ d.hood K) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧
      ∀ q ∈ O, ∀ y ∈ d.collar.touch q, L ∈ 𝓝[d.tube] y := by
  let A := {q | ∀ y ∈ d.collar.touch q, L ∈ 𝓝[d.tube] y}
  refine ⟨interior A, isOpen_interior, fun q hq => mem_interior_iff_mem_nhds.mpr ?_,
    fun _ h => interior_subset h⟩
  apply d.collar.touch_upper
  rw [d.collar.touch_eq (hs hq)]
  rintro y rfl
  exact eventually_eventually_nhdsWithin.mpr (Drum.mem_hood.mp hL y hq)

variable {u : Hy (V 4 → State)}

lemma tend_all (hk : k ≤ ∞)
    (h : ∀ n : ℕ, n ≤ k → TendsCAt n uf @u w q) :
    TendsCAt k uf @u w q := by
  induction k using WithTop.recTopCoe with
  | top => exact ((WithTop.coe_lt_top _).not_ge hk).elim
  | coe k =>
    induction k using ENat.recTopCoe with
    | top => exact TendsCAt.infty fun n => h n (cast_le_infty n)
    | coe k => exact h k le_rfl

lemma change_target (hq : q ∈ d.tube)
    (h : TendsCAt n uf @u (d.extend w) q)
    (hw : ContDiffAt ℝ n w q) :
    TendsCAt n uf @u w q := by
  refine ⟨hw, h.eventually_contDiffAt, fun j hj => ?_⟩
  have he : d.extend w =ᶠ[𝓝[d.tube] q] w := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact d.collar.extend_eq hp
  rw [← iter_congr_rel d.uniqueDiffOn_tube hq (h.contDiffAt.of_le hj) (hw.of_le hj) he]
  exact h.tendsto_jet j hj

lemma result [WP] [Seeley.Theory] (hk : k ≤ ∞) (hc : IsCompact K) (hs : K ⊆ d.tube)
    (h : Assumption d K k P₀ w P b) :
    ∃ (O : Set (V 4)) (u : Hy (V 4 → State)), Perturbed d k K O w P b u := by
  obtain ⟨L, hL, hcL, hsL, h', hf⟩ := enlarge hc h
  obtain ⟨u, hu⟩ := coherent hcL hsL h'
  obtain ⟨O, hO, hKO, ht⟩ := ambient hs hL
  have mem (q) (hq : q ∈ O) (y) (hy : y ∈ d.collar.touch q) : y ∈ L :=
    mem_of_mem_nhdsWithin (d.collar.touch_subset _ hy) (ht q hq y hy)
  have sub : O ∩ d.tube ⊆ L :=
    fun _ h => mem _ h.1 _ (by rw [d.collar.touch_eq h.2]; exact rfl)
  let v : Hy (V 4 → State) := d.extend u
  have conv (q) (hq : q ∈ O) : TendsCAt k uf @v (d.extend w) q := by
    refine tend_all hk fun n hn => TendsCAt.of_nearJet fun p hp =>
      d.collar.nearJet_extend hp fun y hy z hz => hu.convergence n hn y (mem q hq y hy) z ?_
    exact tendsto_nhdsWithin_iff.mpr
      ⟨hz.mono nhdsWithin_le_nhds, hz.tendsto (ht q hq y hy)⟩
  refine ⟨O, v, hO, hKO, ?_, ?_, ?_, .of_forall (d.collar.clean_extend u), ?_, ?_, conv⟩
  · exact hu.sol.mono fun g p hp => (g p (sub hp)).extend hp.2
  · exact hu.bottom.mono fun g x hx =>
      (d.collar.extend_eq hx.2).trans (g x (sub hx))
  · exact .of_forall (d.collar.extend_of_eqOn (d.collar.eqOn_extend u))
  · exact fun h => (hu.smooth (hf h)).mono fun g p hp =>
      d.collar.smooth_extend fun y hy => g y (mem p hp y hy)
  · intro q hq
    refine tend_all hk fun n hn =>
      change_target hq.2 ((conv q hq.1).of_le hn)
        (hu.convergence n hn q (sub hq) q ?_).cd₀
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ => sub hq⟩

end wrap

end Stabilize

public theorem stability_impl [WP] [Seeley.Theory] : Stability :=
  ⟨fun hk _ _ _ _ _ hc hs h => Stabilize.result hk hc hs h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.stability_impl

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
