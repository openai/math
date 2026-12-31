module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStatPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.RawLite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Extra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Reading rays of the future cap

Given a draw of unbounded accuracy on the fixed future collar,
we want ray-flow comparison in order to transport the congruence.
We get weak comparison strictly above the bottom by the statistical
kernel theorem directly. Through the bottom we also need a crude
comparison (raw rays, phase but no derivatives). Use the corrected
vector field as close to the bottom as possible; there remains a
layer of thickness O(K⁻²) with only an O(K) raw field bound.
We split rays at that layer.

This is to bridge a *one-sided* seam. We can't simply invoke interior
comparison through the seam: even on vacuum margins we allow solutions
whose useful estimates, or even uniform domains, do not pass through
the bottom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

noncomputable section

namespace DrawRay
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open Bichar Geometry.Kernel Ultra

/-! ## An endpoint convergence principle -/

abbrev Q := ℝ × Phase

/-- Spacetime footprint of an extended phase. -/
def foot (q : Q) := tx q.1 q.2.1

/-- Extended generator. -/
def gen (g : Met) (q : Q) : Q := (1, field g q)

/-- Label back at a fixed time. -/
def tag (g : Met) (s : ℝ) (q : Q) := ray g q.1 q.2 s

lemma foot_cont : Continuous foot := continuous_fst.tx continuous_snd.fst

def orbit (g : Met) (s : ℝ) (e : Phase) (u : ℝ) : Q := (u, ray g s e u)

section Real

variable {g : Met} {s t : ℝ} {e : Phase} {q : Q}

@[simp] lemma orbit_self : orbit g s e s = (s, e) := Prod.ext rfl (ray_self ..)

lemma deriv_orbit (h : Lives g s e t) :
    HasDerivAt (orbit g s e) (gen g (orbit g s e t)) t :=
  (hasDerivAt_id _).prodMk h.deriv

lemma cd_tag (h : Lives g q.1 q.2 s) : ContDiffAt ℝ 1 (tag g s) q :=
  h.cd1.comp q (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

lemma advects (h : Lives g q.1 q.2 s) :
    fderiv ℝ (tag g s) q (gen g q) = 0 := by
  have h0 := lives_refl h.start
  have eo : orbit g q.1 q.2 q.1 = q := orbit_self
  have hf : DifferentiableAt ℝ (tag g s) (orbit g q.1 q.2 q.1) := by
    rw [eo]
    exact (cd_tag h).differentiableAt (by decide)
  have hd := hf.hasFDerivAt.comp_hasDerivAt q.1 (deriv_orbit h0)
  rw [eo] at hd
  refine hd.unique ((hasDerivAt_const q.1 (tag g s q)).congr_of_eventuallyEq ?_)
  filter_upwards [(good g).isOpen_life _ _ |>.mem_nhds h0] with u hu
  exact Lives.comp hu h

def Inside (K : Set Q) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  Lives g s e t ∧ ∀ u ∈ uIcc s t, orbit g s e u ∈ K

lemma trap {K : Set Q} (ck : IsCompact K)
    (hd : K ∩ {q | q.1 ∈ uIcc s t} ⊆ domain g)
    (hs : (s, e) ∈ K)
    (step : ∀ u ∈ uIcc s t, Inside K g s e u → orbit g s e u ∈ interior K) :
    Inside K g s e t := by
  have hx := hd (show (s, e) ∈ _ from ⟨hs, left_mem_uIcc⟩)
  have stay : ∀ u ∈ uIcc s t ∩ (rays g).life s e, orbit g s e u ∈ K := by
    have hI := (good g).isPreconnected_life s e
    refine Evolution.bootstrap (ordConnected_uIcc.inter hI.ordConnected).isPreconnected
      ⟨left_mem_uIcc, lives_refl hx⟩ _ (by simpa) ?_ ?_
    · intro u hu hm
      have h := mem_interior_iff_mem_nhds.mp (step u hu.1 ⟨hu.2, hm⟩)
      exact (deriv_orbit hu.2).continuousAt.continuousWithinAt h
    · exact fun u hu hf => ck.isClosed.mem_of_frequently_of_tendsto
        (hf.mono fun v hv => hv v right_mem_uIcc) (deriv_orbit hu.2).continuousAt.continuousWithinAt
  have hl := (good g).subset_life_of_isCompact_graph isPreconnected_uIcc left_mem_uIcc hx
    (ck.inter_right (isClosed_Icc.preimage continuous_fst)) hd
    (fun u hu h => ⟨stay u ⟨hu, h⟩, hu⟩)
  exact ⟨hl right_mem_uIcc, fun u hu => stay u ⟨hu, hl hu⟩⟩

/-- Compact tube in extended phase, with C¹ back-labeling for g. -/
structure Tube (K : Set Q) (U : Set (V 4)) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Prop where
  compact : IsCompact K
  base {q : Q} : q ∈ K → foot q ∈ U
  lives {q : Q} : q ∈ K → Lives g q.1 q.2 s
  room {u} : u ∈ uIcc s t → orbit g s e u ∈ interior K

lemma tube {U : Set (V 4)} (ho : IsOpen U) (h : Through g U s e t) :
    ∃ K, Tube K U g s e t := by
  have hc : IsCompact (orbit g s e '' uIcc s t) :=
    isCompact_uIcc.image_of_continuousOn fun _ hu =>
      (deriv_orbit (h.lives.sub hu)).continuousAt.continuousWithinAt
  have hop : IsOpen {q : Q | foot q ∈ U ∧ Lives g q.1 q.2 s} :=
    (ho.preimage foot_cont).inter ((good g).isOpen_flowSet.preimage
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  obtain ⟨K, ck, hr, hk⟩ := exists_compact_between hc hop
    (image_subset_iff.mpr fun u hu => ⟨h.mem u hu, (h.lives.sub hu).rev⟩)
  exact ⟨K, ck, fun hq => (hk hq).1, fun hq => (hk hq).2, fun hu => hr ⟨_, hu, rfl⟩⟩

end Real

variable {U : Set (V 4)} {g₀ : Met} {g : Hy Met}
  {s₀ t₀ : ℝ} {s t : Hy ℝ} {e₀ : Phase} {e : Hy Phase}

lemma slow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (ℝ → E)} {u : Hy ℝ}
    (hu : Ev (u ∈ uIcc s t))
    (hd : ∀ v : Hy ℝ, Ev (v ∈ uIcc s u) →
      Ev (DifferentiableAt ℝ f v) ∧ Near (𝓝 0) ((t - s) • deriv f v)) :
    Near (𝓝 0) (dist (f s) (f u)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hb : Ev (∀ v ∈ uIcc s u, DifferentiableAt ℝ f v ∧ ‖(t - s) • deriv f v‖ ≤ ε / 2) := by
    refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
    obtain ⟨h, h'⟩ := hd v hv
    exact h.and ((h'.norm.ev_lt (.const (ε / 2)) (by simpa)).mono fun h => le_of_lt h)
  filter_upwards [hu, hb] with i hu hb
  have h : ‖u - s‖ ≤ ‖t - s‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases mem_uIcc.mp hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact (sub_le_sub_right h₂ s).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr h₂)]
      exact (sub_le_sub_left h₁ s).trans (le_abs_self _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  rcases eq_or_ne (u : ℝ) s with he|hne
  · simpa [he]
  · have hts := (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).trans_le h
    have hm : ∀ v ∈ uIcc s u, ‖deriv f v‖ ≤ (ε / 2) / ‖t - s‖ :=
      fun v hv => (le_div_iff₀' hts).mpr (by rw [← norm_smul]; exact (hb v hv).2)
    refine ((convex_Icc ..).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (hb v hv).1) hm left_mem_uIcc right_mem_uIcc).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left h (div_nonneg (half_pos hε).le hts.le)).trans_lt ?_
    rw [div_mul_cancel₀ _ hts.ne']
    exact half_lt_self hε

/-- Comparison conclusion on a single segment; includes existence. -/
def Reaches (g₀ : Met) (s₀ : ℝ) (e₀ : Phase) (t₀ : ℝ)
    (g : Hy Met) (s : Hy ℝ) (e : Hy Phase) (t : Hy ℝ) : Prop :=
  Ev (Lives g s e t) ∧ Near (𝓝 (ray g₀ s₀ e₀ t₀)) (ray g s e t)

/-- A comparison lens on the whole interval of times: the generator,
after applying `F`, tends to the reference one, when multiplied by
the interval length. -/
def Lens (U : Set (V 4)) (g₀ : Met) (s₀ t₀ : ℝ) (g : Hy Met) (s t : Hy ℝ)
    (F : Hy (Q → Q)) : Prop :=
  ∀ ⦃q₀⦄ ⦃q : Hy Q⦄, foot q₀ ∈ U → q₀ ∈ domain g₀ →
    Near (𝓝 q₀) q → Ev (q.1 ∈ uIcc s t) →
    Ev (q ∈ domain g ∧ DifferentiableAt ℝ F q) ∧
    Near (𝓝 q₀) (F q) ∧
    Near (𝓝 ((t₀ - s₀) • gen g₀ q₀)) ((t - s) • fderiv ℝ F q (gen g q))

namespace Lens
open Ultra.Extensions

variable {F : Hy (Q → Q)} {K : Set Q}
  (h : Lens U g₀ s₀ t₀ g s t F) (hk : Tube K U g₀ s₀ e₀ t₀)
include h hk

/-- As long as the original ray stays in the tube, reading the
back-label of F(orbit) instead of that of the orbit ensures infinitesimal
change. This avoids any estimate on the generator itself. -/
lemma tag_slow {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) (hi : Ev (Inside K g s e u)) :
    Near (𝓝 0) (dist (tag g₀ s₀ (F (orbit g s e s))) (tag g₀ s₀ (F (orbit g s e u)))) := by
  refine slow (f := tag g₀ s₀ ∘ F ∘ orbit g s e) hu fun v hv => ?_
  have hm : Ev (orbit g s e v ∈ K) := by
    filter_upwards [hi, hv] with i hi hv using hi.2 v hv
  obtain ⟨q₀, hq, hn⟩ := hk.compact.exists_near hm
  have hl := hk.lives hq
  have hv' : Ev ((orbit g s e v).1 ∈ uIcc s t) := by
    filter_upwards [hu, hv] with i hu hv using uIcc_subset_uIcc_left hu hv
  obtain ⟨hd, hf, hg⟩ := h (hk.base hq) hl.start hn hv'
  have ha := (cd_tag hl)
  have hj := (hf.map_nhds (ha.continuousAt_fderiv (by simp))).clm_apply hg
  rw [map_smul, advects hl, smul_zero] at hj
  have hd' : Ev (HasDerivAt (tag g₀ s₀ ∘ F ∘ orbit g s e)
      (fderiv ℝ (tag g₀ s₀) (F (orbit g s e v))
        (fderiv ℝ F (orbit g s e v) (gen g (orbit g s e v)))) v) := by
    filter_upwards [hf.ev (ha.eventually (by simp)), hd, hi, hv] with i ha hd hi hv
    exact (ha.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt v
      (hd.2.hasFDerivAt.comp_hasDerivAt v (deriv_orbit (hi.1.sub hv)))
  exact ⟨hd'.mono (fun h => h.differentiableAt),
    hj.congr (hd'.mono (fun h => by rw [map_smul, h.deriv]))⟩

lemma dom : Ev (K ∩ {q | q.1 ∈ uIcc s t} ⊆ domain g) := by
  have : Ev (∀ q ∈ K, q.1 ∈ uIcc s t → q ∈ domain g) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hm => ev_imp.mpr fun hu => ?_
    obtain ⟨q₀, hq, hn⟩ := hk.compact.exists_near hm
    exact (h (hk.base hq) (hk.lives hq).start hn hu).1.mono fun h => h.1
  exact this.mono fun h _ hq => h _ hq.1 hq.2

variable (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e) (ht : Near (𝓝 t₀) t)
include hs he ht

/-- Thus every point reached in the tube has the right limiting label
and, therefore, the right limiting phase. This gives a bootstrap. -/
lemma follows {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) (hi : Ev (Inside K g s e u)) :
    ∃ u₀ ∈ uIcc s₀ t₀, Near (𝓝 (orbit g₀ s₀ e₀ u₀)) (orbit g s e u) := by
  obtain ⟨q₀, hq, hn⟩ := hk.compact.exists_near (hi.mono fun h => h.2 u right_mem_uIcc)
  have hu₀ : q₀.1 ∈ uIcc s₀ t₀ :=
    ⟨(hs.min ht).le hn.fst (hu.mono fun h => h.1),
      hn.fst.le (hs.max ht) (hu.mono fun h => h.2)⟩
  have hl := hk.lives hq
  have hb := (h (hk.base hq) hl.start hn hu).2.1.map_nhds (cd_tag hl).continuousAt
  have ns : Near (𝓝 (s₀, e₀)) (orbit g s e s) := by simpa using hs.prodMk he
  have m : (s₀, e₀) ∈ K := by simpa using interior_subset (hk.room left_mem_uIcc)
  have ha := (h (hk.base m) (hk.lives m).start ns (.of_forall left_mem_uIcc)).2.1.map_nhds
    (cd_tag (hk.lives m)).continuousAt
  have et : e₀ = tag g₀ s₀ q₀ :=
    (ray_self ..).symm.trans ((ha.trans_dist (h.tag_slow hk hu hi)).unique hb)
  have eo : orbit g₀ s₀ e₀ q₀.1 = q₀ := by rw [et]; exact Prod.ext rfl hl.back
  exact ⟨_, hu₀, by rwa [eo]⟩

lemma stays : Ev (Inside K g s e t) := by
  have hp : Ev (∀ u ∈ uIcc s t, Inside K g s e u → orbit g s e u ∈ interior K) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_imp.mpr fun hi => ?_
    obtain ⟨_, hm, hn⟩ := h.follows hk hs he ht hu hi
    exact hn.open isOpen_interior (hk.room hm)
  have h0 : Ev ((s, e) ∈ K) :=
    (hs.prodMk he).mem (by simpa using mem_interior_iff_mem_nhds.mp (hk.room left_mem_uIcc))
  filter_upwards [h.dom hk, h0, hp] with i hd h0 hp using trap hk.compact hd h0 hp

omit hk

lemma reaches (ho : IsOpen U) (h₀ : Through g₀ U s₀ e₀ t₀) :
    Reaches g₀ s₀ e₀ t₀ g s e t := by
  obtain ⟨K, hk⟩ := tube ho h₀
  have hi := h.stays hk hs he ht
  obtain ⟨u₀, _, hn⟩ := h.follows hk hs he ht (.of_forall right_mem_uIcc) hi
  have et : u₀ = t₀ := hn.fst.unique ht
  rw [et] at hn
  exact ⟨hi.mono fun h => h.1, hn.snd⟩

end Lens

lemma via_split {θ : Hy ℝ} (hn : Near (𝓝 0) θ)
    (single : ∀ {a₀ b₀ f₀} {a b : Hy ℝ} {f : Hy Phase},
      Through g₀ U a₀ f₀ b₀ →
      Near (𝓝 a₀) a → Near (𝓝 f₀) f → Near (𝓝 b₀) b →
      Ev (0 ≤ a ∧ 0 ≤ b) →
      (Ev (a ≤ θ ∧ b ≤ θ) ∨ Ev (θ ≤ a ∧ θ ≤ b)) →
      Reaches g₀ a₀ f₀ b₀ g a f b)
    (h₀ : Through g₀ U s₀ e₀ t₀)
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e) (ht : Near (𝓝 t₀) t)
    (hp : Ev (0 ≤ s)) (hp' : Ev (0 ≤ t)) :
    Reaches g₀ s₀ e₀ t₀ g s e t := by
  by_cases same : Ev (s ≤ θ ∧ t ≤ θ) ∨ Ev (θ ≤ s ∧ θ ≤ t)
  · exact single h₀ hs he ht (hp.and hp') same
  rw [← ev_or, ← ev_not] at same
  have hm : Ev (θ ∈ uIcc s t) :=
    same.mono fun h => ⟨min_le_iff.mpr (by grind), le_max_iff.mpr (by grind)⟩
  have hm₀ : 0 ∈ uIcc s₀ t₀ :=
    ⟨(hs.min ht).le hn (hm.mono fun h => h.1), hn.le (hs.max ht) (hm.mono fun h => h.2)⟩
  have hpθ : Ev (0 ≤ θ) := by
    filter_upwards [hm, hp, hp'] with i hm hp hp' using (le_min hp hp').trans hm.1
  have thru := h₀.sub hm₀
  obtain ⟨l, f⟩ := single thru hs he hn (hp.and hpθ) (by
    rw [← ev_or]
    exact .of_forall (by simp [le_total]))
  obtain ⟨l', f'⟩ := single (thru.changeStart h₀) hn f ht (hpθ.and hp') (by
    rw [← ev_or]
    exact .of_forall (by simp [le_total]))
  have endpt : Ev (Lives g s e t) := by
    filter_upwards [l, l'] with i l l' using l.trans l'
  rw [thru.lives.comp h₀.lives] at f'
  refine ⟨endpt, f'.congr ?_⟩
  filter_upwards [l, endpt] with i l h using l.comp h

/-! ## Reading a draw -/

def need := max (max Geometry.Kernel.order pointOrder) 2

/-- Comparison setting read from a draw: `g₀` limiting, `r` reference,
`g` actual. -/
structure View (U : Set (V 4)) (g₀ : Met) (r g : Hy Met) (p : Hy Scale) : Prop where
  op : IsOpen U
  regular : ∀ x₀ ∈ U, Regular g₀ x₀
  ref_tends : TendsCOn 60 uf (@r) g₀ U
  ref_sliced {x : Hy (V 4)} : Halo U x → Ev (Sliced (r x))
  actual {x : Hy (V 4)} : Halo U x → Ev (0 ≤ x 0) →
    Ev (Regular g x ∧ ContDiffAt ℝ 60 g x ∧ ‖fderiv ℝ (g - r) x‖ ≤ p.K)
  metric {x₀} {x : Hy (V 4)} : x₀ ∈ U → Near (𝓝 x₀) x → Ev (0 ≤ x 0) →
    Near (𝓝 (g₀ x₀)) (g x)
  good : Ev (p.Good need)
  large : Near atTop p.K
  test {x : Hy (V 4)} : Halo U x → Ev (p.K⁻¹ ^ 2 ≤ x 0) → Ev (Test p r g x)

lemma small_dist {E : Type} [PseudoMetricSpace E] {a : E} {x y : Hy E} {w : Hy ℝ}
    (hx : Near (𝓝 a) x) (hw : Near (𝓝 0) w) (h : Ev (dist y x ≤ w)) :
    Near (𝓝 a) y :=
  hx.trans_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (h.mono fun h => by rwa [dist_comm]) hw.tendsto)

variable {p : Hy Scale}

lemma view {P : Plan} {k : ℕ} {M : Hy ℝ} {d : Hy Draw}
    (h : P.Collar U) (hk : 60 ≤ k) (hM : Near atTop M) (hK : Near atTop p.K)
    (hp : Ev (p.Good need)) (hd : Ev (d.Valid k P U g M p)) :
    View U (P.c .future).g d.ref d.c.g p := by
  have hw : Near (𝓝 0) M⁻¹ := tendsto_inv_atTop_zero.comp hM.tendsto
  refine ⟨h.op, fun x hx => ⟨(h.regular hx).cd_g.of_le (by decide), (h.regular hx).sliced⟩,
    ?_, ?_, ?_, ?_, hp, hK, ?_⟩
  · intro x₀ hx
    have hc := (h.regular hx).cd_g
    refine TendsCAt.of_near_jet hc fun x hn => ?_
    have hu := hn.open h.op hx
    refine ⟨?_, fun j hj => small_dist
      (hn.map_nhds (hc.continuousAt_iteratedFDeriv hj)) hw ?_⟩
    · filter_upwards [hd, hu] with i hd hu using (hd.background hu).2.1
    · filter_upwards [hd, hu] with i hd hu
      obtain ⟨_, hr, hjn⟩ := hd.background hu
      rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (hr.of_le hj) ((h.regular hu).cd_g.of_le hj)]
      exact jnorm_le_iff.mp hjn.le j (by exact_mod_cast hj)
  · rintro x ⟨_, hx, hn⟩
    filter_upwards [hd, hn.open h.op hx] with i hd hu using (hd.background hu).1
  · rintro x ⟨_, hx, hn⟩ ht
    filter_upwards [hd, hn.open h.op hx, ht] with i hd hu ht
    have hab : x ∈ above U := ⟨hu, ht⟩
    have hc := (hd.future.vacuum hab).self_of_nhds
    have cd : ContDiffAt ℝ 60 d.c.g x := hc.cd_g.of_le (by exact_mod_cast hk)
    exact ⟨⟨cd.of_le (by decide), hc.sliced⟩, cd, hd.coarse hab⟩
  · intro x₀ x hx hn ht
    refine small_dist (hn.map_nhds (h.regular hx).cd_g.continuousAt) hw ?_
    filter_upwards [hd, hn.open h.op hx, ht] with i hd hu ht
    rw [dist_eq_norm]
    exact (hd.metric ⟨hu, ht⟩).le
  · rintro x ⟨_, hx, hn⟩ ht
    filter_upwards [hd, hn.open h.op hx, ht] with i hd hu ht
      using hd.test ⟨hu, (sq_nonneg _).trans ht⟩ ht

namespace View

variable {r : Hy Met} (h : View U g₀ r g p)
include h

lemma tiny : Near (𝓝 0) p.K⁻¹ := tendsto_inv_atTop_zero.comp h.large.tendsto

lemma floor_near : Near (𝓝 0) (p.K⁻¹ ^ 2) := by simpa using h.tiny.pow 2

lemma weak [Geometry.Kernel.API] :
    ∃ c : Hy Corr, Weak uf (@g) (@c) g₀ {x ∈ U | 0 < x 0} := by
  suffices h : Stat Geometry.Kernel.order {x ∈ U | 0 < x 0} g₀ r g p (fun _ => 1)
    from ⟨_, h.plus.toWeak⟩
  refine ⟨⟨h.op.inter (isOpen_lt continuous_const (continuous_apply _)),
    fun x hx => (h.regular x hx.1).sliced,
    fun x hx => h.ref_tends x hx.1, ?_⟩,
    h.good.mono (fun hg => hg.mono (by simp [need])), h.large, ?_, ?_⟩
  · rintro y ⟨x, hx, hn⟩
    have hh : Halo U y := ⟨x, hx.1, hn⟩
    filter_upwards [h.ref_sliced hh,
      h.actual hh (((hn.apply 0).ev_pos hx.2).mono fun h => h.le)] with i h₁ h₂
      using ⟨h₁, h₂.1.sliced, h₂.2.1⟩
  · rintro y ⟨x, hx, hn⟩
    exact h.test ⟨x, hx.1, hn⟩ ((h.floor_near.ev_lt (hn.apply 0) hx.2).mono fun h => h.le)
  · intro x _
    exact ⟨.of_forall ⟨zero_lt_one, contDiffAt_const⟩, .refl _,
      by simpa [jnorm_const] using Bound.refl 1⟩

/-! ## Above the layer -/

/-- Layer thickness. -/
def edge (s : Scale) := 3 * s.K⁻¹ ^ 2

lemma layer : Near (𝓝 0) (edge p) := by
  simpa [edge] using (Near.const 3).mul h.floor_near

omit h in
lemma footprint {s : Scale} (h : s.Good 2) :
    s.r ^ (0.09 : ℝ) ≤ s.K⁻¹ ^ 2 := by
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos h.K_pos 2)]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h.r_pos 0.99)
  rw [← mul_assoc, ← Real.rpow_add h.r_pos, mul_one]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (h.gap.le.trans h.η_le)
  exact Real.rpow_le_self_of_le_one h.r_pos.le h.r_lt.le (by norm_num)

lemma le_K {a : ℝ} {b : Hy ℝ} (hb : Near (𝓝 a) b) : Ev (b ≤ p.K) := by
  filter_upwards [hb.ev_lt (.const _) (lt_add_one a), h.large.ev (eventually_ge_atTop (a + 1))]
    with i h₁ h₂ using le_trans h₁.le h₂

lemma ge_tiny {a : ℝ} {b : Hy ℝ} (hb : Near (𝓝 a) b) (ha : 0 < a) : Ev (p.K⁻¹ ≤ b) :=
  (h.tiny.ev_lt hb ha).mono fun h => h.le

lemma point {x : Hy (V 4)} (hx : Halo U x) (ht : Ev (p.K⁻¹ ^ 2 ≤ x 0)) :
    Ev (PointData p r g (fun _ => 1) x) := by
  obtain ⟨x₀, hx₀, hn⟩ := hx
  have hs := (h.regular _ hx₀).sliced
  have hr := h.ref_tends _ hx₀
  have hd := h.ge_tiny ((hr.near hn).map_nhds continuousAt_id.matrix_det.abs)
    (abs_pos.mpr hs.det_ne)
  have hi := h.ge_tiny ((hr.near hn).map_nhds
    (((continuousAt_id.matrix_inv hs.det_ne).matrix_elem 0 0).abs))
    (abs_pos.mpr hs.inv_neg.ne)
  have hj : Ev (∀ j ∈ Iic (60 : ℕ), ‖iteratedFDeriv ℝ j r x‖ ≤ p.K) := by
    refine (eventually_all_finite (finite_Iic (60 : ℕ))).mpr fun j hj => ?_
    change j ≤ 60 at hj
    exact h.le_K (hr.near_jet hn (by exact_mod_cast hj)).norm
  have hx : Halo U x := ⟨_, hx₀, hn⟩
  have ht' : Ev (0 ≤ x 0) := ht.mono fun h => (sq_nonneg _).trans h
  filter_upwards [hd, hi, hj, h.ref_sliced hx, hr.ev_contDiffAt hn (by decide),
    h.actual hx ht', h.test hx ht, h.good] with i hd hi hj hs hc ha ht hg
  exact ⟨hs, ha.1.sliced, hd, hi, hc, ha.2.1, jnorm_le_iff.mpr hj, ht.osc.jet.le, ht.ric.jet.le,
    contDiffAt_const, (inv_lt_one_of_one_lt₀ hg.K_gt).le, by simpa [jnorm_const] using hg.K_gt.le⟩

lemma localData {x : Hy (V 4)} (hx : Halo U x) (ht : Ev (edge p ≤ x 0)) :
    Ev (LocalData p r g (fun _ => 1) x) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have hd : Ev (dist y x ≤ 2 * p.K⁻¹ ^ 2) := by
    filter_upwards [hy, h.good] with i hy hg
    rw [dist_eq_norm]
    exact hy.trans (mul_le_mul_of_nonneg_left (footprint (hg.mono (by simp [need]))) zero_le_two)
  obtain ⟨x₀, hx₀, hn⟩ := hx
  have hw : Near (𝓝 0) (2 * p.K⁻¹ ^ 2) := by simpa using (Near.const 2).mul h.floor_near
  refine h.point ⟨_, hx₀, small_dist hn hw hd⟩ ?_
  filter_upwards [hd, ht] with i hd ht
  have hz := (dist_le_pi_dist y x 0).trans hd
  rw [Real.dist_eq, abs_le] at hz
  unfold edge at ht
  linarith only [hz.1, ht]

/-- The correction also used for `weak`. -/
def corr (f g : Met) (s : Scale) : Corr :=
  device.statCorr f g s (fun _ => 1)

def F (c : Corr) (q : Q) : Q := (q.1, c.dress q.1 q.2)

omit h in
lemma push {q : Q} (hp : q.2.2 ≠ 0) {c : Corr} (hc : c.Regular 2 (foot q)) (g : Met) :
    DifferentiableAt ℝ (F c) q ∧
    fderiv ℝ (F c) q (gen g q) = (1, cField g c (F c q)) := by
  obtain ⟨cf, hr⟩ := hc.self_of_nhds
  have df : DifferentiableAt ℝ (fun y : Q => c.dress y.1 y.2) q :=
    differentiableAt_snd.fst.prodMk
      (((hr _ hp).1.differentiableAt (by decide)).comp (f := fun y => (foot y, y.2.2)) q
        ((differentiableAt_fst.tx differentiableAt_snd.fst).prodMk differentiableAt_snd.snd))
  have he : c.undress (F c q).1 (F c q).2 = q.2 := Prod.ext rfl (cf.left _)
  have dh := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk df.hasFDerivAt
  refine ⟨dh.differentiableAt, ?_⟩
  change HasFDerivAt (F c) _ q at dh
  rw [dh.fderiv, cField, he]
  rfl

omit h in
lemma atPhase_F (c : Corr) (q : Q) :
    atPhase (foot q) (F c q).2.2 = F c q :=
  Prod.ext (tx_zero q.1 q.2.1) (Prod.ext (sp_tx q.1 q.2.1) rfl)

lemma bounds [PointAPI] {x : Hy (V 4)} (hx : Halo U x) (ht : Ev (edge p ≤ x 0)) :
    Ev (PointBounds pointOrder p r g (fun _ => 1) (corr r g p) x) := by
  filter_upwards [h.good, h.le_K (.const (pointOrder : ℝ)), h.localData hx ht] with i hg hk hl
    using pointwise.bounds (hg.mono (by simp [need])) hk hl

lemma F_near [PointAPI] {q₀ : Q} {q : Hy Q}
    (hx : foot q₀ ∈ U) (hn : Near (𝓝 q₀) q) (ht : Ev (edge p ≤ foot q 0)) :
    Near (𝓝 q₀) (F (corr r g p) q) := by
  have hm : Near (𝓝 0) (p.K⁻¹ * ‖q.2.2‖) := by
    simpa using h.tiny.mul hn.snd.snd.norm
  have hb := h.bounds ⟨_, hx, hn.map_nhds foot_cont.continuousAt⟩ ht
  refine hn.fst.prodMk (hn.snd.fst.prodMk (small_dist hn.snd.snd hm ?_))
  filter_upwards [hb] with i hb
  rw [dist_eq_norm]
  exact hb.fwd _

lemma cField_near [PointAPI] {q₀ : Q} {q : Hy Q}
    (hx : foot q₀ ∈ U) (hq : q₀ ∈ domain g₀)
    (hn : Near (𝓝 q₀) q) (ht : Ev (edge p ≤ foot q 0)) :
    Near (𝓝 (field g₀ q₀)) (cField g (corr r g p) (F (corr r g p) q)) := by
  have href := tends_field (s := q₀.1) (e := q₀.2) (n := 0)
    ((h.ref_tends _ hx).of_le (by decide)) hq.1.sliced hq.2
  have hf := h.F_near hx hn ht
  have hb := h.bounds ⟨_, hx, hn.map_nhds foot_cont.continuousAt⟩ ht
  refine small_dist (href.near hf) h.tiny ?_
  have hp := hf.snd.snd.norm
  filter_upwards [hb, h.ge_tiny hp (norm_pos_iff.mpr hq.2), h.le_K hp] with i hb hlo hhi
  rw [dist_eq_norm]
  have e := hb.value hlo hhi
  rw [atPhase_F] at e
  exact e

lemma dom {q₀ : Q} {q : Hy Q} (hx : foot q₀ ∈ U) (hq : q₀ ∈ domain g₀)
    (hn : Near (𝓝 q₀) q) (ht : Ev (0 ≤ foot q 0)) :
    Ev (q ∈ domain g) := by
  filter_upwards [h.actual ⟨_, hx, hn.map_nhds foot_cont.continuousAt⟩ ht,
    hn.snd.snd.ev_ne (.const 0) hq.2] with i ha hp using ⟨ha.1, hp⟩

lemma upper [PointAPI] (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (hp : Ev (edge p ≤ s ∧ edge p ≤ t)) :
    Lens U g₀ s₀ t₀ g s t (F (corr r g p)) := by
  intro q₀ q hx hq hn hu
  have hm : Ev (edge p ≤ foot q 0) := by
    filter_upwards [hu, hp] with i hu hp
    rw [foot, tx_zero]
    exact (le_min hp.1 hp.2).trans hu.1
  have hd := h.dom hx hq hn (hm.mono fun h => le_trans (by unfold edge; positivity) h)
  have hb := h.bounds ⟨_, hx, hn.map_nhds foot_cont.continuousAt⟩ hm
  refine ⟨?_, h.F_near hx hn hm, (ht.sub hs).smul ?_⟩
  · filter_upwards [hd, hb] with i hd hb using ⟨hd, (push hd.2 hb.regular g).1⟩
  · refine ((Near.const 1).prodMk (h.cField_near hx hq hn hm)).congr ?_
    filter_upwards [hd, hb] with i hd hb using (push hd.2 hb.regular g).2.symm

/-! ## In the layer -/

lemma thin {x₀ : V 4} {x : Hy (V 4)} (hx : x₀ ∈ U) (hn : Near (𝓝 x₀) x) (ht : Ev (0 ≤ x 0))
    {a : Hy ℝ} (ha : Ev (|a| ≤ edge p)) :
    Near (𝓝 0) (a • fderiv ℝ g x) := by
  have ha₀ : Near (𝓝 0) a :=
    squeeze_zero_norm' (ha.mono fun h => h) h.layer.tendsto
  have href := h.ref_tends _ hx
  have hf := (href.fderiv_right (m := 0) (by decide)).near hn
  have hm : Near (𝓝 0) (a • fderiv ℝ r x) := by simpa using ha₀.smul hf
  have hw : Near (𝓝 0) (3 * p.K⁻¹) := by simpa using (Near.const 3).mul h.tiny
  refine small_dist hm hw ?_
  filter_upwards [ha, h.good, h.actual ⟨_, hx, hn⟩ ht, href.ev_contDiffAt hn (by decide)]
    with i ha hg hb hc
  refine (dist_smul₀ a (fderiv ℝ g x) (fderiv ℝ r x)).le.trans ?_
  rw [dist_eq_norm, Real.norm_eq_abs,
    ← fderiv_sub (hb.2.1.differentiableAt (by decide)) (hc.differentiableAt (by decide))]
  refine (mul_le_mul ha hb.2.2 (norm_nonneg _) ((abs_nonneg _).trans ha)).trans ?_
  rw [edge, pow_two, mul_assoc, mul_assoc, inv_mul_cancel₀ hg.K_pos.ne', mul_one]

def H (y : Mat 4 4 × V 3) := ham y.1 y.2

omit h in
lemma force_coord (a : ℝ) (g : Met) (x : V 4) (v : V 3) (j : Fin 3)
    (hr : Regular g x) (hv : v ≠ 0) :
    (a • force g x v) j =
      -fderiv ℝ H (g x, v) ((a • fderiv ℝ g x) (tx 0 (Pi.single j 1)), 0) := by
  have d : DifferentiableAt ℝ H (g x, v) :=
    (cd_ham (n := 1) hr.sliced hv).differentiableAt (by decide)
  have hd := d.hasFDerivAt.comp x
    (((hr.cd.differentiableAt (by decide)).hasFDerivAt).prodMk (hasFDerivAt_const v x))
  rw [Pi.smul_apply, ← dotProduct_single_one (force g x v), force_dot]
  change a • (-fderiv ℝ (H ∘ fun y => (g y, v)) x (tx 0 _)) = _
  rw [hd.fderiv, smul_neg, ContinuousLinearMap.comp_apply, ← map_smul]
  congr 2
  exact Prod.ext rfl (smul_zero a)

lemma gen_thin {q₀ : Q} {q : Hy Q} (hx : foot q₀ ∈ U) (hq : q₀ ∈ domain g₀)
    (hn : Near (𝓝 q₀) q) (ht : Ev (0 ≤ foot q 0))
    {a : Hy ℝ} (ha : Ev (|a| ≤ edge p)) :
    Near (𝓝 0) (a • gen g q) := by
  have ha₀ : Near (𝓝 0) a :=
    squeeze_zero_norm' (ha.mono fun h => h) h.layer.tendsto
  have hu := hn.map_nhds foot_cont.continuousAt
  have hp := (h.metric hx hu ht).prodMk hn.snd.snd
  have hf := h.thin hx hu ht ha
  have hv := hp.map_nhds (cd_vel (n := 0) hq.1.sliced hq.2).continuousAt
  have ht₀ : Near (𝓝 (0 : ℝ)) (a • (1 : ℝ)) := by simpa using ha₀
  have hv₀ : Near (𝓝 0) (a • Bichar.vel (g (foot q)) q.2.2) := by simpa using ha₀.smul hv
  refine ht₀.prodMk (hv₀.prodMk ?_)
  change Near (𝓝 0) (a • force g (foot q) q.2.2)
  have cd : ContDiffAt ℝ 1 H (g₀ (foot q₀), q₀.2.2) := cd_ham hq.1.sliced hq.2
  have d := hp.map_nhds (cd.continuousAt_fderiv (by decide))
  refine near_pi.mpr fun j => ?_
  have w := hf.clm_apply (.const (tx 0 (Pi.single j 1)))
  rw [zero_apply] at w
  have z := (d.clm_apply (w.prodMk (.const 0))).neg
  rw [← Prod.zero_eq_mk, map_zero, neg_zero] at z
  exact z.congr ((h.dom hx hq hn ht).mono fun h => (force_coord _ _ _ _ _ h.1 h.2).symm)

lemma lower (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (hnn : Ev (0 ≤ s ∧ 0 ≤ t))
    (hp : Ev (s ≤ edge p ∧ t ≤ edge p)) :
    Lens U g₀ s₀ t₀ g s t id := by
  have ha : Ev (|t - s| ≤ edge p) := by
    filter_upwards [hnn, hp] with i hnn hp
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hnn.1).trans hp.2, (sub_le_self _ hnn.2).trans hp.1⟩
  have ha₀ : Near (𝓝 0) (t - s) := squeeze_zero_norm' (ha.mono fun h => h) h.layer.tendsto
  intro q₀ q hx hq hn hu
  have hm : Ev (0 ≤ foot q 0) := by
    filter_upwards [hnn, hu] with i hnn hu
    rw [foot, tx_zero]
    exact (le_min hnn.1 hnn.2).trans hu.1
  refine ⟨(h.dom hx hq hn hm).mono (fun h => ⟨h, differentiableAt_id⟩), hn, ?_⟩
  rw [(ht.sub hs).unique ha₀, zero_smul]
  simpa only [fderiv_id, ContinuousLinearMap.id_apply] using h.gen_thin hx hq hn hm ha

lemma rawLite [PointAPI] : RawLite U g g₀ where
  regular hx := h.regular _ hx
  metric hx hn ht :=
    ⟨(h.actual ⟨_, hx, hn⟩ ht).mono (fun h => h.1), h.metric hx hn ht⟩
  flow thru hs he ht hn hp := by
    refine via_split h.layer ?_ thru hs he ht hn hp
    intro s₀ t₀ e₀ s t e thru hs he ht hn hp
    rcases hp with hp|hp
    · exact (h.lower hs ht hn hp).reaches hs he ht h.op thru
    · exact (h.upper hs ht hp).reaches hs he ht h.op thru

end View
end DrawRay

open Filter Ultra Geometry.Kernel Bichar

/-- Comparison through the bottom for raw rays, and weak comparison in the
strict interior, from an unlimited-accuracy draw on a fixed collar. -/
public theorem draw_ray [Geometry.Kernel.API] [PointAPI]
    {P : Plan} {U : Set (V 4)} {k : ℕ} {M : Hy ℝ} {s : Hy Scale} {d : Hy Draw} {g : Hy Met}
    (h : P.Collar U) (hk : 60 ≤ k) (hM : Near atTop M) (hK : Near atTop s.K)
    (hs : Ev (s.Good (max (max Geometry.Kernel.order pointOrder) 2)))
    (hd : Ev (d.Valid k P U g M s)) :
    RawLite U d.c.g (P.c .future).g ∧
    ∃ c : Hy Corr, Weak uf (fun i => (@d i).c.g) (@c) (P.c .future).g {x ∈ U | 0 < x 0} :=
  have v := DrawRay.view h hk hM hK hs hd
  ⟨v.rawLite, v.weak⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat
