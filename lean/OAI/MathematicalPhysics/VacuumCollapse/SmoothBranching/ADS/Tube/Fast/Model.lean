module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast.Transform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast.Wind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileRod

/-!
# Diffraction model and fast update

Given coefficients and local comparison (the `Studio`), we prove
the fast solver theorem. These data are constructed in `Solution`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Toll.Tactic DecArith FilterAll
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open _root_.Filter Topology

/-!
## Transport with diffraction

The model PDE on scaled coordinates is

`L = ∂t + B + i ∑ Gij ∂i∂j` (`propagate`).

Here `i,j` run over the two transverse coordinates, the real
coefficients Gij and endomorphism B are frozen at the axis
(thus depending only on time and angle). Taking the real Fourier
transform (Hartley) and cutting, we get a time ODE whose large
term is skew.

This leads to our solution operator `play`. We prove its key
estimates by comparison to a given approximate solution.
-/

section Dispersion
open Size.Extensions

def play [Setup] [UIdx] (A : Fld Rate) (f : Fld Signal) :=
  strike (ride A (strike f))

namespace Play

section
variable [Setup] [UIdx] {A : Fld Rate} {f g : Fld Signal}

lemma box (hA : ContDiff ℝ ∞ A) (hf : Boxed f) : Boxed (play A f) :=
  (Ride.box hA hf.strike).strike

lemma add (hA : ContDiff ℝ ∞ A) (hf : Boxed f) (hg : Boxed g) :
    play A (f + g) = play A f + play A g := by
  unfold play
  rw [strike_add hf hg, Ride.add hA hf.strike.cd hg.strike.cd,
    strike_add (Ride.box hA hf.strike) (Ride.box hA hg.strike)]

lemma map (L : Rate) {B : Fld Rate}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hf : Boxed f) (h : ∀ z u, B z (L u) = L (A z u)) :
    play B (L ∘ f) = L ∘ play A f := by
  unfold play
  rw [strike_map hf, Ride.map L hA hB hf.strike.cd h,
    strike_map (Ride.box hA hf.strike)]

lemma conj {B : Fld Rate}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hf : Boxed f) (h : ∀ z u, B z (conjC u) = conjC (A z u)) :
    play B (conjC ∘ f) = conjC ∘ play A f :=
  map conjC_lin.tubeCL hA hB hf h

lemma smul (hA : ContDiff ℝ ∞ A) (hf : Boxed f) (c : ℝ) :
    play A (c • f) = c • play A f :=
  map (c • ContinuousLinearMap.id ℝ Signal) hA hA hf (by simp)

lemma per (hA : RayPer A) (hf : RayPer f) : RayPer (play A f) :=
  strike_per fun z k => Ride.periodic k (fun _ => hA _ _) (fun _ => strike_per hf _ _) z

lemma cts {A : Par → Fld Rate} {f : Par → Fld Signal}
    (hA : Cts A) (hb : ∀ p, Boxed (f p)) (hf : Cts f) :
    Cts (fun p => play (A p) (f p)) :=
  strike_cts (fun p => Ride.box (hA.cd p) (hb p).strike) (Ride.cts hA (strike_cts hb hf))

lemma silent {I : Set ℝ} (hI : IsPreconnected I) (hs : firstTime ∈ I)
    (hA : ContDiff ℝ ∞ A) (hf : Boxed f)
    (h0 : ∀ y : V 4, y 0 ∈ I → f y = 0)
    {z : V 4} (hz : z 0 ∈ I) : play A f z = 0 := by
  refine strike_zero_at fun y => ?_
  rw [← tx_sp (page z y), page_zero]
  exact Ride.eq_zero hA hf.strike.cd hI hs
    (fun t ht => strike_zero_at fun b => h0 _ (by rwa [page_zero, tx_zero])) hz

end

lemma ghost_back [Setup] [Ready] {A : HF Rate} {f : HF Signal}
    (hA : Stable A) (hf : Mild Sharp f) (h : Ghost Sharp (play A f)) :
    Ghost Sharp f := by
  obtain ⟨_,hf⟩ := hf
  have g := hA.wind_ghost (reflects (hA.output hf.strike) h)
  exact reflects hf fun c => (g c).congr
    (filter_all _ => Ride.solves ¡hA.coat.cd ¡hf.strike.cd)

end Play

/-! ### The dispersive equation -/

abbrev MatrixField := Side → Side → Fld ℝ

def hess (i j : Side) (u : Fld Signal) :=
  pd (sideIx i) (pd (sideIx j) u)

def term (G : MatrixField) (u : Fld Signal) (i j : Side) : Fld Signal :=
  fun z => G i j z • rotC (hess i j u z)

def propagate (B : Fld Rate) (G : MatrixField) (u : Fld Signal) : Fld Signal :=
  wind B u + ∑ i, ∑ j, term G u i j

def tone (G : MatrixField) (i j : Side) (z : V 4) :=
  G i j z * -(freq 1 i z * freq 1 j z)

def tune (G : MatrixField) (z : V 4) :=
  ∑ i, ∑ j, tone G i j z

def rate (B : Fld Rate) (G : MatrixField) : Fld Rate :=
  fun z => B z + tune G z • rotC_lin.tubeCL

def Frozen {E : Type} (f : Fld E) := ∀ z y, f (page z y) = f z

lemma rate_apply (B : Fld Rate) (G : MatrixField) (z : V 4) (s : Signal) :
    rate B G z s = B z s + tune G z • rotC s := rfl

lemma rate_cts [Setup] {B : Par → Fld Rate} {G : Par → MatrixField}
    (hB : Cts B) (hG : ∀ i j, Cts (fun p => G p i j)) :
    Cts (fun p => rate (B p) (G p)) := by
  intro p z
  unfold rate tune tone
  exact (hB p z).add ((TendsCAt.sum fun i _ => TendsCAt.sum fun j _ =>
    (hG i j p z).mul (((freq_cd 1 i).mul (freq_cd 1 j)).neg.contDiffAt.tendsCAt))
    |>.smul contDiffAt_const.tendsCAt)

section
variable {B : Fld Rate} {G : MatrixField}

lemma rate_per (hB : RayPer B) (hG : ∀ i j, RayPer (G i j)) :
    RayPer (rate B G) := by
  intro z k
  simp only [rate, tune, tone, hB z k, hG _ _ z k, freq, transverse_add, transverse_deck, add_zero]

lemma rate_conj {G' : MatrixField}
    (hB : ∀ z u, B z (conjC u) = conjC (B z u))
    (hG : ∀ i j z, G' i j z = -G i j z) (z : V 4) (u : Signal) :
    rate B G' z (conjC u) = conjC (rate B G z u) := by
  simp only [rate_apply, tune, tone, hG, neg_mul, Finset.sum_neg_distrib]
  rw [conjC_lin.map_add, conjC_lin.map_smul, conjC_rot, hB, smul_neg, neg_smul]

variable [Setup] [UIdx] {u : Fld Signal}

lemma hess_box (hu : Boxed u) (i j : Side) : Boxed (hess i j u) :=
  (hu.pd _).pd _

lemma term_box (hg : ∀ i j, ContDiff ℝ ∞ (G i j)) (hu : Boxed u) (i j : Side) :
    Boxed (term G u i j) :=
  ((hess_box hu i j).map rotC_lin.tubeCL).smul (hg i j)

lemma term_strike (hg : ∀ i j, Frozen (G i j)) (hu : Boxed u)
    (i j : Side) (z : V 4) :
    strike (term G u i j) z = tone G i j z • rotC (strike u z) := by
  have h : strike (term G u i j) z = G i j z • rotC (strike (hess i j u) z) :=
    strike_map_at (hess_box hu i j) (G i j z • rotC_lin.tubeCL) z (by
      funext y
      rw [Function.comp_apply, term, hg i j]; rfl)
  rw [h, hess, strike_pd₂ hu, rotC_lin.map_smul, ← mul_smul]
  rfl

lemma box_two {f : Side → Fld Signal} (hf : ∀ i, Boxed (f i)) :
    Boxed (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact (hf _).add (hf _)

lemma strike_two {f : Side → Fld Signal} (hf : ∀ i, Boxed (f i)) (z : V 4) :
    strike (∑ i, f i) z = ∑ i, strike (f i) z := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, strike_add (hf _) (hf _)]
  rfl

lemma intertwine (hb : ContDiff ℝ ∞ B) (hg : ∀ i j, ContDiff ℝ ∞ (G i j))
    (fb : Frozen B) (fg : ∀ i j, Frozen (G i j)) (hu : Boxed u) :
    strike (propagate B G u) = wind (rate B G) (strike u) := by
  let v := fun z => B z (u z)
  have hv : Boxed v := Boxed.bi (.id ℝ _) hb hu
  have h (z) : strike v z = B z (strike u z) :=
    strike_map_at hu _ z (by funext y; simp [v, fb z])
  have hs (i) := box_two (term_box hg hu i)
  funext z
  rw [propagate, show wind B u = pd 0 u + v from rfl,
    strike_add ((hu.pd _).add hv) (box_two hs), strike_add (hu.pd _) hv,
    strike_time hu, Pi.add_apply, Pi.add_apply, h, strike_two hs,
    wind, rate_apply, add_assoc, tune]
  simp only [strike_two (term_box hg hu _), term_strike fg hu, Finset.sum_smul]

end

variable [Setup]

/-- Hypotheses on phase generator and lower order term. -/
structure Profiled (B : HF Rate) (G : Hy MatrixField) : Prop where
  coatB : Coat 0 B
  coatG (i j : Side) : Coat 0 (G i j)
  frozen : Ev (Frozen B ∧ ∀ i j, Frozen (G i j))
  lower : ∃ K : ℝ, 0 < K ∧ Ev (∀ z ∈ slab, ‖B z‖ ≤ K)

namespace Profiled

variable {B : HF Rate} {G : Hy MatrixField} {u : HF Signal}

lemma stable (h : Profiled B G) : Stable (rate B G) := by
  have ht (i j : Side) : Coat 0 (tone G i j) := by
    unfold tone
    toll [h.coatG i j, coat_freq 1 i, coat_freq 1 j]
  have hp : Coat 0 (tune G) := by
    unfold tune
    simp only [Fin.sum_univ_two]
    exact ((ht _ _).add (ht _ _)).add ((ht _ _).add (ht _ _))
  refine ⟨h.coatB.add ?_, ?_⟩
  · toll [hp]
  obtain ⟨K,hK,hb⟩ := h.lower
  refine ⟨K,hK,?_⟩
  filter_upwards [hp.cd, hb] with i d b
  refine ⟨_, d.continuous, fun z hz u => ?_⟩
  rw [rate_apply, add_sub_cancel_right]
  exact ((B z).le_opNorm u).trans (mul_le_mul_of_nonneg_right (b z hz) (norm_nonneg _))

lemma hess_sharp (hu : Sharp 0 u) (i j : Side) : Sharp 0 (hess i j u) := by
  simpa only [pay_side, sub_zero] using! (hu.pd (sideIx j)).pd (sideIx i)

lemma term_sharp (h : Profiled B G) (hu : Sharp 0 u) (i j : Side) :
    Sharp 0 (term G u i j) := by
  unfold term
  toll [h.coatG i j, hess_sharp hu i j]

lemma pde_sharp (h : Profiled B G) (hu : Sharp 0 u) :
    Mild Sharp (propagate B G u) := by
  have hs : Sharp 0 (∑ i, ∑ j, term G u i j) := by
    simp only [Fin.sum_univ_two]
    exact ((h.term_sharp hu _ _).add (h.term_sharp hu _ _)).add
      ((h.term_sharp hu _ _).add (h.term_sharp hu _ _))
  have hb := Sharp.bi (.id ℝ _) h.coatB hu
  exact ⟨_, ((hu.pd 0).add (hb.mono (by simpa using pay_nn 0))).add
    (hs.mono (by simpa using pay_nn 0))⟩

lemma relation (h : Profiled B G) (hu : Sharp 0 u) :
    Ev (strike (propagate B G u) = wind (rate B G) (strike u)) := by
  have hg : Ev (∀ i j, ContDiff ℝ ∞ (G i j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (h.coatG i j).cd
  exact filter_all _ =>
    intertwine ¡h.coatB.cd ¡hg (¡h.frozen).1 (¡h.frozen).2 ¡hu.box

end Profiled

omit [Setup] in
lemma wind_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Fld E}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (A : Fld (E →L[ℝ] E)) :
    wind A (u - v) = wind A u - wind A v := by
  funext z
  simp only [wind, Pi.sub_apply, map_sub, pd_sub (hu.differentiable (by simp) z)
    (hv.differentiable (by simp) z)]
  abel

/-! ### The comparison estimate -/

variable [Ready]

private lemma start_in (x : Hy (V 3)) :
    Ev (tx firstTime x ∈ slab) :=
  filter_all _ => ⟨le_rfl, (¡span).order.le⟩

/-- Compare to an approximate solution, for an error upgraded
at late times. Only values in the core are needed for the comparison. -/
theorem Profiled.compare {B : HF Rate} {G : Hy MatrixField} {f u : HF Signal} {d : ℝ}
    (h : Profiled B G) (hd : d ≤ b/3)
    (hf : Mild Sharp f) (hu : Sharp 0 u)
    (hi : ∀ z : Hy (V 4), Ev (z 0 = firstTime) → Size d (u z))
    (he : ∀ z : Hy (V 4), Ev (z ∈ slab) → NearAxis z →
      Size 0 (f z - propagate B G u z))
    (hl : ∀ z : Hy (V 4), Ev (z ∈ slab ∧ separated ≤ z 0) → NearAxis z →
      Size d (f z - propagate B G u z)) :
    Sharp d (play (rate B G) f - u) := by
  let A : HF Rate := rate B G
  let y : HF Signal := ride A (strike f)
  let w : HF Signal := y - strike u
  have ha : Stable A := h.stable

  have hr : Mild Sharp (f - propagate B G u) := by toll [hf, h.pde_sharp hu]
  obtain ⟨_, hr⟩ := hr
  obtain ⟨v, hf⟩ := hf
  have hy : Sharp v y := ha.output hf.strike
  have hw : Mild Sharp w := by
    unfold w
    toll [hy, hu.strike]
  obtain ⟨_, hw⟩ := hw

  have rel : Ev (wind A w = strike (f - propagate B G u)) := by
    obtain ⟨_, hp⟩ := h.pde_sharp hu
    filter_upwards [hy.cd, hu.strike.cd, ha.coat.cd, hf.strike.cd,
      hf.box, hp.box, h.relation hu] with i cy cu ca cf bf bp e
    rw [wind_sub cy cu, strike_sub bf bp, e, show wind A y = strike f from Ride.solves ca cf]

  have hval (z : Hy (V 4)) (hz : Ev (z ∈ slab)) {c : ℝ}
      (hb : ∀ q : Hy Plane, NearAxis (page z q) →
        Size c ((f - propagate B G u) (page z q))) :
      Size c (wind A w z) := by
    refine (hr.strike_better hz (fun q => ?_)).congr
      (filter_all _ => congrFun (¡rel).symm _)
    by_cases hn : NearAxis (page z q)
    · exact hb q hn
    · exact hr.tiny (slab_page hz q) hn _

  have hw' : Sharp d w := by
    refine hw.promote fun z hz => ha.gain hw.cd hd ?_ ?_ ?_ hz
    · intro x
      have hu0 : Size d (strike u (tx firstTime x)) :=
        hu.strike_better (start_in x) fun _ =>
          hi _ (.of_forall (by intro; rw [page_zero, tx_zero]))
      simpa only [w, Pi.sub_apply, y, Ride.init, zero_sub] using hu0.neg
    · intro z hz
      exact hval z hz fun _ => he _ (slab_page hz _)
    · intro z hz
      have hz' := (ev_and.mp hz).1
      exact hval z hz' fun _ =>
        hl _ ((slab_page hz' _).and (filter_all _ => by rw [page_zero]; exact (¡hz).2))

  refine (hw'.strike.add (twice hu d)).congr ?_
  filter_upwards [hy.box, hu.strike.box] with i hy hu
  rw [strike_sub hy hu, sub_add_sub_cancel]
  rfl

end Dispersion

/-!
## Physical and scaled coordinates

The two transverse chart coordinates in units of w, separately
on each tube. Profiles of type Speck go to Sharp here after cutoff;
and we can send Sharp fields (assuming deck-periodicity) to
Speck on the spacetime, by zero extension.
-/

section Rescale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma q_nn : 0 ≤ q := by norm_num [q]
lemma q_one : q ≤ 1 := by norm_num [q]
lemma q_lo : q₀ ≤ q := by norm_num [q₀, q]

variable [Setup]

lemma edge_half : r/3 < r/2 := by darith [Setup.r_pos]
lemma half_lt : r/2 < r := by darith [Setup.r_pos]
lemma edge_lt_r : r/3 < r := edge_half.trans half_lt

section
variable [UIdx]

def factor (i : Fin 4) : ℝ := if i < 2 then 1 else w

def condense (z : V 4) : V 4 := factor * z
def enlarge (z : V 4) : V 4 := (factor : V 4)⁻¹ * z

lemma factor_pos (i : Fin 4) : 0 < factor i := by unfold factor; split <;> [exact one_pos; exact wpos]
lemma factor_side (i : Side) : factor (sideIx i) = w := by fin_cases i <;> rfl

lemma condense_cd : ContDiff ℝ ∞ condense :=
  contDiff_const.mul contDiff_id

lemma enlarge_cd : ContDiff ℝ ∞ enlarge :=
  contDiff_const.mul contDiff_id

lemma condense_time (z : V 4) : condense z 0 = z 0 := one_mul _
lemma enlarge_time (z : V 4) : enlarge z 0 = z 0 := by
  change (1:ℝ)⁻¹ * z 0 = _
  rw [inv_one, one_mul]

lemma condense_y (z : V 4) : transverse (condense z) = w • transverse z := by
  ext i; fin_cases i <;> rfl

lemma enlarge_condense (z : V 4) : enlarge (condense z) = z :=
  funext fun i => inv_mul_cancel_left₀ (factor_pos i).ne' _

lemma condense_enlarge (z : V 4) : condense (enlarge z) = z :=
  funext fun i => mul_inv_cancel_left₀ (factor_pos i).ne' _

lemma condense_deck (z : V 4) (k : ℤ) :
    condense (z + deck k) = condense z + deck k := by
  rw [condense, mul_add, condense]
  congr 1
  funext i
  by_cases e : i = 1
  · subst i; exact one_mul _
  rw [Pi.mul_apply, deck, Pi.single_eq_of_ne e, mul_zero]

lemma enlarge_deck (z : V 4) (k : ℤ) :
    enlarge (z + deck k) = enlarge z + deck k := by
  simpa only [condense_deck, condense_enlarge] using enlarge_condense (enlarge z + deck k)

lemma box_condense {z : V 4} :
    WithinBox z ↔ ‖transverse (condense z)‖ ≤ r/3 := by rw [box_iff, condense_y]

lemma veil_deck : RayPer veil := by
  intro z k
  rw [veil, veil, transverse_add, transverse_deck, add_zero]

lemma veil_germ {z : V 4} (hz : ‖w • transverse z‖ < r/6) : veil =ᶠ[𝓝 z] 1 := by
  have h : condense z ∈ disc (r/6) := by simpa [disc, condense_y]
  exact (condense_cd.continuous.continuousAt.eventually
    ((disc_open _).eventually_mem h)).mono fun y hy =>
      (veil_eq (condense_y y)).trans (rayCut_one edge_pos.le edge_lt (le_of_lt hy))

lemma pds_condense {f : Fld E} (hf : ContDiff ℝ ∞ f) (l : Word) (z : V 4) :
    pds l (f ∘ condense) z = (l.map factor).prod • pds l f (condense z) := by
  simpa only [condense, zero_add] using! TiltAt.pds_affine (a := 0) (d := factor)
    (l := l) (x := z) (hf.contDiffAt.of_le (by exact WithTop.coe_le_coe.mpr le_top))

end

variable {z : Hy (V 4)} {s : Bool} {v : ℝ} {f : HF E}

lemma near_iff : NearAxis z ↔ Size 1 (transverse (condense z)) := by
  simp only [condense_y]
  refine ⟨NearAxis.scaled, fun h => ?_⟩
  have : Size 0 (w⁻¹ • (w • transverse z)) := by
    toll [h, show Size (-1) w⁻¹ by simpa only [← wp_inv, Real.rpow_one] using Size.wp (-1)]
  exact this.congr (.of_forall (inv_smul_smul₀ wpos.ne' _))

lemma near_enlarge : NearAxis (enlarge z) ↔ Size 1 (transverse z) := by
  rw [near_iff]; simp only [condense_enlarge]

lemma OnBox.disc (hz : OnBox z) : Ev (condense z ∈ slab ∩ disc r) := by
  filter_upwards [hz] with i h
  refine ⟨?_, (box_condense.mp h.2).trans_lt edge_lt_r⟩
  simpa only [slab, slabTo, Set.mem_ofPred, condense_time] using h.1

lemma NearAxis.box (hn : NearAxis z) (hz : Ev (z ∈ slab)) : OnBox z :=
  hz.and (filter_all _ => box_iff.mpr ((¡hn.inner).le.trans edge_lt.le))

lemma NearAxis.core (hn : NearAxis z) (hz : Ev (z ∈ slab)) : RayCore (condense z) :=
  ⟨(hn.box hz).disc, near_iff.mp hn⟩

lemma slab_enlarge (hz : Ev (z ∈ slab)) : Ev (enlarge z ∈ slab) := by
  simpa only [slab, slabTo, Set.mem_ofPred, enlarge_time]

lemma stamp_of_tilt
    (h : TiltAt loss (w^v) (Tube.cost q (condense z)) f (condense z)) :
    Stamp z v (f ∘ condense) := by
  have h' := TiltAt.affine (a := 0) (d := factor) (x := z)
    (h.congr_point (.of_forall (zero_add _).symm))
    (.of_forall (fun i => (factor_pos i).ne'))
  simp only [zero_add] at h'
  apply h'.mono_rate
  intro i
  simp only [Pi.mul_apply, factor, Tube.cost, speed, pay]
  split
  · rw [show (fun [UIdx] => 1 * w ^ (-q)) = _ from funext (fun _ => one_mul _)]
  · simp only [neg_zero, Real.rpow_zero]
    refine ((show w ≲[loss] w from .refl _).mul (rate_bound q_one)).trans ?_
    exact .of_abs_le (.of_forall (by intro; rw [mul_inv_cancel₀ wpos.ne']))

lemma tilt_of_stamp (h : Stamp (enlarge z) v f) :
    TiltAt loss (w^v) ((factor : V 4)⁻¹ * speed) (f ∘ enlarge) z := by
  simpa only [zero_add] using! TiltAt.affine (a := 0) (d := (factor : V 4)⁻¹) (x := z)
    (h.tilt.congr_point (.of_forall (zero_add _).symm))
    (.of_forall fun i => inv_ne_zero (factor_pos i).ne')

lemma tilt_of_stamp_iso (h : Stamp (enlarge z) v f) :
    TiltAt loss (w^v) (fun _ => w^(-(1:ℝ))) (f ∘ enlarge) z := by
  refine (tilt_of_stamp h).mono_rate fun i => ?_
  simp only [Pi.mul_apply, Pi.inv_apply, factor, speed, pay]
  split
  · simpa only [inv_one, one_mul] using wp_bound (neg_le_neg q_one)
  · simp only [neg_zero, Real.rpow_zero, mul_one, ← wp_inv, Real.rpow_one]; exact .refl _

lemma tilt_of_stamp_core (h : Stamp (enlarge z) v f) (hn : Size 1 (transverse z)) :
    TiltAt loss (w^v) (Tube.cost q z) (f ∘ enlarge) z := by
  refine (tilt_of_stamp h).mono_rate fun i => ?_
  simp only [Pi.mul_apply, Pi.inv_apply, factor, speed, pay, Tube.cost]
  split
  · simp only [inv_one, one_mul]; exact .refl _
  · simpa only [neg_zero, Real.rpow_zero, mul_one] using core_rate (p := q) hn

/-! ### Cutting into the chart -/

def take [UIdx] [Load] (s : Bool) (f : Fld E) : Fld E :=
  fun z => veil z • f (chart s (condense z))
namespace Take

section
variable [UIdx] (s : Bool)

lemma box [Load] (L : Loaded) {f : Fld E} (hf : ContDiff ℝ ∞ f) :
    Boxed (take s f) :=
  ⟨veil_box.cd.smul ((hf.comp (L.chartCd s)).comp condense_cd),
   fun h => by rw [take, veil_box.off h, zero_smul]⟩

lemma per [Load] (L : Loaded) (f : Fld E) : RayPer (take s f) := by
  intro z k
  rw [take, take, veil_deck, condense_deck, (L.ray s).turn]

lemma cts (R : Rack) {f : Par → Fld E} (hf : Cts f) :
    Cts (fun p => vary (take s (f p)) p) :=
  fun p _ => veil_box.cd.contDiffAt.tendsCAt.smul
    ((condense_cd.contDiffAt.tendsCAt.andThen (R.chartCts s p _)).andThen (hf p _))

lemma germ [Load] (f : Fld E) {z : V 4} (hz : ‖w • transverse z‖ < r/6) :
    take s f =ᶠ[𝓝 z] (f ∘ chart s) ∘ condense :=
  (veil_germ hz).mono fun _ h => by rw [take, h, Pi.one_apply, one_smul]; rfl

end

variable [Pick]

lemma val (hn : NearAxis z) :
    Ev (take s f z = f (chart s (condense z))) :=
  filter_all _ => (germ s f ¡hn.inner).eq_of_nhds

lemma panel (hz : RayCore z) :
    Ev (take s f (enlarge z) = f (chart s z)) := by
  simpa only [condense_enlarge] using (val (s := s) (f := f) (near_enlarge.mpr hz.2))

variable [Ready]

lemma sharp (hf : Speck q s v f) : Sharp v (take s f) := by
  refine Sharp.mk' (filter_all _ => box s ¡loaded (¡hf.fine).cd) ?_ ?_
  · intro z hz hn
    exact (stamp_of_tilt (hf.tilt hz.disc)).germ (filter_all _ => germ s f ¡hn.inner)
  · intro z hz hn c
    have h := stamp_of_tilt (hf.tail q_nn hz.disc (mt near_iff.mpr hn) c)
    exact ((stamp_veil hz).bi h (ContinuousLinearMap.lsmul ℝ ℝ)).mono (by rw [zero_add])

lemma ghost_back (hf : Speck q s v f) (hg : Ghost Sharp (take s f)) :
    Ghost (Spot slab 1) f :=
  fun c => (hf.sharpen q_nn (fun _ hz =>
    ((hg c).val (slab_enlarge (ev_and.mp hz.1).1)).congr (panel hz))).spot q_lo q_one

end Take

/-! ### Zero extension -/

def emit [UIdx] [Load] (s : Bool) (f : Fld E) : Fld E :=
  viaRay s (f ∘ enlarge)

namespace Emit

section
variable [UIdx] {f : Fld E}

lemma supp (hb : Boxed f) {z : V 4} (hz : z ∉ disc (r/2)) :
    f (enlarge z) = 0 :=
  hb.off fun h => hz (by
    have : ‖transverse z‖ ≤ r/3 := by simpa only [condense_enlarge] using box_condense.mp h
    exact this.trans_lt edge_half)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma periodic (hp : RayPer f) : RayPer (f ∘ enlarge) := by
  intro z k
  rw [Function.comp_apply, enlarge_deck, hp]
  rfl

lemma family (R : Rack) {f : Par → Fld E}
    (hb : ∀ p, Boxed (f p)) (hp : ∀ p, RayPer (f p)) (hc : Cts f) (s : Bool) :
    Family (fun p => vary (emit s (f p)) p) :=
  R.via_family s half_lt (fun p => periodic (hp p))
    (fun p _ _ => supp (hb p))
    (fun p _ _ => enlarge_cd.contDiffAt.tendsCAt.andThen (hc p _))

variable [Load]

lemma off (hb : Boxed f) {x : V 4} (hx : x ∉ tube s (r/2)) :
    emit s f x = 0 :=
  viaRay_supp (fun _ _ => supp hb) hx

lemma inTube (hb : Boxed f) (s : Bool) : InTube s (emit s f) :=
  fun _ hx => off hb fun h => hx (subset_closure h)

omit [NormedSpace ℝ E] in
lemma val (L : Loaded) (s : Bool) (hp : RayPer f) {z : V 4} (hz : z ∈ disc r) :
    emit s f (chart s z) = f (enlarge z) :=
  L.via_chart s (periodic hp) hz

end

variable [Pick] [Ready]

omit [NormedSpace ℝ E] in
lemma ev (s : Bool) (hp : Ev (RayPer f)) (hz : Ev (z ∈ disc r)) :
    Ev (emit s f (chart s z) = f (enlarge z)) :=
  filter_all _ => val ¡loaded s ¡hp ¡hz

lemma speck (hf : Sharp v f) (hp : Ev (RayPer f)) (s : Bool) :
    Speck q s v (emit s f) := by
  apply Speck.fromCore q_nn (v₀ := v)
  · exact spot_via s (q_lo.trans q_one) half_lt (filter_all _ => periodic ¡hp)
      (filter_all _ => fun _ _ => supp ¡hf.box)
      (filter_all _ => fun _ _ => ((¡hf.cd).comp enlarge_cd).contDiffAt)
      (fun _ hz => tilt_of_stamp_iso (hf.bounds (slab_enlarge (ev_and.mp hz).1)))
  · exact filter_all _ => inTube ¡hf.box s
  · rintro z ⟨hz,hn⟩
    apply (tilt_of_stamp_core (hf.bounds (slab_enlarge (ev_and.mp hz).1)) hn).congr
    exact filter_all _ =>
      ((disc_open r).eventually_mem (¡hz).2).mono fun _ hy => val ¡loaded s ¡hp hy
  · intro z hz hn c
    exact (hf.tiny (slab_enlarge (ev_and.mp hz).1) (mt near_enlarge.mp hn) c).congr
      (filter_all _ => (val ¡loaded s ¡hp (¡hz).2).symm)

omit [NormedSpace ℝ E] in
lemma near (s : Bool) (hp : Ev (RayPer f)) (hn : NearAxis z) (hz : Ev (z ∈ slab)) :
    Ev (emit s f (chart s (condense z)) = f z) := by
  simpa only [enlarge_condense] using ev s hp (ev_and.mp (hn.core hz).1).2

end Emit

end Rescale

/-!
## The fast preconditioner

Here we assemble the linear solver, given the coefficients
(`Studio`) in the diffraction model and a local comparison
assertion about the model PDE; see `Right` below.

On a pure charge in band:

1. Take the input into physical chart coordinates, cutting near
   the axis (`Fast.take`).
2. Solve the model PDE by the approximate inverse `play`
   (cut Fourier transforms and ODE).
3. Emit the resulting chart field as a spacetime field and
   send as a TT amplitude.

Zero otherwise.
-/

section Studio

/-- One per sheet at each parameter. -/
structure Studio where
  B : Fld Rate
  G : Charge → MatrixField

abbrev Light := CX Pot

section
variable [Setup] [Load]

def voice (s : Bool) (A : Fld Light) : Fld Signal :=
  fun x => playC (Lines.hear s x) (A x)

def sing (s : Bool) (u : Fld Signal) : Fld Light :=
  fun x => playC (Lines.send s x) (u x)

variable [UIdx]

def listen (s : Bool) (A : Fld Light) :=
  take s (voice s A)

def Studio.pitch (S : Studio) (k : Charge) :=
  rate S.B (S.G k)

def Studio.track (S : Studio) (s : Bool) (k : Charge) (t : Fld Signal) :=
  play (S.pitch k) (take s t)

def Studio.output (S : Studio) (s : Bool) (k : Charge) (t : Fld Signal) :=
  sing s (emit s (S.track s k t))

end

variable [Setup]

/-- Global clauses, including parity. -/
structure Slick (S : Par → Studio) : Prop where
  B : Cts (fun p => (S p).B)
  G (k : Charge) (i j : Side) : Cts (fun p => (S p).G k i j)
  perB (p : Par) : RayPer (S p).B
  perG (p : Par) (k : Charge) (i j : Side) : RayPer ((S p).G k i j)
  even (p : Par) : ∀ z u, (S p).B z (conjC u) = conjC ((S p).B z u)
  odd (p : Par) (k : Charge) (i j : Side) : (S p).G (-k) i j = -(S p).G k i j

/-- The remaining comparison assertion is only on the core and only for
values. The improved bound is required if the amplitude is pure TT. -/
structure Right (s : Bool) (S : Hy (Par → Studio)) : Prop where
  slick : Ev (Slick S)
  stability [Pick] {k : Hy Charge} : Ev (Single s k) → Ev (Band k) →
    Profiled (S param).B ((S param).G k)
  localize [Pick] {k : Hy Charge} {t : HF Signal} {A : HF Light}
      (h : Model s k t A) {z : Hy (V 4)}
      (hz : Ev (z ∈ slab)) (hn : NearAxis z) :
      let e : Hy Signal := predict k A (chart s (condense z)) -
        propagate (S param).B ((S param).G k) (listen s A) z
      Size 0 e ∧ (Ev (PureTT k A) → Size (b/10) e)

namespace Slick

variable {S : Par → Studio}

lemma cts (h : Slick S) (k : Charge) : Cts (fun p => (S p).pitch k) :=
  rate_cts h.B (h.G k)

lemma per (h : Slick S) (k : Charge) (p : Par) : RayPer ((S p).pitch k) :=
  rate_per (h.perB p) (h.perG p k)

lemma conj (h : Slick S) (k : Charge) (p : Par) (z : V 4) (u : Signal) :
    (S p).pitch (-k) z (conjC u) = conjC ((S p).pitch k z u) :=
  rate_conj (h.even p) (fun i j => congrFun (h.odd p k i j)) z u

end Slick

/-! ### Exact polarization and past -/

section
variable [UIdx] [Load] {k : Charge} {s : Bool} {x : V 4}

lemma tt_single (hs : Single s k) (h : Lines.Shape k) (A : Fld Light) :
    playC (Lines.tt k x) (A x) = sing s (voice s A) x :=
  Prod.ext (h.tt_single hs _ _) (h.tt_single hs _ _)

omit [UIdx] in
lemma voice_sing (h : Lines.Illuminated s x) (f : Fld Signal) :
    voice s (sing s f) x = f x :=
  Prod.ext (h.hear_send _) (h.hear_send _)

lemma voice_emit (hl : ∀ x ∈ slab ∩ Lines.collar s, Lines.Illuminated s x)
    {f : Fld Signal} (hf : Boxed f) (hx : x ∈ slab) :
    voice s (sing s (emit s f)) x = emit s f x := by
  by_cases hc : x ∈ tube s (r/2)
  · exact voice_sing (hl x ⟨hx, tube_mono (by darith [Setup.r_pos]) hc⟩) _
  · rw [voice, sing, Emit.off hf hc, (linearRight playC_bi _).map_zero,
      (linearRight playC_bi _).map_zero]

lemma emit_tt (hs : Single s k) (h : Lines.Shape k)
    (hl : ∀ x ∈ slab ∩ Lines.collar s, Lines.Illuminated s x)
    {f : Fld Signal} (hf : Boxed f) :
    PureTT k (sing s (emit s f)) := by
  intro x hx
  rw [tt_single hs h, sing, voice_emit hl hf hx]
  rfl
lemma output_past (S : Studio) (k : Charge) (s : Bool) (L : Loaded)
    (hcd : ContDiff ℝ ∞ (S.pitch k)) {t : Fld Signal}
    (hf : ContDiff ℝ ∞ t) (hp : past.EqOn t 0) :
    past.EqOn (S.output s k t) 0 := by
  intro x hx
  suffices emit s (S.track s k t) x = 0 by
    rw [Studio.output, sing, this, (linearRight playC_bi _).map_zero]
    rfl
  by_cases hc : x ∈ tube s r
  · have he : x 0 ≤ crossing - 1.25*τ := hx.2.resolve_left
      (not_le.mpr ((by norm_num : (4:ℝ)<6).trans_le (L.sideTube hx.1 hc)))
    rw [emit, viaRay, ite_eq_left hc, Function.comp_apply, Studio.track]
    have hh : enlarge (back s x) 0 ∈ Set.Icc firstTime (x 0) := by
      rw [enlarge_time, ← (onRay_back hc).time L]
      exact ⟨hx.1.1, le_rfl⟩
    refine Play.silent isPreconnected_Icc ⟨le_rfl,hx.1.1⟩ hcd (Take.box s L hf) ?_ hh
    intro y hy
    have hp' : chart s (condense y) ∈ past := by
      refine ⟨?_, .inr ?_⟩
      · simpa only [slab, slabTo, Set.mem_ofPred, (L.ray s).time, condense_time]
          using (show y 0 ∈ Set.Icc firstTime topTime from ⟨hy.1,hy.2.trans hx.1.2⟩)
      · rw [(L.ray s).time, condense_time]; exact hy.2.trans he
    rw [take, hp hp', Pi.zero_apply, smul_zero]
  · exact viaRay_off _ hc

end

/-! ### Input bounds -/

variable [Pick] [Ready] [SymAPI] {s : Bool} {k : Hy Charge} {A : HF Light} {t : HF Signal}

lemma listen_sharp (h : Speck q s 0 A) : Sharp 0 (listen s A) :=
  Take.sharp ((h.bi_spot (reverse_bi playC_bi)
    ((SymAPI.hear s).spot.rate q_lo) q_lo).mono (by norm_num))

lemma sing_speck {v : ℝ} (h : Speck q s v t) : Speck q s v (sing s t) :=
  (h.bi_spot (reverse_bi playC_bi)
    ((SymAPI.send s).spot.rate q_lo) q_lo).mono (by rw [add_zero])

/-! ### The solver estimate -/

namespace Right

variable {S : Hy (Par → Studio)} (r : Right s S) (h : Model s k t A)

local notation "B" => Studio.B (S param)
local notation "G" => Studio.G (S param) k
local notation "error" => take s t - propagate B G (listen s A)
local notation "trk" => Studio.track (S param) s k t
local notation "out" => Studio.output (S param) s k t

include h in
omit [SymAPI] in
lemma input : Mild Sharp (take s t) := by
  obtain ⟨_,m⟩ := h.input
  exact ⟨_, Take.sharp m⟩

include r h

omit [SymAPI] in
private lemma local_error (z : Hy (V 4)) (hz : Ev (z ∈ slab)) (hn : NearAxis z) :
    Size 0 (error z) ∧ (Boost k t A → Ev (separated ≤ z 0) → Size (b/10) (error z)) := by
  obtain ⟨he,hl⟩ := r.localize h hz hn
  let y : Hy (V 4) := chart s (condense z)
  have hy := (RayPt.of_chart s (hn.core hz).1).slabX
  have e : Ev ((t y - predict k A y) +
      (predict k A y - propagate B G (listen s A) z) = error z) := by
    filter_upwards [Take.val (s := s) (f := t) hn] with i hi
    rw [Pi.sub_apply, sub_add_sub_cancel, hi]
  refine ⟨((h.error _ hy).add he).congr e, fun hb hz' => ?_⟩
  have hy' : Ev (separated ≤ y 0) := filter_all _ => by
    rw [show y = chart s (condense z) from rfl, ((¡loaded).ray s).time, condense_time]
    exact ¡hz'
  exact ((hb.late _ (hy.and hy')).add (hl hb.polarized)).congr e

lemma track : Sharp 0 trk := by
  have u := listen_sharp h.amp
  have e : Sharp 0 (trk - listen s A) := by
    refine (r.stability h.single h.band).compare (by darith [Setup.b_pos])
      (input h) u ?_ (fun z hz hn => (r.local_error h z hz hn).1)
        (fun z hz hn => (r.local_error h z (ev_and.mp hz).1 hn).1)
    exact fun z hz => u.val (filter_all _ => ⟨(¡hz).ge, (¡hz).le.trans (¡span).order.le⟩)
  simpa only [sub_add_cancel] using e.add u

lemma track_gain (hb : Boost k t A) : Sharp (b/10) (trk - listen s A) := by
  refine (r.stability h.single h.band).compare (by darith [Setup.b_pos])
    (input h) (listen_sharp h.amp) ?_ (fun z hz hn => (r.local_error h z hz hn).1)
    (fun z hz hn => (r.local_error h z (ev_and.mp hz).1 hn).2 hb (ev_and.mp hz).2)
  intro z hz
  apply Size.zero.congr
  filter_upwards [hb.init, hz, loaded] with i hi he l
  rw [listen, take, voice, hi _ (by rw [(l.ray s).time, condense_time, he]),
    (linearRight playC_bi _).map_zero, smul_zero]

omit h [SymAPI] in
lemma per : Ev (RayPer trk) :=
  filter_all _ => Play.per ((¡r.slick).per _ _) (Take.per _ ¡loaded _)

lemma output : Speck q s 0 out :=
  sing_speck (Emit.speck (r.track h) r.per s)

lemma gain (hb : Boost k t A) : Speck q s (b/100) (out - A) := by
  refine ((r.output h).sub h.amp).sharpen q_nn fun z hz => ?_
  let x : Hy (V 4) := chart s z
  have hx := (RayPt.of_chart s hz.1).slabX
  have hu := (r.track_gain h hb).val (slab_enlarge (ev_and.mp hz.1).1)
  have hs : Size (b/10) (emit s trk x - voice s A x) := by
    apply hu.congr
    filter_upwards [Emit.ev s (r.per (k := k) (t := t)) (ev_and.mp hz.1).2,
      Take.panel (s := s) (f := voice s A) hz] with i e f
    rw [Pi.sub_apply, listen, f, ← e]
  have he : Ev (sing s (voice s A) x = A x) :=
    filter_all _ => (tt_single ¡h.single ((¡SymAPI.shape) k) A).symm.trans
      ((¡hb.polarized) x ¡hx)
  have m : Size (b/10) (playC (Lines.send s x) (emit s trk x - voice s A x)) := by
    toll [hs, (SymAPI.send s).spot.val hx]
  refine (m.mono (show b/100 ≤ _ by darith [Setup.b_pos])).congr ?_
  filter_upwards [he] with i e
  rw [(linearRight playC_bi _).map_sub]
  exact congrArg (playC (Lines.send s x) (emit s trk x) - ·) e

lemma reflects (hg : Ghost (Spot slab 1) out) : Ghost (Spot slab 1) t := by
  have ht := r.track h
  have hy : Ghost Sharp trk := by
    intro c
    refine ht.promote fun z hz => ?_
    by_cases hn : NearAxis z
    · let x : Hy (V 4) := chart s (condense z)
      have hx : Ev (x ∈ slab) := (RayPt.of_chart s (hn.core hz).1).slabX
      have m : Size c (voice s out x) := by
        unfold voice
        toll [(hg c).val hx, (SymAPI.hear s).spot.val hx]
      exact m.congr (filter_all _ =>
        (voice_emit ((¡SymAPI.illuminates) s) ¡ht.box ¡hx).trans
          ¡(Emit.near s (r.per (k := k) (t := t)) hn hz))
    · exact ht.tiny hz hn c
  obtain ⟨_,hm⟩ := h.input
  exact Take.ghost_back hm
    (Play.ghost_back (r.stability h.single h.band).stable (input h) hy)

lemma effect : Effect s k t A out := by
  refine ⟨r.output h, ?_, ?_, r.reflects h, r.gain h⟩
  · exact filter_all _ =>
      emit_tt ¡h.single ((¡SymAPI.shape) _) ((¡SymAPI.illuminates) s) ¡(r.track h).box
  · obtain ⟨_,hm⟩ := h.input
    exact filter_all _ =>
      output_past _ _ _ ¡loaded (((¡r.slick).cts _).cd _) (¡hm.fine).cd ¡h.input_past

end Right

end Studio

/-!
## The global linear solver

Making a total real-linear map, compatible with conjugation and
continuous for families. The total extension is insignificant;
we only need to handle smooth spacetime fields, so precompose
with any linear projection onto them (on the real/imaginary components).
-/

section Linear

/-! ### Smooth projection -/

namespace Project

def smooth : Submodule ℝ (Fld (V 2)) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by simp only [Set.mem_ofPred]; exact contDiff_const
  add_mem' := by simp only [Set.mem_ofPred]; exact fun hx hy => hx.add hy
  smul_mem' := by simp only [Set.mem_ofPred]; exact fun _ _ hx => contDiff_const.smul hx

theorem possible : ∃ p, LinearMap.comp p smooth.subtype = LinearMap.id :=
  LinearMap.exists_extend _

def cut : Fld (V 2) →ₗ[ℝ] Fld (V 2) :=
  smooth.subtype.comp possible.choose

lemma cd (f) : ContDiff ℝ ∞ (cut f) := (possible.choose f).property

lemma fixed {f} (hf : ContDiff ℝ ∞ f) : cut f = f :=
  congrArg Subtype.val
    (DFunLike.congr_fun possible.choose_spec (⟨f, hf⟩ : smooth))

end Project

def prepare (f : Fld Signal) : Fld Signal :=
  fun x => (Project.cut (Prod.fst ∘ f) x, Project.cut (Prod.snd ∘ f) x)

lemma prepare_cd (f) : ContDiff ℝ ∞ (prepare f) :=
  (Project.cd _).prodMk (Project.cd _)

lemma prepare_fixed {f} (hf : ContDiff ℝ ∞ f) : prepare f = f := by
  unfold prepare
  rw [Project.fixed (show ContDiff ℝ ∞ (Prod.fst ∘ f) from hf.fst),
      Project.fixed (show ContDiff ℝ ∞ (Prod.snd ∘ f) from hf.snd)]
  rfl

lemma prepare_add (f g) : prepare (f + g) = prepare f + prepare g :=
  funext fun _ => Prod.ext (congrFun (Project.cut.map_add _ _) _)
    (congrFun (Project.cut.map_add _ _) _)

lemma prepare_smul (a : ℝ) (f) : prepare (a • f) = a • prepare f :=
  funext fun _ => Prod.ext (congrFun (Project.cut.map_smul _ _) _)
    (congrFun (Project.cut.map_smul _ _) _)

lemma prepare_conj (f) : prepare (conjC ∘ f) = conjC ∘ prepare f :=
  funext fun x => Prod.ext rfl (congrFun (map_neg Project.cut (Prod.snd ∘ f)) x)

/-! ### Constructing the row -/

variable [Setup]

section
variable [UIdx] [Load] (s : Bool)

def put (f : Fld Signal) := sing s (emit s f)

lemma put_add (f g) : put s (f+g) = put s f + put s g := by
  funext x
  simp only [put, Pi.add_apply, sing]
  rw [← (linearRight playC_bi _).map_add]
  unfold emit viaRay
  split
  · rfl
  · rw [add_zero]

lemma put_smul (a : ℝ) (f) : put s (a • f) = a • put s f := by
  funext x
  simp only [put, Pi.smul_apply, sing]
  rw [← (linearRight playC_bi _).map_smul]
  unfold emit viaRay
  split
  · rfl
  · rw [smul_zero]

lemma put_conj (f) : put s (conjC ∘ f) = conjC ∘ put s f := by
  funext x
  have e : emit s (conjC ∘ f) x = conjC (emit s f x) := by
    unfold emit viaRay
    split
    · rfl
    · rw [conjC_lin.map_zero]
  simp only [Function.comp_apply, put, sing, e]
  exact Prod.ext rfl (map_neg (Lines.send s x) _)

def rawOutput (S : Studio) (k : Charge) (t : Fld Signal) :=
  put s (play (S.pitch k) (take s (prepare t)))

lemma raw_linear (L : Loaded) (S : Studio) (k : Charge)
    (hcd : ContDiff ℝ ∞ (S.pitch k)) :
    IsLinearMap ℝ (rawOutput s S k) where
  map_add f g := by
    have e : take s (prepare f + prepare g) = take s (prepare f) + take s (prepare g) :=
      funext fun z => smul_add _ _ _
    unfold rawOutput
    rw [prepare_add, e, Play.add hcd (Take.box s L (prepare_cd _))
      (Take.box s L (prepare_cd _)), put_add]
  map_smul a f := by
    have e : take s (a • prepare f) = a • take s (prepare f) :=
      funext fun z => by rw [take, Pi.smul_apply, Pi.smul_apply, take, smul_comm]
    unfold rawOutput
    rw [prepare_smul, e, Play.smul hcd (Take.box s L (prepare_cd _)), put_smul]

lemma raw_conj (L : Loaded) (S : Studio) (k : Charge)
    (hc : ∀ k, ContDiff ℝ ∞ (S.pitch k))
    (h : ∀ z u, S.pitch (-k) z (conjC u) = conjC (S.pitch k z u)) (t : Fld Signal) :
    rawOutput s S (-k) (conjC ∘ t) = conjC ∘ rawOutput s S k t := by
  have e : take s (conjC ∘ prepare t) = conjC ∘ take s (prepare t) :=
    funext fun _ => (conjC_lin.map_smul _ _).symm
  unfold rawOutput
  rw [prepare_conj, e, Play.conj (hc k) (hc (-k)) (Take.box s L (prepare_cd _)) h,
    put_conj]

open Classical in
def bundle (S : Studio) (k : Charge) : Fld Signal →ₗ[ℝ] Fld Light :=
  if h : IsLinearMap ℝ (rawOutput s S k) then h.mk' _ else 0

open Classical in
def reserve (T : Bool → Studio) (k : Charge) : Fld Signal →ₗ[ℝ] Fld Light :=
  if h : Band k ∧ ∃ s, Single s k then bundle h.2.choose (T h.2.choose) k
  else 0

lemma reserve_zero (T : Bool → Studio) {k : Charge}
    (h : ¬(Band k ∧ ∃ s, Single s k)) :
    reserve T k = 0 := dite_eq_right h

variable {s}

lemma reserve_apply (L : Loaded) (T : Bool → Studio) {k : Charge}
    (hs : Single s k) (hb : Band k) (hc : ContDiff ℝ ∞ ((T s).pitch k)) (t : Fld Signal) :
    reserve T k t = rawOutput s (T s) k t := by
  have h : Band k ∧ ∃ s, Single s k := ⟨hb, _, hs⟩
  have e : h.2.choose = s :=
    by_contra fun hn => hs.1 (h.2.choose_spec.2 s hn)
  rw [reserve, dite_eq_left h, e, bundle, dite_eq_left (raw_linear s L (T s) k hc)]
  rfl

lemma reserve_conj (L : Loaded) (T : Bool → Studio)
    (hc : ∀ s k, ContDiff ℝ ∞ ((T s).pitch k))
    (h : ∀ s k z u, (T s).pitch (-k) z (conjC u) = conjC ((T s).pitch k z u))
    (k : Charge) (t : Fld Signal) :
    reserve T (-k) (conjC ∘ t) = conjC ∘ reserve T k t := by
  have nB : Band (-k) ↔ Band k := by simp [Band]
  have nS (s : Bool) : Single s (-k) ↔ Single s k := by simp [Single]
  by_cases e : Band k ∧ ∃ s, Single s k
  · obtain ⟨b,s,hs⟩ := e
    rw [reserve_apply L _ ((nS s).mpr hs) (nB.mpr b) (hc _ _),
      reserve_apply L _ hs b (hc _ _), raw_conj s L _ k (hc _) (h s k)]
  · have e' : ¬(Band (-k) ∧ ∃ s, Single s (-k)) := by simpa only [nB,nS]
    rw [reserve_zero T e', reserve_zero T e]
    exact funext fun _ => conjC_lin.map_zero.symm

lemma reserve_output (L : Loaded) (T : Bool → Studio) {k : Charge}
    (hs : Single s k) (hb : Band k) (hc : ContDiff ℝ ∞ ((T s).pitch k))
    {t : Fld Signal} (ht : ContDiff ℝ ∞ t) :
    reserve T k t = (T s).output s k t := by
  rw [reserve_apply L T hs hb hc, rawOutput, prepare_fixed ht]
  rfl

end

lemma reserve_family [UIdx] (R : Rack) {S : Bool → Par → Studio}
    (h : ∀ s, Slick (S s)) (send : ∀ s, Family (vary (Lines.send s)))
    (k : Charge) {t : Par → Fld Signal} (ht : Family t) :
    Family (fun p => vary (reserve (fun s => S s p) k (t p)) p) := by
  by_cases e : Band k ∧ ∃ s, Single s k
  case neg =>
    have eq : (fun p => vary (reserve (fun s => S s p) k (t p)) p) = 0 := by
      funext p
      let := data p
      change reserve _ k _ = _
      rw [reserve_zero _ e]
      rfl
    rw [eq]
    exact .zero
  obtain ⟨b,s,hs⟩ := e
  let u := fun p => vary (take s (t p)) p
  have cu : Cts u := Take.cts s R ht.cts
  have bu (p : Par) : Boxed (u p) :=
    letI := data p; Take.box s (R.loaded p) (ht.cts.cd p)
  let v p := play ((S s p).pitch k) (u p)
  have ca := (h s).cts k
  have cv : Cts v := Play.cts ca bu cu
  have fam := (send s).bi playC_bi (Emit.family R
    (fun p => Play.box (ca.cd p) (bu p))
    (fun p => Play.per ((h s).per k p) (letI := data p; Take.per s (R.loaded p) _))
    cv s)
  have eq : (fun p => vary (reserve (fun s => S s p) k (t p)) p) =
      fun p => vary ((S s p).output s k (t p)) p := by
    funext p
    let := data p
    exact reserve_output (R.loaded p) (fun s => S s p) hs b (ca.cd p) (ht.cts.cd p)
  rw [eq]
  exact fam

lemma Effect.congr [Pick] {s : Bool} {k : Hy Charge} {t : HF Signal} {A u v : HF Light}
    (h : Effect s k t A u) (e : Ev (u = v)) : Effect s k t A v :=
  ⟨h.profile.congr e, filter_all _ => ¡e ▸ ¡h.polarized, filter_all _ => ¡e ▸ ¡h.on_past,
   fun hg => h.reflects fun c => (hg c).congr (filter_all _ => (¡e).symm),
   fun hb => (h.gain hb).congr (filter_all _ => congrArg (· - A) ¡e)⟩

theorem extend [Ready] [SymAPI] (S : Hy (Bool → Par → Studio))
    (h : ∀ s, Right s (S s)) : ∃ row, Works row := by
  have slick : Ev (∀ s, Slick (S s)) := eventually_all.mpr fun s => (h s).slick
  have send : Ev (∀ s, Family (vary (Lines.send s))) :=
    eventually_all.mpr fun s => (SymAPI.send s).family
  refine ⟨fun p => vary (reserve (fun s => S s p)) p, ?_, ?_, ?_, ?_⟩
  · exact filter_all _ => fun k _ => reserve_family ¡rack ¡slick ¡send k
  · filter_upwards [rack,slick] with i R g p
    let := data p
    exact reserve_conj (R.loaded p) (fun s => S s p)
      (fun s k => ((g s).cts k).cd p)
      (fun s k => (g s).conj k p)
  · exact .of_forall fun p k =>
      letI := data p
      reserve_zero (fun s => S s p)
  · intro _ s k t A m
    refine ((h s).effect m).congr ?_
    obtain ⟨_,ht⟩ := m.input
    exact filter_all _ =>
      (reserve_output ¡loaded (fun s => S s param) ¡m.single ¡m.band
        ((((¡slick) s).cts k).cd param) (¡ht.fine).cd).symm

end Linear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast
