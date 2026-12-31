module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Image
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Canvas

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Smooth endpoint shutters for a passage

Ci2. We put two masks on the chain to isolate the phase-space apertures.
The masks have to be mild even in very high orders of differentiation.
So we don't take the literal bump of the phase-derived gap. Instead we
use a fixed smooth separator in the mixed coordinates, on direction
space. The low-order bounds on the phase suffice for the uniform
continuity needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Masker

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Ultra Param Bichar EAlg Ch
open Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

local notation "yc" => Budget.level YY

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Wash (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bounded : ∀ x, |f x| ≤ 1

variable [FiniteDimensional ℝ E]

theorem plateau {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    (h : Disjoint A B) :
    ∃ f : E → ℝ, Wash f ∧ (∀ x ∈ A, f x = 1) ∧ ∀ x ∈ B, f x = 0 := by
  obtain ⟨u, su, hu, cu⟩ := hB.isOpen_compl.exists_contDiff_support_eq (n:=⊤)
  obtain ⟨v, sv, hv, cv⟩ := hA.isOpen_compl.exists_contDiff_support_eq (n:=⊤)

  have U x : u x = 0 ↔ x ∈ B := by
    simpa [su] using (Function.notMem_support (f := u) (x := x)).symm
  have V x : v x = 0 ↔ x ∈ A := by
    simpa [sv] using (Function.notMem_support (f := v) (x := x)).symm
  have pu x := (cu (Set.mem_range_self x)).1
  have pv x := (cv (Set.mem_range_self x)).1
  have p x : 0 < u x + v x :=
    (add_nonneg (pu x) (pv x)).lt_of_ne' fun e => by
      obtain ⟨eu, ev⟩ := (add_eq_zero_iff_of_nonneg (pu x) (pv x)).mp e
      exact Set.disjoint_left.mp h ((V _).mp ev) ((U _).mp eu)
  refine ⟨fun x => u x / (u x + v x), ⟨hu.div (hu.add hv) (fun x => (p x).ne'), ?_⟩,
    fun x hx => (div_eq_one_iff_eq (p x).ne').mpr ?_, fun x hx => ?_⟩
  · intro x
    rw [abs_of_nonneg (div_nonneg (pu x) (p x).le), div_le_one (p x)]
    exact le_add_of_nonneg_right (pv x)
  · rw [(V x).mpr hx, add_zero]
  · simp only [(U x).mpr hx, zero_div]

open Metric in
/-- Internal sets in a compactum with no YY-close pair
can be separated at YY smooth cost. -/
theorem separator (A B : Hy (Set E)) {K : Set E}
    (hK : IsCompact K) (hA : Ev (A ⊆ K))
    (apart : ∀ x y : Hy E, Ev (x ∈ A) → Ev (y ∈ B) → ¬ ‖x - y‖ ≺[yc] 1) :
    ∃ f : Hy (E → ℝ), Std YY f ∧
      Ev (Wash f ∧ (∀ x ∈ A, f x = 1) ∧ ∀ x ∈ B, f x = 0) := by
  obtain ⟨r, _, sr, _, pr, dist⟩ := OnPatch.uniform
    (d := fun z : E × E => ‖z.1 - z.2‖)
    (p := fun z => z.1 ∈ A → z.2 ∈ B → False)
    (a := fun _ => 1)
    (k := YY) (fun z hz =>
      ⟨ev_imp.mpr fun h => ev_imp.mpr fun g => (apart _ _ h g hz).elim, .rfl⟩)
  obtain ⟨t, st, ht⟩ := ((sr.map fun r t => t ⊆ K ∧ t.Finite ∧
    K ⊆ ⋃ y ∈ t, ball y (r / 3)).ev_exists.mp
      (pr.mono fun h => Metric.finite_approx_of_totallyBounded hK.totallyBounded _
        (by positivity)))
  let c : Hy (Set E) := {z ∈ t | ∃ x ∈ A, x ∈ ball z (r / 3)}
  have sc : Std YY c := (st.map Set.powerset).of_mem_finite
    (ht.right.left.mono Set.Finite.powerset)
    (.of_forall (fun hz => hz.1))

  have spec : Std YY (fun f : E → ℝ => Wash f ∧
      (∀ x ∈ ⋃ z ∈ c, closedBall z (r / 3), f x = 1) ∧
        ∀ x ∈ (⋃ z ∈ c, ball z (r / 2))ᶜ, f x = 0) := by ustd [sc, sr]
  obtain ⟨f, sf, hf⟩ := spec.ev_exists.mp (by
    filter_upwards [pr, ht] with i h ht
    have fin : c.Finite := ht.2.1.subset fun _ hz => hz.1
    refine plateau (fin.isClosed_biUnion fun _ _ => isClosed_closedBall)
      (isOpen_biUnion fun _ _ => isOpen_ball).isClosed_compl ?_
    exact disjoint_compl_right.mono_left (Set.iUnion₂_mono fun _ _ =>
      closedBall_subset_ball (by linarith only [h])))
  refine ⟨_, sf, ?_⟩
  filter_upwards [pr, hA, ht, hf, dist] with i h hA ht hf hd
  refine ⟨hf.1, fun x hx => hf.2.1 x ?_, fun x hx => hf.2.2 x ?_⟩
  · obtain ⟨z, hz, hball⟩ := Set.mem_iUnion₂.mp (ht.2.2 (hA hx))
    exact Set.mem_iUnion₂.mpr ⟨z, ⟨hz, x, hx, hball⟩, ball_subset_closedBall hball⟩
  · intro hbad
    obtain ⟨z, ⟨-, y, hy, hb⟩, hb'⟩ := Set.mem_iUnion₂.mp hbad
    refine (hd (y, x) ?_).1 hy hx
    rw [abs_norm, ← dist_eq_norm]
    exact (dist_triangle_right y x z).trans (by linarith only [h, mem_ball.mp hb, mem_ball.mp hb'])

/-- A standard positive aperture, radius or margin. -/
structure Width (r : Hy ℝ) : Prop where
  std : Std YY r
  pos : Ev (0 < r)

namespace Width

variable {r s : Hy ℝ} (h : Width r) (g : Width s)
include h

theorem same : r ≐[yc] 1 :=
  ⟨h.std.level_bound, by ugrow [(h.std.map Inv.inv).level_bound, h.pos]⟩

theorem le {z : Hy ℝ} (hz : z ≺[yc] 1) : Ev (z ≤ r) :=
  (OnPatch.small_lt hz h.std h.pos).mono le_of_lt

include g in
protected theorem min : Width (min r s) :=
  ⟨h.std.map₂ g.std min, filter_all _ => lt_min ¡h.pos ¡g.pos⟩

protected theorem div (n : ℝ) (hn : 0 < n) : Width (r / n) :=
  ⟨h.std.map (·/n), h.pos.mono (div_pos · hn)⟩

theorem half : Width (r / 2) := h.div 2 (by norm_num)

end Width

theorem wash_typed [Scale] {f : Hy (E → ℝ)} (sf : Std YY f)
    (hf : Ev (Wash f)) {x : Hy E} (hx : ‖x‖ ≲[yc] 1) :
    Typed 0 0 f x :=
  (Warm.of_lim hx).typed sf (hf.mono fun h _ _ => h.smooth.contDiffAt)

end Smooth

/-- Smooth direction for designing shutters (not necessarily
the same altitude as `normed`). -/
def sky (k : V 3) : V 3 := (rad k)⁻¹ • k

theorem sky_smul (k : V 3) {r : ℝ} (hr : 0 < r) :
    sky (r • k) = sky k := by
  rw [sky, rad_smul, abs_of_pos hr, mul_inv_rev, mul_smul, inv_smul_smul₀ hr.ne']; rfl

theorem rad_pos {k : V 3} (hk : k ≠ 0) : 0 < rad k :=
  (norm_pos_iff.mpr hk).trans_le (norm_le_rad _)

theorem rad_sky {k : V 3} (hk : k ≠ 0) : rad (sky k) = 1 := by
  rw [sky, rad_smul, abs_of_pos (inv_pos.mpr (rad_pos hk)), inv_mul_cancel₀ (rad_pos hk).ne']

theorem sky_sm {k : V 3} (hk : k ≠ 0) : ContDiffAt ℝ ∞ sky k :=
  ((contDiffAt_rad hk).inv (rad_pos hk).ne').smul contDiffAt_id

theorem rad_same (k : Hy (V 3)) : rad k ≐[yc] ‖k‖ := by
  ugrow [show Ev (‖k‖ ≤ rad k) from .of_forall (norm_le_rad _),
    show Ev (rad k ≤ √((3 : ℕ) : ℝ) * ‖k‖) from .of_forall (rad_le _),
    (Budget.Bound.const (b := yc) (√((3 : ℕ) : ℝ)))]

private theorem warm_nonzero {k : Hy (V 3)} (hk : ‖k‖ ≐[yc] 1) : Warm (· ≠ 0) k := by
  obtain ⟨x, sx, _, hx⟩ := Warm.of_lim hk.1
  refine ⟨_, sx, ?_, hx⟩
  simp only [dist_eq_norm] at hx
  exact (show Ev (‖x‖ ≠ 0) by vgrow! [hk, hx]).mono fun h => norm_ne_zero_iff.mp h

theorem down {b : Budget} {x y z : Hy ℝ} (h : y ≺[b] z) (g : x ≲[b] y) : x ≺[b] z :=
  fun q => h (q.trans g)

theorem sky_fine {k l : Hy (V 3)} (hk : ‖k‖ ≐[yc] 1)
    (d : ‖k - l‖ ≺[yc] 1) : ‖sky k - sky l‖ ≺[yc] 1 := by
  refine down d (halo_lipschitz (k := YY) (f := sky) (x := k) ?_
    (by simp only [sub_self, norm_zero]; ugrow []) (by simpa only [norm_sub_rev] using d))
  intro z hz
  exact ((warm_nonzero hk).perturb hz).jetAt (.const _) (.const _)
    (.of_forall (fun _ hx => (sky_sm hx).of_le (WithTop.coe_le_coe.mpr le_top)))

section AngleMask

/-- A YY smooth washer applied in angular coordinates. -/
def shade (f : Phase → ℝ) : Band := fun _ _ x k => f (x, sky k)

variable [Scale]

theorem shade_mask (ok : Scale.Ok) (C : Hy Studio)
    {f : Hy (Phase → ℝ)} (sf : Std YY f) (hf : Ev (Wash f)) :
    Band.MaskAt 0 C (shade f) := by
  refine ⟨fun _ _ _ _ _ _ _ => hf.mono fun h => h.bounded _, ?_⟩
  intro K e s t x u ht
  simp only [zero_mul]
  let : Fact Scale.Ok := ⟨ok⟩
  have hx : ‖x‖ ≲[yc] 1 := by ugrow [ht.space]
  have A : Typed 0 0 (fun p : Phase => f (p.1, sky p.2)) (x, u) :=
    ((Warm.of_lim hx).prodMk (warm_nonzero ht.norm)).typed (by ustd [sf])
      (hf.mono fun h _ hn => h.smooth.contDiffAt.comp _
        (contDiffAt_fst.prodMk ((sky_sm hn.2).comp _ contDiffAt_snd)))

  have pull : Typed 0 0 (fun z : Args => z.2.2 - (x, u)) (s, t, x, u) :=
    Typed.id_sub.snd.snd
  refine (A.comp_centered (f := fun z : Args => z.2.2) pull).congr ?_
  exact ht.rng.pos.mono fun h => Eventually.of_forall fun z => by
    simp only [onScale, shade, sky_smul _ h]

end AngleMask

section Close

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

def Adj (x y : Hy E) : Prop := ‖x - y‖ ≺[yc] 1

namespace Adj

variable {x y z : Hy E}

theorem tiny (h : Adj x y) : ‖x - y‖ ≺[yc] 1 := h

theorem symm (h : Adj x y) : Adj y x := by
  unfold Adj; simpa only [norm_sub_rev] using h.tiny

theorem eq (h : Ev (x = y)) : Adj x y := by
  unfold Adj
  vgrow [show Ev (x - y = 0) from h.mono sub_eq_zero.mpr]

theorem refl (x : Hy E) : Adj x x := eq (.of_forall rfl)

theorem trans (h : Adj x y) (g : Adj y z) : Adj x z := by
  unfold Adj
  ugrow [h.tiny, g.tiny,
    show Ev (‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖) from .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)]

theorem fst {x y : Hy (E × F)} (h : Adj x y) : Adj x.1 y.1 :=
  down h.tiny (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fst_le (x - y))))

theorem snd {x y : Hy (E × F)} (h : Adj x y) : Adj x.2 y.2 :=
  down h.tiny (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_snd_le (x - y))))

theorem pair {a b : Hy F} (h : Adj x y) (g : Adj a b) : Adj (x, a) (y, b) := by
  change ‖(x - y, a - b)‖ ≺[yc] 1
  vgrow [h.tiny, g.tiny]

theorem real {s t : Hy ℝ} : Adj s t ↔ s - t ≺[yc] 1 := by
  unfold Adj
  simp only [Real.norm_eq_abs]
  exact ⟨fun h => by ugrow [h], fun h => by ugrow [h]⟩

theorem real_zero {s : Hy ℝ} (hs : s ≺[yc] 1) : Adj s 0 :=
  real.mpr (by simpa only [sub_zero] using hs)

theorem add_left (h : Adj x y) (z : Hy E) : Adj (z + x) (z + y) := by
  simpa only [Adj, add_sub_add_left_eq_sub] using h

theorem sub_right (h : Adj x y) (z : Hy E) : Adj (x - z) (y - z) := by
  simpa only [Adj, sub_sub_sub_cancel_right] using h

protected theorem norm (h : Adj x y) : Adj ‖x‖ ‖y‖ :=
  down h.tiny (.of_le (.of_forall (norm_nonneg _)) (.of_forall (abs_norm_sub_norm_le ..)))

variable [NormedSpace ℝ E]

theorem seg (h : Adj x y) (hz : Ev (z ∈ segment ℝ x y)) : Adj z x :=
  halo_segment (Adj.refl x).tiny h.symm.tiny hz

end Adj

end Close

/-! ## Uniform continuity of the gap -/

def ends (S : Band) (z : Args) : Phase :=
  (S.y z.1 z.2.1 z.2.2.1 z.2.2.2, S.p z.1 z.2.1 z.2.2.1 z.2.2.2)

open ContinuousLinearMap in
private def axes : (Args →L[ℝ] ℝ) →L[ℝ] Phase :=
  (pi fun j => apply ℝ ℝ (0, 0, 0, Pi.single j 1)).prod
    (pi fun j => apply ℝ ℝ (0, 0, Pi.single j 1, 0))

private theorem axes_eq (S : Band) (s t : ℝ) (x k : V 3)
    (d : DifferentiableAt ℝ S.all (s, t, x, k)) :
    axes (fderiv ℝ S.all (s, t, x, k)) = ends S (s, t, x, k) := by
  have dk := (hasFDerivAt_const (𝕜 := ℝ) s k).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) t k).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) x k).prodMk (hasFDerivAt_id (𝕜 := ℝ) k)))
  have dx := (hasFDerivAt_const (𝕜 := ℝ) s x).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) k x)))
  apply Prod.ext
  · funext j
    exact congrArg (fun m : V 3 →L[ℝ] ℝ => m (Pi.single j 1))
      (d.hasFDerivAt.comp k dk).fderiv.symm
  · funext j
    exact congrArg (fun m : V 3 →L[ℝ] ℝ => m (Pi.single j 1))
      (d.hasFDerivAt.comp x dx).fderiv.symm

-- Abstract settings for either aperture.

def gap (back : Bool) (f : Face) (S : Band) (z : Args) : ℝ :=
  sightGap f (if back then (z.2.2.1, (ends S z).2) else ((ends S z).1, z.2.2.2))

structure Conic (S : Band) : Prop where
  phase {K : ℝ} : 0 < K → phScale K S = S.all
  y {K : ℝ} : 0 < K → ∀ s t x k, S.y s t x (K • k) = S.y s t x k
  p {K : ℝ} : 0 < K → ∀ s t x k, S.p s t x (K • k) = K • S.p s t x k

theorem conic [Master] [MasterSym] (c : Coeff) : Conic (front c) := by
  refine ⟨fun hK => phScale_front hK, fun hK _ _ _ _ => y_smul hK, ?_⟩
  intro K hK s t x k
  have eq : (fun z => front c s t z (K • k)) = K • (fun z => front c s t z k) :=
    funext fun _ => phase_smul hK
  funext j
  simp only [Pi.smul_apply, Band.p, pd]
  rw [eq, fderiv_const_smul_field]
  rfl

theorem gap_smul (back : Bool) (f : Face) {S : Band} (h : Conic S)
    (s t : ℝ) (x k : V 3) {r : ℝ} (hr : 0 < r) :
    gap back f S (s, t, x, r • k) = gap back f S (s, t, x, k) := by
  suffices ∀ y p : V 3, sightGap f (y, r • p) = sightGap f (y, p) by
    cases back <;> simp [gap, ends, h.y hr, h.p hr, this]
  intro y p
  have eq : normed (y, r • p) = normed (y, p) :=
    congrArg (Prod.mk y) (sky_smul p hr)
  rw [sightGap, eq]; rfl

variable [Scale]

/-- Motor and grid hypotheses used in designing and applying shutters. -/
structure Rig (S : Hy Scan) (g : Hy Met) (e : Hy ℝ) : Prop where
  engine : Engine S.C g S.F
  conic : Ev (Conic S.F.S)
  band : Studio.Range S.C S.K e
  two : Ev (S.G.lo + 1 < S.G.hi)
  grid {s t : Hy ℝ} : s ≺[yc] 1 → t ≺[yc] 1 → Grid.Good (S.grid s t) S.C
  allows : AllowsAt 0 S.C S.M S.G

abbrev Slot (S : Hy Scan) (e : Hy ℝ) (z : Hy Args) :=
  Studio.Test S.C S.K e z.1 z.2.1 z.2.2.1 z.2.2.2

variable {S : Hy Scan} {g : Hy Met} {e : Hy ℝ}

omit [Scale] in
private theorem slot_convex (C : Studio) :
    Convex ℝ {z : Args | C.Slot z.1 z.2.1} := by
  let f : Args →ₗ[ℝ] ℝ := LinearMap.fst ..
  let g : Args →ₗ[ℝ] ℝ := (LinearMap.fst ..).comp (LinearMap.snd ..)
  simp only [Studio.Slot, show ∀ z : Args, z.1 ≤ z.2.1 ↔ 0 ≤ z.2.1 - z.1
    from fun _ => sub_nonneg.symm, Set.ofPred_and]
  exact (convex_halfSpace_ge f.isLinear _).inter
    ((convex_halfSpace_ge (g - f).isLinear (0 : ℝ)).inter
      ((convex_halfSpace_le g.isLinear _).inter (convex_halfSpace_le (g - f).isLinear _)))

private theorem segment_slot {x y z : Hy Args} (hx : Slot S e x)
    (hy : Slot S e y) (h : Adj x y) (hz : Ev (z ∈ segment ℝ x y)) : Slot S e z := by
  refine ⟨hx.rng, ?_, ?_, ?_⟩
  · exact filter_all _ => (slot_convex _).segment_subset ¡hx.slot ¡hy.slot ¡hz
  · filter_upwards [hx.space, hy.space, hz] with i hx hy hz
    rcases hz with ⟨a, b, ha, hb, hab, he⟩
    rw [← he]
    simp only [← mem_closedBall_zero_iff] at hx hy ⊢
    exact convex_closedBall 0 1 hx hy ha hb hab
  · vgrow! [hx.norm, (h.seg hz).snd.snd.snd.tiny]

namespace Rig

variable (h : Rig S g e)
include h

theorem ok : Scale.Ok := h.engine.ok

private theorem low {x : Hy Args} (hx : Slot S e x) :
    JetAt yc 2 1 S.F.S.all x := by
  have test := h.engine.test hx
  have at3 : JetAt yc 3 1 (phScale S.K S.F.S) x :=
    ⟨(test.phase.jet (.const 3)).cd, test.low⟩
  refine (at3.of_le (show Ev (2 ≤ (3 : ℕ)) from .of_forall (by intro; decide))).congr ?_
  exact filter_all _ => EventuallyEq.of_eq ((¡h.conic).phase ¡h.band.pos).symm

private theorem ends_jet {x : Hy Args} (hx : Slot S e x) :
    JetAt yc 1 1 (ends S.F.S) x := by
  have low := h.low hx
  refine ((low.fderiv (k := 1)).map axes).congr ?_
  filter_upwards [low.cd] with i hc
  filter_upwards [hc.eventually (by norm_num)] with z hd
  exact (axes_eq _ _ _ _ _ (hd.differentiableAt (by norm_num))).symm

private theorem ends_p {s t : Hy ℝ} {x k : Hy (V 3)}
    (hx : Slot S e (s, t, x, k)) : ‖S.F.S.p s t x k‖ ≐[yc] 1 := by
  let u : Hy Phase := (S.F.S.y s t x (S.K • k), S.K • k)
  have q : ‖u.2‖ ≐[yc] S.K := hx.norm_freq
  have qu : Ev (‖u.2‖ ≠ 0) := by ugrow [q, h.band.pos]
  have freq := h.engine.medium.freq (h.engine.valid.near_start hx.slot)
    (h.engine.valid.short hx.slot) (qu.mono fun h => norm_ne_zero_iff.mp h)
  have eq : Ev ((ray g s u t).2 = S.K • S.F.S.p s t x k) := by
    filter_upwards [(h.engine.test hx).generates, h.conic, h.band.pos] with i hg hc hp
    exact (congrArg Prod.snd hg.arrival).trans (hc.p hp s t x k)
  vgrow [q, h.band.pos, freq, eq]

theorem gap_fine (back : Bool) (f : Hy Face) {x y : Hy Args}
    (hx : Slot S e x) (hy : Slot S e y) (d : Adj x y) :
    Adj (gap back f S.F.S x) (gap back f S.F.S y) := by
  have g : Adj (ends S.F.S x) (ends S.F.S y) :=
    down d.tiny (segment_lipschitz fun _ hz => h.ends_jet (segment_slot hx hy d hz))
  cases back
  · have k : Adj (sky x.2.2.2) (sky y.2.2.2) := sky_fine hx.norm d.snd.snd.snd.tiny
    exact ((g.fst.pair k).sub_right _).norm
  · have k : Adj (sky (ends S.F.S x).2) (sky (ends S.F.S y).2) :=
      sky_fine (h.ends_p hx) g.snd.tiny
    exact ((d.snd.snd.fst.pair k).sub_right _).norm

end Rig

/-! ## Angular shutters -/

def Compass (z : Phase) : Prop := ‖z.1‖ ≤ 1 ∧ rad z.2 = 1

omit [Scale] in
theorem Compass.bound {z : Phase} (h : Compass z) : z ∈ Metric.closedBall 0 1 :=
  mem_closedBall_zero_iff.mpr (max_le h.1 ((norm_le_rad _).trans h.2.le))

namespace Rig

variable (h : Rig S g e)
include h

theorem compass {s t : Hy ℝ} (w : Ev (S.C.Slot s t)) {z : Hy Phase}
    (hz : Ev (Compass z)) : Slot S e (s, t, z) :=
  ⟨h.band, w, hz.left, by ugrow [rad_same z.2, hz.right]⟩

/-- The angular shutter works as long as this short step stays
in the studio, at times infinitesimally close to the design times. -/
theorem angular (back : Bool) (f : Hy Face) {s₀ t₀ θ : Hy ℝ}
    (w₀ : Ev (S.C.Slot s₀ t₀)) (hw : Width θ) :
    ∃ m : Hy Band, Band.MaskAt 0 S.C m ∧
      ∀ (s t : Hy ℝ), Ev (S.C.Slot s t) → Adj s₀ s → Adj t₀ t →
      ∀ (imp : Hy Bool) (x k : Hy (V 3)), Ev (S.F.Gate 1 imp s t x k) →
        (Ev (m s t x k ≠ 0) → Ev (gap back f S.F.S (s, t, x, k) ≤ θ)) ∧
        (gap back f S.F.S (s, t, x, k) ≺[yc] 1 → Ev (m s t x k = 1)) := by

  let g₀ : Hy (Phase → ℝ) := fun z => gap back f S.F.S (s₀, t₀, z)
  let A : Hy (Set Phase) := {z | Compass z ∧ g₀ z ≤ θ / 4}
  let B : Hy (Set Phase) := {z | Compass z ∧ θ / 2 ≤ g₀ z}
  have ha : Ev (A ⊆ Metric.closedBall 0 1) := by
    filter_upwards with i z hz
    exact hz.1.bound
  obtain ⟨filt, sf, hf⟩ := separator A B (isCompact_closedBall ..) ha (by
    intro x y hx hy d
    have a : Adj (g₀ x) (g₀ y) :=
      h.gap_fine back f (h.compass w₀ hx.left) (h.compass w₀ hy.left)
        ((Adj.refl _).pair ((Adj.refl _).pair d))
    have le := (hw.div 8 (by norm_num)).le (Adj.real.mp a.symm)
    apply ev_const.mp
    filter_upwards [hw.pos, hx.right, hy.right, le] with i p hx hy hl
    linarith only [p, hx, hy, hl])
  refine ⟨shade filt, shade_mask h.ok _ sf hf.left,
    fun s t w a b imp x k ht => ?_⟩
  obtain ⟨_, band⟩ := h.engine.band (ht.mono fun h => h.amp)
  let z : Hy Phase := (x, sky k)
  have ne := band.pos.mono norm_pos_iff.mp
  have hz : Ev (Compass z) := by
    filter_upwards [ne, h.engine.χ_supp, ht] with i hk hb ht
    exact ⟨(hb _ ht.aperture).trans (by norm_num), rad_sky hk⟩
  have d := h.gap_fine back f (h.compass w₀ hz) (h.compass w hz)
    (a.pair (b.pair (Adj.refl _)))

  have d' : Adj (g₀ z) (gap back f S.F.S (s, t, x, k)) :=
    d.trans (.eq (filter_all _ => gap_smul back f ¡h.conic s t x k
      (inv_pos.mpr (rad_pos ¡ne))))
  constructor
  · intro hn
    have le := hw.half.le (Adj.real.mp d'.symm)
    filter_upwards [hn, hf.right.right, hz, le] with i hn hf hz le
    have l : ¬ θ / 2 ≤ g₀ z := fun l => hn (hf z ⟨hz, l⟩)
    linarith only [l, le]
  · intro tiny
    have a : g₀ z ≺[yc] 1 := by
      simpa only [sub_zero] using Adj.real.mp (d'.trans (.real_zero tiny))
    have le := (hw.div 4 (by norm_num)).le a
    exact filter_all _ => (¡hf.right.left) z ⟨¡hz, ¡le⟩

end Rig

/-! ## Radial shutter -/

structure Bandpass (R : ℝ) (f : V 3 → ℝ) : Prop extends Wash f where
  full (x : V 3) : ‖x‖ ∈ Set.Icc R⁻¹ R → f x = 1
  only (x : V 3) : f x ≠ 0 → ‖x‖ ∈ Set.Ioo (R⁻¹ / 2) (2 * R)

omit [Scale] in
theorem bandpass {R : ℝ} (hR : 0 < R) : ∃ f, Bandpass R f := by
  have sub : Set.Icc R⁻¹ R ⊆ Set.Ioo (R⁻¹ / 2) (2 * R) :=
    fun _ hx => ⟨(half_lt_self (inv_pos.mpr hR)).trans_le hx.1,
      hx.2.trans_lt (by linarith)⟩
  obtain ⟨f, hf, h, g⟩ := plateau (E := V 3) (isClosed_Icc.preimage continuous_norm)
    (isOpen_Ioo.preimage continuous_norm).isClosed_compl
    (disjoint_compl_right.mono_left (Set.preimage_mono sub))
  exact ⟨f, hf, h, fun x hn => by_contra fun hx => hn (g x hx)⟩

def radial (f : V 3 → ℝ) (K : ℝ) : Band :=
  fun _ _ _ k => f (K⁻¹ • k)

theorem radial_mask (ok : Scale.Ok) (C : Hy Studio) (K : Hy ℝ)
    {R : Hy ℝ} (hr : Width R)
    {f : Hy (V 3 → ℝ)} (sf : Std YY f) (hf : Ev (Bandpass R f)) :
    Band.MaskAt 0 C (radial f K) := by
  refine ⟨fun _ _ _ _ _ _ _ => hf.mono fun h => h.bounded _, ?_⟩
  intro L e s t x u ht
  let : Fact Scale.Ok := ⟨ok⟩
  unfold onScale radial
  simp only [zero_mul, smul_smul]
  let a : Hy ℝ := K⁻¹ * L
  by_cases h : Ev (‖a • u‖ ≤ 2 * R)
  · have b : ‖a • u‖ ≲[yc] 1 := by ugrow [h, hr.same]
    have ha : a ≲[yc] 1 := by vgrow [ht.norm, b]
    refine (wash_typed sf (hf.mono fun h => h.toWash) b).comp_centered
      (x := (s, t, x, u)) (f := fun z : Args => a • z.2.2.2) ?_
    simp only [← smul_sub]
    exact Typed.id_sub.snd.snd.snd.const_smul (ha.mono level_le_sub)
  · refine Typed.zero.congr ?_
    filter_upwards [ev_not.mpr h, hf] with i h hf
    have c : Continuous (fun z : Args => ‖a • z.2.2.2‖) :=
      by fun_prop
    filter_upwards [c.continuousAt (x := (s, t, x, u)) (lt_mem_nhds (not_le.mp h))]
      with z hz
    exact by_contra fun hn => (hf.only _ hn).2.not_gt hz

/-- Endpoint trims. We expose the radial constants (used later
to choose a fixed annulus for the open frequency variable). -/
structure Shutters (S : Hy Scan) (θ R : Hy ℝ) (m : Hy Masks) : Prop where
  angle : Width θ
  factor : Width R
  mask : AllowsAt 0 S.C m S.G
  middle : Ev (∀ i, i ≠ S.G.lo → i ≠ S.G.hi - 1 → m i = 1)
  opens {s t : Hy ℝ} : s ≺[yc] 1 → t ≺[yc] 1 → Opens S θ R ⟨m, default⟩ s t
  radial : Ev (∀ a b x k, m S.G.lo a b x k ≠ 0 → ‖k‖ / S.K ∈ Set.Icc (R⁻¹ / 2) (2 * R))

omit [Scale] in
private theorem tick_adj {s t : Hy ℝ} (hs : s ≺[yc] 1) (ht : t ≺[yc] 1) (i : Hy ℕ) :
    Adj ((S.grid 0 0).time i) ((S.grid s t).time i) := by
  simp only [Scan.grid, Grid.ends_time]
  by_cases h : Ev (i = S.G.lo)
  · exact (Adj.eq (h.mono fun h => ite_eq_left h)).trans
      (((Adj.real_zero hs).symm.add_left _).trans (Adj.eq (h.mono fun h => (ite_eq_left h).symm)))
  by_cases g : Ev (i = S.G.hi)
  · refine (Adj.eq ?_).trans
      (((Adj.real_zero ht).symm.add_left (S.dst.center 0)).trans (Adj.eq ?_))
    all_goals
      filter_upwards [ev_not.mpr h, g] with j h g
      rw [ite_eq_right h, ite_eq_left g]
  refine Adj.eq ?_
  filter_upwards [ev_not.mpr h, ev_not.mpr g] with j h g
  simp [h, g]

omit [Scale] in
private theorem norm_radial {K : ℝ} (hp : 0 < K) (k : V 3) :
    ‖K⁻¹ • k‖ = ‖k‖ / K := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), div_eq_inv_mul]

namespace Rig

variable (h : Rig S g e)
include h

theorem lo : Ev (S.G.lo ∈ S.G.steps) := by
  filter_upwards [h.two] with i h
  exact S.G.mem_steps.mpr ⟨le_rfl, by omega⟩

theorem last : Ev (S.G.hi - 1 ∈ S.G.steps) := by
  filter_upwards [h.two] with i h
  exact S.G.mem_steps.mpr (by omega)

theorem shutters [EngineTheory] {θ R : Hy ℝ} (hw : Width θ) (hr : Width R) :
    ∃ m : Hy Masks, Shutters S θ R m := by
  have z : 0 ≺[yc] 1 := by ugrow []
  have w := h.grid z z
  obtain ⟨l, ml, hl⟩ := h.angular false S.src (w.slot (i := S.G.lo) h.lo) hw
  obtain ⟨r, mr, hh'⟩ := h.angular true S.dst (w.slot (i := S.G.hi - 1) h.last) hw
  obtain ⟨f, sf, hf⟩ := (hr.std.map Bandpass).ev_exists.mp (hr.pos.mono bandpass)
  let m : Hy Masks :=
    ((1 : Masks).put (S.G.hi - 1) r).put S.G.lo (l * radial f S.K)
  have left : Ev (m S.G.lo = l * radial f S.K) := .of_forall (Masks.put_eq ..)

  have right : Ev (m (S.G.hi - 1) = r) := by
    filter_upwards [h.two] with i hi
    unfold m
    rw [Masks.put_ne _ _ _ (by omega : S.G.hi - 1 ≠ S.G.lo), Masks.put_eq]
  have rad : Ev (∀ a b x k, m S.G.lo a b x k ≠ 0 → ‖k‖ / S.K ∈ Set.Icc (R⁻¹ / 2) (2 * R)) := by
    filter_upwards [left, h.band.pos, hf] with i hl hp hf a b x k hn
    rw [hl] at hn
    rw [← norm_radial hp]
    exact Set.Ioo_subset_Icc_self (hf.only _ (right_ne_zero_of_mul hn))
  refine ⟨m, hw, hr, ((AllowsAt.one.put _ mr).put _
    (ml.mul h.ok (radial_mask h.ok _ _ hr sf hf))), ?_, ?_, rad⟩
  · refine .of_forall (fun i hi hj => ?_)
    unfold m
    beta_reduce
    rw [Masks.put_ne _ _ _ hi, Masks.put_ne _ _ _ hj]; rfl
  intro s t hs ht
  have grid := h.grid hs ht
  have in' := hl _ _ (grid.slot (i := S.G.lo) h.lo)
    (tick_adj hs ht _) (tick_adj hs ht _) (S.G.pulse S.imp S.G.lo)
  have out' := hh' _ _ (grid.slot (i := S.G.hi - 1) h.last)
    (tick_adj hs ht _) (tick_adj hs ht _) (S.G.pulse S.imp (S.G.hi - 1))
  constructor <;> intro x k hg
  · intro hn
    refine (in' x k hg).1 ?_
    filter_upwards [hn, left] with i hn hl
    simp only [Scan.trim, hl] at hn
    exact left_ne_zero_of_mul hn

  · intro tiny ran
    filter_upwards [(in' x k hg).2 tiny, ran, hf, h.band.pos, left] with i one ran hf hp hl
    simp only [Scan.trim, hl, Pi.mul_apply, one, one_mul]
    apply hf.full
    rw [norm_radial hp]
    exact ⟨(le_div_iff₀ hp).mpr (by simpa only [← div_eq_inv_mul] using ran.1),
      (div_le_iff₀ hp).mpr ran.2⟩
  · intro hn
    have ratio : Ev (‖k‖ / S.K ∈ Set.Icc (R⁻¹ / 2) (2 * R)) := filter_all _ => (¡rad) _ _ _ _ ¡hn
    ugrow [ratio.left, ratio.right, h.band.pos, hr.same, hr.pos]
  · intro hn
    refine (out' x k hg).1 ?_
    filter_upwards [hn, right] with i hn eq
    simpa only [Scan.trim, eq] using hn
  · intro tiny
    filter_upwards [(out' x k hg).2 tiny, right] with i one eq
    simpa only [Scan.trim, eq] using one

end Rig

/-! ## Shutters constrain all traced walks -/

/-- An allowed mask subordinate to the shutters. -/
structure Refines (S : Hy Scan) (m N : Hy Masks) : Prop where
  mask : Allows S.C N S.G
  keeps : Ev (∀ i a b x k, N i a b x k ≠ 0 → m i a b x k ≠ 0)

/-- Frozen apertures and endpoint times. -/
structure View (S : Hy Scan) (g : Hy Met) (e : Hy ℝ) (m : Hy Masks) (θ R s t : Hy ℝ) :
    Prop extends Rig S g e, Shutters S θ R m where
  hs : s ≺[yc] 1
  ht : t ≺[yc] 1

variable {θ R s t : Hy ℝ} {m N : Hy Masks}

namespace Refines

variable [EngineTheory]

theorem mul {L : Hy Masks} (h : Refines S m N) (ok : Scale.Ok) (hL : Allows S.C L S.G) :
    Refines S m (N * L) :=
  ⟨h.mask.mul ok hL, h.keeps.mono fun g i a b x k hn =>
    g i a b x k (left_ne_zero_of_mul hn)⟩

theorem halfDiff {L : Hy Masks} (h : Refines S m N) (ok : Scale.Ok) (hL : Refines S m L)
    {i : Hy ℕ} (hi : Ev (i ∈ S.G.steps)) :
    Refines S m (N.halfDiff L i) := by
  refine ⟨h.mask.halfDiff ok hL.mask hi, ?_⟩
  filter_upwards [h.keeps, hL.keeps] with _ hn hl j a b x k hh hm
  apply hh

  have h₁ : N j a b x k = 0 := by_contra fun h => hn j a b x k h hm
  have h₂ : L j a b x k = 0 := by_contra fun h => hl j a b x k h hm
  simp only [Masks.halfDiff, Masks.put, Masks.splice]
  split
  · next he =>
      rw [← he]
      simp [h₁, h₂]
  · split <;> assumption

end Refines

namespace View

variable (v : View S g e m θ R s t)
include v

theorem good : Grid.Good (S.grid s t) S.C := v.grid v.hs v.ht

theorem base [EngineTheory] : Refines S m (S.M * m) :=
  ⟨(v.allows.mul v.ok v.mask).mono v.ok (.of_forall (by norm_num)),
    .of_forall (fun _ _ _ _ _ hn => right_ne_zero_of_mul hn)⟩

theorem fixed (h : Refines S m N) :
    FixedInput S.F N S.imp (S.grid s t) e := by
  intro x k gate
  have ran : Ev (‖k‖ / S.K ∈ Set.Icc (R⁻¹ / 2) (2 * R)) :=
    filter_all _ => (¡v.radial) _ _ _ _ ((¡h.keeps) _ _ _ _ _ (¡gate).mask)
  have same : ‖k‖ ≐[yc] S.K := by
    ugrow [ran.left, ran.right, v.factor.same, v.factor.pos, v.band.pos]
  exact ⟨v.band.std, by ugrow [same, v.band.pos, v.band.huge v.ok, v.band.scale v.ok,
    level_le_sub]⟩

end View

abbrev OnWalk (S : Hy Scan) (g : Hy Met) (N : Hy Masks) (s t : Hy ℝ) (w : Hy Walk) :=
  Ev (WalkOK g S.F N S.imp (S.grid s t) w)

namespace View

variable (v : View S g e m θ R s t)
variable (h : Refines S m N) {w : Hy Walk} (hw : OnWalk S g N s t w)
include v h hw

omit v in
private theorem gate {i : Hy ℕ} (hi : Ev (i ∈ S.G.steps)) :
    Ev (S.gate s t i (w.arrival g (S.grid s t) i).1 (w i).2) ∧
    Ev (S.trim ⟨m, default⟩ s t i (w.arrival g (S.grid s t) i).1 (w i).2 ≠ 0) :=
  ⟨filter_all _ => ((¡hw).one.gate i ¡hi),
   filter_all _ => (¡h.keeps) _ _ _ _ _ ((¡hw).gate i ¡hi).mask⟩

theorem freq : ‖(w.first (S.grid s t)).2‖ ≐[yc] S.K :=
  let ⟨a, b⟩ := gate h hw (i := S.G.lo) v.lo
  (v.opens v.hs v.ht).in_scale _ _ a b

theorem first_rad :
    Ev (‖(w.first (S.grid s t)).2‖ / S.K ∈ Set.Icc (R⁻¹ / 2) (2 * R)) :=
  filter_all _ => (¡v.radial) _ _ _ _ ¡(gate h hw (i := S.G.lo) v.lo).2

theorem leftGap :
    Ev (sightGap S.src (w.first (S.grid s t)) ≤ θ) := by
  obtain ⟨a, b⟩ := gate h hw (i := S.G.lo) v.lo
  filter_upwards [(v.opens v.hs v.ht).in_only _ _ a b, hw, v.lo] with _ gap walk lo
  have eq := (congrArg (fun x => (x, (w S.G.lo).2)) (walk.pos _ lo))
  exact (congrArg (sightGap _) eq).le.trans gap

theorem rightGap :
    Ev (sightGap S.dst (w.last g (S.grid s t)) ≤ θ) := by
  obtain ⟨a, b⟩ := gate h hw (i := S.G.hi - 1) v.last
  filter_upwards [(v.opens v.hs v.ht).out_only _ _ a b, hw, v.last] with _ gap walk last
  have eq := congrArg (Prod.mk (w.last g (S.grid s t)).1) (walk.mom _ last)
  exact (congrArg (sightGap _) eq).le.trans gap

theorem first_tol :
    Ev (‖(w.first (S.grid s t)).2‖ ^ (-0.45 : ℝ) ≤ θ) := by
  have huge : 1 ≺[yc] ‖(w.first (S.grid s t)).2‖ := by
    ugrow [v.freq h hw, v.band.huge v.ok, level_le_sub]
  apply v.angle.le
  ugrow [huge]

end View

omit [Scale] in
theorem dist_le_gap (f : Face) (p : Phase) :
    ‖p.1 - sp f.center‖ ≤ sightGap f p := by
  unfold sightGap
  exact norm_fst_le (normed p - normed (sp f.center, covGrad f (f.center 0) (sp f.center)))

/-- Chain kernel with specified masks (including all original factors). -/
abbrev film (S : Scan) (N : Masks) (s t : ℝ) : SpK :=
  S.F.chain N S.imp (S.grid s t)

namespace View

variable [EngineTheory] (v : View S g e m θ R s t)
include v

theorem lit {x y : Hy (V 3)}
    (hz : 1 ≲[powb] ‖film S (S.M * m) s t x y‖) :
    Ev (‖y - sp S.src.center‖ ≤ θ + θ) ∧ Ev (‖x - sp S.dst.center‖ ≤ θ) := by
  obtain ⟨w, p⟩ := v.engine.trace_point v.good v.base.mask hz
  have hw := p.mono (·.walk)
  constructor
  · filter_upwards [p, v.leftGap v.base hw, v.first_tol v.base hw] with i p gap tol
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add
      ((norm_sub_rev ..).le.trans (p.first.trans tol)) ((dist_le_gap ..).trans gap))
  · filter_upwards [p, v.rightGap v.base hw] with i p gap
    rw [← p.last]
    exact (dist_le_gap ..).trans gap

end View

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Masker
