module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.PhotoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Masker.Matte

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Passage images

Ci2, connecting mixed stationary phase to literal spatial data.
Provider of `PassTheory` using `EngineTheory`, `MasterSym`, `PhotoAPI`.

For our calibrated bridge and any prescribed patch scale (small
enough), choose a `Platen` per `Matte`:

* Put trim masks on the entrance and exit steps (`Shutter` file).
  Aperture widths are chosen *after* shrinking charts; contributing
  rays in a chain test must pass the apertures, so entrance and exit
  points are well inside our charts. There's also a radial selection.
* Taper the mixed test (Fourier transform in entrance label) with
  pose and band cutoffs: frequency is compelled anyway into a relative
  annulus by mixed ray resonance.

Here:

* Localize the test near the stationary center — insert a pinhole
  mask on *each* step. This is a telescoping-plus-resonance argument
  (`Focus`). The frequency exponent matters here (even admissibility
  of the pinholes for the chain estimate takes a little work).
* Now we really have the localized integral (`flatten`), so the
  stationary phase output `NegativePrint` matches the physical test
  (`receive`).
* That suffices for playback, as shown in `Matte`: Fourier inversion
  yields the physical kernel to negligible errors, hence we can send
  spatial data. We get the image (`imprints`).

The center resolution and local stationary phase result itself,
including color accuracy for marked passages, are supplied by `PhotoAPI`.

## Flattening the localized kernel integral

A mixed chain with a small spot in every variable is literally the
localized integral of `Scan.flatShot`; see `flatten`.

Pure, finite-dimensional. We prove the full integrand continuous
and compactly supported, then use Fubini. To simplify the book-keeping
of integrability, we exploit linear extensions of the integral.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Masker

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
section

open Ultra Param Bichar EAlg Ch
open Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

open MeasureTheory Set
open Micro (cis)
open scoped Real

@[reducible] local instance (priority := 2000) procComplex : NormedSpace ℂ Proc := inferInstance

private abbrev Block (n : ℕ) := Fin n → V 3

variable {n : ℕ}

/-! ### Volume -/

private def align (p : ℝ × Block n × Block (n + 1)) : Y n
  | .inl _ => p.1
  | .inr (.inl (i, a)) => p.2.2 i a
  | .inr (.inr (i, a)) => p.2.1 i a

private theorem preserving : MeasurePreserving (align (n := n)) := by
  have c : Continuous (align (n := n)) := continuous_pi fun i => by
    rcases i with _|⟨i, a⟩|⟨i, a⟩
    · exact continuous_fst
    · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd.snd)
    · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd.fst)
  refine ⟨c.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have e : align ⁻¹' (univ.pi s) = s .u ×ˢ
      (univ.pi fun i => univ.pi fun a => s (.x i a)) ×ˢ
      (univ.pi fun i => univ.pi fun a => s (.k i a)) := by
    ext; simp [Set.mem_pi, align, Ix.u, Ix.x, Ix.k, Unique.forall_iff]
    exact fun _ => and_comm
  rw [Measure.map_apply c.measurable (MeasurableSet.univ_pi hs), e]
  change (volume.prod (volume.prod volume)) _ = _
  rw [Measure.prod_prod, Measure.prod_prod]
  simp only [volume_pi, Measure.pi_pi, Fintype.prod_sum_type,
    Fintype.prod_prod_type, Fintype.prod_unique]
  exact congrArg _ (mul_comm _ _)

/-! ### Iterated integrals -/

private def snoc (x : Block n) (v : V 3) : Block (n + 1) := Fin.snoc x v

private def loop : {n : ℕ} → (Block n → Proc) → Proc
  | 0, f => f 0
  | _ + 1, f => intV fun v => loop (fun x => f (snoc x v))

private theorem loop_eq {f : Block n → Proc} (h : Integrable f) :
    loop f = ∫ x, f x := by
  induction n with
  | zero => rw [loop, Measure.volume_pi_eq_dirac 0, integral_dirac]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => V 3) (Fin.last n)).symm
    have pres : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove _ (Fin.last n)).symm _
    have e' (p : V 3 × Block n) : e p = snoc p.2 p.1 :=
      Fin.insertNth_last (α:= fun _ => V 3) p.1 p.2
    have i : Integrable (fun p => f (snoc p.2 p.1)) (volume.prod volume) := by
      have := (pres.integrable_comp h.aestronglyMeasurable).mpr h
      simp only [Function.comp_def, e'] at this
      exact this
    rw [loop, ← pres.integral_comp' f]
    simp only [e']
    exact (intV_eq_integral i.integral_prod_left
      (i.prod_right_ae.mono fun _ h => ih h)).trans (integral_prod _ i).symm

private theorem loop_map (L : Proc →ₗ[ℂ] Proc) (f : Block n → Proc) :
    loop (fun x => L (f x)) = L (loop f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [loop, ih, map_intV]

private theorem loop_r (a : ℝ) (f : Block n → Proc) :
    loop (fun x => a • f x) = a • loop f :=
  loop_map (a • LinearMap.id) f

private theorem loop_c (a : ℂ) (f : Block n → Proc) :
    loop (fun x => a • f x) = a • loop f :=
  loop_map (a • LinearMap.id) f

private theorem loop_mul (a : Proc) (f : Block n → Proc) :
    loop (fun x => a * f x) = a * loop f :=
  loop_map (LinearMap.mulLeft ℂ a) _

private theorem loop_pair {f : Block n × Block (n + 1) → Proc}
    (h : Integrable f (volume.prod volume)) :
    loop (fun x => loop (fun k => f (x, k))) = ∫ p, f p := by
  have e : (fun x => loop (fun k => f (x, k))) =ᵐ[volume] (fun x => ∫ k, f (x, k)) :=
    h.prod_right_ae.mono fun _ h => loop_eq h
  exact (loop_eq (h.integral_prod_left.congr e.symm)).trans
    ((integral_congr_ae e).trans (integral_prod f h).symm)

private theorem fold {f : Y n → Proc} (h : Integrable f) :
    (∫ y, f y) = ∫ u, loop fun x => loop fun k => f (align (u, x, k)) := by
  have i : Integrable (f ∘ align) (volume.prod volume) :=
    (preserving.integrable_comp h.aestronglyMeasurable).mpr h
  calc
    _ = ∫ p, f (align p) := by
      rw [← preserving.map_eq, integral_map preserving.measurable.aemeasurable]
      rw [preserving.map_eq]
      exact h.aestronglyMeasurable
    _ = ∫ u, ∫ p, f (align (u, p)) := integral_prod _ i
    _ = _ := integral_congr_ae (i.prod_right_ae.mono fun _ h => (loop_pair h).symm)

private def get (x : Block n) (i : ℕ) := if h : i < n then x ⟨i, h⟩ else 0

private theorem get_old (x : Block n) (v : V 3) {i : ℕ} (h : i < n) :
    get (snoc x v) i = get x i := by
  simp only [get, dite_eq_left h, dite_eq_left (show i < n + 1 from by omega)]
  exact Fin.snoc_castSucc (α := fun _ => V 3) v x ⟨i, h⟩

private theorem get_new (x : Block n) (v : V 3) :
    get (snoc x v) n = v := by
  rw [get, dite_eq_left (by omega)]
  exact Fin.snoc_last (α := fun _ => V 3) v x

private theorem loop_strand (f : ℕ → V 3 → Proc) :
    loop (fun k : Block n => strand 0 n (fun i => f i (get k i))) =
      strand 0 n (fun i => intV (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop, strand_succ _ (Nat.zero_le _)]
    exact Eq.trans (intV_congr (g := fun v => f n v * _) fun v => by
      rw [← ih, ← loop_mul]
      refine congrArg loop (funext fun k => ?_)
      rw [strand_succ _ (Nat.zero_le _), get_new]
      exact congrArg _ (strand_congr fun i _ hi => by rw [get_old _ _ hi]))
      (map_intV (LinearMap.mulRight ℂ _) (f n)).symm

private def path (a b : V 3) (x : Block n) : ℕ → V 3
  | 0 => a
  | i + 1 => if i < n then get x i else b

private theorem path_last (a b : V 3) (x : Block n) :
    path a b x (n + 1) = b := ite_eq_right (lt_irrefl n)

private theorem path_old (a b v : V 3) (x : Block n) {i} (h : i ≤ n + 1) :
    path a b (snoc x v) i = path a v x i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [path, path, ite_eq_left (by omega)]
    split
    · exact get_old _ _ ‹_›
    · obtain rfl : i = n := by omega
      exact get_new _ _

private theorem loop_path (K : ℕ → SpK) (lo : ℕ) (a b : V 3) :
    loop (fun x : Block n => strand 0 (n + 1)
      (fun i => K (lo + i) (path a b x (i + 1)) (path a b x i))) =
      SpK.stack K lo (lo + n + 1) b a := by
  induction n generalizing b with
  | zero => simp [loop, strand, path, SpK.stack_one]
  | succ n ih =>
    rw [loop, SpK.stack_succ _ (by omega), SpK.comp]
    refine intV_congr fun v => ?_
    change _ = _ * SpK.stack K lo (lo + n + 1) v a
    rw [← ih, ← loop_mul]
    refine congrArg loop (funext fun x => ?_)
    rw [strand_succ _ (Nat.zero_le _), path_last, path_old _ _ _ _ le_rfl, path_last]
    exact congrArg _ (strand_congr fun i _ hi => by
      rw [path_old _ _ _ _ hi, path_old _ _ _ _ hi.le])

/-! ### Exposing frequency integrals -/

private def composite (S : Scan) (m : Masks) (z : W) (μ : ℝ → ℝ)
    (y : Y n) : Proc :=
  cis (S.K * z .q * y .u) • μ (y .u) • strand 0 (n + 1) (fun i =>
    S.rawSlot m z i ((S.negative n).x z y (i + 1)) ((S.negative n).x z y i) (y.k i))

/-- Regularity entails continuity of the flattened integrand. -/
structure Exposure (S : Scan) (n : ℕ) (m : Masks) (z : W) (μ : ℝ → ℝ) : Prop where
  pos : 0 < S.K
  len : S.G.hi = S.G.lo + n + 1
  well : S.F.Well 1 S.C (S.M * m) S.G
  fits : (S.slots z).Fits S.C
  smooth (u : ℝ) : u ∈ tsupport μ →
    ContinuousAt ((S.negative n).left z) u ∧ ContinuousAt μ u

variable {S : Scan} {m : Masks} {z : W} {μ : ℝ → ℝ}

namespace Exposure

variable (h : Exposure S n m z μ)
include h

private theorem regular {i : ℕ} (hi : i ≤ n) :
    S.F.Regular 1 ((S.M * m) (S.G.lo + i)) ((S.slots z).time (S.G.lo + i))
      ((S.slots z).time (S.G.lo + i + 1)) := by
  have step : S.G.lo + i ∈ S.G.steps := Finset.mem_Ico.mpr ⟨by omega, by rw [h.len]; omega⟩
  exact h.well.regular _ step (h.fits.2 _ step)

private theorem intV_slot {i : ℕ} (hi : i ≤ n) (x y : V 3) :
    intV (S.rawSlot m z i x y) = S.F.step (S.M * m) S.imp (S.slots z) (S.G.lo + i) x y := by
  unfold Scan.rawSlot
  simp only [ ← Sym.pic_wave]
  rw [Sym.step, (h.regular hi).kernel_eq_pic, intV_smul_real,
    intV_eq (((h.regular hi).integrable_pic _ _ _).comp_smul h.pos.ne'),
    Measure.integral_comp_smul_of_nonneg _ _ _ (hR := h.pos.le),
    show Module.finrank ℝ (V 3) = 3 by simp [V],
    smul_inv_smul₀ (pow_ne_zero _ h.pos.ne')]

omit h in
private theorem continuousAt_strand {y : Y n} {r : ℕ} {f : Y n → ℕ → Proc}
    (c : ∀ i, i < r → ContinuousAt (fun y => f y i) y) :
    ContinuousAt (fun y => strand 0 r (f y)) y := by
  induction r with
  | zero => exact continuousAt_const
  | succ r ih =>
    simp only [strand_succ _ (Nat.zero_le _)]
    exact (c _ (by omega)).mul (ih fun i hi => c i (by omega))

private theorem continuous : Continuous (composite (n := n) S m z μ) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have u : ContinuousAt (fun y : Y n => y .u) y :=
    (continuous_apply _).continuousAt
  by_cases hv : y .u ∈ tsupport μ
  case neg =>
    exact continuousAt_const (y := (0 : Proc)) |>.congr
      ((u.eventually (notMem_tsupport_iff_eventuallyEq.mp hv)).mono fun y hy => by
        simp [composite, show μ (y .u) = 0 from hy])
  obtain ⟨a, b⟩ := h.smooth _ hv

  have cc : Continuous cis := by unfold Micro.cis; fun_prop
  refine (cc.continuousAt.comp (continuousAt_const.mul u)).smul
    ((b.comp (f := fun y : Y n => y .u) u).smul (continuousAt_strand fun i hi => ?_))
  have x (j : ℕ) : ContinuousAt (fun y => (S.negative n).x z y j) y := by
    unfold Negative.x
    split_ifs
    · exact a.comp (f := fun y : Y n => y .u) u
    · exact (continuous_pi fun i => continuous_apply _).continuousAt
    · exact continuousAt_const
  have k : ContinuousAt (fun y : Y n => y.k i) y := by
    simp only [Y.k, dite_eq_left hi]
    exact (continuous_pi fun i => continuous_apply _).continuousAt
  simp only [Scan.rawSlot, ← Sym.pic_wave]
  exact (continuousAt_const (y := S.K ^ 3)).smul
    (((h.regular (Nat.le_of_lt_succ hi)).pic _ _ _ _).continuousAt.comp
      (f := fun y : Y n =>
        ((_, _, (S.negative n).x z y (i + 1), (S.negative n).x z y i), S.K • y.k i))
      ((continuousAt_const.prodMk (continuousAt_const.prodMk ((x (i + 1)).prodMk (x i)))).prodMk
        ((continuousAt_const (y := S.K)).smul k)))

omit h in
private theorem x_align (N : Negative n) (z : W) (u : ℝ) (x : Block n)
    (k : Block (n + 1)) (i : ℕ) :
    N.x z (align (u, x, k)) i = path (N.left z u) (N.right z) x i := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Negative.x, path, get, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs <;> rfl

omit h in
private theorem k_align (u : ℝ) (x : Block n) (k : Block (n + 1)) (i : ℕ) :
    (align (u, x, k)).k i = get k i := by
  unfold Y.k get
  split <;> rfl

private theorem inner (u : ℝ) (x : Block n) :
    loop (fun k => composite S m z μ (align (u, x, k))) =
      let X := path ((S.negative n).left z u) ((S.negative n).right z) x
      cis (S.K * z .q * u) • μ u • strand 0 (n + 1)
        (fun i => S.F.step (S.M * m) S.imp (S.slots z) (S.G.lo + i) (X (i + 1)) (X i)) := by
  let X := path ((S.negative n).left z u) ((S.negative n).right z) x
  simp only [composite, x_align, k_align,
    show ∀ k, align (u, x, k) .u = u from fun _ => rfl, loop_c, loop_r]
  rw [loop_strand (fun i => S.rawSlot m z i (X (i + 1)) (X i))]
  exact congrArg _ (congrArg _ (strand_congr fun i _ hi => h.intV_slot (by omega) _ _))

private theorem mixed (c : HasCompactSupport (composite (n := n) S m z μ)) :
    (∫ y : Y n, composite S m z μ y) =
      (S.F.chain (S.M * m) S.imp (S.slots z)).mixed
        ((S.negative n).right z) ((S.negative n).left z) (S.K * z .q) μ := by
  rw [fold (h.continuous.integrable_of_hasCompactSupport c), SpK.mixed, Sym.chain]
  simp only [h.inner, loop_c, loop_r, loop_path]
  rw [show (S.slots z).hi = S.G.lo + n + 1 from h.len]
  rfl

end Exposure

/-! ### Spots -/

/-- Slot factors of the locator. We include a spot on the very last
arrival too; on the kernel in question this factor is identically one. -/
def pins (S : Scan) (z : W) (c : Y n) : Masks := fun j _ _ x k =>
  let i := j - S.G.lo
  spot (S.radius⁻¹ • (S.K⁻¹ • k - c.k i)) *
    spot (S.radius⁻¹ • (x - (S.negative n).x z c (i + 1))) ^ 2

def pip (S : Scan) (c : Y n) (u : ℝ) : ℝ :=
  spot (S.radius⁻¹ • (u - c .u))

private theorem pin (pk : 0 < S.K) (c y : Y n) (i : ℕ) (hi : i ≤ n) (s t : ℝ) :
    let v := S.radius⁻¹ • (y - c)
    pins S z c (S.G.lo + i) s t ((S.negative n).x z y (i + 1)) (S.K • y.k i) =
      spot (v.k i) * spot (v.x (i + 1)) ^ 2 := by
  dsimp only [pins]
  rw [Nat.add_sub_cancel_left, inv_smul_smul₀ pk.ne']
  simp only [Negative.x, Y.x, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Y.k,
    dite_eq_left (Nat.lt_succ_iff.mpr hi)]
  split
  · rfl
  · rw [sub_self, smul_zero]; rfl

private theorem composite_pins (pk : 0 < S.K) (c y : Y n) :
    composite S (m * pins S z c) z (fun u => pip S c u * μ u) y =
      locator (S.radius⁻¹ • (y - c)) • composite S m z μ y := by
  let X := (S.negative n).x z y
  let v := S.radius⁻¹ • (y - c)
  let slot (m : Masks) (i : ℕ) := S.rawSlot m z i (X (i + 1)) (X i) (y.k i)
  let r (i : ℕ) := spot (v.k i) * spot (v.x (i + 1)) ^ 2
  have e (i : ℕ) (_ : 0 ≤ i) (hi : i < n + 1) :
      slot (m * pins S z c) i = r i • slot m i := by
    simp only [slot, Scan.rawSlot, Sym.wave, X, Pi.mul_apply, pin pk c y i (by omega)]
    rw [← mul_assoc, mul_comm _ (spot _ * _), mul_smul]
    rw [smul_comm _ (r i), smul_comm _ (r i), smul_comm _ (r i)]
  rw [composite, composite, strand_congr e, strand_smul_zero, locator,
    smul_comm _ (cis _), mul_smul, mul_smul, smul_comm (μ _)]
  rfl

/-- Mixed chain with slot and label pinholes is literally the flat shot.
`a` allows an outer cutoff. -/
theorem flatten {c : Y n}
    (h : Exposure S n (m * pins S z c) z μ) {a : ℝ}
    (e : μ = fun u => pip S c u *
      (a * S.src.xjac (z (.src 0)) (tx u (sp (pose z).1)))) :
    (S.F.chain (S.M * (m * pins S z c)) S.imp (S.slots z)).mixed
      ((S.negative n).right z) ((S.negative n).left z) (S.K * z .q) μ =
      a • S.flatShot m z c := by
  let ν := fun u => a * S.src.xjac (z (.src 0)) (tx u (sp (pose z).1))
  have w (y : Y n) : composite S (m * pins S z c) z μ y =
      locator (S.radius⁻¹ • (y - c)) • composite S m z ν y := by
    rw [e]; exact composite_pins h.pos c y
  rw [← h.mixed, Scan.flatShot, ← integral_smul]
  · exact integral_congr_ae (Eventually.of_forall fun y => by
      rw [w, composite]
      dsimp [ν]
      rw [mul_smul, smul_comm _ a, smul_comm _ a])
  · refine compact_zero (isCompact_closedBall c S.radius) (fun y hy => ?_)
    rw [w]
    have p : 0 < S.radius := Real.rpow_pos_of_pos h.pos _
    have z : locator (S.radius⁻¹ • (y - c)) = 0 := by
      by_contra n
      have le := norm_le_locator n
      rw [norm_smul, norm_inv, Real.norm_of_nonneg p.le,
        inv_mul_le_iff₀ p, mul_one, ← dist_eq_norm] at le
      exact hy le
    rw [z, zero_smul]

end

section
open scoped FilterAll Ultra.Grow

open Ultra Param Bichar EAlg Ch
open Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

local notation "yc" => Budget.level YY

open MeasureTheory
open Micro (cis)

/-! ## Microscopic masks -/

private theorem spot_wash {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] : Wash (spot (E := E)) where
  smooth := contDiff_spot
  bounded x := by
    unfold spot
    rw [abs_of_nonneg speck.nonneg]
    exact speck.le_one

variable [Scale]

section

variable [Fact Scale.Ok]

section

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem spot_type (x : Hy V) : Typed 0 0 spot x := by
  by_cases hx : Ev (‖x‖ ≤ 1)
  · exact wash_typed (.const _) (.of_forall spot_wash) (by ugrow [hx])
  · refine Typed.zero.congr ((ev_not.mpr hx).mono fun hx => ?_)
    filter_upwards [continuous_norm.continuousAt (x := x) (lt_mem_nhds (not_le.mp hx))]
      with y hy
    exact by_contra fun n => (spot_le n).not_gt hy

/-- Composition on a microscope radius, at derivative fee p. -/
private theorem scope {r p : Hy ℝ} (cost : r⁻¹ ≲[sub] hh ^ (-p))
    {f : Hy (E → V)} {x : Hy E}
    (h : Typed p p (fun z => f z - f x) x) (c : Hy V) :
    Typed p 0 (fun z => spot (r⁻¹ • (f z - c))) x := by
  apply (spot_type _).comp_centered
  simp only [← smul_sub, sub_sub_sub_cancel_right]
  simpa using h.const_smul_cost cost

end

namespace Radius

variable {S : Hy Scan} {e : Hy ℝ} (h : Studio.Range S.C S.K e)
include h

omit [Fact Scale.Ok] in
private theorem pos : Ev (0 < S.radius) := h.pos.mono fun pk => Real.rpow_pos_of_pos pk _

private theorem same : S.radius ≐[sub] hh ^ (0.4 * e) := by
  unfold Scan.radius
  ugrow [h.scale scaleOk, h.pos, scaleOk.pos]

private theorem small : S.radius ≺[sub] 1 :=
  Budget.Bound.trans_strict (same h).1 (scaleOk.strict_rpow (h.std.map _)
    (h.epos.mono fun p => mul_pos (by norm_num) p))

private theorem gap : hh ^ (0.45 * e) ≺[sub] S.radius := by
  have g : hh ^ (0.05 * e) ≺[sub] 1 :=
    scaleOk.strict_rpow (h.std.map _) (h.epos.mono fun p => mul_pos (by norm_num) p)
  ugrow [same h, g, scaleOk.pos]

private theorem fee : S.radius⁻¹ ≲[sub] hh ^ (-(0.41 * e)) := by
  have g : hh ^ (0.01 * e) ≺[sub] 1 :=
    scaleOk.strict_rpow (h.std.map _) (h.epos.mono fun p => mul_pos (by norm_num) p)
  ugrow [same h, g, scaleOk.pos]

private theorem full {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [HasContDiffBump V] {v : Hy V} (hit : ‖v‖ ≲[sub] hh ^ (0.45 * e)) :
    Ev (spot (S.radius⁻¹ • v) = 1) := by
  refine Ev.mono (p := ‖S.radius⁻¹ • v‖ ≤ 1 / 2) ?_ spot_eq_one
  simp only [norm_smul]
  ugrow [gap h, hit]

/-- The slot mask must be admissible even at different pricing scales.
If the frequency spot possibly sees a test point, the new frequency
is comparable, since the spot radius is infinitesimal and the slot
center has frequency bounded above and below (up to subpowers). -/
private theorem mask {c : Hy (V 3)} (hc : ‖c‖ ≐[sub] 1) (b : Hy (V 3)) :
    Band.Mask S.C (fun _ _ x k =>
      spot (S.radius⁻¹ • (S.K⁻¹ • k - c)) * spot (S.radius⁻¹ • (x - b)) ^ 2) := by
  refine ⟨fun _ _ _ _ _ _ _ => .of_forall (by
    intro
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (spot_wash.bounded _)).trans
      (pow_le_one₀ (abs_nonneg _) (spot_wash.bounded _))), ?_⟩
  intro L p s t x u ht
  let a : Hy ℝ := S.K⁻¹ * L
  unfold onScale
  simp only [smul_smul, sq]
  by_cases near : Ev (‖S.radius⁻¹ • (a • u - c)‖ ≤ 1)
  case neg =>
    refine Typed.zero.congr ((ev_not.mpr near).mono fun far => ?_)
    have f : Continuous (fun z : Args => ‖S.radius⁻¹ • (a • z.2.2.2 - c)‖) := by fun_prop
    filter_upwards [f.continuousAt (x := (s, t, x, u)) (lt_mem_nhds (not_le.mp far))]
      with z hz
    exact mul_eq_zero_of_left (by_contra fun n => (spot_le n).not_gt hz) _
  simp only [norm_smul] at near
  have gap : ‖a • u - c‖ ≺[sub] 1 := by ugrow [near, pos h, small h]

  have norm : ‖a • u‖ ≐[sub] 1 := by vgrow! [hc, gap]
  have ratio : a ≐[sub] 1 := by
    simp only [norm_smul] at norm
    ugrow [ht.norm, norm, level_le_sub]
  have same : S.K ≐[sub] L := by
    dsimp [a] at ratio
    ugrow [ratio]
  have cost := fee (S := S) (ht.rng.of_same scaleOk h.pos same)
  have k := scope (x := (s, t, x, u)) (f := fun z : Args => a • z.2.2.2) cost (by
    simp only [← smul_sub]
    exact Typed.id_sub.snd.snd.snd.const_smul ratio.1) c
  have y := scope (x := (s, t, x, u)) (f := fun z : Args => z.2.2.1) cost
    Typed.id_sub.snd.snd.fst b
  simpa only [add_zero] using k.mul (y.mul y)

end Radius
end

/-! ## Localizing

We give the mixed probe linear meaning on arbitrary masks. On
admissible masks it agrees with the mixed test. -/

section
omit [Scale]

/-- Extended mixed chain. -/
def shoot (S : Scan) (d : Prompt) (q : ℝ) (μ : ℝ → ℝ) (N : Masks) : Proc :=
  intV fun u => cis (S.K * q * u) • μ u • film S N d.s d.t (d.Z S) (d.X S u)

variable (S : Scan) (d : Prompt) (q : ℝ)

private theorem shoot_site (μ : ℝ → ℝ) :
    BySite S.G.steps (shoot S d q μ) :=
  (S.F.chain_site S.imp (d.G S)).post
    { toFun := fun K => intV fun u => cis (S.K * q * u) • μ u • K (d.Z S) (d.X S u)
      map_add' := by intros; simp only [Pi.add_apply, smul_add, intV_add]
      map_smul' := by
        intro r K
        simp only [Pi.smul_apply, smul_comm _ r, intV_smul_real, RingHom.id_apply] }

private theorem shoot_diff (μ ν : ℝ → ℝ) (N : Masks) :
    shoot S d q μ N - shoot S d q (ν * μ) N = shoot S d q ((1 - ν) * μ) N := by
  simp only [shoot, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, sub_mul, one_mul, sub_smul,
    smul_sub, intV_sub]

end

/-- Weight admissible with the same small label support as the tape. -/
structure Weight (S : Hy Scan) (e η : Hy ℝ) (d : Hy Prompt) (μ : Hy (ℝ → ℝ)) : Prop where
  edge : Ev (∀ u, μ u ≠ 0 → |u| ≤ η)
  curve : OnCurve e (d.X S) μ

variable {S : Hy Scan} {g : Hy Met} {R η : Hy ℝ} {P : Hy Pad} {d : Hy Prompt}
  {μ : Hy (ℝ → ℝ)} {N : Hy Masks}

section
variable {e : Hy ℝ}

theorem Pilot.weight (h : Pilot S g e R η P d) : Weight S e η d (d.weight S P) :=
  ⟨filter_all _ => fun u hu => ((¡h.edge) u hu).2.trans
    (div_le_self (¡h.width.pos).le (by norm_num)), h.curve⟩

variable (w : Weight S e η d μ)
include w

theorem Weight.mul (ok : Scale.Ok) {ν : Hy (ℝ → ℝ)}
    (t : ∀ u : Hy ℝ, Typed (0.41 * e) 0 ν u) :
    Weight S e η d (ν * μ) := by
  let : Fact Scale.Ok := ⟨ok⟩
  have sub : Ev (tsupport (ν * μ) ⊆ tsupport μ) :=
    .of_forall (fun h => tsupport_mul_subset_right (f := ν) h)
  refine ⟨w.edge.mono fun h u n => h u (right_ne_zero_of_mul n),
    fun u hu => w.curve.supp u (hu.mono fun h => right_ne_zero_of_mul h),
    fun u hu => w.curve.curve u (filter_all _ => (¡sub) ¡hu), fun u hu => ?_⟩
  simpa only [add_zero] using! (t u).mul (w.curve.weight u (filter_all _ => (¡sub) ¡hu))

theorem Weight.smooth : Ev (∀ u, u ∈ tsupport μ →
    ContinuousAt (d.X S) u ∧ ContinuousAt μ u) :=
  ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_and.mpr
    ⟨((w.curve.curve u hu).jet (.const 0)).cd.mono (·.continuousAt),
     ((w.curve.weight u hu).jet (.const 0)).cd.mono (·.continuousAt)⟩

theorem Weight.shoot_eq [EngineTheory] (h : Pilot S g e R η P d)
    (r : Refines S P.m N) (q : Hy ℝ) :
    Ev (shoot S d q μ N =
      (film S N d.s d.t).mixed (d.Z S) (d.X S) (S.K * q) μ) := by
  filter_upwards [w.edge, w.smooth, h.nice r] with _ edge sm nice
  refine intV_eq (Continuous.integrable_of_hasCompactSupport
    (continuous_iff_continuousAt.mpr fun u => ?_)
    (compact_zero (isCompact_closedBall 0 η) fun u hu => ?_))
  · by_cases hu : u ∈ tsupport μ
    · obtain ⟨x, b⟩ := sm _ hu
      have cc : Continuous (fun u => cis (S.K * q * u)) := by unfold Micro.cis; fun_prop
      exact cc.continuousAt.smul (b.smul (nice.continuous.continuousAt.comp
        (continuousAt_const.prodMk x)))
    · exact continuousAt_const (y := (0 : Proc)) |>.congr
        ((notMem_tsupport_iff_eventuallyEq.mp hu).mono fun y hy => by
          simp only [hy, Pi.zero_apply, zero_smul, smul_zero])
  · rw [show μ u = 0 from by_contra fun n => hu (by simpa using edge _ n),
      zero_smul, smul_zero]

end

/-- Data for localizing a single negative. -/
structure Focus (T : Hy PassPlan) (S : Hy Scan) (g : Hy Met) (R η : Hy ℝ)
    (P : Hy Pad) (d : Hy Prompt) (q : Hy ℝ) {n : Hy ℕ} (c : Family (Y n)) : Prop
    extends Pilot S g T.e R η P d where
  len : Ev (S.G.hi = S.G.lo + n + 1)
  aim : Ev (‖d.aim‖ ≤ η / 400)
  sharp : Resolved T S η (d.query q) c

variable {T : Hy PassPlan} {q : Hy ℝ} {n : Hy ℕ} {c : Family (Y n)}

namespace Focus

variable (h : Focus T S g R η P d q c)
include h

private theorem index {j : Hy ℕ} (hj : Ev (j ∈ S.G.steps)) :
    Ev (j - S.G.lo ≤ n ∧ S.G.lo + (j - S.G.lo) = j) := by
  filter_upwards [hj, h.len] with _ hj e
  obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj
  omega

theorem pins_mask : Allows S.C (pins S (d.query q) c) S.G := by
  let : Fact Scale.Ok := ⟨h.ok⟩
  intro j hj
  exact Radius.mask h.band (h.sharp.freq _ (h.index hj).left) _

theorem pip_type (u : Hy ℝ) : Typed (0.41 * T.e) 0 (pip S c) u := by
  let : Fact Scale.Ok := ⟨h.ok⟩
  exact scope (f := fun x : ℝ => x) (Radius.fee h.band) Typed.id_sub _

theorem pinned_weight : Weight S T.e η d (pip S c * d.weight S P) :=
  h.weight.mul h.ok h.pip_type

variable [EngineTheory]

/-- The crux: if this mixed image is not negligible then a walk
respects every mask **and** lies in the plateau of every locator.
Here the masks in `N` can include differences. -/
theorem trace (r : Refines S P.m N) (wt : Weight S T.e η d μ)
    (live : 1 ≲[powb] ‖shoot S d q μ N‖) :
    ∃ (u : Hy ℝ) (w : Hy Walk), Ev (μ u ≠ 0) ∧
      OnWalk S g N d.s d.t w ∧ Ev (pip S c u = 1) ∧
      ∀ j : Hy ℕ, Ev (j ∈ S.G.steps) →
        Ev (pins S (d.query q) c j ((d.G S).time j) ((d.G S).time (j + 1))
          (w.arrival g (d.G S) j).1 (w j).2 = 1) := by
  let : Fact Scale.Ok := ⟨h.ok⟩
  obtain ⟨u, w, hu, pass, deriv⟩ := h.engine.trace_mixed h.good r.mask (h.fixed r) wt.curve
    (live.trans (.norm_ev_eq (wt.shoot_eq h.toPilot r q)))
  have hw := pass.mono (·.walk)
  have im : ImageWalk T S n η (d.query q) g u w :=
    ⟨filter_all _ => (¡wt.edge) _ ¡hu, ⟨N, pass⟩, h.freq r hw,
      filter_all _ => (¡(h.leftGap r hw)).trans ¡h.aperture,
      filter_all _ => (¡(h.rightGap r hw)).trans ¡h.aperture,
      deriv⟩

  have hit := h.sharp.hit im
  have label : ‖u - c .u‖ ≲[sub] hh ^ (0.45 * T.e) := by ugrow [hit.label]
  refine ⟨u, w, hu, hw, Radius.full h.band label, fun j hj => ?_⟩
  have hi := (h.index hj).left
  filter_upwards [Radius.full h.band (hit.freq _ hi),
    Radius.full h.band (hit.pos _ hi), (h.index hj).right] with _ f x e
  rw [e] at f x
  simp only [pins, f, show S.slots (d.query q) = d.G S from rfl] at x ⊢
  rw [x, one_pow, one_mul]

theorem insert_pip (r : Refines S P.m N) (wt : Weight S T.e η d μ) :
    ‖shoot S d q μ N - shoot S d q (pip S c * μ) N‖ ≺[powb] 1 := by
  let : Fact Scale.Ok := ⟨h.ok⟩
  have edge : Weight S T.e η d ((1 - pip S c) * μ) :=
    wt.mul h.ok fun u =>
      (Typed.const_of_lim (c := 1) (by ugrow [])).sub (h.pip_type u)
  simp only [shoot_diff]
  intro live
  obtain ⟨u, _, n, _, e, _⟩ := h.trace r edge live
  exact (ev_not.mp n) (e.mono fun e => by simp [e])

theorem insert_pins (r : Refines S P.m N) (wt : Weight S T.e η d μ) :
    ‖shoot S d q μ N - shoot S d q μ (N * pins S (d.query q) c)‖ ≺[powb] 1 := by
  intro live
  obtain ⟨j, hj, diff⟩ := BySite.pop h.good.lt (h.good.length_sub h.engine.valid)
    (shoot S d q μ) (.of_forall (shoot_site _ _ _ _)) N (N * pins S (d.query q) c)
  have half := r.halfDiff h.ok (r.mul h.ok h.pins_mask) hj
  obtain ⟨_, w, _, hw, _, full⟩ := h.trace half wt
    (live.trans (diff.mono sub_le_powb))
  refine ev_not.mp ?_ (full j hj)
  filter_upwards [hw, hj] with _ hw hj plateau
  apply (hw.gate j hj).mask
  simp only [Masks.halfDiff, Masks.put_eq, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply]
  unfold Prompt.G at plateau
  rw [plateau, mul_one, sub_self, smul_zero]

omit [EngineTheory] in
theorem pip_discards : Ev (∀ u, pip S c u ≠ 0 → P.label u = 1) := by
  let : Fact Scale.Ok := ⟨h.ok⟩
  have r : Ev (S.radius ≤ η / 400) := (h.width.div 400 (by norm_num)).le
    (by ugrow [Radius.small h.band, level_le_sub])
  have gap : Ev (|c .u - d.v| ≤ η / 400) :=
    (h.width.div 400 (by norm_num)).le (by
      have lbl : c .u - d.v ≺[yc] 1 := h.sharp.label
      ugrow [lbl])
  filter_upwards [h.label.full, h.aim, h.width.pos, r, gap, Radius.pos h.band]
    with _ full aim p r gap pos u hu
  have near := spot_le hu
  rw [norm_smul, norm_inv, Real.norm_of_nonneg pos.le,
    inv_mul_le_iff₀ pos, mul_one, Real.norm_eq_abs] at near
  refine full _ (le_trans ?_ (show η / 400 + η / 400 + η / 400 ≤ η / 40 / 2 by linarith))
  obtain ⟨_, _, v, _⟩ := aim_le.mp aim
  rw [show u = (u - c .u + (c .u - d.v)) + d.v by ring]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (near.trans r) gap)) v)

theorem localize :
    ‖fft (d.tape S P) (S.K * q) -
      P.pose d.aim • S.flatShot P.m (d.query q) c‖ ≺[powb] 1 := by
  have hit := (h.insert_pip h.base h.weight).norm_gap_trans
    (h.insert_pins h.base h.pinned_weight)
  simp only [mul_assoc] at hit
  refine Budget.Bound.trans_strict (.norm_ev_eq ?_) hit
  have narrow := h.base.mul h.ok h.pins_mask
  simp only [mul_assoc] at narrow
  filter_upwards [h.weight.shoot_eq h.toPilot h.base q, h.pinned_weight.shoot_eq h.toPilot narrow q,
    h.band.pos, h.len, h.well narrow, h.good.fits, h.pinned_weight.smooth, h.pip_discards]
    with _ A B pk len well fits smooth discard
  rw [A, B]
  exact congrArg (fft (d.tape S P) (S.K * q) - ·)
    (flatten ⟨pk, len, well, fits, smooth⟩ (by
      ext u
      simp only [Pi.mul_apply, Prompt.weight]
      by_cases hu : pip S c u = 0
      · rw [hu, zero_mul, zero_mul]
      · rw [discard _ hu, mul_one]
        rfl)).symm

end Focus

/-! ## Receiving the negative -/

variable {a R₀ : Hy ℝ}

namespace Platen

section
variable {e : Hy ℝ} (h : Platen S g e R η P)
include h

theorem frame : Ev (∀ z, P.dark z ≠ 0 →
    ‖Pass.pose z‖ ≤ η / 400 ∧ z .q ∈ Set.Icc (η / 2) (η / 2)⁻¹) :=
  filter_all _ => fun _ hz => ⟨(¡h.pose.edge) _ (left_ne_zero_of_mul hz),
    (¡h.ann.edge) _ (right_ne_zero_of_mul hz)⟩

theorem shutter (le : Ev (η ≤ a)) : Shutter a P.dark := by
  refine ⟨h.pose.std.map₂ h.ann.std (fun f g z => f (Pass.pose z) * g (z .q)), ?_,
    (η / 2)⁻¹, h.width.std.map (fun η => (η / 2)⁻¹), ?_⟩
  · filter_upwards [h.pose.wash, h.ann.wash] with _ p q
    exact (p.smooth.comp poseL.contDiff).mul (q.smooth.comp (contDiff_apply ..))
  · filter_upwards [h.frame, h.width.pos, le] with _ f p le
    rw [inv_inv]
    exact ⟨by positivity, fun z hz => ⟨(f z hz).1.trans (by linarith), (f z hz).2⟩⟩

theorem keep (p₀ : Ev (0 < R₀)) (le : Ev (R₀ ≤ R)) :
    KeepCenter S R₀ P.m P.dark := by
  refine ⟨fun z tiny => ?_, h.middle, P.θ,
    fun hs ht => widen h.band.pos h.toShutters (.of_forall le_rfl) p₀ le hs ht⟩
  have ptiny : ‖Pass.pose z‖ ≺[yc] 1 := by
    have est : Ev (‖Pass.pose z‖ ≤ ‖poseL‖ * ‖z - mark‖) := by
      refine .of_forall ?_
      intro
      have zero : poseL mark = 0 := by simp [mark, Prod.mk_zero_zero]
      simpa only [map_sub, zero, sub_zero] using! poseL.le_opNorm (z - mark)
    ugrow [est, tiny]
  have q : Ev (|z .q - 1| ≤ ‖z - mark‖) := .of_forall (norm_le_pi_norm (z - mark) .q)
  have p := (h.width.div 400 (by norm_num)).half.le ptiny
  have near : Ev (|z .q - 1| ≤ 1 / 2) := by ugrow [q, tiny]
  filter_upwards [h.pose.full, h.ann.full, p, near, h.width.pos, h.small] with _ a b p near pos le
  have ge : 2 ≤ η⁻¹ := by simpa using (inv_le_inv₀ (by norm_num) pos).mpr le
  rw [abs_le] at near
  rw [Pad.dark, a _ p, b _ ⟨by linarith, by linarith⟩, one_mul]

end

end Platen

private theorem shrink (le : Ev (η ≤ a)) {z : Hy W} (r : Resolved T S a z c) :
    Resolved T S η z c :=
  ⟨r.label, r.freq, fun w => r.hit {
    w with
    small := filter_all _ => (¡w.small).trans ¡le
    first := filter_all _ => (¡w.first).trans ¡le
    last := filter_all _ => (¡w.last).trans ¡le }⟩

open Code Cal Stab Geo

variable [Device] [Cal.Program] [Built] [Bench] [Scope] [Stock]
  [Clock] [Annual] [Gait] [Graphite] [Rain] [Ruler] [Ink]
  [EngineTheory]

omit [Bench] [Scope] [Stock] [Clock] [Annual] [Gait] in
theorem Platen.receive (h : Platen S g T.e R η P)
    (len : Ev (S.G.hi = S.G.lo + n + 1)) (le : Ev (η ≤ a))
    {C : Family (W → Y n)} (st : Stroke T S a R₀ C)
    {B : Hy Spool} (b : NegativePrint S C P.m P.dark B) :
    NegativeTape S P B := by
  refine ⟨b.spool, b.supp, fun d hs ht q dark => ?_⟩
  have frame : Ev (‖Pass.pose (d.query q)‖ ≤ η / 400 ∧
      q ∈ Set.Icc (η / 2) (η / 2)⁻¹) :=
    filter_all _ => (¡h.frame) _ ¡dark
  have qp : Ev (0 < q) := filter_all _ =>
    (half_pos ¡h.width.pos).trans_le (¡frame).2.1
  have qs : q ≐[yc] 1 := by
    ugrow [frame.right.left, frame.right.right, h.width.same, h.width.pos]

  have pose : Ev (‖Pass.pose (d.query q)‖ ≤ a) :=
    filter_all _ => (¡frame).1.trans ((div_le_self (¡h.width.pos).le (by norm_num)).trans ¡le)
  have f : Focus T S g R η P d q (C (d.query q)) :=
    ⟨h.pilot d hs ht, len, by simpa only [Prompt.pose_query] using frame.left,
      shrink le (st.resolves pose qp qs)⟩
  refine (b.shot (d.query q)).norm_gap_trans ?_
  have ed : Ev (P.dark (d.query q) = P.ann q * P.pose d.aim) :=
    .of_forall (by intro; rw [Pad.dark, Prompt.pose_query, mul_comm]; rfl)
  refine Budget.Bound.trans_strict (.norm_ev_eq
    (g := P.ann q • (P.pose d.aim • S.flatShot P.m (d.query q) (C (d.query q)) -
      fft (d.tape S P) (S.K * q))) (ed.mono fun e => by rw [e, mul_smul, smul_sub])) ?_
  simp only [norm_smul]
  ugrow [f.localize.norm_gap_symm, h.ann.wash.mono (fun w => w.bounded q)]

/-! ## Collapse to a single beam -/

variable [Drum] [Master] [MasterSym] [PhotoAPI]

theorem imprints (h : Exposed T S) (extra : Hy Image → Prop)
    (accept : ∀ I : Hy Image, (∀ {p : Hy MarkPlan}, Marked T S p →
      TrueColor (p.target T) I) → extra I) :
    Imprints S extra := by
  have win := h.window
  have rig : Rig S g₀ T.e :=
    ⟨win.engine, win.front.mono (fun e => e.symm ▸ conic _), h.band, win.two,
      fun s t => (h.cuts s t).1, h.allows⟩
  let n : Hy ℕ := S.G.hi - S.G.lo - 1
  have len : Ev (S.G.hi = S.G.lo + n + 1) := win.two.mono fun le => by dsimp [n]; omega
  obtain ⟨a, R₀, C, sa, pa, s₀, p₀, st⟩ := h.stroke len
  intro ε R se pe sr pr
  have w : Width (max R R₀) :=
    ⟨sr.map₂ s₀ max, pr.mono fun p => p.trans_le (le_max_left ..)⟩
  obtain ⟨ρ, wρ, make⟩ := platen rig h.src h.dst w
  have limit : Width (min (min ρ a) ε) := (wρ.min ⟨sa, pa⟩).min ⟨se, pe⟩
  refine ⟨_, limit.std, limit.pos, ?_⟩

  intro η sη hη
  simp only [Set.mem_Ioc, le_min_iff, ev_and] at hη
  obtain ⟨pη, ⟨lρ, la⟩, le⟩ := hη
  obtain ⟨P, plate⟩ := make ⟨sη, pη⟩ lρ
  obtain ⟨B, neg, color⟩ := st.print plate.mask (plate.shutter la)
  have tape := plate.receive len la st neg
  exact ⟨P.image B,
    plate.playback tape (filter_all _ => (¡plate.aperture).trans ¡le) pr
      (.of_forall (le_max_left ..)),
    accept _ (fun m => color m (plate.keep p₀ (.of_forall (le_max_right ..))))⟩

omit [Scale] in
theorem pass : PassTheory := by
  constructor
  · intro _ T S h
    exact imprints h (fun _ => True) fun _ _ => trivial
  · intro _ T S h m hm
    exact imprints h (TrueColor (m.target T)) fun _ a => a hm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Pass.Masker.pass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Masker
