module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet.Metric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Ellipticity via packet tests

Ch5–7. For the wave operator and its adjoint, acting on
a packet, we compute the leading symbol and bound
the error as a smaller packet. We use this to show that
a non-negligible pairing into (or out of) the wave inverse,
in an elliptic regime, can be reduced to a direct pairing (at
the same box position and momentum).

Providers for `ThinAPI` and `NeumannAPI`: in particular,
above the frequency of a source, a substantial test pairing
with a solution detects equally high spatial momentum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow Ultra.ShowStd Ultra.UPar

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.LocalTactic

open Param Ultra
open scoped _root_.ContDiff
open EAlg WJ
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Playback of linear wave coefficients as packets -/

abbrev TensorMat := Matrix SymIx SymIx ℝ

def tmul (m : TensorMat) (v : Ten ℂ) : Ten ℂ :=
  m.map Complex.ofReal *ᵥ v

def tmulB : TensorMat →L[ℝ] Ten ℂ →L[ℝ] Ten ℂ :=
  Bend.toContinuous
    { toFun := fun m => Bend.toContinuous
        { toFun := tmul m
          map_add' := Matrix.mulVec_add _
          map_smul' := Matrix.mulVec_smul _ }
      map_add' := fun m n => ContinuousLinearMap.ext fun v =>
        show tmul (m + n) v = tmul m v + tmul n v by
          simp only [tmul, Matrix.map_add _ Complex.ofReal_add, Matrix.add_mulVec]
      map_smul' := fun t m => ContinuousLinearMap.ext fun v =>
        show tmul (t • m) v = t • tmul m v by
          simp only [tmul, Matrix.map_smul Complex.ofReal t (Complex.ofRealCLM.map_smul t), Matrix.smul_mulVec] }

lemma dot_tmul (m : TensorMat) (v w : Ten ℂ) :
    star v ⬝ᵥ tmul m w = star (tmul mᵀ v) ⬝ᵥ w := by
  have e : (mᵀ.map Complex.ofReal)ᴴ = m.map Complex.ofReal := by
    ext
    simp
  rw [tmul, Matrix.dotProduct_mulVec, tmul, Matrix.star_mulVec, e]

def taction (m : V 4 → TensorMat) (X : CFld) : CFld :=
  fun y => tmul (m y) (X y)

def dual (m : V 4 → TensorMat) : V 4 → TensorMat :=
  fun y => (m y)ᵀ

lemma pair_taction (m : V 4 → TensorMat) (X Y : CFld) :
    pair X (taction m Y) = pair (taction (dual m) X) Y := by
  rw [pair_def, pair_def]
  exact congrArg _ (funext fun y => dot_tmul (m y) (X y) (Y y))

section
variable [Scale] [Fact Scale.Ok] {p a : Hy ℝ} {x : Hy (V 4)} {b : Hy Beam}
variable {γ : Hy Bend} {X : Hy CFld} {m : Hy (V 4 → TensorMat)}

lemma Rate.transpose (g : Rate p x a m) : Rate p x a (dual m) :=
  g.map transposeL

omit [Fact Scale.Ok] in
lemma Disk.taction (h : Disk p x X) (g : Rate p x 0 m) :
    Disk p x (taction m X) :=
  .of_zero ((g.cd.and h.cd).mono fun c => tmulB.contDiff.comp c.1 |>.clm_apply c.2)
    fun _ j => (h.off j).mono fun v => by rw [Packet.taction, v, tmul, Matrix.mulVec_zero]

lemma RateBent.taction (h : RateBent γ p b a X) (g : Rate p b.x 0 m) :
    RateBent γ p b a (taction m X) := by
  refine ⟨h.disk.taction g, fun y j => ?_⟩
  exact (((g.typed _ j).bilinear tmulB (h.typed _ j)).congr_cost (.of_forall (zero_add _))).congr
    (.of_forall (.of_forall fun _ => by
      rw [strip, Packet.taction, tmul, ← Matrix.mulVec_smul]; rfl))

lemma RateBent.base (h : RateBent γ p b a X) {f : Hy (V 4 → ℝ)} (g : Rate p b.x 0 f) :
    RateBent γ p b a (f • X) :=
  (h.smul g).mono (.of_forall (zero_add _).ge)

end

/-! ## Operator and formal adjoint -/

abbrev aCoeff (c : Ch.Coeff) (i j : Fin 4) : V 4 → ℝ := fun y => (c y).a i j
abbrev bCoeff (c : Ch.Coeff) (i : Fin 4) : V 4 → TensorMat := fun y => (c y).b i
abbrev cCoeff (c : Ch.Coeff) : V 4 → TensorMat := fun y => (c y).c

def lowerOp (c : Ch.Coeff) (u : CFld) : CFld :=
  (∑ i, taction (bCoeff c i) (pd i u)) + taction (cCoeff c) u

def lowerAdj (c : Ch.Coeff) (X : CFld) : CFld :=
  (∑ i, -pd i (taction (dual (bCoeff c i)) X)) + taction (dual (cCoeff c)) X

def principalOp (c : Ch.Coeff) (u : CFld) : CFld :=
  ∑ i, ∑ j, aCoeff c i j • pd i (pd j u)

def principalAdj (c : Ch.Coeff) (X : CFld) : CFld :=
  ∑ i, ∑ j, pd j (pd i (aCoeff c i j • X))

def formalAdj (c : Ch.Coeff) (X : CFld) : CFld :=
  -(principalAdj c X + lowerAdj c X)

lemma slate_eq (c : Ch.Coeff) (u : CFld) :
    Ch.slate c u = -(principalOp c u + lowerOp c u) := by
  funext y
  simp only [principalOp, lowerOp, Pi.neg_apply, Pi.add_apply, Finset.sum_apply]
  rfl

def dotStar : Ten ℂ →L[ℝ] Ten ℂ →L[ℝ] ℂ :=
  (dotC.bilinearRestrictScalars ℝ).comp (starL' ℝ).toContinuousLinearMap

lemma pair_smul_real (X u : CFld) (f : V 4 → ℝ) :
    pair X (f • u) = pair (f • X) u := by
  rw [pair_def, pair_def]
  congr 1
  funext y
  change _ ⬝ᵥ (f y • u y) = star (f y • X y) ⬝ᵥ _
  rw [star_smul, star_trivial (f y), smul_dotProduct, dotProduct_smul]

lemma pair_add_left (X Y u : CFld) :
    pair (X + Y) u = pair X u + pair Y u := by
  simp only [← star_pair u, map_add, star_add]

lemma pair_neg_left (X u : CFld) :
    pair (-X) u = -pair X u := by
  simp only [← star_pair u, map_neg, star_neg]

section
variable {X u v w A B : Hy CFld}

lemma pair_add (h : Ev (pair X v = pair A u)) (g : Ev (pair X w = pair B u)) :
    Ev (pair X (v + w) = pair (A + B) u) := by
  filter_upwards [h, g] with _ e f
  rw [pair_add_left, map_add, e, f]

lemma pair_sum_swap {ι : Type} {s : Finset ι} {f g : Hy (ι → CFld)}
    (h : ∀ i : ι, Ev (pair X (f i) = pair (g i) u)) :
    Ev (pair X (∑ i ∈ s, f i) = pair (∑ i ∈ s, g i) u) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_forall (by intro; rw [← star_pair u]; simp)
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact pair_add (h i) ih

end

variable [Scale] {p : Hy ℝ} {x : Hy (V 4)} {c : Hy Ch.Coeff} {X u : Hy CFld}

/-- Smooth through the box. -/
def Shiny (p : Hy ℝ) (x : Hy (V 4)) (u : Hy CFld) :=
  ∀ y : Hy (V 4), Mic p x y → Ev (ContDiffAt ℝ ∞ u y)

lemma Shiny.cont (h : Shiny p x u) : MicCont p u x :=
  fun _ m => (h _ m).mono fun g => g.continuousAt

lemma Shiny.pd (h : Shiny p x u) (i : Fin 4) : Shiny p x (pd i u) :=
  fun _ m => (h _ m).mono fun g => g.pd i (by simp)

lemma Disk.shiny (h : Disk p x X) : Shiny p x X :=
  fun _ _ => h.cd.mono fun g => g.contDiffAt

open MeasureTheory in
lemma Disk.integrable (h : Disk p x X) (hu : Shiny p x u) :
    Ev (Integrable (fun y => star (X y) ⬝ᵥ u y)) :=
  pair_integrable h.supp h.shiny.cont hu.cont

lemma pair_pd (h : Disk p x X) (hu : Shiny p x u) (i : Fin 4) :
    Ev (pair X (pd i u) = -pair (pd i X) u) := by
  have du : Ev (∀ y ∈ tsupport X, DifferentiableAt ℝ u y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      (hu y (h.supp.tsupport y hy)).mono fun g => g.differentiableAt (by simp)
  filter_upwards [h.cd, du, (h.pd i).integrable hu, h.integrable (hu.pd i), h.integrable hu]
    with _ g dU i₁ i₂ i₃
  rw [pair_eq i₂, pair_eq i₁]
  exact without_expected_type integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := dotStar) (v := Pi.single i 1) (f := X) (g := u)
    i₁ i₂ i₃ (fun y _ => g.differentiable (by simp) y) dU

variable [Fact Scale.Ok]

lemma Rate.aCoeff (hc : Rate p x 0 c) (i j : Fin 4) :
    Rate p x 0 (aCoeff c i j) :=
  (hc.map (.fst ..)).map (entryL i j)

lemma Rate.bCoeff (hc : Rate p x 0 c) (i : Fin 4) :
    Rate p x 0 (bCoeff c i) :=
  ((hc.map (.snd ..)).map (.fst ..)).map (.proj i)

lemma Rate.cCoeff (hc : Rate p x 0 c) :
    Rate p x 0 (cCoeff c) :=
  (hc.map (.snd ..)).map (.snd ..)

lemma lower_adjoint (hc : Rate p x 0 c) (h : Disk p x X) (hu : Shiny p x u) :
    Ev (pair X (lowerOp c u) = pair (lowerAdj c X) u) := by
  refine pair_add (pair_sum_swap fun i => ?_) (.of_forall (pair_taction _ X u))
  filter_upwards [pair_pd (h.taction (hc.bCoeff i).transpose) hu i] with _ e
  rw [pair_taction, pair_neg_left]
  exact e

lemma principal_adjoint (hc : Rate p x 0 c) (h : Disk p x X) (hu : Shiny p x u) :
    Ev (pair X (principalOp c u) = pair (principalAdj c X) u) := by
  refine pair_sum_swap fun i => pair_sum_swap fun j => ?_
  have g : Disk p x (aCoeff c i j • X) := h.smul (hc.aCoeff i j).cd
  filter_upwards [pair_pd g (hu.pd j) i, pair_pd (g.pd i) hu j] with _ e f
  rw [pair_smul_real, e, f, neg_neg]

lemma adjoint (hc : Rate p x 0 c) (h : Disk p x X) (hu : Shiny p x u) :
    Ev (pair X (Ch.slate c u) = pair (formalAdj c X) u) := by
  filter_upwards [pair_add (principal_adjoint hc h hu) (lower_adjoint hc h hu)] with _ e
  rw [slate_eq, formalAdj, map_neg, pair_neg_left, e]

/-! ## Principal symbol -/

section
omit [Scale] [Fact Scale.Ok]

def packetSign (c : Ch.Coeff) (γ : Bend) (b : Beam) (y : V 4) : ℝ :=
  bil (c y).a (grad (boxPhase γ b) y) (grad (boxPhase γ b) y)

def leading (c : Ch.Coeff) (γ : Bend) (b : Beam) (i j : Fin 4) (X : CFld) : CFld :=
  aCoeff c i j • velOn γ b i (velOn γ b j X)

lemma leading_adj (c : Ch.Coeff) (γ : Bend) (b : Beam) (i j : Fin 4) (X : CFld) :
    leading c γ b i j X = velOn γ b j (velOn γ b i (aCoeff c i j • X)) := by
  funext y
  rw [leading, Pi.smul_apply', vel_vel, vel_vel, Pi.smul_apply', smul_comm, mul_comm]

lemma leading_sum (c : Ch.Coeff) (γ : Bend) (b : Beam) (X : CFld) :
    ∑ i, ∑ j, leading c γ b i j X = -(packetSign c γ b • X) := by
  funext y
  simp only [Finset.sum_apply, leading, Pi.neg_apply, Pi.smul_apply', vel_vel, packetSign,
    bil, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_neg, neg_smul, mul_left_comm]

end

variable {r : Hy ℝ} {b : Hy Beam} {γ : Hy Bend}

namespace RateBent

lemma sum_sub {ι : Type} {f g : Hy (ι → CFld)} {s : Finset ι} {a : Hy ℝ}
    (h : ∀ i : ι, RateBent γ p b a (f i - g i)) :
    RateBent γ p b a ((∑ i ∈ s, f i) - ∑ i ∈ s, g i) := by
  simp only [← Finset.sum_sub_distrib]
  exact sum h

variable (h : RateBent γ p b 0 X) (v : VelRate γ p b r) (hc : Rate p b.x 0 c)
include h v hc

lemma principal : RateBent γ p b (0 - r - p) (principalOp c X - -(packetSign c γ b • X)) := by
  simp only [← leading_sum]
  refine sum_sub fun i => sum_sub fun j => ?_
  exact ((h.second_error v i j).base (hc.aCoeff i j)).congr (.of_forall (smul_sub _ _ _))

lemma principal_adj :
    RateBent γ p b (0 - r - p) (principalAdj c X - -(packetSign c γ b • X)) := by
  simp only [← leading_sum, leading_adj]
  exact sum_sub fun i => sum_sub fun j => (h.base (hc.aCoeff i j)).second_error v j i

omit h hc [Fact Scale.Ok] in
lemma lower_le : Ev (0 - r ≤ 0) :=
  (v.pos.and v.le).mono fun j => sub_nonpos.mpr (j.1.trans j.2)

lemma lower : RateBent γ p b (0 - r) (lowerOp c X) :=
  add (sum fun i => (h.pd v i).taction (hc.bCoeff i))
    ((h.taction hc.cCoeff).mono (lower_le v))

lemma lower_adj : RateBent γ p b (0 - r) (lowerAdj c X) :=
  add (sum fun i => ((h.taction (hc.bCoeff i).transpose).pd v i).neg)
    ((h.taction hc.cCoeff.transpose).mono (lower_le v))

omit h hc in
lemma both {U V W : Hy CFld} (f : RateBent γ p b (0 - r - p) (U - -W))
    (g : RateBent γ p b (0 - r) V) :
    RateBent γ p b (0 - r - p) (-(U + V) - W) :=
  (f.add (g.mono (v.pos.mono fun j => sub_le_self _ j))).neg.congr
    (.of_forall (by intro; abel))

lemma slate : RateBent γ p b (0 - r - p) (Ch.slate c X - packetSign c γ b • X) := by
  simp only [slate_eq]
  exact both v (h.principal v hc) (h.lower v hc)

lemma formal : RateBent γ p b (0 - r - p) (formalAdj c X - packetSign c γ b • X) :=
  both v (h.principal_adj v hc) (h.lower_adj v hc)

end RateBent

/-! ## Finite Neumann descent -/

variable {d a e ε : Hy ℝ}

section
omit [Scale] [Fact Scale.Ok]

lemma far_nat (sa : Std YY a) (se : Std YY ε) (he : Ev (0 < ε)) :
    ∃ n : Hy ℕ, Std YY n ∧ Ev (a < n * ε) := by
  choose f g using (exists_nat_gt (R := ℝ))
  exact ⟨f (a/ε), ((show Std YY (a/ε) by show_std [sa, se]).map f),
    he.mono fun j => (div_lt_iff₀ j).mp (g _)⟩

lemma descent {P : Hy ℝ → Prop} (localP : Local YY P) (se : Std YY ε) (he : Ev (0 < ε))
    (nonempty : ∃ a : Hy ℝ, Std YY a ∧ P a)
    (bound : ∃ d : Hy ℝ, Std YY d ∧ ∀ a : Hy ℝ, Std YY a → P a → Ev (d ≤ a)) :
    ∃ a : Hy ℝ, Std YY a ∧ P a ∧ ¬ P (a - ε) := by
  by_contra! h
  obtain ⟨a, sa, ha⟩ := nonempty
  obtain ⟨d, sd, hb⟩ := bound
  obtain ⟨n, sn, lt⟩ := far_nat (a := a - d) (by show_std [sa, sd]) se he
  have p : Local YY (fun n : Hy ℕ => P (a - n * ε)) := by show_local [localP]
  have pn : P (a - n * ε) := by
    refine p.induction (by simpa) ?_ n sn
    intro k sk j
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub]
    exact h _ (by show_std [sa, sk, se]) j
  exact ev_not.mp (lt.mono fun _ => by linarith) (hb _ (by show_std [sa, sn, se]) pn)

end

def PricedOn (γ : Hy Bend) (p : Hy ℝ) (b : Hy Beam) (φ : Hy (CFld →ₗ[ℂ] ℂ)) :=
  ∃ d : Hy ℝ, Std YY d ∧ ∀ X : Hy CFld, Bent γ p b X → ‖φ X‖ ≲[sub] hh ^ d

variable {φ : Hy (CFld →ₗ[ℂ] ℂ)}

lemma pick_peak (h : Bent γ p b X) (lower : 1 ≲[powb] ‖φ X‖)
    (upper : PricedOn γ p b φ) (se : Std YY ε) (he : Ev (0 < ε)) :
    ∃ a : Hy ℝ, Std YY a ∧ (∃ Y : Hy CFld, Bent γ p b Y ∧ hh ^ a ≲[sub] ‖φ Y‖) ∧
      ¬ ∃ Y : Hy CFld, Bent γ p b Y ∧ hh ^ (a - ε) ≲[sub] ‖φ Y‖ := by
  have ok : Scale.Ok := Fact.out
  apply descent (P := fun a => ∃ Y : Hy CFld, Bent γ p b Y ∧ hh ^ a ≲[sub] ‖φ Y‖)
    _ se he
  · obtain ⟨a, sa, v⟩ := cost_exists ok lower
    exact ⟨a, sa, X, h, v⟩
  · obtain ⟨d, sd, j⟩ := upper
    exact ⟨d, sd, fun a sa ⟨Y, g, v⟩ => (ok.rpow_le_rpow sa sd).mp (v.trans (j Y g))⟩
  · show_local

variable {q : Hy ℝ}

lemma RateBent.normalize (h : RateBent γ p b (-e) X) :
    Bent γ p b (hh ^ e • X) :=
  ((h.smul (.const (a := @e) (c := hh ^ e) (by ugrow []))).mono (.of_forall (by simp))).bent

omit [Fact Scale.Ok] [Scale] in
lemma map_error (φ : CFld →ₗ[ℂ] ℂ) (Y Z : CFld) (m q : ℝ) :
    ‖φ (m • (Z - q • Y))‖ = ‖m‖ * ‖φ Z - q • φ Y‖ := by
  rw [φ.map_smul_of_tower, map_sub, φ.map_smul_of_tower, norm_smul]

lemma compare_error {y z : Hy ℂ} (top : q ≐[sub] hh ^ (-d))
    (v : hh ^ a ≲[sub] ‖y‖)
    (t : ‖hh ^ e‖ * ‖z - q • y‖ ≺[sub] hh ^ (a - (d - e))) :
    hh ^ (a - d) ≲[sub] ‖z‖ := by
  have ok : Scale.Ok := Fact.out
  have b : hh ^ (a - d) ≲[sub] ‖q • y‖ := by
    simp only [norm_smul]
    ugrow [ok.pos, top, v]
  have n : Ev (‖q • y‖ ≤ ‖z‖ + ‖z - q • y‖) := .of_forall (by
    intro
    simpa only [sub_sub_cancel] using norm_sub_le z (z - q • y))
  ugrow [ok.pos, b, t, n]

lemma peak_step {F : Hy (CFld → CFld)}
    (sd : Std YY d) (se : Std YY e) (gap : Ev (e < d)) (top : q ≐[sub] hh ^ (-d))
    (err : ∀ Y : Hy CFld, Bent γ p b Y → RateBent γ p b (-e) (F Y - q • Y))
    (h : Bent γ p b X) (lower : 1 ≲[powb] ‖φ X‖) (upper : PricedOn γ p b φ) :
    ∃ Y : Hy CFld, Bent γ p b Y ∧ 1 ≲[powb] ‖φ (F Y)‖ := by
  obtain ⟨a, sa, ⟨Y, g, v⟩, lim⟩ := pick_peak h lower upper (ε := d - e)
    (by show_std [sd, se]) (gap.mono sub_pos.mpr)
  refine ⟨Y, g, substantial Fact.out (by show_std [sa, sd]) (compare_error (e := @e) top v ?_)⟩
  exact fun t => lim ⟨_, (err _ g).normalize, by simpa only [map_error]⟩

/-- Ellipticity margin reducing the operator to scalar multiplication
on either side of a pairing (for detection up to negligible errors).

Principal symbol equals a nonzero constant of size `h^-d` plus a
smaller error of size `h^-e` with `e < d`. We require also
`r+p ≤ e`, controlling lower order terms and differentiations of
the amplitude. -/
structure EllipticBox (c : Hy Ch.Coeff) (γ : Hy Bend) (p : Hy ℝ) (b : Hy Beam) :
    Prop where
  coeff : Rate p b.x 0 c
  sign :
    ∃ r q d e : Hy ℝ, VelRate γ p b r ∧ Std YY d ∧ Std YY e ∧
      Ev (r + p ≤ e) ∧ Ev (e < d) ∧ q ≐[sub] hh ^ (-d) ∧
      Rate p b.x (-e) (fun y => packetSign c γ b y - q)

namespace EllipticBox

lemma error (le : Ev (r + p ≤ e))
    (g : Rate p b.x (-e) (fun y => packetSign c γ b y - q))
    (h : Bent γ p b X) {Z : Hy CFld}
    (step : RateBent γ p b (0 - r - p) (Z - packetSign c γ b • X)) :
    RateBent γ p b (-e) (Z - q • X) := by
  have j := (RateBent.of_bent h).smul g
  simp only [add_zero, sub_smul] at j
  change RateBent γ p b (-e) (packetSign c γ b • X - q • X) at j
  simpa only [sub_add_sub_cancel] using (step.mono (le.mono fun _ => by linarith)).add j

lemma input (E : EllipticBox c γ p b)
    (h : Bent γ p b X) (lower : 1 ≲[powb] ‖φ X‖) (upper : PricedOn γ p b φ) :
    ∃ Y : Hy CFld, Bent γ p b Y ∧ 1 ≲[powb] ‖φ (Ch.slate c Y)‖ := by
  obtain ⟨_, _, _, _, v, sd, se, le, gap, top, g⟩ := E.sign
  exact peak_step sd se gap top
    (fun _ j => error le g j ((RateBent.of_bent j).slate v E.coeff)) h lower upper

lemma adj (E : EllipticBox c γ p b)
    (h : Bent γ p b X) (lower : 1 ≲[powb] ‖φ X‖) (upper : PricedOn γ p b φ) :
    ∃ Y : Hy CFld, Bent γ p b Y ∧ 1 ≲[powb] ‖φ (formalAdj c Y)‖ := by
  obtain ⟨_, _, _, _, v, sd, se, le, gap, top, g⟩ := E.sign
  exact peak_step sd se gap top
    (fun _ j => error le g j ((RateBent.of_bent j).formal v E.coeff)) h lower upper

end EllipticBox

omit [Scale] [Fact Scale.Ok] in
lemma norm_pair_comm (X Y : CFld) : ‖pair X Y‖ = ‖pair Y X‖ := by
  rw [← star_pair X, norm_star]

lemma pair_bound (h : Bent γ p b X) (hu : MicCont p u b.x)
    (v : ∀ y : Hy (V 4), Mic p b.x y → ‖u y‖ ≲[sub] hh ^ d) :
    ‖pair X u‖ ≲[sub] hh ^ d := by
  obtain ⟨y, m, w⟩ := pair_witness Fact.out h.supp (RateBent.of_bent h).disk.shiny.cont hu
  simpa using w.trans ((h.value y).mul (v y m))

lemma priced_pair (hu : Shiny p b.x u) (sd : Std YY d)
    (v : ∀ y : Hy (V 4), Mic p b.x y → ‖u y‖ ≲[sub] hh ^ d) :
    PricedOn γ p b (pair u) :=
  ⟨d, sd, fun _ h => .trans (.of_ev_eq (.of_forall (norm_pair_comm _ _)))
    (pair_bound h hu.cont v)⟩

lemma EllipticBox.output (E : EllipticBox c γ p b)
    (hu : Shiny p b.x u) (sd : Std YY d)
    (v : ∀ y : Hy (V 4), Mic p b.x y → ‖u y‖ ≲[sub] hh ^ d)
    (h : Bent γ p b X) (lower : 1 ≲[powb] ‖pair X u‖) :
    ∃ Y : Hy CFld, Bent γ p b Y ∧ 1 ≲[powb] ‖pair Y (Ch.slate c u)‖ := by
  obtain ⟨Y, g, w⟩ := E.adj h
    (lower.trans (.of_ev_eq (.of_forall (norm_pair_comm _ _)))) (priced_pair hu sd v)
  refine ⟨Y, g, w.trans (.of_ev_eq ?_)⟩
  filter_upwards [adjoint E.coeff (RateBent.of_bent g).disk hu] with _ eq
  rw [eq, norm_pair_comm]

omit [Scale] [Fact Scale.Ok] in
lemma sign_cd (c : Ch.Coeff) (γ : Bend) (b : Beam) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (packetSign c γ b) := by
  have g : ContDiff ℝ ∞ (grad (boxPhase γ b)) :=
    contDiff_pi.mpr fun i => (Bend.phase_smooth _ _).pd i (by simp)
  exact (dotProductB.contDiff.comp g).clm_apply
    ((mulVecB.contDiff.comp hc.fst).clm_apply g)

lemma elliptic_box
    (hc : Rate p b.x 0 c) (v : VelRate γ p b r)
    (sp : Std YY p) (sr : Std YY r)
    (sd : Std YY d) (se : Std YY e)
    (gap : Ev (r + p < d)) (margin : Ev (-d < e))
    (top : q ≐[sub] hh ^ (-d))
    (g : ∀ y : Hy (V 4), Mic p b.x y → Typed p e (fun z => packetSign c γ b z - q) y) :
    EllipticBox c γ p b := by
  refine ⟨hc, r, q, d, max (r + p) (-e), v, sd, by show_std [sr, sp, se],
    .of_forall (le_max_left _ _), ?_, top, ?_, ?_⟩
  · exact (gap.and margin).mono fun j => max_lt j.1 (neg_lt.mp j.2)
  · exact hc.cd.mono fun h => (sign_cd _ _ _ h).sub contDiff_const
  · exact fun _ m => (g _ m).mono (.of_forall le_rfl)
      (.of_forall (by intro; exact neg_le.mp (le_max_right _ _)))

omit [Fact Scale.Ok]

omit [Scale] in
lemma thin_pos : Ev (0 < thinWidth) := by upar

omit [Scale] in
lemma lim_zero : Lim ‖(0 : Bend)‖ := by
  simp only [norm_zero]
  exact Budget.Bound.zero

section
variable [Clock] [Drum] [ClockOK] [DrumOK] [CbLow] {n : Hy Fld}

lemma lc_rate (hn : ValidN n) (hx : InCh x) (hp : Ev (b0 ≤ p)) :
    Rate p x 0 (lc n) :=
  letI := hx.ok.fact
  ⟨hn.ch_lc.1, fun _ m => ((hn.atZ (hx.mic m)).lc_typed).mono_p hp⟩

lemma elliptic_adapted (hn : ValidN n) (hx : InCh b.x)
    (fr : Freq b.k r) (hr : Ev (1/3 ≤ r)) (hr' : Ev (r ≤ 1)) (off : ¬ NearCone b) :
    EllipticBox (lc n) (bend b.x) (1/3) b := by
  have := hx.ok.fact
  obtain ⟨d, sd, gap, top⟩ := off_sym hx fr off
  exact elliptic_box (lc_rate hn hx (by upar))
    (.of_bound (bend_lim hx) fr.bound third_nn hr)
    (.const _) fr.std sd (e := 2/3 - 2*r) (by show_std [fr.std])
    gap ((gap.and hr').mono fun j => by linarith [j.1, j.2]) top
    (fun _ m => packet_error_adapted hn hx fr.bound m)

lemma elliptic_thin (hn : ValidN n) (hx : InCh b.x)
    (fr : Freq b.k r) (hr : Ev (thinWidth < r)) (off : ¬ Freq (sp b.k) r) :
    EllipticBox (lc n) 0 thinWidth b := by
  have := hx.ok.fact
  have top := temporal_sym hx fr ((thin_pos.and hr).mono fun j => j.1.trans j.2) off
  exact elliptic_box (lc_rate hn hx (by upar))
    (.of_bound lim_zero fr.bound (thin_pos.mono le_of_lt) (hr.mono le_of_lt))
    (.const _) fr.std (d := 2*r) (by show_std [fr.std]) (e := thinWidth/2 - 2*r)
    (by show_std [fr.std]) (hr.mono fun _ => by linarith)
    (thin_pos.mono fun _ => by linarith) top
    (fun _ m => packet_error_thin hn hx lim_zero fr.bound m)

end

variable [FocusTheory]

lemma thin_pair_freq (ok : Scale.Ok) (sp : Std YY p)
    (hu : MicTyped thinWidth p u b.x)
    (h : ThinTest b X) (lower : 1 ≲[powb] ‖pair X u‖) :
    ‖b.k‖ ≲[sub] hh ^ (-(max thinWidth p)) := by
  have := ok.fact
  obtain ⟨a, sa, v⟩ := cost_exists ok lower
  have f := strip_zero_iff.mp (found_bent h v)
  exact f.freq ok (.const _) (thin_pos.mono le_of_lt) sa sp hu

omit [Scale]

theorem makeThinAPI : ThinAPI where
  boxTest h := ⟨0, lim_zero, h⟩
  found_iff ok sa hu :=
    letI := ok.fact
    strip_zero_iff.symm.trans (found_bent_iff (.const _) (thin_pos.mono le_of_lt) sa
      ⟨fun _ m => (hu _ m).1, fun _ m => (hu _ m).2⟩)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeThinAPI

theorem makeNeumannAPI [Clock] [Drum] [ClockOK] [DrumOK] [CbLow] :
    NeumannAPI where
  spatial := by
    intro _ n b X u p r d hn hx fr h sp hr sd hu lower
    have := hx.ok.fact
    by_contra off
    have wr : Ev (thinWidth < r) := hr.mono fun j => j.1.trans_lt j.2
    obtain ⟨Y, g, w⟩ := (elliptic_thin hn hx fr wr off).output
      (fun _ m => (hu _ m).1) sd (fun _ m => (hu _ m).2.1) h lower
    have v := thin_pair_freq hx.ok sp ⟨d, sd, fun _ m => (hu _ m).2.2⟩ g w
    have t := (fr.same_norm hx.ok ((thin_pos.and wr).mono fun j => j.1.trans j.2)).2.trans v
    have le := (hx.ok.rpow_le_rpow (by show_std [fr.std]) (by show_std [sp])).mp t
    exact ev_not.mp (hr.mono fun j => by rw [max_eq_right j.1]; exact not_le.mpr (neg_lt_neg j.2))
      le

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeNeumannAPI

end

/-! ## Local alternative for wave transfers

At an elliptic endpoint we can apply the preceding descent, so
both ends must match, by ordinary packet orthogonality.
This is the first part of the packet geometry analysis, using
only the elementary energy bounds on the wave.
-/

open Param Ultra
open scoped ContDiff
open EAlg
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

variable [Scale] {p p' l r u u' d : Hy ℝ} {b b' : Hy Beam} {X Y : Hy CFld} {γ γ' : Hy Bend}

/-! ### Unequal widths -/

def unplane (b : Beam) (Y : CFld) : CFld :=
  fun y => Micro.cis (-(b.k ⬝ᵥ y)) • Y y

section
omit [Scale]

lemma unplane_eq (γ : Bend) (b : Beam) (Y : CFld) (y : V 4) :
    unplane b Y y = Micro.cis (shear γ b y) • strip γ b Y y := by
  rw [unplane, strip, smul_smul, ← Micro.cis_add]
  unfold shear
  rw [sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add]

lemma unplane_shift (b b' : Beam) (γ : Bend) (Y : CFld) (y : V 4) :
    Micro.cis (-((b'.k - b.k) ⬝ᵥ y)) •
      (Micro.cis (-shear γ b' y) • unplane b Y y) = strip γ b' Y y := by
  rw [unplane, strip, smul_smul, smul_smul, ← Micro.cis_add, ← Micro.cis_add,
    shear, sub_dotProduct]
  congr 2
  abel

end

section
variable [Fact Scale.Ok]

lemma unplane_rate (hg : Lim ‖γ‖) (fr : Freq b.k u) (h : Bent γ p b Y)
    (y : Hy (V 4)) :
    Typed (max p (u-p)) 0 (unplane b Y) y := by
  have s : MicSupp p b.x (unplane b Y) := fun _ n =>
    h.supp _ (n.mono fun g e => g (by beta_reduce at e ⊢; rw [unplane, e, smul_zero]))
  refine typed_all s (fun z m => ?_) y
  have j := ((RateBent.of_bent h).typed z m).mono_p
    (q := max p (u-p)) (.of_forall (le_max_left ..))
  exact (((shear_wave hg fr m).csmul j).congr_cost (.of_forall (zero_add _))).congr
    (.of_forall (.of_forall (unplane_eq _ _ _)))

lemma momentum_gap [FocusTheory] (hg : Lim ‖γ‖) (hg' : Lim ‖γ'‖)
    (fr : Freq b.k u) (fr' : Freq b'.k u')
    (h : Bent γ p b Y) (h' : Bent γ' p' b' X)
    (w : 1 ≲[powb] ‖pair X Y‖)
    (sp' : Std YY p') (hp' : Ev (0 ≤ p'))
    (sd : Std YY d)
    (le : Ev (max p (u-p) ≤ d)) (le' : Ev (max p' (u'-p') ≤ d)) :
    ‖b'.k - b.k‖ ≲[sub] hh ^ (-d) := by
  obtain ⟨a, sa, v⟩ := cost_exists Fact.out w
  have f : Found p' (fun y => Micro.cis (-shear γ' b' y) • unplane b Y y)
      b'.x (b'.k - b.k) a := by
    rw [demodulate]
    simpa only [unplane_shift] using found_bent h' v
  refine (f.freq Fact.out sp' hp' sa sd ⟨_, .const (0+0), fun y m =>
    ((cis_negative (shear_wave hg' fr' m)).mono_p le').csmul
      ((unplane_rate hg fr h y).mono_p le)⟩).trans (.of_ev_eq ?_)
  exact le'.mono fun j => by rw [max_eq_right ((le_max_left ..).trans j)]

omit [Fact Scale.Ok] in
lemma overlap (h : Bent γ p b Y) (h' : Bent γ' p' b' X)
    (w : 1 ≲[powb] ‖pair X Y‖) :
    ∃ y : Hy (V 4), Mic p b.x y ∧ Mic p' b'.x y := by
  by_contra! hn
  have j := pair_eq_of_eq (f := @Y) (g := 0) h'.supp (by
    intro y m'
    exact Classical.byContradiction fun nt => hn y (h.supp y (ev_not.mpr nt)) m')
  simp only [map_zero] at j
  have z : Ev (‖pair X Y‖ = 0) := j.mono fun e => by rw [e, norm_zero]
  exact (show ‖pair X Y‖ ≺[powb] 1 by ugrow [z]) w

end

variable [Clock]

structure Row (l r : Hy ℝ) (x : Hy (V 4)) : Prop where
  chamber : InCh x
  time : Ev (x 0 ∈ Set.Icc (l+1) (r-1))

structure Seat [Drum] (l r : Hy ℝ) (b : Hy Beam) (u p : Hy ℝ) (γ : Hy Bend) :
    Prop extends Row l r b.x where
  freq : Freq b.k u
  upper : Ev (u ≤ 1)
  mode : (Ev (u ≤ 0.40) ∧ @p = (fun [UIdx] => thinWidth) ∧ @γ = (fun [UIdx] => 0)) ∨
    (Ev (0.40 ≤ u) ∧ @p = (fun [UIdx] => 1/3) ∧ @γ = (fun [UIdx] => bend b.x))

/-- Same-site (diagonal) transfer. -/
structure Touch [Drum] (b b' : Hy Beam) (u u' : Hy ℝ) : Prop where
  freq : Ev (u = u')
  mic : Mic thinWidth b.x b'.x
  diff : ‖b'.k - b.k‖ ≲[sub] hh ^ (-(u' - thinWidth))
  close : Ev (0.40 < u') → BeamClose b b'

section
variable [Drum]

lemma seated (h : WTest l r b u X) :
    ∃ (p : Hy ℝ) (γ : Hy Bend), Seat l r b u p γ ∧ Bent γ p b X := by
  have row : Row l r b.x := ⟨h.center, h.time⟩
  rcases h.packet with ⟨le, g⟩ | ⟨le, g⟩
  · exact ⟨thinWidth, 0, ⟨row, h.freq, h.range.right, .inl ⟨le, rfl, rfl⟩⟩, g⟩
  · exact ⟨1/3, bend b.x, ⟨row, h.freq, h.range.right, .inr ⟨le, rfl, rfl⟩⟩, g⟩

namespace Seat

variable (s : Seat l r b u @p @γ)
include s

lemma std : Std YY p := by
  rcases s.mode with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact .const _

lemma lower : Ev (thinWidth ≤ p) := by
  rcases s.mode with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> upar

lemma pos : Ev (0 < p) :=
  (thin_pos.and s.lower).mono fun j => j.1.trans_le j.2

lemma third : Ev (p ≤ 1/3) := by
  rcases s.mode with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> upar

lemma width : Ev (p ≤ max u (Param.b / 4) - thinWidth) := by
  rcases s.mode with ⟨_, rfl, _⟩ | ⟨le, rfl, _⟩
  · exact .of_forall (by
      intro
      rw [le_sub_iff_add_le]
      exact le_max_of_le_right (by norm_num [thinWidth, Param.b]))
  · filter_upwards [le] with _ j
    rw [le_sub_iff_add_le]
    exact le_max_of_le_left (le_trans (by norm_num [thinWidth, Param.b]) j)

lemma spread (hu : Ev (u ≤ d)) (high : Ev (Param.b / 4 ≤ d)) :
    Ev (max p (u-p) ≤ d - thinWidth) := by
  filter_upwards [s.width, s.lower, hu, high] with _ j k v w
  exact max_le (j.trans (sub_le_sub_right (max_le v w) _)) (sub_le_sub v k)

lemma narrow (hu : Ev (0.40 < u)) (h : Bent γ p b X) : NarrowTest b X := by
  rcases s.mode with ⟨le, _, _⟩ | ⟨_, rfl, rfl⟩
  · exact (ev_not.mp (hu.mono not_le.mpr) le).elim
  · exact h

lemma bound : b.freq ≲[sub] hh⁻¹ := by
  have j := s.freq.bound.trans (s.chamber.ok.rpow_le (s.upper.mono neg_le_neg))
  exact j.trans (by ugrow [s.chamber.ok.pos])

lemma lim [ClockOK] [DrumOK] [CbLow] : Lim ‖γ‖ := by
  rcases s.mode with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact lim_zero
  · exact bend_lim s.chamber

end Seat

omit [Clock] [Drum] in
lemma gap_match_le (ok : Scale.Ok)
    (fr : Freq b.k u) (fr' : Freq b'.k u') (le : Ev (u' ≤ u))
    (h : ‖b'.k - b.k‖ ≲[sub] hh ^ (-(max u u' - thinWidth))) :
    Ev (u = u') :=
  (fr.perturb_of_bound ok (by show_std [fr.std, fr'.std])
    ((le.and thin_pos).mono fun j => by rw [max_eq_left j.1]; exact sub_lt_self _ j.2) h).unique ok fr'

omit [Clock] [Drum] in
lemma gap_match (ok : Scale.Ok)
    (fr : Freq b.k u) (fr' : Freq b'.k u')
    (h : ‖b'.k - b.k‖ ≲[sub] hh ^ (-(max u u' - thinWidth))) :
    Ev (u = u') := by
  rcases ev_or.mp (.of_forall (le_total u' u)) with j | j
  · exact gap_match_le ok fr fr' j h
  · exact (gap_match_le ok fr' fr j (by simpa only [max_comm, norm_sub_rev] using h)).mono Eq.symm

lemma touch_direct [ClockOK] [DrumOK] [CbLow] [FocusTheory]
    (s : Seat l r b u p γ) (s' : Seat l r b' u' p' γ')
    (h : Bent γ p b Y) (h' : Bent γ' p' b' X)
    (high : Ev (Param.b / 4 ≤ u'))
    (w : 1 ≲[powb] ‖pair X Y‖) :
    Touch b b' u u' := by
  have := s.chamber.ok.fact
  have big : Ev (Param.b / 4 ≤ max u u') := high.mono le_max_of_le_right
  have g := momentum_gap s.lim s'.lim s.freq s'.freq h h' w s'.std (s'.pos.mono le_of_lt)
    (by show_std [s.freq.std, s'.freq.std])
    (s.spread (.of_forall (le_max_left ..)) big) (s'.spread (.of_forall (le_max_right ..)) big)
  have e := gap_match s.chamber.ok s.freq s'.freq g
  obtain ⟨_, m, m'⟩ := overlap h h' w
  refine ⟨e, (m.mono s.lower).trans (m'.symm.mono s'.lower),
    g.trans (.of_ev_eq (e.mono fun j => by rw [j, max_self])), fun hu => ?_⟩
  exact pair_close s.chamber s.bound (s.narrow ((e.and hu).mono fun j => j.1.symm ▸ j.2) h)
    (s'.narrow hu h') (w.trans (.of_ev_eq (.of_forall (norm_pair_comm ..))))

end

/-! ### Energy prices -/

open Ch
variable {x y : Hy (V 4)} {n : Hy Fld}

lemma Row.open_mic (h : Row l r x) (m : Mic p x y) :
    Ev (l < y 0 ∧ y 0 < r) := by
  have j : Ev (‖y 0 - x 0‖ < 1) := by ugrow [m.time.1]
  filter_upwards [h.time, j] with _ t z
  rw [Real.norm_eq_abs, abs_lt] at z
  constructor <;> linarith only [t.1, t.2, z.1, z.2]

lemma Row.inHall [ClockOK] (h : Row l r x) (m : Mic p x y) :
    InHall l r y :=
  ⟨(h.chamber.mic m).2, .of_mem ((h.open_mic m).mono fun j => ⟨j.1.le, j.2.le⟩)⟩

lemma Row.halo (h : Row l r x) : Halo l r (x 0) :=
  .of_mem ((h.open_mic (p := 0) (.refl _)).mono fun j => ⟨j.1.le, j.2.le⟩)

lemma Row.src (h : Row l r x) (g : Disk p x X) : Src l r X := by
  intro z _
  refine ev_and.mpr ⟨g.cd.mono (fun c => c.contDiffAt), ev_imp.mpr fun le => ?_⟩
  exact g.off (fun m => ev_not.mp ((h.open_mic m).mono fun j => not_le.mpr j.1) le)

lemma Row.pair_congr [ClockOK] {f g : Hy CFld} (h : Row l r x) (supp : MicSupp p x X)
    (j : ∀ y : Hy (V 4), InHall l r y → Ev (f y = g y)) :
    Ev (pair X f = pair X g) :=
  pair_eq_of_eq supp fun _ m => j _ (h.inHall m)

variable {s t a a' : Hy ℝ}

omit [Clock] in
lemma exp_log_moderate (ok : Scale.Ok) (h : t ≲[Budget.level YY] L) :
    Real.exp t ≲[powb] 1 := by
  obtain ⟨c, sc, _, j⟩ := Budget.bound_level_iff.mp h
  refine ok.powb_iff.mpr ⟨-c, sc.map (-·), ?_⟩
  filter_upwards [ok.pos, ok.L_pos, j] with _ pos lp e
  rw [abs_of_pos lp, L, Real.log_inv] at e
  rw [abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos pos, Real.exp_le_exp,
    mul_neg, mul_comm, ← mul_neg]
  exact (le_abs_self _).trans e

omit [Clock] in
lemma exp_log_substantial (ok : Scale.Ok) (h : t ≲[Budget.level YY] L) :
    Real.exp t ≐[powb] 1 := by
  have v := exp_log_moderate ok (t := -t) (by ugrow [h])
  simp only [Real.exp_neg] at v
  have p : Ev (0 < Real.exp t) := .of_forall (Real.exp_pos _)
  exact ⟨exp_log_moderate ok h, by ugrow [v, p]⟩

variable [Green] [Volume] [Act2]

def factor : Hy (ℝ → ℝ → ℝ) := fun l t => Real.exp (-gain * (t-l))

structure Amount (l t a : Hy ℝ) : Prop where
  std : Std YY a
  same : factor l t ≐[sub] hh ^ a

lemma amount (ok : Scale.Ok) (h : NearTime l t) : ∃ a : Hy ℝ, Amount l t a := by
  unfold NearTime at h
  have v : factor l t ≐[powb] 1 :=
    exp_log_substantial ok (by ugrow [h, gain_std.level_bound])
  obtain ⟨a, sa, j⟩ := ok.exists_exponent v
  exact ⟨a, sa, j⟩

lemma Row.amount (h : Row l r x) (w : Showing n l r) :
    ∃ a : Hy ℝ, Amount l (x 0) a :=
  Packet.amount w.ok (w.near h.halo)

omit [Act2] [Green] [Clock] [Scale] in
lemma factor_pos (l t : Hy ℝ) : Ev (0 < factor l t) :=
  .of_forall (Real.exp_pos _)

lemma factor_bound (h : Ev (t ≤ s + 1)) :
    factor l s ≲[sub] factor l t := by
  have j : Ev (factor l s ≤ Real.exp gain * factor l t) := by
    filter_upwards [h, gain_ge] with _ le pos
    rw [factor, factor, ← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ gain from by linarith only [pos])]
  ugrow [j, factor_pos l s, (gain_std.map Real.exp).level_bound.mono level_le_sub]

lemma Amount.le (ht : Amount l t a) (hs : Amount l s a')
    (ok : Scale.Ok) (h : Ev (t ≤ s + 1)) :
    Ev (a ≤ a') :=
  (ok.rpow_le_rpow hs.std ht.std).mp
    (hs.same.2.trans ((factor_bound h).trans ht.same.1))

lemma Amount.mic (ht : Amount l t a) (m : Mic p t s) : Amount l s a := by
  have j : Ev (‖s - t‖ < 1) := by ugrow [m.1]
  simp only [Real.norm_eq_abs, abs_lt] at j
  refine ⟨ht.std, (factor_bound ?_).trans ht.same.1, ht.same.2.trans (factor_bound ?_)⟩ <;>
    exact j.mono fun _ => by linarith

omit [Clock] [Green] [Act2] in
lemma Amount.value (h : Amount l (x 0) a) {f : Hy CFld} (ok : Scale.Ok)
    (v : Weighted l r d f) (hx : InHall l r x) :
    ‖f x‖ ≲[sub] hh ^ (d - a) := by
  have j : factor l (x 0) * ‖f x‖ ≲[sub] hh ^ d := v hx
  ugrow [j, h.same, ok.pos]

lemma bent_weighted (h : Bent γ p b Y) (cost : Amount l b.time a) :
    Weighted l r a Y := by
  intro z _
  by_cases m : Mic p b.x z
  · simpa only [factor, mul_one] using (cost.mic m.time).same.1.mul (h.value z)
  · exact .trans (.of_ev_eq (((RateBent.of_bent h).disk.off m).mono
      (fun e => by simp only [e, norm_zero, mul_zero]))) .zero

variable [Drum] [ClockOK] [DrumOK] [CbLow]

namespace Seat

omit [ClockOK] [DrumOK] [CbLow] [Green] [Volume] [Act2] in
lemma src (s : Seat l r b u p γ) (h : Bent γ p b Y) : Src l r Y :=
  s.toRow.src (RateBent.of_bent h).disk

omit [Green] [Volume] [Act2] in
lemma cost (s : Seat l r b u p γ) (h : Bent γ p b Y) : Cost l r 1 0 Y :=
  letI := s.chamber.ok.fact
  fun y _ => (h.typed s.lim (s.pos.mono le_of_lt) s.freq y).mono_p
    ((s.third.and s.upper).mono fun j => max_le (j.1.trans (by norm_num)) j.2)

lemma weighted (s : Seat l r b u p γ) (h : Bent γ p b Y)
    (window : Showing n l r) (price : Amount l b.time a) :
    Weighted l r (a - 10) (w n l Y) :=
  weighted_w window (s.src h) (s.cost h) (.const _) (by upar) (.const _) price.std
    (bent_weighted h price)

end Seat

variable [Act1]

section
variable (window : Showing n l r) (row : Seat l r b u p γ) (row' : Seat l r b' u' p' γ')
  (h : Bent γ p b Y) (h' : Bent γ' p' b' X)
include window row row' h

omit [Volume] [Act2] [DrumOK] [CbLow] in
lemma Seat.shiny_w : Shiny p' b'.x (w n l Y) :=
  fun _ m => (src_w window (row.src h) (row'.inHall m)).left

omit [Act1] in
lemma Seat.value_w (src : Amount l b.time a) (tgt : Amount l b'.time a')
    (y : Hy (V 4)) (m : Mic p' b'.x y) :
    ‖w n l Y y‖ ≲[sub] hh ^ (a - 10 - a') :=
  (tgt.mic m.time).value window.ok (row.weighted h window src) (row'.inHall m)

include h'

lemma Seat.price (src : Amount l b.time a) (tgt : Amount l b'.time a') :
    ‖pair X (w n l Y)‖ ≲[sub] hh ^ (a - 10 - a') :=
  letI := window.ok.fact
  pair_bound h' (row.shiny_w window row' h).cont (row.value_w window row' h src tgt)

lemma descend_output (E : EllipticBox (lc n) γ' p' b')
    (lower : 1 ≲[powb] ‖pair X (w n l Y)‖) :
    ∃ Z : Hy CFld, Bent γ' p' b' Z ∧ 1 ≲[powb] ‖pair Z Y‖ := by
  have := window.ok.fact
  obtain ⟨_, src⟩ := row.amount window
  obtain ⟨_, tgt⟩ := row'.amount window
  obtain ⟨Z, j, v⟩ := E.output (row.shiny_w window row' h)
    (by show_std [src.std, tgt.std]) (row.value_w window row' h src tgt) h' lower
  refine ⟨Z, j, v.trans (.of_ev_eq ?_)⟩
  exact (row'.pair_congr j.supp (fun _ => linWave_w window (row.src h))).mono (congrArg norm)

lemma descend_input (E : EllipticBox (lc n) γ p b)
    (lower : 1 ≲[powb] ‖pair X (w n l Y)‖) :
    ∃ Z : Hy CFld, Bent γ p b Z ∧ 1 ≲[powb] ‖pair X Z‖ := by
  have := window.ok.fact
  obtain ⟨d, src⟩ := row.amount window
  obtain ⟨e, tgt⟩ := row'.amount window
  have upper : PricedOn γ p b ((pair X).comp (w n l)) :=
    ⟨d - 10 - e, by show_std [src.std, tgt.std], fun _ j => row.price window row' j h' src tgt⟩
  obtain ⟨Z, j, v⟩ := E.input (φ := (pair X).comp (w n l)) h lower upper
  refine ⟨Z, j, v.trans (.of_ev_eq ?_)⟩
  exact (row'.pair_congr h'.supp (fun _ => w_linWave window (row.src j))).mono (congrArg norm)

variable [FocusTheory]

lemma touch_elliptic (high : Ev (Param.b / 4 ≤ u'))
    (lower : 1 ≲[powb] ‖pair X (w n l Y)‖)
    (ell : EllipticBox (lc n) γ p b ∨ EllipticBox (lc n) γ' p' b') :
    Touch b b' u u' := by
  rcases ell with E | E
  · obtain ⟨_, g, v⟩ := descend_input window row row' h h' E lower
    exact touch_direct row row' g h' high v
  · obtain ⟨_, g, v⟩ := descend_output window row row' h h' E lower
    exact touch_direct row row' h g high v

end

omit [Green] [Act1] [Volume] [Act2] in
lemma Seat.visible (s : Seat l r b u @p @γ) (hn : ValidN n)
    (dark : ¬ EllipticBox (lc n) γ p b) :
    (Ev (Param.b / 4 ≤ u) → Freq (sp b.k) u) ∧
    (Ev (0.40 < u) → NearCone b) := by
  rcases s.mode with ⟨le, rfl, rfl⟩ | ⟨le, rfl, rfl⟩
  · have j : Ev (thinWidth < Param.b / 4) := by upar
    exact ⟨fun high => Classical.byContradiction fun h => dark
      (elliptic_thin hn s.chamber s.freq ((j.and high).mono fun v => v.1.trans_le v.2) h),
      fun lt => (ev_not.mp (lt.mono not_le.mpr) le).elim⟩
  · have hr : Ev (1/3 < u) := le.mono fun j => lt_of_lt_of_le (by norm_num) j
    have cone : NearCone b := Classical.byContradiction fun h => dark
      (elliptic_adapted hn s.chamber s.freq (hr.mono le_of_lt) s.upper h)
    exact ⟨fun _ => near_spatial s.chamber s.freq hr cone, fun _ => cone⟩

/-- Off diagonal: full-sized output spatial momentum.
At either high-frequency endpoint, also close to characteristic. -/
structure Lit (b b' : Hy Beam) (u u' : Hy ℝ) : Prop where
  spatial : Freq (sp b'.k) u'
  cone : Ev (0.40 < u) → NearCone b
  cone' : Ev (0.40 < u') → NearCone b'

lemma touch_or_lit [FocusTheory]
    (pairing : WPair n l r b b' u u' Y X) (lower : 1 ≲[powb] ‖pair X (w n l Y)‖) :
    Touch b b' u u' ∨ Lit b b' u u' := by
  obtain ⟨p, γ, row, h⟩ := seated pairing.src
  obtain ⟨p', γ', row', h'⟩ := seated pairing.tgt
  by_cases ell : EllipticBox (lc n) γ p b ∨ EllipticBox (lc n) γ' p' b'
  · exact .inl (touch_elliptic pairing.window row row' h h' pairing.high lower ell)
  · have v := row.visible pairing.window.valid (mt Or.inl ell)
    have v' := row'.visible pairing.window.valid (mt Or.inr ell)
    exact .inr ⟨v'.1 pairing.high, v.2, v'.2⟩

lemma short_price (pairing : WPair n l r b b' u u' Y X)
    (short_time : Ev (b'.time ≤ b.time + 1)) :
    ‖pair X (w n l Y)‖ ≲[sub] hh ^ (-(10:ℝ)) := by
  obtain ⟨_, _, row, h⟩ := seated pairing.src
  obtain ⟨_, _, row', h'⟩ := seated pairing.tgt
  obtain ⟨_, src⟩ := row.amount pairing.window
  obtain ⟨_, tgt⟩ := row'.amount pairing.window
  have j := tgt.le src pairing.window.ok short_time
  exact (row.price pairing.window row' h h' src tgt).trans
    (pairing.window.ok.rpow_le (j.mono fun _ => by linarith))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet
