module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WP.EvolveStep
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Tame estimate for linear slab evolution

The panel on a slowly varying background, with errors.
We charge for derivatives at a fixed scale. Gate coefficients
obey this scale without losses; the Maxwell coefficient gains
an extra derivative. Use large exponential weight to control
the state by the errors, then Sobolev embedding.

This supports the retarded soft solver at a low derivative rate;
cf. ADS atube, slow (soft) mapping.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WP

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open scoped DecArith FilterAll RealArith Ultra.Grow
open Panel Soft Maxwell

variable [Setup]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Ply

/-! ## Background coefficients -/

abbrev here : Hy UIdx := inferInstance

def rate (p : ℝ) (n : ℕ) : Hy ℝ := w ^ (-p * n)

variable {p : ℝ} {k : ℕ}

omit [Setup] in
lemma rate_pos (hp : q ≤ p) : 0 < p :=
  (show 0 < q by unfold q; darith).trans_le hp

lemma rate_zero (p : ℝ) : @rate _ p 0 = (fun [UIdx] => (1:ℝ)) := by
  funext i; simp [rate]

lemma rate_mono (hp : q ≤ p) {i j : ℕ} (h : i ≤ j) : rate p i ≲ rate p j :=
  Bound.of_le (.of_forall (wppos _).le)
    (.of_forall (wple (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr h)
      (neg_nonpos.mpr (rate_pos hp).le))))

lemma rate_mul (p : ℝ) (i j : ℕ) : rate p i * rate p j ≲ rate p (i+j) := by
  simp only [rate,Nat.cast_add,mul_add,wp_add]
  exact .rfl

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : HF E}

-- With a reserve of d derivatives

abbrev Reg (p : ℝ) (d k : ℕ) :=
  jets k fun i => U here (rate p (i-d))

lemma reg_post (hp : q ≤ p) {d : ℕ} (hf : (Reg p d k).fits f)
    {φ : E → F} (hc : ContDiff ℝ ∞ φ) :
    (Reg p d k).fits (φ ∘ f) := by
  refine pdsPost_mem (fun _ _ _ =>
    U_mul ((rate_mul ..).trans (rate_mono hp (by omega)))) ?_ hf hc
  intro G _ _ _ g hg
  have h := hf.self
  rw [Nat.zero_sub,rate_zero] at h ⊢
  exact U_post hg h

section
variable [Ready] [Pick]

lemma fine_ref : Ev (Fine refSol) :=
  filter_all _ => (¡loaded).refFine

lemma reg_ref (hp : q ≤ p) (k : ℕ) : (Reg p 1 k).fits refSol := by
  have hl : q₀ ≤ p := le_trans (by unfold q₀ q; darith) hp
  refine ⟨fine_ref, fun l _ =>
    ⟨filter_all _ => (¡fine_ref).pds l,
      fun x hx => (given.refTame l x hx).trans ?_⟩⟩
  refine Bound.trans (Bound.of_le (.of_forall (wppos _).le)
    (.of_forall (wple (mul_le_mul_of_nonneg_right (neg_le_neg hl) (Nat.cast_nonneg _)))))
    (rate_mono hp (by omega))

lemma reg_prim (hp : q ≤ p) (k : ℕ) : (Reg p 0 k).fits (primer refSol) :=
  have h0 := jets_to le_rfl (fun i _ => U_mono
    (rate_mono hp (show i-1 ≤ i by omega))) (reg_ref hp k)
  have h1 : (Reg p 0 k).fits (parts refSol) :=
    .pi (fun i => (reg_ref hp (k+1)).diff [i] le_rfl)
  have h := h0.pair h1; h

lemma reg_frame (hp : q ≤ p) (k : ℕ) : (Reg p 1 k).fits frame :=
  have h := (reg_ref hp k).map Rules.linear.Split.cof; h

lemma coeff_frame (hp : q ≤ p) : Coeff here frame := by
  have h := reg_frame hp 1
  refine ⟨h.fine, filter_all _ => fun _ hx => (¡sound).mem hx, fun i => ?_⟩
  rw [← rate_zero p]
  exact h.est [i] le_rfl

end

/-! ## Rated weighted classes -/

abbrev Cost (p : ℝ) (k : ℕ) (Λ A : Hy ℝ) : Ply :=
  Ws here Λ k fun i => rate p i * A

variable {Λ A B : Hy ℝ}

lemma cost_mono (h : A ≲ B) : (Cost p k Λ A).To (Cost p k Λ B) :=
  Ws_mono le_rfl fun _ _ => Bound.mul (.refl _) h

lemma cost_mul : (Reg p 0 k).MulTo (Cost p k Λ A) (Cost p k Λ A) :=
  Ws_U_mul fun i j _ => by
    simp only [Nat.sub_zero,← mul_assoc]
    exact (rate_mul ..).mul (.refl _)

lemma cost_send (K : Wavelet E F) (hl : Large here Λ)
    (hq : Ev (Quiet f)) (hf : (Cost p k Λ A).fits f) :
    (Cost p k Λ (A/Λ)).fits (K.send f) :=
  Ws_mono le_rfl (fun _ _ => by ugrow [hl.pos]) (Ws_send_adv K hl.nn hq hf)

variable {s : HF State} {e : HF Error}

section
open Size.Extensions
variable [Ready] [Pick]

lemma circuit_quiet (hs : Ev (Quiet s)) {f : Action E} (hw : Wired (@f)) :
    Ev (Quiet (f 0 refSol 0 s)) :=
  filter_all _ => hw.quiet 0 ¡fine_ref .zero ¡hs

lemma cost_gate (hp : q ≤ p) {B : Prim × E → F} (hc : ContDiff ℝ ∞ B)
    (hm : ∀ z, IsLinearMap ℝ (fun x => B (z,x))) (hf : (Cost p k Λ A).fits f) :
    (Cost p k Λ A).fits (fun x => B (primer refSol x, f x)) := by
  have hd : ContDiff ℝ ∞ (fun z => (hm z).tubeCL) :=
    contDiff_clm_apply_iff.mpr fun _ => hc.comp (contDiff_id.prodMk contDiff_const)
  have h := cost_mul bi_eval (reg_post hp (reg_prim hp k) hd) hf
  exact h

lemma cost_action [SlabAPI] (hp : q ≤ p) (hl : Large here Λ)
    (hs : Ev (Quiet s)) (hv : (Cost p k Λ A).fits s)
    {f : Action E} (hw : Wired (@f)) :
    (Cost p k Λ A).fits (f 0 refSol 0 s) := by
  induction hw with
  | input => exact Ply.fits.zero.pair hv
  | pair _ _ a b => exact a.pair b
  | gate B hc _ hm _ a => exact without_expected_type cost_gate hp (gate_cd 0 hc) hm a
  | wave K h a => exact Ws_parts K hl.span hl.nn (circuit_quiet hs h) a
  | groutDiv h a => exact Ws_div grout hl.span hl.nn (circuit_quiet hs h) a

lemma cost_max [MaxwellAPI] [MaxAPI] (hp : q ≤ p) (hl : Large here Λ)
    {a : HF Pot} (ha : Ev (Quiet a)) (hv : (Cost p k Λ A).fits a)
    (hout : (Cost p k Λ A).fits (out frame a)) (hg : Ev (slab.EqOn (gauge a) 0)) :
    (Cost p k Λ (A/Λ)).fits a := by
  refine Ws_mono le_rfl (fun _ _ => by ugrow [])
    (Ws_max hl (coeff_frame hp) ha hout
      (Ws_congr hl.span .zero (filter_all _ => fine_gauge ¡hv.fine)
        (filter_all _ => (¡hg).symm)) ?_)
  intro j l h hj
  have hc := reg_post hp (reg_frame hp k) cd_gamma
  refine W_mul ?_ bi_eval (hc.est j (by omega)) (edge_est hv l (by omega))
  simp only [← mul_assoc]
  refine Bound.mul ((rate_mul ..).trans (rate_mono hp (by omega))) (.refl _)

end

/-! ## Gain at a large weight -/

def lowerError (e : Error) : Rows := (e.1,e.2.1)
def currentError (e : Error) : MaxA := e.2.2

omit [Setup] in
lemma lower_lin : IsLinearMap ℝ lowerError := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

omit [Setup] in
lemma current_lin : IsLinearMap ℝ currentError := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

lemma fault_eq [MaxwellAPI] [UIdx] [Load] {s : Fld State} {e : Fld Error}
    (h : Sound) (hs : Fault s e) :
    slab.EqOn (stream.send (supply 0 refSol 0 s) + lowerError ∘ e) (rows ∘ s) ∧
    slab.EqOn (driveA 0 refSol 0 s + currentError ∘ e) (out frame (pot ∘ s)) := by
  constructor
  · intro x hx
    rw [Pi.add_apply,stream_send h.refFine .zero hs.quiet]
    exact congrArg lowerError (hs.eqn hx).symm
  · exact ((out_law (fun _ hx => h.mem hx)).mp
      (fun _ hx => congrArg currentError (hs.eqn hx))).symm

lemma cost_gain [Ready] [Pick] [SlabAPI] [MaxwellAPI] [MaxAPI]
    (hp : q ≤ p) (hl : Large here Λ) (hs : Ev (Fault s e))
    (hv : (Cost p k Λ A).fits s) (he : (Cost p k Λ (A/Λ)).fits e) :
    (Cost p k Λ (A/Λ)).fits s := by
  have hq : Ev (Quiet s) := filter_all _ => (¡hs).quiet
  apply fits_state
  · exact Ws_congr hl.span
      ((cost_send stream hl (circuit_quiet hq wired_supply)
        (cost_action hp hl hq hv wired_supply)).add (he.map lower_lin))
      (hv.map rows_lin).fine (filter_all _ => (fault_eq ¡sound ¡hs).1)
  · exact cost_max hp hl (filter_all _ => without_expected_type (¡hq).map pot_lin) (hv.map pot_lin)
      (Ws_congr hl.span
        ((cost_action hp hl hq hv wiredA).add
          (cost_mono (by ugrow [hl.big]) (he.map current_lin)))
        (filter_all _ => fine_out ¡(coeff_frame hp).fine ¡(hv.map pot_lin).fine)
        (filter_all _ => (fault_eq ¡sound ¡hs).2))
      (filter_all _ => (¡hs).gauge)

/-! ## Measuring and normalizing -/

def measureCost [UIdx] (p : ℝ) (k : ℕ) (Λ : ℝ) (f : Fld E) : ℝ :=
  ∑ l ∈ words k, mass Λ (pds l f) / rate p l.length

lemma cost_iff :
    (Cost p k Λ A).fits f ↔ Ev (Fine f) ∧ measureCost p k Λ f ≲ A := by
  have rp (l : Word) : Ev (0 < rate p l.length) := .of_forall (wppos _)
  constructor
  · intro h
    refine ⟨h.fine,Bound.sum fun l hl => ?_⟩
    have h : mass Λ (pds l f) ≲ rate p l.length * A :=
      (h.est l (mem_words.mp hl)).est
    ugrow [h, rp l]
  · rintro ⟨hf,h⟩
    refine ⟨hf,fun l hl => ⟨filter_all _ => (¡hf).pds l, ?_⟩⟩
    have hh : mass Λ (pds l f) / rate p l.length ≲ A := by
      refine (Bound.of_le (.of_forall (div_nonneg mass_nonneg (wppos _).le)) ?_).trans h
      exact .of_forall (Finset.single_le_sum
        (f := fun l => mass Λ (pds l f) / rate p l.length)
        (fun _ _ => div_nonneg mass_nonneg (wppos _).le) (mem_words.mpr hl))
    change mass Λ (pds l f) ≲ _
    ugrow [hh, rp l]

lemma cost_of_fixed (h : Ev Span) {t : ℝ} (ht : 0 ≤ t)
    (hf : (Cost p k t A).fits f) : (Cost p k 0 A).fits f :=
  ⟨hf.fine, fun l hl => ⟨(hf.est l hl).fine,
    (le_bound (c := Real.exp t) posMass
      (filter_all _ => localMass.exp ¡h (¡(hf.est l hl).fine).cont ht)).trans
        (hf.est l hl).est⟩⟩

lemma cost_fault [Ready] [Pick] [SlabAPI] [MaxwellAPI] [MaxAPI]
    (hp : q ≤ p) (hs : Ev (Fault s e))
    (he : (Cost p k 0 A).fits e) :
    (Cost p k 0 A).fits s := by
  have hf : Ev (Fine s) := filter_all _ => (¡hs).quiet.toFine
  by_contra bad
  have large (t : ℝ) (ht : 0 ≤ t) : A ≺ measureCost p k t s :=
    fun hb => bad (cost_of_fixed span ht (cost_iff.mpr ⟨hf,hb⟩))
  obtain ⟨Λ,h,he'⟩ := slow (J := here) span
    (fun t => |t * A| < |measureCost p k t s|) (fun t ht =>
      (show t * A ≺ measureCost p k t s by ugrow [large t ht]).lt)
  let X : Hy ℝ := measureCost p k Λ s
  have hx : Ev (0 < |X|) := filter_all _ => lt_of_le_of_lt (abs_nonneg _) ¡he'
  have ha : Λ * A ≲ X := ⟨1,one_pos, filter_all _ => by rw [one_mul]; exact (¡he').le⟩
  have hv : (Cost p k Λ X).fits s := cost_iff.mpr ⟨hf,.rfl⟩
  have hg : (Cost p k Λ (X/Λ)).fits e :=
    cost_mono (by ugrow [ha,h.pos]) (jets_to le_rfl (fun _ _ => W_anti h.nn) he)
  have gain : X ≲ X / Λ := (cost_iff.mp (cost_gain hp h hs hv hg)).2
  exact h.big (by ugrow [hx,gain,h.big])

/-! ## Returning to pointwise bounds -/

lemma rate_wp [UIdx] (p : ℝ) (n : ℕ) (u : ℝ) :
    rate p n * w^u = w ^ (u - p*n) := by
  rw [sub_eq_add_neg,wp_add,← neg_mul,mul_comm]; rfl

variable [Ready] {v : ℝ}

lemma cost_of_spot (hf : Spot slab p v f) {u : ℝ} (hu : u < v) (k : ℕ) :
    (Cost p k 0 (w ^ u)).fits f :=
  ⟨hf.fine, fun l _ => W_of_U span (.of_forall le_rfl)
    ⟨filter_all _ => (¡hf.fine).pds l, fun x hx => by
      simp only [rate_wp]
      exact Bound.of_le (.of_forall (norm_nonneg _))
        ((hf.est l x hx).test (by rarith [hu]))⟩⟩

lemma spot_of_cost (hp : q ≤ p) (hf : ∀ k, (Cost p k 0 (w ^ v)).fits f) :
    Spot slab p (v-3*p) f := by
  refine ⟨(hf 0).fine,fun l x hx => ?_⟩
  have hd : (Wk here 0 3 (rate p (3+l.length) * w ^ v)).fits (pds l f) :=
    Ws_mono le_rfl (fun _ hi =>
      (rate_mono hp (Nat.add_le_add_right hi _)).mul (.refl _)) ((hf _).diff l le_rfl)
  have h := (Wk_embed span le_rfl hd).atPt x hx
  simp only [rate_wp,Nat.cast_add,Nat.cast_ofNat] at h
  rw [show v-3*p-p*l.length = v-p*(3+l.length) by ring]
  exact loss.of_bound h

omit [Setup] [Ready] in
theorem linearProvider [SlabAPI] [MaxwellAPI] [MaxAPI] [Seeley.Theory] :
    LinearAPI where
  solve := solve
  tame := by
    intro _ _ _ s e hs _ p v hp hb
    have h := rate_pos hp
    exact (spot_of_cost hp (fun k => cost_fault hp hs
      (cost_of_spot hb (show v-p < v by rarith [h]) k))).mono (by rarith [h])

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.WP.linearProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WP
