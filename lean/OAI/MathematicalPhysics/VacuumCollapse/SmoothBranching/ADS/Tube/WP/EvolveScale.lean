module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.EvolveMaxProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WP.EvolveCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Estimates for the stability argument

Weighted L² derivatives, algebra properties, smoothing and Maxwell.

We prove certain slab estimates (for deterministic Picard iteration)
by contradiction, and other estimates natively in asymptotic notation
(for scale-costed dust). Here we provide tools for both tasks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WP

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open Size.Extensions
open scoped FilterAll PolyFamily Ultra.Grow

/-- Slabs are defined relative to the Setup, and vary with the filter index.
Here we'll want a *fixed* slab too. Thus fix a sequence of slab indices,
and make this argument explicit where needed. -/
abbrev atJ {α : Sort*} (j : UIdx) (a : [UIdx] → α) := @a j

variable [Setup] {J : Hy UIdx} {Λ Γ A B C : Hy ℝ} {k : ℕ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {f g : HF E}

structure LTwoOnSlab (J : Hy UIdx) (Λ A : Hy ℝ) (f : HF E) : Prop where
  fine : Ev (Fine f)
  est : atJ J mass Λ f ≲ A

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma posMass : Ev (0 ≤ atJ J mass Λ f) :=
  .of_forall (letI := J; mass_nonneg)

open Ply

/-- Weighted L². -/
def W (J : Hy UIdx) (Λ A : Hy ℝ) : Ply where
  fits := LTwoOnSlab J Λ A
  gather := {
    zero := ⟨.of_forall Fine.zero, Bound.zero.congr
      (.of_forall (letI := J; mass_zero.symm)) (.of_forall rfl)⟩
    add hf hg := ⟨filter_all _ => (¡hf.fine).add ¡hg.fine,
      (Bound.of_le posMass (filter_all _ =>
        letI := J; localMass.add (¡hf.fine).cont (¡hg.fine).cont)).trans
        (hf.est.add hg.est)⟩
    congr hf he := ⟨filter_all _ => ¡he ▸ ¡hf.fine,
      hf.est.congr (filter_all _ => by rw [¡he]) (.of_forall rfl)⟩ }
  map h hf := ⟨filter_all _ => (¡hf.fine).map h, by
    refine Bound.trans (le_bound (c := ‖h.tubeCL‖) posMass ?_) hf.est
    exact filter_all _ => (letI := J; localMass.lin h.tubeCL (¡hf.fine).cont)⟩

structure SupOnSlab (J : Hy UIdx) (A : Hy ℝ) (f : HF E) : Prop where
  fine : Ev (Fine f)
  atPt (x : Hy (V 4)) : Ev (x ∈ atJ J slab) → ‖f x‖ ≲ A

/-- Sup. -/
def U (J : Hy UIdx) (A : Hy ℝ) : Ply where
  fits := SupOnSlab J A
  gather := {
    zero := ⟨.of_forall Fine.zero, fun _ _ => by simpa using Bound.zero (y := A)⟩
    add hf hg := ⟨filter_all _ => (¡hf.fine).add ¡hg.fine,
      fun x hx => (Bound.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_add_le _ _))).trans ((hf.atPt x hx).add (hg.atPt x hx))⟩
    congr hf he := ⟨filter_all _ => ¡he ▸ ¡hf.fine, fun x hx =>
      (hf.atPt x hx).congr (filter_all _ => by rw [¡he]) (.of_forall rfl)⟩ }
  map h hf := ⟨filter_all _ => (¡hf.fine).map h, fun x hx =>
    (le_bound (c := ‖h.tubeCL‖) (.of_forall (norm_nonneg _))
      (.of_forall (h.tubeCL.le_opNorm _))).trans (hf.atPt x hx)⟩

lemma W_mono (h : A ≲ B) : (W J Λ A).To (W J Λ B) :=
  fun hf => ⟨hf.fine,hf.est.trans h⟩

lemma U_mono (h : A ≲ B) : (U J A).To (U J B) :=
  fun hf => ⟨hf.fine, fun x hx => (hf.atPt x hx).trans h⟩

lemma U_mul (h : A * B ≲ C) : (U J A).MulTo (U J B) (U J C) :=
  fun hb hf hg => ⟨filter_all _ => Fine.bi hb ¡hf.fine ¡hg.fine, fun x hx => by
    let L := hb.toContinuousBilinearMap
    refine Bound.trans ?_ ((hf.atPt x hx).mul (hg.atPt x hx) |>.trans h)
    refine le_bound (c := ‖L‖) (.of_forall (norm_nonneg _)) ?_
    exact .of_forall (by intro _; rw [← mul_assoc]; exact L.le_opNorm₂ _ _)⟩

lemma W_dom {p : HF F} (hf : (W J Λ A).fits f) (hp : Ev (Fine p))
    (h : ∀ x : Hy (V 4), Ev (x ∈ atJ J slab) → ‖p x‖ ≲ B * ‖f x‖)
    (hle : B * A ≲ C) : (W J Λ C).fits p := by
  obtain ⟨D,hD,hd⟩ := uniformizeBound (· ∈ atJ J slab) (fun x => ‖p x‖)
    (fun x => B * ‖f x‖) h
  refine ⟨hp, Bound.trans (le_bound (b := |B| * atJ J mass Λ f) (c := D) posMass ?_)
    (Bound.trans (by vgrow [hf.est]) hle)⟩
  filter_upwards [hd,hp,hf.fine] with i hd hp hf
  rw [← mul_assoc]
  let := J
  refine localMass.le_mul hp.cont hf.cont (mul_nonneg hD.le (abs_nonneg _)) ?_
  exact fun x hx => by simpa only [abs_mul,abs_norm,← mul_assoc] using hd x hx

lemma W_mul (h : A * B ≲ C) : (U J A).MulTo (W J Λ B) (W J Λ C) :=
  fun hb hf hg => W_dom hg (filter_all _ => Fine.bi hb ¡hf.fine ¡hg.fine)
    (fun x hx => by
      let L := hb.toContinuousBilinearMap
      refine Bound.trans ?_ ((hf.atPt x hx).mul (.refl _))
      exact le_bound (c := ‖L‖) (.of_forall (norm_nonneg _))
        (.of_forall (by intro _; rw [← mul_assoc]; exact L.le_opNorm₂ _ _))) h

lemma W_dom' {p : HF F} (hf : (W J Λ A).fits f) (hp : Ev (Fine p))
    (h : ∀ x : Hy (V 4), Ev (x ∈ atJ J slab) → ‖p x‖ ≲ ‖f x‖) :
    (W J Λ A).fits p :=
  W_dom (B := 1) hf hp (fun x hx => by simpa only [one_mul] using h x hx) (by ugrow [])

lemma W_congr (hf : (W J Λ A).fits f) (hg : Ev (Fine g))
    (he : Ev ((atJ J slab).EqOn f g)) : (W J Λ A).fits g :=
  W_dom' hf hg fun _ hx => Bound.of_le (.of_forall (norm_nonneg _))
    (filter_all _ => by rw [(¡he) ¡hx])

lemma W_anti (h : Ev (Γ ≤ Λ)) : (W J Γ A).To (W J Λ A) :=
  fun hf => ⟨hf.fine,(Bound.of_le posMass
    (filter_all _ => (letI := J; localMass.anti (¡hf.fine).cont ¡h))).trans hf.est⟩

lemma W_of_U (hs : Ev (atJ J Span)) (hp : Ev (0 ≤ Λ)) : (U J A).To (W J Λ A) := by
  intro _ _ _ _ f hf
  obtain ⟨D,hD,hd⟩ := uniformizeBound (· ∈ atJ J slab) (fun x => ‖f x‖) (fun _ => A) hf.atPt
  refine ⟨hf.fine, (le_bound (b := |A|) (c := D) posMass ?_).trans (by ugrow [])⟩
  filter_upwards [hd,hf.fine,hs,hp] with i hd hf hs hp
  let := J
  exact localMass.of_le hs hf.cont hp (mul_nonneg hD.le (abs_nonneg _))
    (fun x hx => (le_abs_self _).trans (hd x hx))

variable {φ : E → F}

lemma U_post (hφ : ContDiff ℝ ∞ φ) (hf : (U J 1).fits f) :
    (U J 1).fits (φ ∘ f) := by
  refine ⟨filter_all _ => (¡hf.fine).post fun _ => hφ.contDiffAt, fun x hx => ?_⟩
  obtain ⟨D,_,hd⟩ := hf.atPt x hx
  obtain ⟨K,hk⟩ := (isCompact_closedBall (0:E) D).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  exact (Bound.of_le (.of_forall (norm_nonneg _))
    (filter_all _ => hk _ (by simpa [Metric.mem_closedBall] using ¡hd))).trans (.const K)

lemma W_diff (hφ : ContDiff ℝ ∞ φ) (hf : (U J 1).fits f) (hg : (U J 1).fits g)
    (hd : (W J Λ A).fits (f-g)) :
    (W J Λ A).fits (φ ∘ f - φ ∘ g) := by
  refine W_dom' hd ((U_post hφ hf).sub (U_post hφ hg)).fine fun x hx => ?_
  obtain ⟨D,_,hd⟩ := ((hf.atPt x hx).add (hg.atPt x hx))
  obtain ⟨K,hk⟩ := (isCompact_closedBall (0:E) D).exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by simp)).continuousOn
  refine le_bound (c := K) (.of_forall (norm_nonneg _)) ?_
  filter_upwards [hd] with _ h
  have h := (le_abs_self _).trans (by simpa only [abs_one,mul_one] using h)
  refine (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hφ.differentiable (by simp) z) hk ?_ ?_
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (le_add_of_nonneg_left (norm_nonneg (f x))).trans h
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (le_add_of_nonneg_right (norm_nonneg (g x))).trans h

/-! ## Weighted jets -/

abbrev Ws (J : Hy UIdx) (Λ : Hy ℝ) (k : ℕ) (X : ℕ → Hy ℝ) : Ply :=
  jets k fun i => W J Λ (X i)

abbrev Wk (J : Hy UIdx) (Λ : Hy ℝ) (k : ℕ) (A : Hy ℝ) : Ply :=
  Ws J Λ k fun _ => A

variable {X Y Z : ℕ → Hy ℝ}

lemma Ws_mono {j : ℕ} (h : j ≤ k) (hm : ∀ i ≤ j, X i ≲ Y i) :
    (Ws J Λ k X).To (Ws J Λ j Y) :=
  jets_to h fun i hi => W_mono (hm i hi)

lemma Ws_congr (hs : Ev (atJ J Span)) (hf : (Ws J Λ k X).fits f)
    (hg : Ev (Fine g)) (he : Ev ((atJ J slab).EqOn f g)) :
    (Ws J Λ k X).fits g :=
  ⟨hg, fun l hl => W_congr (hf.est l hl) (filter_all _ => (¡hg).pds l)
    (filter_all _ => letI := J; (¡hf.fine).eq_pds ¡hg (¡hs).start.unique ¡he l)⟩

lemma Ws_U_mul (h : ∀ i j, i+j ≤ k → X i * Y j ≲ Z (i+j)) :
    (jets k (fun i => U J (X i))).MulTo (Ws J Λ k Y) (Ws J Λ k Z) :=
  jets_mul fun i j hij => W_mul (h i j hij)

lemma Wk_iff :
    (Wk J Λ k A).fits f ↔ Ev (Fine f) ∧ atJ J fuel k Λ f ≲ A := by
  constructor
  · intro hf
    exact ⟨hf.fine, Bound.sum fun _ hl => (hf.est _ (mem_words.mp hl)).est⟩
  · rintro ⟨hf,he⟩
    exact ⟨hf, fun l hl => ⟨filter_all _ => (¡hf).pds l,
      (Bound.of_le posMass (.of_forall (letI := J; fuel_term hl))).trans he⟩⟩

lemma Wk_embed (hs : Ev (atJ J Span)) (hk : 3 ≤ k) :
    (Wk J 0 k A).To (U J A) := by
  intro E _ _ _ f hf
  have h3 := Wk_iff.mp (Ws_mono hk (fun _ _ => .refl _) hf)
  exact ⟨hf.fine, fun _ hx =>
    (le_bound (c := burdenC) (.of_forall (norm_nonneg _))
      (filter_all _ => letI := J; burden_embed ¡hs ¡hf.fine ¡hx)).trans h3.2⟩

lemma Wk_U (hs : Ev (atJ J Span)) {j : ℕ} (hk : j+3 ≤ k) :
    (Wk J 0 k A).To (jets j fun _ => U J A) :=
  fun hf => ⟨hf.fine, fun l hl => Wk_embed hs le_rfl (hf.diff l (by omega))⟩

/-! ## Operators of order −1 and 0 -/

lemma W_send_adv (K : Wavelet E F) (hp : Ev (0 ≤ Λ))
    (hq : Ev (atJ J Quiet f)) (hf : (W J Λ A).fits f) :
    (W J Λ (A / (1+Λ))).fits (atJ J K.send f) := by
  refine ⟨filter_all _ => (letI := J; K.fine_send ¡hf.fine), ?_⟩
  have h : (1+Λ) * (atJ J mass Λ (atJ J K.send f)) ≲ atJ J mass Λ f :=
    le_bound (filter_all _ => letI := J;
      mul_nonneg (add_nonneg zero_le_one ¡hp) mass_nonneg)
      (filter_all _ => letI := J; K.mass_send ¡hp ¡hq)
  have hn : Ev (0 < 1 + Λ) := filter_all _ => add_pos_of_pos_of_nonneg one_pos ¡hp
  ugrow [h,hf.est,hn]

lemma W_pd_send [SlabAPI] (K : Wavelet E F) (hs : Ev (atJ J Span)) (hp : Ev (0 ≤ Λ))
    (hq : Ev (atJ J Quiet f)) (hf : (W J Λ A).fits f) (i : Fin 4) :
    (W J Λ A).fits (pd i (atJ J K.send f)) := by
  obtain ⟨D,_,hd⟩ := SlabAPI.smoothing K
  suffices h : (W J Λ A).fits (atJ J K.send (pd i f)) from
    h.congr (filter_all _ => letI := J; K.send_pd ¡hq i)
  exact ⟨filter_all _ => (letI := J; K.fine_send ((¡hf.fine).pd i)),
    (le_bound (c := D) posMass (filter_all _ => letI := J;
      hd ¡hs ¡hp reach_pos.le ¡hq i)).trans hf.est⟩

lemma Ws_send_adv (K : Wavelet E F) (hp : Ev (0 ≤ Λ))
    (hq : Ev (atJ J Quiet f)) (hf : (Ws J Λ k X).fits f) :
    (Ws J Λ k (fun i => X i / (1+Λ))).fits (atJ J K.send f) :=
  ⟨filter_all _ => (letI := J; K.fine_send ¡hf.fine), fun l hl =>
    (W_send_adv K hp (filter_all _ => letI := J; (¡hq).pds l)
      (hf.est l hl)).congr (filter_all _ => letI := J; K.send_pds ¡hq l)⟩

lemma Ws_send (K : Wavelet E F) (hp : Ev (0 ≤ Λ))
    (hq : Ev (atJ J Quiet f)) (hf : (Ws J Λ k X).fits f) :
    (Ws J Λ k X).fits (atJ J K.send f) := by
  refine Ws_mono le_rfl (fun i _ => ?_) (Ws_send_adv K hp hq hf)
  ugrow [hp]

lemma Ws_pd_send [SlabAPI] (K : Wavelet E F) (hs : Ev (atJ J Span)) (hp : Ev (0 ≤ Λ))
    (hq : Ev (atJ J Quiet f)) (hf : (Ws J Λ k X).fits f) (i : Fin 4) :
    (Ws J Λ k X).fits (pd i (atJ J K.send f)) := by
  refine ⟨filter_all _ => (letI := J; (K.fine_send ¡hf.fine).pd i), fun l hl =>
    (W_pd_send K hs hp (filter_all _ => letI := J; (¡hq).pds l)
      (hf.est l hl) i).congr ?_⟩
  exact filter_all _ => letI := J; (congrArg (pd i) (K.send_pds ¡hq l)).trans
    ((K.fine_send ¡hf.fine).pdsPd l i).symm

lemma Ws_parts (K : Wavelet E F) [SlabAPI] (hs : Ev (atJ J Span)) (hp : Ev (0 ≤ Λ))
    (hq : Ev (atJ J Quiet f)) (hf : (Ws J Λ k X).fits f) :
    (Ws J Λ k X).fits (parts (atJ J K.send f)) :=
  .pi (Ws_pd_send K hs hp hq hf)

/-! ## Maxwell module -/

open Maxwell CEFE.FormCalc

def out (m : Fld Mtx) (u : Fld Pot) : Fld MaxA :=
  fun x => gamma (m x) (edge₁ u x)

structure Large (J : Hy UIdx) (Λ : Hy ℝ) : Prop where
  span : Ev (atJ J Span)
  pos : Ev (0 < Λ)
  big : 1 ≺ Λ

lemma Large.nn (h : Large J Λ) : Ev (0 ≤ Λ) := filter_all _ => (¡h.pos).le

structure Coeff (J : Hy UIdx) (m : HF Mtx) : Prop where
  fine : Ev (Fine m)
  range : Ev (∀ x ∈ atJ J slab, m x ∈ port.range)
  deriv (i : Fin 4) : (U J 1).fits (pd i m)

section
variable [UIdx] {m : Fld Mtx} {u : Fld Pot}

omit [UIdx] in
lemma fine_out (hm : Fine m) (hu : Fine u) : Fine (out m u) :=
  (Fine.bi bi_eval (hm.post fun _ => cd_gamma.contDiffAt) hu.edge₁ :
    Fine (fun x => (gamma ∘ m) x (edge₁ u x)))

lemma out_law [MaxwellAPI] (hr : ∀ x ∈ slab, m x ∈ port.range) {v : Fld MaxA} :
    Law m u v ↔ slab.EqOn (out m u) v :=
  ⟨fun h _ hx => (gamma_eq (hr _ hx) _).trans (h hx),
   fun h _ hx => (gamma_eq (hr _ hx) _).symm.trans (h hx)⟩

lemma fine_gauge (hu : Fine u) : Fine (gauge u) :=
  (H₁.fine_send hu).edge₀

lemma pds_gauge (hu : Quiet u) (l : Word) :
    pds l (gauge u) = gauge (pds l u) := by
  unfold Maxwell.gauge edge₀
  rw [(H₁.fine_send hu.toFine).pdsParts,H₁.send_pds hu]

omit [Setup] [UIdx] in
lemma pds_edge (hu : Fine u) (l : Word) :
    pds l (edge₁ u) = edge₁ (pds l u) := by
  unfold edge₁
  rw [hu.parts.pdsMap (plin% d₁),hu.pdsParts]

end

variable {m : HF Mtx} {u : HF Pot}

section
variable [MaxwellAPI] [MaxAPI]

lemma W_max (h : Large J Λ) (hm : Coeff J m) (hq : Ev (atJ J Quiet u))
    (hw : (W J Λ A).fits (out m u))
    (hg : (W J Λ (A/Λ)).fits (atJ J Maxwell.gauge u)) :
    (W J Λ (A/Λ)).fits u := by
  obtain ⟨D,_,hd⟩ := MaxAPI.energy
  have ht : Ev (∀ i x, x ∈ atJ J slab → D * ‖pd i m x‖ ≤ Λ) := by
    refine eventually_all.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hs : D * ‖pd i m x‖ ≺ Λ := by ugrow [(hm.deriv i).atPt x hx, h.big]
    exact filter_all _ => (le_abs_self _).trans ((¡hs.lt).le.trans (abs_of_nonneg ¡h.nn).le)
  have e : Λ * atJ J mass Λ u ≲ A := by
    refine Bound.trans (Bound.of_le (filter_all _ => letI := J;
      mul_nonneg ¡h.nn mass_nonneg)
      (filter_all _ => letI := J;
        hd ¡h.span _ ¡hm.fine ¡hm.range _ ¡hq _ ¡hw.fine
          ((out_law ¡hm.range).mpr (fun _ _ => rfl)) _ ¡h.pos ¡ht)) ?_
    ugrow [hw.est,hg.est,h.pos]
  exact ⟨filter_all _ => (letI := J; (¡hq).toFine), by ugrow [e,h.pos]⟩

lemma Ws_max (h : Large J Λ) (hm : Coeff J m) (hq : Ev (atJ J Quiet u))
    (hw : (Ws J Λ k X).fits (out m u))
    (hg : (Ws J Λ k (fun i => X i / Λ)).fits (atJ J Maxwell.gauge u))
    (comm : ∀ j l : Word, j.length + l.length ≤ k → 0 < j.length →
      (W J Λ (X (j.length+l.length))).fits
        (fun x => pds j (gamma ∘ m) x (pds l (edge₁ u) x))) :
    (Ws J Λ k (fun i => X i / Λ)).fits u := by
  have hu : Ev (Fine u) := filter_all _ => letI := J; (¡hq).toFine
  refine ⟨hu, fun r hr => W_max h hm (filter_all _ => letI := J; (¡hq).pds r) ?_
    ((hg.est r hr).congr (filter_all _ => letI := J; pds_gauge ¡hq r))⟩
  have hc := pdsBi_comm_mem (f := gamma ∘ m) bi_eval
    (filter_all _ => (¡hm.fine).post fun _ => cd_gamma.contDiffAt)
    (filter_all _ => (¡hu).edge₁) (W J Λ (X r.length)).gather r
    (fun j l e hj => by rw [← e]; exact comm j l (e.le.trans hr) hj)
  refine ((hw.est r hr).sub hc).congr ?_
  filter_upwards [hu] with _ hu
  rw [pds_edge hu]
  exact sub_sub_cancel _ _

end

omit [Setup] in
lemma edge_est {P : ℕ → Ply} (hu : (jets k P).fits u) (l : Word) (hl : l.length < k) :
    (P (l.length+1)).fits (pds l (edge₁ u)) :=
  have dx (i : Fin 4) := hu.est (i :: l) hl
  ((Ply.fits.pi (a := fun i => pd i (pds l u)) dx).map (plin% d₁)).congr
    (filter_all _ => (pds_edge ¡hu.fine l).symm)

lemma slow (hs : Ev (atJ J Span)) (p : Hy (ℝ → Prop))
    (hp : ∀ t : ℝ, 0 ≤ t → Ev (p t)) :
    ∃ Λ : Hy ℝ, Large J Λ ∧ Ev (p Λ) := by
  obtain ⟨N,hN,h⟩ := overspill (fun n => p n) (fun n => hp _ (Nat.cast_nonneg n))
  refine ⟨N,⟨hs,?_,?_⟩,h⟩
  · exact filter_all _ => Nat.cast_pos.mpr (show 1 ≤ N from ¡(near_atTop.mp hN 1))
  · rintro ⟨D,_,hd⟩
    obtain ⟨n,hn⟩ := exists_nat_gt D
    obtain ⟨_,hd,hge⟩ := (hd.and (near_atTop.mp hN n)).exists
    rw [abs_one,mul_one] at hd
    exact not_le.mpr hn ((Nat.cast_le.mpr hge).trans ((le_abs_self _).trans hd))

/-- Low bounded output regularity if the coefficient has bounded derivatives. -/
lemma low_max [MaxwellAPI] [MaxAPI]
    (hs : Ev (atJ J Span)) (hm : Coeff J m)
    (hc : (jets k (fun _ => U J 1)).fits (gamma ∘ m)) (hq : Ev (atJ J Quiet u))
    (hw : (Wk J 0 k 1).fits (out m u))
    (hg : Ev ((atJ J slab).EqOn (atJ J Maxwell.gauge u) 0)) :
    (Wk J 0 k 1).fits u := by
  have hu : Ev (Fine u) := filter_all _ => letI := J; (¡hq).toFine
  refine Wk_iff.mpr ⟨hu,?_⟩
  by_contra! hbad
  have bad : 1 ≺ atJ J fuel k 0 u := hbad
  have hh t (ht : 0 ≤ t) : Ev (1 ≤ atJ J fuel k t u) := by
    have le : atJ J fuel k 0 u ≲ atJ J fuel k t u :=
      le_bound (c := Real.exp t) (.of_forall (letI := J; fuel_nonneg))
        (filter_all _ => letI := J; fuel_le' ¡hs ¡hu ht)
    have h : 1 ≺ atJ J fuel k t u := by ugrow [bad,le]
    exact filter_all _ => (le_abs_self _).trans ((¡h.lt).le.trans
      (abs_of_nonneg (letI := J; fuel_nonneg)).le)
  obtain ⟨Λ,h,he⟩ := slow hs _ hh
  let A : Hy ℝ := atJ J fuel k Λ u
  have h1 : 1 ≲ A := Bound.of_le (.of_forall zero_le_one) he
  have self : (Wk J Λ k A).fits u := Wk_iff.mpr ⟨hu,.rfl⟩
  have gain : (Wk J Λ k (A/Λ)).fits u := by
    refine Ws_max (X := fun _ => A) h hm hq
      (jets_to le_rfl (fun _ _ _ _ _ _ _ hf => W_anti h.nn (W_mono h1 hf)) hw)
      (Ws_congr hs .zero (filter_all _ => letI := J; fine_gauge ¡hu)
        (filter_all _ => (¡hg).symm)) ?_
    exact fun j l hjl hj => W_mul (by ugrow []) bi_eval (hc.est j (by omega))
      (edge_est self l (by omega))
  have hgain : A ≲ A / Λ := (Wk_iff.mp gain).2
  exact h.big (by ugrow [hgain,h1,h.big])

/-! ## The fork

All low derivatives in L², bounded.
Also one very top derivative estimated **with** exponential discount.
This is a smooth algebra. Even the top Maxwell commutator total order k+2
is handled within these estimates.
-/

/-- Parameters for fork regularity. -/
structure Cut (J : Hy UIdx) (Λ : Hy ℝ) (k : ℕ) (A : Hy ℝ) : Prop where
  span : Ev (atJ J Span)
  nn : Ev (0 ≤ Λ)
  order : 9 ≤ k
  base : 1 ≲ A

def fork (J : Hy UIdx) (Λ : Hy ℝ) (k : ℕ) (A : Hy ℝ) : Ply :=
  (Wk J 0 k 1).both (Wk J Λ (k+1) A)

namespace Cut

def arm (J : Hy UIdx) (Λ : Hy ℝ) (k : ℕ) (A : Hy ℝ) (i : ℕ) : Ply :=
  (W J Λ A).both <| (every (fun _ : i ≤ k => W J 0 1)).both
    (every (fun _ : i+3 ≤ k => U J 1))

lemma spread (h : Cut J Λ k A) :
    (fork J Λ k A).To (jets (k+1) (arm J Λ k A)) :=
  fun hf => ⟨hf.1.fine, fun l hl => ⟨hf.2.est _ hl, hf.1.est l,
    fun hle => (Wk_U h.span hle hf.1).est l le_rfl⟩⟩

lemma gather :
    (jets (k+1) (arm J Λ k A)).To (fork J Λ k A) :=
  fun hf => ⟨⟨hf.fine, fun l hl => (hf.est l (by omega)).2.1 hl⟩,
    ⟨hf.fine, fun l hl => (hf.est l hl).1⟩⟩

lemma mulArm (h : Cut J Λ k A) (i j : ℕ) (hij : i+j ≤ k+1) :
    (arm J Λ k A i).MulTo (arm J Λ k A j) (arm J Λ k A (i+j)) := by
  have small (a b : ℕ) (ha : a+3 ≤ k) :
      (arm J Λ k A a).MulTo (arm J Λ k A b) (arm J Λ k A (a+b)) :=
    fun hb hf hg =>
      let hu := hf.2.2 ha
      ⟨W_mul (by ugrow []) hb hu hg.1,
        fun _ => W_mul (by ugrow []) hb hu (hg.2.1 (by omega)),
        fun _ => U_mul (by ugrow []) hb hu (hg.2.2 (by omega))⟩
  rcases le_or_gt (i+3) k with hi | hi
  · exact @small i j hi
  · rw [add_comm]; exact @MulTo.flip _ _ _ (@small j i (by have := h.order; omega))

lemma basic (h : Cut J Λ k A) : (fork J Λ k A).To (U J 1) :=
  fun hf => Wk_embed h.span (by have := h.order; omega) hf.1

lemma arm_base (h : Cut J Λ k A) : (U J 1).To (arm J Λ k A 0) :=
  fun hf => ⟨W_mono h.base (W_of_U h.span h.nn hf),
    fun _ => W_of_U h.span (.of_forall le_rfl) hf, fun _ => hf⟩

lemma post (h : Cut J Λ k A) (hφ : ContDiff ℝ ∞ φ) (hf : (fork J Λ k A).fits f) :
    (fork J Λ k A).fits (φ ∘ f) :=
  gather (pdsPost_mem h.mulArm (fun hg => h.arm_base (U_post hg (h.basic hf)))
    (h.spread hf) hφ)

lemma mul (h : Cut J Λ k A) :
    (fork J Λ k A).MulTo (fork J Λ k A) (fork J Λ k A) :=
  fun hb hf hg => gather (jets_mul h.mulArm hb (h.spread hf) (h.spread hg))

lemma send (h : Cut J Λ k A) (K : Wavelet E F)
    (hq : Ev (atJ J Quiet f)) (hf : (fork J Λ k A).fits f) :
    (fork J Λ k A).fits (atJ J K.send f) :=
  ⟨Ws_send K (.of_forall le_rfl) hq hf.1, Ws_send K h.nn hq hf.2⟩

lemma parts_send [SlabAPI] (h : Cut J Λ k A) (K : Wavelet E F)
    (hq : Ev (atJ J Quiet f)) (hf : (fork J Λ k A).fits f) :
    (fork J Λ k A).fits (parts (atJ J K.send f)) :=
  ⟨Ws_parts K h.span (.of_forall le_rfl) hq hf.1, Ws_parts K h.span h.nn hq hf.2⟩

lemma congr (h : Cut J Λ k A) (hf : (fork J Λ k A).fits f)
    (hg : Ev (Fine g)) (he : Ev ((atJ J slab).EqOn f g)) :
    (fork J Λ k A).fits g :=
  ⟨Ws_congr h.span hf.1 hg he, Ws_congr h.span hf.2 hg he⟩

lemma enter (h : Cut J Λ k A) : (Wk J 0 (k+1) 1).To (fork J Λ k A) :=
  fun hf => ⟨Ws_mono (Nat.le_succ _) (fun _ _ => .rfl) hf,
    jets_to le_rfl (fun _ _ _ _ _ _ _ hf => W_anti h.nn (W_mono h.base hf)) hf⟩

lemma coeff (h : Cut J Λ k A) (hm : (fork J Λ k A).fits m)
    (hr : Ev (∀ x ∈ atJ J slab, m x ∈ port.range)) : Coeff J m :=
  ⟨hm.1.fine,hr,fun i =>
    ((h.spread hm).est [i] (by simp)).2.2 (by have := h.order; change 4 ≤ k; omega)⟩

lemma high_max [MaxwellAPI] [MaxAPI]
    (h : Cut J Λ k A) (hl : Large J Λ) (hk : 12 ≤ k)
    (hm : (fork J Λ k A).fits m) (hr : Ev (∀ x ∈ atJ J slab, m x ∈ port.range))
    (hq : Ev (atJ J Quiet u))
    (hw : (fork J Λ k A).fits (out m u))
    (hg : Ev ((atJ J slab).EqOn (atJ J Maxwell.gauge u) 0))
    (hh : (Wk J Λ (k+1) A).fits u) :
    (Wk J Λ (k+1) (A/Λ)).fits u := by
  have hc := h.coeff hm hr
  have hm' := h.post cd_gamma hm
  have low : (Wk J 0 8 1).fits u :=
    low_max h.span hc (Wk_U h.span (by omega) hm'.1) hq
      (Ws_mono (by omega) (fun _ _ => .rfl) hw.1) hg
  have hu := Wk_U h.span (j := 5) le_rfl low
  refine Ws_max hl hc hq hw.2
    (Ws_congr h.span .zero (filter_all _ => letI := J; fine_gauge ¡hh.fine)
      (filter_all _ => (¡hg).symm)) ?_
  intro j l hjl hj
  have df := (h.spread hm').est j (by omega)
  by_cases small : j.length+3 ≤ k
  · exact W_mul (by ugrow []) bi_eval (df.2.2 small) (edge_est hh l (by omega))
  · exact MulTo.flip (W_mul (by ugrow [])) bi_eval df.1 (edge_est hu l (by omega))

end Cut

/-! ## Obtaining Picard estimates by contradiction -/

abbrev Test (E F : Type) := [UIdx] → Fld F → Fld E → Fld E → Prop

structure Criterion (S : Test E F) : Prop where
  regular [UIdx] {d f g} : S d f g → Fine d ∧ TrueCopy f ∧ TrueCopy g

  high {J : Hy UIdx} {Λ A : Hy ℝ} {k : ℕ} (hk : 12 ≤ k)
      (hl : Large J Λ) (h : Cut J Λ k A)
      {d : HF F} {f g : HF E} (hs : Ev (atJ J S d f g))
      (hd : (Wk J 0 (k+2) 1).fits d)
      (hf : (fork J Λ k A).fits f)
      (hg : (Wk J Λ (k+1) A).fits g) :
    (Wk J Λ (k+1) (A/Λ)).fits g

  low {J : Hy UIdx} {Λ A : Hy ℝ}
      (hl : Large J Λ)
      {d e : HF F} {f g u v : HF E} (hs : Ev (atJ J S d f g)) (ht : Ev (atJ J S e u v))
      (hd : (Wk J 0 13 1).fits d) (he : (Wk J 0 13 1).fits e)
      (hf : (Wk J 0 12 1).fits f) (hu : (Wk J 0 12 1).fits u)
      (hv : (Wk J 0 12 1).fits v)
      (hΔd : (Wk J Λ 1 A).fits (d-e))
      (hΔf : (W J Λ A).fits (f-u)) :
    (W J Λ (A/Λ)).fits (g-v)

lemma Wk_bounded {M : ℝ} (hf : Ev (Fine f)) (hb : Ev (atJ J burden k f ≤ M)) :
    (Wk J 0 k 1).fits f :=
  Wk_iff.mpr ⟨hf,(Bound.of_le (.of_forall (letI := J; fuel_nonneg)) hb).trans (.const M)⟩

namespace Criterion
open scoped RealArith

def High [UIdx] (S : Fld F → Fld E → Fld E → Prop) (k : ℕ) (M Λ : ℝ) : Prop :=
  ∀ {d f g}, S d f g → burden (k+2) d ≤ M → burden k f ≤ M →
    fuel (k+1) Λ g ≤ 1 + fuel (k+1) Λ f / 2

def Low [UIdx] (S : Fld F → Fld E → Fld E → Prop) (M Λ : ℝ) : Prop :=
  ∀ {d f g e u v}, S d f g → S e u v →
    burden 13 d ≤ M → burden 12 f ≤ M →
    burden 13 e ≤ M → burden 12 u ≤ M → burden 12 v ≤ M →
    mass Λ (g-v) ≤ (mass Λ (f-u) + burden 1 (d-e)) / 2

variable {S : Test E F} {d : HF F}

lemma ok (h : Criterion S) (hs : Ev (atJ J S d f g)) :
    Ev (Fine d) ∧ Ev (Fine f) ∧ Ev (Fine g) :=
  ⟨filter_all _ => letI := J; (h.regular ¡hs).1,
   filter_all _ => letI := J; (h.regular ¡hs).2.1.toFine,
   filter_all _ => letI := J; (h.regular ¡hs).2.2.toFine⟩

lemma high_ev (h : Criterion S) (hk : 12 ≤ k) (hl : Large J Λ) (M : ℝ) :
    Ev (atJ J High (atJ J S) k M Λ) := by
  refine ev_forall.mpr fun d => ev_forall.mpr fun f => ev_forall.mpr fun g =>
    ev_imp.mpr fun hs => ev_imp.mpr fun hd => ev_imp.mpr fun hf => ?_
  obtain ⟨ud,uf,ug⟩ := h.ok hs
  let A : Hy ℝ := atJ J fuel (k+1) Λ g
  by_contra! hbad
  have he : Ev (1 + atJ J fuel (k+1) Λ f / 2 < A) :=
    filter_all _ => not_le.mp ¡(ev_not.mpr hbad)
  have hpos : Ev (0 ≤ atJ J fuel (k+1) Λ f) :=
    .of_forall (letI := J; fuel_nonneg)
  have h1 : 1 ≲ A :=
    Bound.of_le (.of_forall zero_le_one) (filter_all _ => by rarith [¡he,¡hpos])
  have gain := h.high hk hl ⟨hl.span,hl.nn,by omega,h1⟩ hs (Wk_bounded ud hd)
    ⟨Wk_bounded uf hf,Wk_iff.mpr ⟨uf, le_bound (c := 2) hpos
      (filter_all _ => by rarith [¡he])⟩⟩ (Wk_iff.mpr ⟨ug,.rfl⟩)
  have : A ≲ A/Λ := (Wk_iff.mp gain).2
  exact hl.big (by ugrow [this,h1,hl.big])

lemma low_ev (h : Criterion S) (hl : Large J Λ) (M : ℝ) :
    Ev (atJ J Low (atJ J S) M Λ) := by
  refine ev_forall.mpr fun d => ev_forall.mpr fun f => ev_forall.mpr fun g =>
    ev_forall.mpr fun e => ev_forall.mpr fun u => ev_forall.mpr fun v =>
    ev_imp.mpr fun hs => ev_imp.mpr fun ht => ev_imp.mpr fun hd =>
    ev_imp.mpr fun hf => ev_imp.mpr fun he => ev_imp.mpr fun hu => ev_imp.mpr fun hv => ?_
  obtain ⟨id,if_,ig⟩ := h.ok hs
  obtain ⟨ie,iu,iv⟩ := h.ok ht
  let A : Hy ℝ := atJ J mass Λ (g-v)
  by_contra hbad
  have hy : Ev ((atJ J mass Λ (f-u) + atJ J burden 1 (d-e))/2 < A) :=
    filter_all _ => not_le.mp ¡(ev_not.mpr hbad)
  have hd0 : Ev (0 ≤ atJ J burden 1 (d-e)) := .of_forall (letI := J; burden.nonneg)
  have hf0 : Ev (0 ≤ atJ J mass Λ (f-u)) := posMass
  have hA : Ev (0 < A) := filter_all _ => by rarith [¡hy,¡hd0,¡hf0]
  have hΔd : (Wk J 0 1 A).fits (d-e) :=
    Wk_iff.mpr ⟨filter_all _ => (¡id).sub ¡ie,
      le_bound (a := atJ J burden 1 (d-e)) (c := 2) hd0
         (filter_all _ => by rarith [¡hy,¡hf0])⟩
  have gain := h.low hl hs ht (Wk_bounded id hd) (Wk_bounded ie he)
    (Wk_bounded if_ hf) (Wk_bounded iu hu) (Wk_bounded iv hv)
    (jets_to le_rfl (fun _ _ => W_anti hl.nn) hΔd)
    ⟨filter_all _ => (¡if_).sub ¡iu, le_bound (c := 2) hf0
      (filter_all _ => by rarith [¡hy,¡hd0])⟩
  have : A ≲ A/Λ := gain.est
  exact hl.big (by ugrow [this,hA,hl.big])

lemma estimates (h : Criterion S) [j : UIdx] (hs : Span) : Estimates S := by
  obtain ⟨Λ,hl,_⟩ := slow (J := j) (.of_forall hs) (fun _ => True)
    (fun _ _ => .of_forall trivial)
  refine ⟨hs,fun h' => (h.regular h').1, fun h' => (h.regular h').2.1,
    fun h' => (h.regular h').2.2, fun hk M => ?_, fun M => ?_⟩
  · obtain ⟨_,hp,hb⟩ := (hl.nn.and (h.high_ev hk hl M)).exists
    exact ⟨_,hp,hb⟩
  · obtain ⟨_,hp,hb⟩ := (hl.nn.and (h.low_ev hl M)).exists
    exact ⟨_,hp,hb⟩

end Criterion

/-! ## Additional operations for circuits -/

section
variable [SlabAPI] (K : Wavelet E F)

lemma W_parts (hs : Ev (atJ J Span)) (hp : Ev (0 ≤ Λ))
    (hq : Ev (atJ J Quiet f)) (hf : (W J Λ A).fits f) :
    (W J Λ A).fits (parts (atJ J K.send f)) :=
  .pi (W_pd_send K hs hp hq hf)

lemma W_parts_diff (hs : Ev (atJ J Span)) (hp : Ev (0 ≤ Λ))
    (hf : Ev (atJ J Quiet f)) (hg : Ev (atJ J Quiet g))
    (hd : (W J Λ A).fits (f-g)) :
    (W J Λ A).fits (parts (atJ J K.send f) - parts (atJ J K.send g)) := by
  refine (W_parts K hs hp (filter_all _ => letI := J; (¡hf).sub ¡hg) hd).congr ?_
  filter_upwards [hf,hg] with i hf hg
  simp only [atJ]
  let := J
  rw [K.send_sub hf.toFine hg.toFine]
  exact funext fun x => funext fun _ =>
    pd_sub ((K.fine_send hf.toFine).diff x) ((K.fine_send hg.toFine).diff x)

variable {a b : HF (Tri E)}

lemma Ws_div (hs : Ev (atJ J Span)) (hp : Ev (0 ≤ Λ))
    (hq : Ev (atJ J Quiet a)) (hf : (Ws J Λ k X).fits a) :
    (Ws J Λ k X).fits (atJ J K.send (edge₃ a)) := by
  let c : Hy (Fin 4 → Fld F) := fun i =>
    pd i (atJ J (K.pre (ContinuousLinearMap.proj i)).send a)
  refine (Ply.fits.sum (a := c) (s := Finset.univ)
    (fun i _ => Ws_pd_send _ hs hp hq hf i)).congr ?_
  exact filter_all _ => letI := J; (K.act_edge₃ (.range reach) ¡hq).symm

lemma Cut.div (h : Cut J Λ k A) (K : Wavelet E F)
    (hq : Ev (atJ J Quiet a)) (hf : (fork J Λ k A).fits a) :
    (fork J Λ k A).fits (atJ J K.send (edge₃ a)) :=
  ⟨Ws_div K h.span (.of_forall le_rfl) hq hf.1, Ws_div K h.span h.nn hq hf.2⟩

lemma W_div_diff (hs : Ev (atJ J Span)) (hp : Ev (0 ≤ Λ))
    (hf : Ev (atJ J Quiet a)) (hg : Ev (atJ J Quiet b))
    (hd : (W J Λ A).fits (a-b)) :
    (W J Λ A).fits (atJ J K.send (edge₃ a) - atJ J K.send (edge₃ b)) := by
  refine ((Ws_div (k := 0) (X := fun _ => A) K hs hp
    (filter_all _ => letI := J; (¡hf).sub ¡hg)
    (jets_start hd.fine hd)).self).congr ?_
  filter_upwards [hf,hg] with _ hf hg
  have h : edge₃ (a-b) = edge₃ a - edge₃ b := by
    let := J
    rw [edge₃_eq]
    exact extD_sub _ hf.toFine hg.toFine
  rw [h]
  exact letI := J; K.send_sub hf.edge₃.toFine hg.edge₃.toFine

end

lemma W_gate {p q : HF F} {B : E × F → G} (hB : ContDiff ℝ ∞ B)
    (hf : (U J 1).fits f) (hg : (U J 1).fits g) (hp : (U J 1).fits p) (hq : (U J 1).fits q)
    (hd : (W J Λ A).fits (f-g)) (he : (W J Λ A).fits (p-q)) :
    (W J Λ A).fits ((fun x => B (f x,p x)) - (fun x => B (g x,q x))) :=
  W_diff hB (hf.pair hp) (hg.pair hq) (hd.pair he)

lemma W_max_compare [MaxwellAPI] [MaxAPI] {v : HF Pot} {n : HF Mtx}
    (h : Large J Λ) (hm : Coeff J m)
    (hu : Ev (atJ J Quiet u)) (hv : Ev (atJ J Quiet v))
    (hm0 : (U J 1).fits m) (hn : (U J 1).fits n)
    (hv1 : (jets 1 (fun _ => U J 1)).fits v)
    (hd : (W J Λ A).fits (m-n))
    (hw : (W J Λ A).fits (out m u - out n v))
    (hg : Ev ((atJ J slab).EqOn (atJ J Maxwell.gauge (u-v)) 0)) :
    (W J Λ (A/Λ)).fits (u-v) := by
  have hq : Ev (atJ J Quiet (u-v)) := filter_all _ => letI := J; (¡hu).sub ¡hv
  refine W_max h hm hq ?_ (W_congr .zero
    (filter_all _ => letI := J; fine_gauge (¡hq).toFine)
    (filter_all _ => (¡hg).symm))
  have edge : (U J 1).fits (edge₁ v) := edge_est hv1 [] Nat.zero_lt_one
  refine (hw.sub (MulTo.flip (W_mul (by ugrow [])) bi_eval
    (W_diff cd_gamma hm0 hn hd) edge)).congr ?_
  filter_upwards [hu,hv] with _ hu hv
  have he : edge₁ (u-v) = edge₁ u - edge₁ v := by
    let := J
    rw [edge₁_eq]
    exact extD_sub _ hu.toFine hv.toFine
  ext x : 1
  simp only [out, Pi.sub_apply, Function.comp_apply, sub_apply,he,map_sub]
  abel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WP
