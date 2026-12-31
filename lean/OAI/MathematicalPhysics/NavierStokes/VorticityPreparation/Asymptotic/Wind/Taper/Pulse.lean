module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Taper.Truss


open OAI.Analysis.AsymptoticField PlanarIsometry
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind.Taper

open Set Filter Function
open scoped FastCol Topology

attribute [local instance] ModelVectorSpace.ultraDist

variable [Scale]

/-! ## Sized Buds -/

section

/-- Estimate at p, including comparison to nearby q. -/
structure Bud {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (p : AsymptoticVector3) (f : 𝓡 → AsymptoticVector3 → Y) (w : ℝ) : Prop where
  small : ∀ t, ‖t‖ < 1 → ‖f t p‖ ≤ w * ‖t‖
  lip : ∀ t, ‖t‖ < 1 → ∀ q, ‖q - p‖ < 1 →
    ‖f t q - f t p‖ ≤ w * ‖t‖ * ‖q - p‖
  jet : ∀ t, ‖t‖ < 1 → JetBound (directions 1) (fun t => f t p) t w

variable {p q : AsymptoticVector3} {w : ℝ} {t : 𝓡}

namespace Bud

section

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : 𝓡 → AsymptoticVector3 → Y}

theorem mono (b : Bud p f w) {v} (h : w ≤ v) : Bud p f v where
  small t ht := (b.small t ht).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  lip t ht q hq := (b.lip t ht q hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _))
  jet t ht := (b.jet t ht).mono h

theorem congr (b : Bud p f w) {g}
    (h : ∀ t, ‖t‖ < 1 → ∀ q, ‖q - p‖ < 1 → g t q = f t q) :
    Bud p g w where
  small t ht := by rw [h _ ht p (by simp)]; exact b.small t ht
  lip t ht q hq := by rw [h _ ht q hq, h _ ht p (by simp)]; exact b.lip t ht q hq
  jet t ht := (b.jet t ht).congr <| (eventually_mem_set.mpr
    (open_disk.isOpen.mem_nhds ht)).mono fun _ hs => h _ hs p (by simp)

theorem small' (b : Bud p f 1) (ht : ‖t‖ < 1) : ‖f t p‖ ≤ ‖t‖ := by
  simpa using b.small t ht

theorem lip' (b : Bud p f 1) (ht : ‖t‖ < 1) (hq : ‖q - p‖ < 1) :
    ‖f t q - f t p‖ ≤ ‖t‖ * ‖q - p‖ := by simpa using b.lip t ht q hq

variable [ModelVectorSpace Y Y₀]

theorem nearby (b : Bud p f 1) (ht : ‖t‖ < 1) (hq : ‖q - p‖ < 1) :
    ‖f t q‖ < 1 :=
  um_pass_lt ((b.lip' ht hq).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) hq.le).trans_lt ht))
    ((b.small' ht).trans_lt ht)

theorem smul (b : Bud p f w) (a : 𝓡 → AsymptoticVector3 → 𝓡) (v : ℝ)
    (j : ∀ t, ‖t‖ < 1 → JetBound (directions 1) (fun t => a t p) t v)
    (h : ∀ t, ‖t‖ < 1 → ∀ q, ‖q - p‖ < 1 →
      ‖a t q - a t p‖ ≤ ‖q - p‖ * v) :
    Bud p (fun t q => a t q • f t q) (v * w) where
  small t ht := by
    rw [mul_assoc]
    exact norm_smul_le_of_le (j t ht).norm (b.small t ht)
  lip t ht q hq := by
    have hv := (j t ht).nonneg
    have le := h t ht q hq
    have bound := um_pass (le.trans (mul_le_of_le_one_left hv hq.le)) (j t ht).norm
    refine um_via (a t q • f t p) ?_ ?_
    · rw [← smul_sub, mul_assoc v, mul_assoc v]
      exact norm_smul_le_of_le bound (b.lip t ht q hq)
    rw [← sub_smul]
    exact (norm_smul_le_of_le le (b.small t ht)).trans_eq (by ring)
  jet t ht := (j t ht).smul (b.jet t ht)

theorem scale (b : Bud p f w) (c : 𝓡) :
    Bud p (fun t q => c • f t q) (‖c‖ * w) :=
  b.smul _ _ (fun _ _ => .const _) (fun _ _ _ _ => by rw [sub_self, norm_zero]; positivity)

end

theorem hor {f} (b : Bud p f w) :
    Bud p (fun t q => hor (f t q)) w where
  small t ht := (norm_hor_le _).trans (b.small t ht)
  lip t ht q hq := by rw [← map_sub]; exact (norm_hor_le _).trans (b.lip t ht q hq)
  jet t ht := CJet.hor (b.jet t ht)

theorem triple {f g} (b : Bud p f w) (d : Bud p g w) :
    Bud p (fun t q => mk3 (f t q) (g t q)) w where
  small t ht := by rw [norm_mk3]; exact max_le (b.small t ht) (d.small t ht)
  lip t ht q hq := by
    rw [← mk3_sub, norm_mk3]
    exact max_le (b.lip t ht q hq) (d.lip t ht q hq)
  jet t ht := CJet.mk3_same (b.jet t ht) (d.jet t ht)

theorem disp {f} (T : Leaf) (b : Bud p f 1) :
    Bud p (fun t q => T.disp (f t q) q) 1 where
  small t ht := (T.small _ ((b.small' ht).trans_lt ht) p).trans (b.small t ht)
  lip t ht q hq := by
    have hp := (b.small' ht).trans_lt ht
    exact um_trans ((T.lip_time q (b.nearby ht hq) hp).trans (b.lip t ht q hq))
      ((T.lip _ hp q p).trans (mul_le_mul_of_nonneg_right (b.small t ht) (norm_nonneg _)))
  jet t ht := (b.jet t ht).toOffset.feed (T.jet _ ((b.small' ht).trans_lt ht) p)

end Bud

variable {A : Gate} {F : AsymptoticVector3 → AsymptoticVector3}

/-! ### Going through a short step -/

namespace Rail
variable (r : Rail A F)
include r

section

variable (unit : ‖stretch F p‖ = 1)
include unit

theorem lip_one (hp : p ∈ A.scope) (hq : ‖q - p‖ < 1) :
    ‖F q - F p‖ ≤ ‖q - p‖ := by simpa [unit] using r.lip hp hq

theorem jet_one (hp : p ∈ A.scope) :
    CJetOffset (directions 1) F p 1 := by simpa [unit] using r.jet p hp

private theorem band (hp : p ∈ A.scope) (hq : ‖q - p‖ < 1) (v) :
    ‖dirDerivWithin univ v F q - dirDerivWithin univ v F p‖ ≤ ‖q - p‖ * ‖v‖ := by
  refine along_le (r.reg.cds_univ isOpen_univ [v])
    (fun s hs => ?_)
  have h := residual_segment hq hs
  have j := r.jet_one ((r.stable hp h).trans unit) (A.near hp h)
  simpa [cds] using ((j.dirDerivWithin_ball one_pos v).unit_dirDerivWithin (q - p)).norm

-- The mixed increment estimate from second derivatives.
private theorem increment (hp : p ∈ A.scope) (hq : ‖q - p‖ < 1) {v} (hv : ‖v‖ < 1) :
    ‖F (q + v) - F q - (F (p + v) - F p)‖ ≤ ‖v‖ * ‖q - p‖ := by
  have g : Regular (fun x => F (x + v) - F x) :=
    (r.reg.after (RegularOn.id.add (.const _))).sub r.reg
  refine along_le g ?_
  intro s hs
  have d := residual_segment hq hs
  rw [(((HasRegularDerivAlongAt.id.add (.const v)).after F (r.reg.regAt univ_mem)).sub
      ((r.reg.regAt univ_mem).cdat _)).eqn, add_zero]
  simpa only [add_sub_cancel_left] using r.band ((r.stable hp d).trans unit)
    (A.near hp d) (q := p + s • (q - p) + v) (by simpa) (q - p)

/-- A short rail respects unit buds (increment on input gives comparable increment
on output). -/
theorem bud (hp : p ∈ A.scope) {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (b : Bud p f 1) :
    Bud p (fun t q => F (q + f t q) - F q) 1 := by
  have d t (ht : ‖t‖ < 1) : ‖p + f t p - p‖ < 1 := by
    simpa using (b.small' ht).trans_lt ht
  have small t (ht : ‖t‖ < 1) :=
    (r.lip_one unit hp (d t ht)).trans (by rw [add_sub_cancel_left]; exact b.small t ht :
      ‖p + f t p - p‖ ≤ 1 * ‖t‖)
  refine ⟨small, ?_, ?_⟩
  · intro t ht q hq
    have e : ‖q + f t p - p‖ < 1 := by
      rw [add_sub_right_comm]
      exact um_add_lt hq ((b.small' ht).trans_lt ht)
    have e' : ‖q + f t q - (q + f t p)‖ < 1 := by
      simpa using um_sub_lt (b.nearby ht hq) ((b.small' ht).trans_lt ht)
    -- Separate the variation of the increment from that of the base point.
    rw [one_mul]
    refine um_via (F (q + f t p) - F q) ?_ ?_
    · rw [sub_sub_sub_cancel_right]
      exact (r.lip_one ((r.stable hp e).trans unit) (A.near hp e) e').trans
        (by simpa using b.lip' ht hq)
    exact (r.increment unit hp hq ((b.small' ht).trans_lt ht)).trans
      (mul_le_mul_of_nonneg_right (b.small' ht) (norm_nonneg _))
  · intro t ht
    have j := r.jet_one ((r.stable hp (d t ht)).trans unit) (A.near hp (d t ht))
    refine ((((CJetOffset.const_unit p).add_same (b.jet t ht).toOffset).feedOffset j).sub_same
      (.const_unit (F p))).cjet ?_
    exact (small t ht).trans (by simpa using ht.le)

end

end Rail

/-! ### Adjusted shifts and weights -/

variable {B C : 𝓡}

theorem div_disk (hc : 1 ≤ ‖C‖) (ht : ‖t‖ < 1) :
    ‖t / C‖ < 1 := by
  rw [norm_div]
  exact (div_lt_one (one_pos.trans_le hc)).mpr (ht.trans_le hc)

/-- Adjustment on input for the longitude shift `t/C` on output. -/
def tuck (F : AsymptoticVector3 → AsymptoticVector3) (C t : 𝓡) (p : AsymptoticVector3) : 𝓡 :=
  wiggle F p (t / C)

/-- Pure vertical shift by the adjusted amount. -/
def slide (F : AsymptoticVector3 → AsymptoticVector3) (C t : 𝓡) (p : AsymptoticVector3) :=
  shift (tuck F C t p) p

/-- Full stride increment on input: includes the given leaf. -/
def seed (F : AsymptoticVector3 → AsymptoticVector3) (B C : 𝓡)
    (T : Leaf) (t : 𝓡) (p : AsymptoticVector3) : AsymptoticVector3 :=
  mk3 (hor (T.disp (B * tuck F C t p) p)) (tuck F C t p)

namespace Rail

variable (r : Rail A F)
include r

private theorem bud_tuck_full (hp : p ∈ A.scope) (hc : 1 ≤ ‖C‖) :
    Bud p (tuck F C) (‖C‖ * ‖stretch F p‖)⁻¹ where
  small t ht := by
    rw [tuck, r.wiggle_norm hp (div_disk hc ht), norm_div]
    exact le_of_eq (by rw [mul_inv, div_eq_mul_inv]; ring)
  lip t ht q hq :=
    (r.wiggle_lip hp (div_disk hc ht) hq).trans (le_of_eq (by
      rw [norm_div, mul_inv, div_eq_mul_inv]; ring))
  jet t ht := by
    have j : JetBound (directions 1) (fun s => s / C) t ‖C‖⁻¹ := by
      simp only [div_eq_mul_inv, ← norm_inv]
      exact ((varJet t).cjet ht.le).mul_one_left (.const _)
    rw [mul_inv]
    refine (j.mul (((CJetOffset.const_unit p).prod_same
      (j.toOffset.mono (inv_le_one_of_one_le₀ hc))).feed
      (r.align.jet_ease hp (div_disk hc ht)))).congr ?_
    filter_upwards [open_disk.isOpen.mem_nhds ht] with s hs
    exact r.align.adjust_eq hp (div_disk hc hs)

theorem bud_tuck (hp : p ∈ A.scope) (hc : 1 ≤ ‖C‖) : Bud p (tuck F C) 1 :=
  (r.bud_tuck_full hp hc).mono (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    hc (r.fast _ hp)))

theorem bud_input (hp : p ∈ A.scope) (hc : 1 ≤ ‖C‖)
    (hb : ‖B‖ ≤ ‖stretch F p‖ * ‖C‖) :
    Bud p (fun t q => B * tuck F C t q) 1 :=
  ((r.bud_tuck_full hp hc).scale B).mono (by
    rw [mul_comm ‖C‖, ← div_eq_mul_inv]
    exact (div_le_one (mul_pos (r.stretch_pos hp) (one_pos.trans_le hc))).mpr hb)

theorem slide_close (hp : p ∈ A.scope) (hc : 1 ≤ ‖C‖) (ht : ‖t‖ < 1) :
    ‖slide F C t p - p‖ < 1 :=
  shift_near (r.wiggle_small hp (div_disk hc ht)) _

theorem slide_mem (hp : p ∈ A.scope) (hc : 1 ≤ ‖C‖) (ht : ‖t‖ < 1) :
    slide F C t p ∈ A.scope :=
  A.near hp (r.slide_close hp hc ht)

theorem slide_lip (hp : p ∈ A.scope) (hc : 1 ≤ ‖C‖) (ht : ‖t‖ < 1)
    (hq : ‖q - p‖ < 1) :
    ‖slide F C t q - slide F C t p‖ ≤ ‖q - p‖ := by
  rw [slide, slide, shift, shift, add_sub_add_comm, ← mk3_sub]
  refine um_add le_rfl ?_
  simpa using ((r.bud_tuck hp hc).lip' ht hq).trans
    (mul_le_of_le_one_left (norm_nonneg _) ht.le)

theorem slide_jet (hp : p ∈ A.scope) (hc : 1 ≤ ‖C‖) (ht : ‖t‖ < 1) :
    CJetOffset (directions 1) (fun s => slide F C s p) t 1 :=
  (CJetOffset.const_unit p).add_same <|
    (CJetOffset.mk3_same (CJetOffset.const_unit (0 : AsymptoticVector2)))
      ((r.bud_tuck hp hc).jet t ht).toOffset

end Rail

namespace Truss

variable (r : Truss A F)
include r

theorem width_lip (hp : p ∈ A.scope) (hq : ‖q - p‖ < 1) :
    ‖width F q - width F p‖ ≤ ‖q - p‖ * weight F p := by
  refine along_le r.toRail.regular_width (fun s hs => ?_)
  have d := residual_segment hq hs
  have hx := A.near hp d
  rw [← r.toRail.wstable hp d, ← r.norm_width hx]
  exact ((r.width_jet _ hx).unit_dirDerivWithin _).norm

/-- Multiplication by width at the adjusted longitude, after a
short step S (possibly identity). -/
theorem bud_width {S : AsymptoticVector3 → AsymptoticVector3} (hp : S p ∈ A.scope)
    (l : ∀ q, ‖q - p‖ < 1 → ‖S q - S p‖ ≤ ‖q - p‖)
    (hc : 1 ≤ ‖C‖)
    {f : 𝓡 → AsymptoticVector3 → AsymptoticVector2} (b : Bud p f 1) :
    Bud p (fun t q => width F (slide F C t (S q)) • f t q)
      (weight F (S p)) := by
  rw [← mul_one (weight _ _)]
  apply b.smul
  · intro t ht
    have hd := r.toRail.slide_close hp hc ht
    have hx := A.near hp hd
    rw [← r.toRail.wstable hp hd, ← r.norm_width hx]
    exact (r.toRail.slide_jet hp hc ht).feed (r.width_jet _ hx)
  intro t ht q hq
  have hd := r.toRail.slide_close hp hc ht
  have hx := A.near hp hd
  rw [← r.toRail.wstable hp hd]
  have lip := (r.toRail.slide_lip hp hc ht ((l q hq).trans_lt hq)).trans (l q hq)
  exact (r.width_lip hx (lip.trans_lt hq)).trans
    (mul_le_mul_of_nonneg_right lip (r.toRail.weight_pos hx).le)

end Truss

end

/-! ## Extension with estimates -/

abbrev Signal := 𝓡 → AsymptoticVector3 → AsymptoticVector2

/-- Ambient horizontal pulse. -/
structure Pulse (f : Signal) : Prop where
  reg : RegularOn (uncurry f) (disk ×ˢ univ)
  small : ∀ t, ‖t‖ < 1 → ∀ p, ‖f t p‖ ≤ ‖t‖
  lip : ∀ t, ‖t‖ < 1 → ∀ p q, ‖f t p - f t q‖ ≤ ‖t‖ * ‖p - q‖
  jet : ∀ t, ‖t‖ < 1 → ∀ p, JetBound (directions 1) (fun t => f t p) t 1

/-- One horizontal contribution, to be extended with a taper. -/
structure Note (A : Gate) (F : AsymptoticVector3 → AsymptoticVector3) (f : Signal) : Prop where
  reg : RegularOn (uncurry f) (disk ×ˢ A.scope)
  echo : ∀ t, ‖t‖ < 1 → Echo A (f t)
  bud : ∀ p ∈ A.scope, Bud p f (weight F p)

/-- Spread along placement into the physical output space. -/
def sing (A : Gate) (F : AsymptoticVector3 → AsymptoticVector3) (f : Signal) : Signal :=
  fun t => spread A (ring ∘ F) (f t)

variable {A : Gate} {F : AsymptoticVector3 → AsymptoticVector3}
  {f g : Signal} {p : AsymptoticVector3} {t : 𝓡}

namespace Pulse

theorem add (a : Pulse f) (b : Pulse g) :
    Pulse (fun t p => f t p + g t p) where
  reg := a.reg.add b.reg
  small t h p := um_add (a.small t h p) (b.small t h p)
  lip t h p q := by
    rw [add_sub_add_comm]
    exact um_add (a.lip t h p q) (b.lip t h p q)
  jet t h p := (a.jet t h p).add_same (b.jet t h p)

/-- A pulse gives shifts in the circular chart. -/
def leaf (h : Pulse f) : Leaf where
  disp t p := mk3 (f t (ring p)) t
  reg := RegOn.mk3 (h.reg.comp (RegularOn.id.fst.prod (ring_regular.after RegularOn.id.snd))
      (fun _ ht => ⟨ht, trivial⟩)) RegularOn.id.fst
  axial _ _ _ := rfl
  small t ht p := by rw [norm_mk3]; exact max_le (h.small t ht _) le_rfl
  lip t ht p q := by
    rw [← mk3_sub, norm_mk3, sub_self, norm_zero]
    exact max_le ((h.lip t ht _ _).trans
      (mul_le_mul_of_nonneg_left (ring_lip p q) (norm_nonneg _))) (by positivity)
  jet t ht p := CJet.mk3_same (h.jet t ht _) ((varJet t).cjet ht.le)

theorem periodic (h : Pulse f) : h.leaf.Periodic :=
  fun t _ n hn p => congrArg (fun y => mk3 (f t y) t) (ring_repeats n hn p)

theorem stride (h : Pulse f) (C d p) :
    h.leaf.stride C d p = p + mk3 (f (C * d) (ring p)) d := by
  simp [Leaf.stride, leaf]

end Pulse

namespace Note

variable (h : Note A F f) (r : Rail A F) (s : Seated A F) (l : Lower A F)

include h in
private theorem taper (hp : p ∈ A.scope) :
    Bud p (fun t q => A.cut q • f t q) (weight F p) := by
  rw [← one_mul (weight _ _)]
  refine (h.bud _ hp).smul _ _ (fun _ _ => .const_of (A.cut_jet p).norm) ?_
  intro t ht q _
  simpa using A.cut_lip q p

include h r s l

private theorem eq (ht : ‖t‖ < 1) (hp : p ∈ A.scope) :
    sing A F f t ((ring ∘ F) p) = A.cut p • f t p :=
  (s.lens r l).eq (h.echo _ ht) hp

theorem core (ht : ‖t‖ < 1) (hp : p ∈ A.core) :
    sing A F f t (ring (F p)) = f t p := by
  change sing A F f t ((ring ∘ F) p) = _
  rw [h.eq r s l ht (A.mem hp), A.cut_one hp, one_smul]

omit h s l in
private theorem placed : Regular (ring ∘ F) :=
  ring_regular.after r.reg

private theorem song_reg :
    RegularOn (uncurry (sing A F f)) (disk ×ˢ univ) :=
  reg_spread open_disk ((placed r).after RegularOn.id.snd) h.reg
    (fun _ _ => s.lens r l) h.echo

private theorem slice (ht : ‖t‖ < 1) : Regular (sing A F f t) :=
  (h.song_reg r s l).comp ((RegularOn.const t).prod RegularOn.id) (fun _ _ => ⟨ht, trivial⟩)

-- Inside the image, bound the spatial differential via pullback.
private theorem dirDerivWithin_inside (hp : p ∈ A.scope) (ht : ‖t‖ < 1) (v) :
    ‖dirDerivWithin univ (dirDerivWithin univ v (ring ∘ F) p) (sing A F f t) ((ring ∘ F) p)‖ ≤
      ‖t‖ * ‖dirDerivWithin univ v (ring ∘ F) p‖ := by
  let G := (sing A F f t) ∘ (ring ∘ F)
  have d := (((placed r).regAt (x := p) univ_mem).cdat v).after _
    ((h.slice r s l ht).regAt univ_mem)
  have n := d.reg.diff.hasFDerivAt
  calc
    _ = ‖fderiv 𝓡 G p v‖ := congrArg norm (d.eqn.symm.trans (dirDerivWithin_univ ..))
    _ ≤ weight F p * ‖t‖ * ‖v‖ := by
      apply ContinuousLinearMap.le_of_opNorm_le
      refine n.le_of_lip' (mul_nonneg (r.weight_pos hp).le (norm_nonneg _)) ?_
      filter_upwards [Metric.ball_mem_nhds p one_pos] with q hq
      rw [Metric.mem_ball, dist_eq_norm] at hq
      rw [h.eq r s l ht hp, h.eq r s l ht (A.near hp hq)]
      exact (h.taper hp).lip t ht q hq
    _ ≤ _ := by
      rw [s.norm_dirDerivWithin r hp, mul_comm (weight F p), mul_assoc]
      exact mul_le_mul_of_nonneg_left (l _ hp v) (norm_nonneg _)

private theorem dirDerivWithin_bound (ht : ‖t‖ < 1) (y v) :
    ‖dirDerivWithin univ v (sing A F f t) y‖ ≤ ‖t‖ * ‖v‖ := by
  by_cases hy : y ∈ (ring ∘ F) '' A.scope
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨u, rfl⟩ := ((s.lens r l).jac p hp).surjective v
    rw [← dirDerivWithin_univ]
    exact h.dirDerivWithin_inside r s l hp ht u
  have o := (s.lens r l).off_near ((placed r).mono (subset_univ _))
  have e : sing A F f t =ᶠ[𝓝 y] fun _ => 0 :=
    (eventually_mem_set.mpr (o.mem_nhds (Off.mk hy))).mono fun _ hy => spread_zero hy _
  rw [dirDerivWithin_univ, e.fderiv_eq]
  simp; positivity

/-- Each note extends into a pulse, given the basic placement and inverse bound. -/
theorem pulse : Pulse (sing A F f) where
  reg := h.song_reg r s l
  small t ht y := by
    by_cases hy : y ∈ (ring ∘ F) '' A.scope
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [h.eq r s l ht hp]
      exact ((h.taper hp).mono (r.weight_le hp)).small' ht
    rw [show sing A F f t y = 0 from spread_zero (Off.mk hy) _]
    simp
  lip t ht _ _ := along_le (h.slice r s l ht)
    (fun _ _ => h.dirDerivWithin_bound r s l ht _ _)
  jet t ht y := by
    by_cases hy : y ∈ (ring ∘ F) '' A.scope
    · obtain ⟨p, hp, rfl⟩ := hy
      exact (((h.taper hp).mono (r.weight_le hp)).jet t ht).congr
        ((eventually_mem_set.mpr (open_disk.isOpen.mem_nhds ht)).mono
          fun _ hd => h.eq r s l hd hp)
    exact (JetBound.const_of (by simp : ‖(0 : AsymptoticVector2)‖ ≤ 1)).congr
      (Eventually.of_forall fun _ => spread_zero (Off.mk hy) _)

end Note

/-! ## Correspondence to the push condition -/

/-- Horizontal displacement to reproduce. -/
def target (F : AsymptoticVector3 → AsymptoticVector3) (B C : 𝓡) (T : Leaf) : Signal :=
  fun t p => hor (F (p + seed F B C T t p) - F p)

/-- Simpler displacement using a vertical input shift. -/
def thread (F : AsymptoticVector3 → AsymptoticVector3) (C : 𝓡) : Signal :=
  fun t p => hor (F (slide F C t p) - F p)

/-- The input-leaf correction to add after threading. -/
def extra (F : AsymptoticVector3 → AsymptoticVector3) (B C : 𝓡) (T : Leaf) : Signal :=
  fun t p => target F B C T t p - thread F C t p

/-- Admissible input to the push problem, using the actual stretch
rather than a lower bound. -/
structure Test (A : Gate) (F : AsymptoticVector3 → AsymptoticVector3)
    (B C : 𝓡) (T : Leaf) : Prop where
  fast : 1 ≤ ‖C‖
  allowed : ∀ p ∈ A.scope, ‖B‖ ≤ ‖stretch F p‖ * ‖C‖
  periodic : A.curved → T.Periodic

variable {B C : 𝓡} {T : Leaf} (r : Rail A F)

theorem speed_ne (hc : 1 ≤ ‖C‖) : C ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hc)

theorem start_test {L : ℝ} (min : ∀ p ∈ A.scope, L ≤ ‖stretch F p‖)
    (hc : 1 ≤ ‖C‖) (hb : ‖B‖ ≤ L * ‖C‖) (per : A.curved → T.Periodic) :
    Test A F B C T :=
  ⟨hc, fun _ hp => hb.trans (mul_le_mul_of_nonneg_right (min _ hp) (norm_nonneg _)), per⟩

namespace Test

variable (h : Test A F B C T)
include h r

theorem bud (hp : p ∈ A.scope) : Bud p (seed F B C T) 1 :=
  ((r.bud_input hp h.fast (h.allowed p hp)).disp T).hor.triple (r.bud_tuck hp h.fast)

theorem live (hp : p ∈ A.scope) (ht : ‖t‖ < 1) : ‖B * tuck F C t p‖ < 1 :=
  ((r.bud_input hp h.fast (h.allowed p hp)).small' ht).trans_lt ht

theorem close (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    ‖p + seed F B C T t p - p‖ < 1 := by
  simpa using ((h.bud r hp).small' ht).trans_lt ht

theorem gap (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    ‖p + seed F B C T t p - slide F C t p‖ < 1 :=
  um_trans_lt' (h.close r hp ht) (r.slide_close hp h.fast ht)

theorem endpoint (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    F p + mk3 (target F B C T t p) (t / C) = F (p + seed F B C T t p) := by
  have e := r.local_latitude (r.slide_mem hp h.fast ht) (h.gap r hp ht) rfl
  refine ext_hor ?_ ?_
  · simp [target]
  · exact ((r.shift_wiggle hp (div_disk h.fast ht)).symm).trans e.symm

theorem seed_shift (c : A.curved) (hp : p ∈ A.scope) (ht : ‖t‖ < 1) {n} (hn : n ∈ cInt) :
    seed F B C T t (shift n p) = seed F B C T t p := by
  have tw : tuck F C t (shift n p) = tuck F C t p :=
    (r.deck c).wiggle_shift hn _ _
  rw [seed, seed, tw, h.periodic c _ (h.live r hp ht) n hn]

/-- Pair estimate on the input side, measuring separation in physical space. -/
theorem around (c : A.curved) (ht : ‖t‖ < 1) {q} (hp : p ∈ A.scope) (hq : q ∈ A.scope) :
    ‖seed F B C T t q - seed F B C T t p‖ ≤ ‖t‖ * ‖ring q - ring p‖ := by
  rcases lt_or_ge ‖ring q - ring p‖ 1 with d | d
  · obtain ⟨n, hn, e⟩ := ring_close (A.on_rim hp c) (A.on_rim hq c) d
    have k := (h.bud r hp).lip' ht (e.trans_lt d)
    rwa [e, h.seed_shift r c hq ht hn] at k
  · exact (um_sub ((h.bud r hq).small' ht) ((h.bud r hp).small' ht)).trans
      (le_mul_of_one_le_right (norm_nonneg _) d)

end Test

include r in
theorem canPush_of_pulse {L : ℝ} (min : ∀ p ∈ A.scope, L ≤ ‖stretch F p‖)
    (find : ∀ (B C : 𝓡) (T : Leaf), Test A F B C T →
      ∃ f, Pulse f ∧ ∀ p ∈ A.core, ∀ t, ‖t‖ < 1 → f t (ring (F p)) = target F B C T t p) :
    CanPush A F L := by
  intro B C hc hb T per
  have h := start_test min hc hb per
  obtain ⟨f, pulse, e⟩ := find B C T h
  refine ⟨pulse.leaf, pulse.periodic, fun p hp d ht => ?_⟩
  rw [pulse.stride, e p hp _ ht]
  simpa [seed, tuck, Leaf.stride, mul_div_cancel_left₀ _ (speed_ne hc)] using
    h.endpoint r (A.mem hp) ht

/-! ## Short case -/

include r
namespace Rail

theorem reg_tuck (hc : 1 ≤ ‖C‖) : RegularOn (uncurry (tuck F C)) (disk ×ˢ A.scope) :=
  r.reg_wiggle.comp (f := fun z : 𝓡 × AsymptoticVector3 => (z.2, z.1 / C)) (RegularOn.id.snd.prod
    (RegularOn.id.fst.div (.const C) (fun _ _ => speed_ne hc)))
    (fun _ hz => ⟨hz.2, div_disk hc hz.1⟩)

theorem reg_thread (hc : 1 ≤ ‖C‖) : RegularOn (uncurry (thread F C)) (disk ×ˢ A.scope) :=
  ((r.reg.after (RegularOn.id.snd.add (RegOn.mk3 (RegularOn.const _) (r.reg_tuck hc)))).sub
      (r.reg.after RegularOn.id.snd)).clm hor

theorem thread_shift (c : A.curved) {n} (hn : n ∈ cInt) (C t p) :
    thread F C t (shift n p) = thread F C t p := by
  simp only [thread, map_sub, slide, tuck]
  rw [(r.deck c).wiggle_shift hn, shift_commute _ n, (r.deck c).hor hn, (r.deck c).hor hn]

end Rail

namespace Test

variable (h : Test A F B C T)
include h

theorem reg_seed : RegularOn (uncurry (seed F B C T)) (disk ×ˢ A.scope) :=
  RegOn.mk3 ((T.reg.comp (((RegularOn.const B).mul (r.reg_tuck h.fast)).prod RegularOn.id.snd)
    (fun _ hz => h.live r hz.2 hz.1)).clm hor) (r.reg_tuck h.fast)

theorem reg_target : RegularOn (uncurry (target F B C T)) (disk ×ˢ A.scope) :=
  ((r.reg.after (RegularOn.id.snd.add (h.reg_seed r))).sub
    (r.reg.after RegularOn.id.snd)).clm hor

theorem echo_target (ht : ‖t‖ < 1) : Echo A (target F B C T t) := by
  intro c n hn p hp
  have next : shift n p + seed F B C T t (shift n p) = shift n (p + seed F B C T t p) := by
    rw [h.seed_shift r c hp ht hn]
    exact add_right_comm ..
  rw [target, target, map_sub, map_sub, next, (r.deck c).hor hn, (r.deck c).hor hn]

/-- For a short rail the whole target is a note. -/
theorem short (u : ∀ p ∈ A.scope, ‖stretch F p‖ = 1) :
    Note A F (target F B C T) where
  reg := h.reg_target r
  echo _ := h.echo_target r
  bud p hp := ((r.bud (u _ hp) hp (h.bud r hp)).hor).mono
    (by simp [weight, u p hp])

end Test

theorem Rail.push_short (s : Seated A F) (l : Lower A F)
    (u : ∀ p ∈ A.scope, ‖stretch F p‖ = 1) : CanPush A F 1 := by
  apply canPush_of_pulse r r.fast
  intro B C T h
  exact ⟨_, (h.short r u).pulse r s l, fun _ hp _ ht => (h.short r u).core r s l ht hp⟩

omit r

/-! ## Input contribution for long chains -/

namespace Test

variable (h : Test A F B C T) (k : Truss A F)
include h k

theorem extra_eq (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    extra F B C T t p =
      width F (slide F C t p) • hor (seed F B C T t p) := by
  rw [extra, target, thread, ← map_sub, sub_sub_sub_cancel_right,
    k.local_horizontal (k.toRail.slide_mem hp h.fast ht) (h.gap k.toRail hp ht) rfl,
    map_smul, map_sub, map_add, slide, hor_shift, add_sub_cancel_left]

theorem extra_note : Note A F (extra F B C T) where
  reg := (h.reg_target k.toRail).sub (k.toRail.reg_thread h.fast)
  echo t ht c n hn p hp := congrArg₂ (· - ·)
    (h.echo_target k.toRail ht c n hn p hp) (k.toRail.thread_shift c hn C t p)
  bud _ hp :=
    (k.bud_width (S := fun x => x) hp (fun _ _ => le_rfl) h.fast
      (h.bud k.toRail hp).hor).congr
        (fun _ ht _ hq => h.extra_eq k (A.near hp hq) ht)

end Test

/-- The long-chain goal reduces to pushing the vertical plot only. -/
theorem Truss.push_of_thread (k : Truss A F) (s : Seated A F)
    {L : ℝ} (min : ∀ p ∈ A.scope, L ≤ ‖stretch F p‖)
    (play : ∀ C : 𝓡, 1 ≤ ‖C‖ → ∃ f, Pulse f ∧
      ∀ p ∈ A.core, ∀ t, ‖t‖ < 1 → f t (ring (F p)) = thread F C t p) :
    CanPush A F L := by
  apply canPush_of_pulse k.toRail min
  intro B C T h
  obtain ⟨f, a, e⟩ := play C h.fast
  have n := h.extra_note k
  refine ⟨_, (n.pulse k.toRail s k.lower).add a, ?_⟩
  intro p hp t ht
  rw [e p hp t ht, n.core k.toRail s k.lower ht hp, extra, sub_add_cancel]

/-! ## Extension of a one-step difference -/

/-- Difference to telescope, for a step `S` and remaining map `G`. -/
def chime (H S G : AsymptoticVector3 → AsymptoticVector3) (C : 𝓡) : Signal :=
  fun t p => thread H C t p - thread G C t (S p)

namespace Factor

variable {D : Gate} {S G H : AsymptoticVector3 → AsymptoticVector3} (k : Factor A D S G H)
include k

theorem slide_lat (hp : p ∈ A.scope) (hc : 1 ≤ ‖C‖) (ht : ‖t‖ < 1) :
    ‖S (slide H C t p) - slide G C t (S p)‖ < 1 ∧
      S (slide H C t p) 2 = slide G C t (S p) 2 := by
  have ht' := div_disk hc ht
  have hd := k.last.wiggle_small (k.maps hp) ht'
  simp only [slide, tuck, k.wiggle_eq hp ht']
  exact ⟨um_trans_lt' (k.first.wiggle_step hp hd) (shift_near hd _),
    k.first.shift_wiggle hp hd⟩

/-- The key calculation: the contribution is width times a one-step displacement. -/
theorem chime_eq (g : Truss D G) (hp : p ∈ A.scope) (hc : 1 ≤ ‖C‖) (ht : ‖t‖ < 1) :
    chime H S G C t p =
      width G (slide G C t (S p)) • hor (S (slide H C t p) - S p) := by
  obtain ⟨d, e⟩ := k.slide_lat hp hc ht
  rw [chime, thread, thread, k.eq hp, k.eq (k.total.slide_mem hp hc ht),
    ← map_sub, sub_sub_sub_cancel_right,
    g.local_horizontal (k.last.slide_mem (k.maps hp) hc ht) d e, map_smul]
  simp only [map_sub, slide, hor_shift]

theorem chime_note (g : Truss D G) (dc : D.curved)
    (unit : ∀ p ∈ A.scope, ‖stretch S p‖ = 1)
    (hc : 1 ≤ ‖C‖) :
    Note A H (chime H S G C) where
  reg := by
    change RegularOn (fun z => uncurry (thread H C) z - uncurry (thread G C) (z.1, S z.2)) _
    exact (k.total.reg_thread hc).sub ((k.last.reg_thread hc).comp
      (f := fun z : 𝓡 × AsymptoticVector3 => (z.1, S z.2))
      (RegularOn.id.fst.prod
        (k.first.reg.after (f := fun z : 𝓡 × AsymptoticVector3 => z.2) RegularOn.id.snd))
        (fun _ hz => ⟨hz.1, k.maps hz.2⟩))
  echo _ _ ac n hn p _ := by
    obtain ⟨m, hm, e⟩ := k.first.deck ac n hn
    unfold chime
    rw [k.total.thread_shift ac hn, e, k.last.thread_shift dc hm]
  bud p hp := by
    have z : Bud p (fun _ _ => (0 : AsymptoticVector2)) 1 :=
      ⟨by intros; simp, by intros; rw [sub_self, norm_zero]; positivity,
        fun _ _ => .const_of (by simp)⟩
    rw [k.weight_eq hp (unit _ hp)]
    exact (g.bud_width (k.maps hp) (fun _ => k.first.lip_one (unit _ hp) hp) hc
      (k.first.bud (unit _ hp) hp (z.triple (k.total.bud_tuck hp hc))).hor).congr
      (fun _ ht _ hq => k.chime_eq g (A.near hp hq) hc ht)

end Factor

end VorticityPreparation.Asymptotic.Wind.Taper

end

end OAI.MathematicalPhysics.NavierStokes
