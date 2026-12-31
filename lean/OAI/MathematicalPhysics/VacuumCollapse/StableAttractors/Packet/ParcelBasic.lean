module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst

-- internal

/-!
# Algebra of packet profiles

Starting from the class `Packed` in Burst.Pack, this develops:

* geometric properties of the `Shape`, `Heart` and assorted cutoffs;
* `Envelope` (envelope bounds and spatial tail, i.e. all conditions but narrow);
* `Packed` algebra including arbitrary weighted internal sums;
* sealing: replace the profile by `sealAt` (support in cage)
  without significantly changing its values on the box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology

open Ep (K H)
open Gauge
open PO -- internal

variable [Epoch]

section
variable [Ladder]
variable {p : ℋ Parcel} {x : ℋ (X 3)}

omit [Epoch] [Ladder] in
theorem Parcel.cases (p : ℋ Parcel) : Ev (p.ribbon = false) ∨ Ev (p.ribbon = true) := /-impl-/ by
  rw [← Ev.or_iff]
  evt []
  cases p.ribbon <;> simp

-- Keep Ladder assumption on geometric API for uniformity/stability.

set_option linter.unusedSectionVars false

theorem Shape.wide_pos (hp : Shape p) : Ev (0 < p.width) := /-impl-/ by
  evt [hp.wide 1] with h
  exact lt_of_lt_of_le (by norm_num) h

theorem Shape.wide_mag (hp : Shape p) : K.Mag 0 p.width := /-impl-/ by
  have hw : Ev (1 ≤ p.width) := by simpa only [Nat.cast_one] using hp.wide 1
  dust [hp.width, hw]

theorem Shape.rib (hp : Shape p) (hr : Ev (p.ribbon = true)) :
    Ev (0 < p.waist) ∧ H.Lo (-1) p.waist ∧ H.Bd (-0.7) p.waist ∧
    Ev (p.tone = (Ep.diffB * p.waist ^ 2)⁻¹) := /-impl-/ by
  have h := (hp.ribbon hr).2
  simp only [Ev.and_iff] at h
  obtain ⟨hl, hh, he⟩ := h
  have hw : Ev (0 < p.waist) := by evt [hl]; exact (inv_pos.mpr H.pos).trans_le hl
  exact ⟨hw, by dust [hl], by dust [hh, hw], he⟩

theorem Shape.tone_hi (hp : Shape p) : H.Bd 2 p.tone := /-impl-/ by
  rcases Parcel.cases p with hr|hr
  · dust [(hp.slow hr).1]
  · dust [hp.rib hr]

theorem Shape.tone_lo (hp : Shape p) : K.Lo 0 p.tone := /-impl-/ by
  rcases Parcel.cases p with hr|hr
  · dust [(hp.slow hr).1]
  · dust [hp.rib hr]

theorem Parcel.caps_s (hr : Ev (p.ribbon = false)) (i : Fin 3) : Ev (p.caps i = 1) := /-impl-/ by
  evt [hr]; simp [caps, hr]

theorem Parcel.caps_z (hr : Ev (p.ribbon = true)) : Ev (p.caps 0 = Ep.RI) := /-impl-/ by
  evt [hr]; simp [caps, hr]

theorem Parcel.caps_y (hr : Ev (p.ribbon = true)) (i : Fin 2) :
    Ev (p.caps i.succ = p.waist⁻¹) := /-impl-/ by
  evt [hr]; simp [caps, hr]

theorem Shape.caps_pos (hp : Shape p) : Ev (∀ i, 0 < p.caps i) := /-impl-/ by
  rcases Parcel.cases p with hr|hr
  · evt [hr]
    simp [Parcel.caps, hr]
  · evt [hr, (hp.rib hr).1] with hr hw
    simp only [Parcel.caps, hr, ite_true]
    exact Fin.cases (Real.rpow_pos_of_pos H.pos _) (fun _ => inv_pos.mpr hw)

theorem Shape.caps_lo (hp : Shape p) (i : Fin 3) : K.Lo 0 (p.caps i) := /-impl-/ by
  rcases Parcel.cases p with hr|hr
  · dust [Parcel.caps_s hr i]
  · induction i using Fin.cases with
    | zero => dust +defeq [Parcel.caps_z hr]
    | succ i => dust [hp.rib hr, Parcel.caps_y hr i]

theorem Shape.cap (hp : Shape p) (i : Fin 3) : K.g.Dom (p.caps i) p.tone := /-impl-/ by
  rcases Parcel.cases p with hr|hr
  · dust [hp.tone_lo, Parcel.caps_s hr i]
  · induction i using Fin.cases with
    | zero => dust +defeq [hp.rib hr, Parcel.caps_z hr]
    | succ i => dust [hp.rib hr, Parcel.caps_y hr i]

theorem Shape.caps_hi (hp : Shape p) : K.g.Dom p.caps p.tone := /-impl-/
  Dom.pi hp.cap

theorem Shape.box_size (hp : Shape p) (hx : Ev (x ∈ p.box)) : K.Bd 0 x := /-impl-/ by
  dust [hp.width, show Ev (‖x‖ ≤ 4 * p.width) from hx]

theorem Shape.box_tile (hp : Shape p) : Ev (p.box ⊆ Net.tile) := /-impl-/ by
  have hs : Ev (4 * p.width ≤ Real.pi * Net.rad) := by
    unfold Net.rad
    dust [hp.width, Real.pi_pos]
  evt [hs]
  exact fun _ hx => le_trans hx hs

theorem Shape.cage_box (hp : Shape p) : Ev (p.cage ⊆ interior p.box) := /-impl-/ by
  evt [hp.wide_pos] with hw
  intro y hy
  have h4 : p.width < 4 * p.width := by linarith
  exact mem_interior_iff_mem_nhds.mpr <|
    (gt_mem_nhds (hy.1.trans_lt h4) |> continuous_norm.continuousAt.eventually).mono
      fun _ hz => hz.le

open Parcel

theorem Shape.cut (hp : Shape p) (x : ℋ (X 3)) :
    K.g.Sym ⊤ p.cut x p.caps 1 := /-impl-/ by
  have hc : K.g.Sym ⊤ (cubeBell p.width) x p.caps 1 :=
    cube fun i => by dust [hp.wide_mag, hp.caps_lo i]
  have hd : K.g.Sym ⊤ (fun y => cubeBell (2*p.width⁻¹) (X.tail y)) x p.caps 1 :=
    sym_cube fun i => drift_coord i.succ (by dust [hp.wide_mag, hp.caps_lo i.succ])
  let g : ℋ (X 3 → ℝ) := fun y =>
    bell ((y 0 - p.label 0) / (0.9 * Ep.shutter)) * cubeBell p.win (X.tail (y-p.label))
  have he : K.g.Sym ⊤ (fun y => if p.ribbon then g y else 1) x p.caps 1 := by
    rcases Parcel.cases p with hr|hr
    · refine (Sym.const Dom.refl).congr ?_
      evt [hr]; exact Eventually.of_forall fun _ => by simp [hr]
    · refine ((Sym.mul (g := fun y => cubeBell p.win (X.tail (y-p.label)))
        (sym_bell (f := fun y => y 0 - p.label 0) (r := 0.9 * Ep.shutter) ?_)
        (sym_cube ?_)).mono (by dust [])).congr ?_
      · exact (drift_coord 0 (by dust [Parcel.caps_z hr])).sub (Drift.const _)
      · exact fun i => (drift_coord i.succ (by
          unfold win; dust [Parcel.caps_y hr i, hp.rib hr])).sub (Drift.const _)
      · evt [hr]; exact Eventually.of_forall fun _ => ite_eq_left hr
  exact ((hc.mul ((Sym.const Dom.refl).sub hd)).mul he).mono (by dust [])

omit [Ladder] in
theorem Parcel.closed_cage [Cur] (p : Parcel) : IsClosed p.cage := /-impl-/ by
  refine (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const X.continuous_tail.norm).inter ?_)
  change IsClosed {y | p.ribbon = true → _}
  cases p.ribbon
  · simp
  · simp only [true_implies]
    exact (isClosed_le ((continuous_apply _).sub continuous_const).abs continuous_const).inter
      (isClosed_le (X.continuous_tail.comp (continuous_id.sub continuous_const)).norm
        continuous_const)

theorem Shape.win_pos (hp : Shape p) : Ev (p.ribbon = true → 0 < p.win) := /-impl-/ by
  rw [Ev.imp_iff]
  intro hr
  evt [(hp.rib hr).1] with hw
  exact Real.rpow_pos_of_pos hw _

theorem Shape.cut_off (hp : Shape p) :
    Ev (∀ y, y ∉ p.cage → p.cut =ᶠ[𝓝 y] 0) := /-impl-/ by
  evt [hp.wide_pos, hp.win_pos] with hw hv
  intro x hx
  refine mem_of_superset ((closed_cage p).isOpen_compl.mem_nhds hx) ?_
  intro y hy
  change p.cut y = 0
  unfold Parcel.cut
  change y ∉ p.cage at hy
  simp only [cage, mem_ofPred_eq, not_and_or, not_le] at hy
  rcases hy with h|h|h
  · rw [cube_zero hw h, zero_mul, zero_mul]
  · have h2 := inv_pos.mpr hw
    rw [cube_one (w := 2 * _) (by positivity) (by linarith only [h, h2]), sub_self, mul_zero, zero_mul]
  · push Not at h
    obtain ⟨hr, h⟩ := h
    have hs : 0 < Ep.shutter := Real.rpow_pos_of_pos H.pos _
    rw [ite_eq_left hr]
    by_cases hf : |y 0 - p.label 0| ≤ 0.9 * Ep.shutter
    · rw [cube_zero (hv hr) (h hf), mul_zero, mul_zero]
    · rw [bell_large (by positivity) (le_of_not_ge hf), zero_mul, mul_zero]

/-- In the heart, sealing is the identity. -/
theorem Heart.cut (h : Heart p x) (hp : Shape p) :
    Ev (p.cut =ᶠ[𝓝 x] fun _ => 1) := /-impl-/ by
  have hw := hp.wide_pos
  have hc : Ev (‖x‖ < 0.99 * p.width) := by
    evt [hw, h.small 2] with hw hs
    push_cast at hs
    linarith only [hs, hw]
  have hd : Ev (2 * p.width⁻¹ < ‖X.tail x‖) := by
    evt [hw, h.off 3] with hw ho
    rw [← div_eq_mul_inv, div_lt_iff₀ hw]
    exact lt_of_lt_of_le (by norm_num) ho
  have he : Ev (p.ribbon = true →
      |x 0 - p.label 0| < 0.99 * (0.9 * Ep.shutter) ∧
      ‖X.tail (x-p.label)‖ < 0.99 * p.win) := by
    rw [Ev.imp_iff]
    intro hr
    refine Ev.and_iff.mpr ⟨?_, ?_⟩
    · evt [h.shutter hr 100] with hs
      have hs' : 0 < Ep.shutter := Real.rpow_pos_of_pos H.pos _
      rw [← mul_assoc]
      exact hs.trans_lt (mul_lt_mul_of_pos_right (by norm_num) hs')
    · have hm : Ev (0 < 0.99 * p.win) := by
        evt [hr, hp.win_pos] with hr hw
        exact mul_pos (by norm_num) (hw hr)
      unfold win at hm ⊢
      dust [hp.rib hr, h.ribbon hr, hm]
  evt [hw, hc, hd, he, hp.win_pos] with hw hc hd he hv
  have he' : ∀ᶠ y in 𝓝 x, p.ribbon = true →
      |y 0 - p.label 0| < 0.99 * (0.9 * Ep.shutter) ∧ ‖X.tail (y-p.label)‖ < 0.99 * p.win := by
    by_cases hr : p.ribbon = true
    · simp only [hr, true_implies]
      refine Eventually.and ?_ ?_
      · exact ((continuous_apply _).sub continuous_const).abs.continuousAt.eventually
          (gt_mem_nhds (he hr).1)
      · exact (X.continuous_tail.comp (continuous_id.sub continuous_const)).norm.continuousAt.eventually
          (gt_mem_nhds (he hr).2)
    · simp [hr]
  filter_upwards [he', continuous_norm.continuousAt.eventually (gt_mem_nhds hc),
    X.continuous_tail.norm.continuousAt.eventually (lt_mem_nhds hd)] with y he hc hd
  rw [Parcel.cut, cube_one hw hc.le, cube_zero (by positivity) hd, sub_zero, one_mul, one_mul]
  split
  · rename_i hr
    have hs : 0 < Ep.shutter := Real.rpow_pos_of_pos H.pos _
    rw [bell_small (by positivity) (he hr).1.le, cube_one (hv hr) (he hr).2.le, one_mul]
  · rfl

theorem Heart.cage (h : Heart p x) (hp : Shape p) :
    Ev (x ∈ p.cage) := /-impl-/ by
  evt [h.cut hp, hp.cut_off] with hc hd
  by_contra hn
  exact one_ne_zero (hc.symm.trans (hd _ hn)).eq_of_nhds

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {p : ℋ Parcel} {x : ℋ (X 3)} {A B : ℋ ℝ} {f g : ℋ (X 3 → E)}

open Parcel

/-- Packed without the narrow-band condition. -/
structure Envelope (p : ℋ Parcel) (f : ℋ (X 3 → E)) (A : ℋ ℝ) : Prop where
  env (x : ℋ (X 3)) (hx : Ev (x ∈ p.box)) : K.g.Sym ⊤ (p.peel f) x p.caps A
  tail (x : ℋ (X 3)) (hx : Ev (x ∈ p.box)) (_ : ¬ Heart p x) : Dust (f x) A

theorem Packed.envelope (hf : Packed p f A) : Envelope p f A := /-impl-/
  ⟨hf.env, hf.tail⟩

omit [Epoch] in
theorem Parcel.dom_peel :
    K.g.Dom (p.peel f x) A ↔ K.g.Dom (f x) A := /-impl-/ by
  have he : Ev (‖p.peel f x‖ = ‖f x‖) := by
    evt []; rw [peel, norm_smul, cis_norm, one_mul]
  constructor <;> intro h <;> dust [h, he]

namespace Envelope

theorem packed (hf : Envelope p f A)
    (hn : ∀ k : ℋ Net.Key, Ev (k ∈ Net.keys) → ¬ Tuned p (Net.eta k 0) →
       Dust (p.hear f k) A) :
    Packed p f A := /-impl-/
  ⟨hf.env, hf.tail, hn⟩

theorem val (hf : Envelope p f A) (hx : Ev (x ∈ p.box)) : K.g.Dom (f x) A := /-impl-/
  dom_peel.mp (hf.env x hx).val

theorem mono (hf : Envelope p f A) (h : K.g.Dom A B) : Envelope p f B := /-impl-/
  ⟨fun x hx => (hf.env x hx).mono h, fun x hx ht => by dust [hf.tail x hx ht, h]⟩

theorem congr (hf : Envelope p f A)
    (he : Ev (∀ x ∈ p.box, f =ᶠ[𝓝 x] g)) :
    Envelope p g A := /-impl-/ by
  refine ⟨fun x hx => (hf.env x hx).congr ?_, fun x hx ht => (hf.tail x hx ht).congr ?_⟩
  · evt [he, hx]
    filter_upwards [he x hx] with y hy
    rw [peel, peel, hy]
  · evt [he, hx]
    exact (he x hx).eq_of_nhds

theorem clm (hf : Envelope p f A) {L : ℋ (X 3 → E →L[ℂ] F)}
    (h : ∀ x : ℋ (X 3), Ev (x ∈ p.box) → K.g.Sym ⊤ L x p.caps B) :
    Envelope p (fun x => L x (f x)) (B*A) := /-impl-/ by
  refine ⟨fun x hx => (sym_eval (h x hx) (hf.env x hx)).congr ?_,
    fun x hx ht => dust_eval (h x hx).val (hf.tail x hx ht)⟩
  evt []
  exact Eventually.of_forall fun _ => (map_smul _ _ _).symm

theorem smul (hf : Envelope p f A) {a : ℋ (X 3 → ℝ)}
    (h : ∀ x : ℋ (X 3), Ev (x ∈ p.box) → K.g.Sym ⊤ a x p.caps B) :
    Envelope p (fun x => a x • f x) (B*A) := /-impl-/
  hf.clm (fun x hx => (h x hx).clm (mulR E))

end Envelope

namespace Packed

theorem val (hf : Packed p f A) (hx : Ev (x ∈ p.box)) : K.g.Dom (f x) A := /-impl-/
  hf.envelope.val hx

theorem mono (hf : Packed p f A) (h : K.g.Dom A B) : Packed p f B := /-impl-/
  (hf.envelope.mono h).packed fun k hk ht => by dust [hf.narrow k hk ht, h]

theorem clm (hf : Packed p f A) {L : ℋ (E →L[ℂ] F)} (hL : K.g.Dom L B) :
    Packed p (fun x => L (f x)) (B * A) := /-impl-/ by
  refine (hf.envelope.clm (fun _ _ => Sym.const hL)).packed fun k hk ht => ?_
  exact (dust_eval hL (hf.narrow k hk ht)).congr (Ev.all (hear_map _ _ _ _).symm)

theorem fixed (hf : Packed p f A) (L : E →L[ℂ] F) :
    Packed p (fun x => L (f x)) A := /-impl-/
  (hf.clm (B := 1) (L := L) (by dust [])).mono (by dust [])

theorem smul (hf : Packed p f A) {a : ℋ ℂ} (ha : K.g.Dom a B) :
    Packed p (fun x => a • f x) (B * A) := /-impl-/
  hf.clm (ha.clm (mulC E))

theorem real_smul (hf : Packed p f A) {a : ℋ ℝ} (ha : K.g.Dom a B) :
    Packed p (fun x => a • f x) (B * A) := /-impl-/
  hf.clm (ha.clm (mulR E))

theorem zero : Packed p (fun _ => (0 : E)) A := /-impl-/ by
  refine ⟨fun _ _ => ?_, fun _ _ _ => Dust.zero, fun k _ _ => ?_⟩
  · unfold peel
    simp only [smul_zero]
    exact Sym.zero
  · exact Dust.zero.congr (Ev.all (map_zero (ear _ _)).symm)

theorem add (hf : Packed p f A) (hg : Packed p g A) :
    Packed p (fun x => f x + g x) A := /-impl-/ by
  refine ⟨fun x hx => ((hf.env _ hx).add (hg.env _ hx)).congr ?_,
    fun _ hx ht => (hf.tail _ hx ht).add (hg.tail _ hx ht),
    fun k hk ht => ((hf.narrow _ hk ht).add (hg.narrow _ hk ht)).congr
      (Ev.all (map_add (ear p k) f g).symm)⟩
  evt []
  exact Eventually.of_forall fun _ => smul_add _ _ _

theorem neg (hf : Packed p f A) : Packed p (fun x => -f x) A := /-impl-/
  hf.fixed (-ContinuousLinearMap.id _ _)

theorem sub (hf : Packed p f A) (hg : Packed p g A) :
    Packed p (fun x => f x - g x) A := /-impl-/ by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Weighted sum over an arbitrary internal index set. -/
theorem hsum {ι : Type} {s : ℋ (Finset ι)} {w : ℋ (ι → ℝ)} {F : ℋ (ι → X 3 → E)}
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Packed p (F i) (w i))
    (hw : K.g.Dom (∑ i ∈ s, |w i|) A) :
    Packed p (fun x => ∑ i ∈ s, F i x) A := /-impl-/ by
  apply mono (h := hw)
  constructor
  · intro x hx
    refine (sym_hsum (f := fun i => p.peel (F i))
      (fun i hi => (h i hi).env x hx) Dom.refl).congr ?_
    evt []
    exact Eventually.of_forall fun y => Finset.smul_sum
  · intro x hx ht
    exact Dust.hsum fun i hi => (h i hi).tail x hx ht
  · intro k hk ht
    refine (Dust.hsum (f := fun i => p.hear (F i) k)
      (fun i hi => (h i hi).narrow k hk ht)).congr ?_
    evt []
    rw [show (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, F i by ext; rw [Finset.sum_apply]]
    exact (map_sum (ear p k) F s).symm

theorem sum {ι : Type} {s : ℋ (Finset ι)} {F : ℋ (ι → X 3 → E)}
    (hs : K.Bd 0 (fun [_] => (s.card : ℝ)))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Packed p (F i) A) :
    Packed p (fun x => ∑ i ∈ s, F i x) A := /-impl-/
  hsum (w := fun _ => A) h (weight_const hs)

end Packed

variable [Ladder]

theorem Shape.phase_drift (hp : Shape p) (x : ℋ (X 3)) :
    K.g.Drift ⊤ p.phase x (fun _ => p.tone) 1 := /-impl-/
  drift_grad (hp.phase x) fun i => (hp.grad x i).cost hp.cap

theorem Shape.peel_sym (hp : Shape p)
    (h : K.g.Sym ⊤ (p.peel f) x p.caps A) :
    K.g.Sym ⊤ f x (fun _ => p.tone) A := /-impl-/ by
  refine (((sym_cis (hp.phase_drift x)).smul (h.cost hp.cap)).mono (by dust [])).congr ?_
  evt []
  filter_upwards with y
  rw [peel, smul_smul, cis_cancel, one_smul]

theorem Envelope.sym (hf : Envelope p f A) (hp : Shape p) (hx : Ev (x ∈ p.box)) :
    K.g.Sym ⊤ f x (fun _ => p.tone) A := /-impl-/
  hp.peel_sym (hf.env _ hx)

theorem Shape.seal_off (hp : Shape p) (hx : ¬ Ev (x ∈ p.box)) :
    Ev (p.sealAt f =ᶠ[𝓝 x] 0) := /-impl-/ by
  evt [Ev.not_iff.mpr hx, hp.cage_box, hp.cut_off] with hx hs hc
  filter_upwards [hc _ (fun h => hx (interior_subset (hs h)))] with y hy
  simp only [sealAt, hy, Pi.zero_apply, zero_smul]

theorem Shape.hear_dom (hp : Shape p)
    (h : ∀ y : ℋ (X 3), Ev (y ∈ p.box) → K.g.Dom (f y) A) (k : ℋ Net.Key) :
    K.g.Dom (p.hear f k) A := /-impl-/ by
  have hs (y : ℋ (X 3)) : K.g.Dom (p.sealAt f y) A := by
    by_cases hy : Ev (y ∈ p.box)
    · exact ((hp.cut y).val.smul (h y hy)).trans (by dust [])
    · exact Dom.zero.congr (by evt [hp.seal_off (f := f) hy] with he; exact he.eq_of_nhds.symm)
  exact dom_ft (fun i _ => hs _) _

theorem Shape.hear_sub (hp : Shape p)
    (h : ∀ y : ℋ (X 3), Ev (y ∈ p.box) → K.g.Dom (f y - g y) A) (k : ℋ Net.Key) :
    K.g.Dom (p.hear f k - p.hear g k) A := /-impl-/
  (hp.hear_dom (f := fun y => f y - g y) h k).congr (Ev.all (map_sub (ear p k) f g))

namespace Envelope

theorem of_dust (hf : Envelope p f A) (hp : Shape p) (hg : Packed p g A)
    (h : ∀ y : ℋ (X 3), Ev (y ∈ p.box) → Dust (f y - g y) A) :
    Packed p f A := /-impl-/ by
  refine hf.packed (fun k hk ht => ?_)
  have he : Dust (p.hear f k - p.hear g k) A :=
    fun r => hp.hear_sub (fun y hy => h y hy r) _
  dust [he, hg.narrow k hk ht]

theorem «seal» (hf : Envelope p f A) (hp : Shape p) : Envelope p (p.sealAt f) A := /-impl-/
  (hf.smul (fun y _ => hp.cut y)).mono (by dust [])

theorem dust_seal (hf : Envelope p f A) (hp : Shape p) (hx : Ev (x ∈ p.box)) :
    Dust (p.sealAt f x - f x) A := /-impl-/ by
  by_cases ht : Heart p x
  · apply Dust.of_eq
    evt [ht.cut hp] with he
    rw [sealAt, he.eq_of_nhds, one_smul]
  · exact ((hf.seal hp).tail _ hx ht).sub (hf.tail _ hx ht)

end Envelope

theorem Envelope.seal_env (hf : Envelope p f A) (hp : Shape p) (x : ℋ (X 3)) :
    K.g.Sym ⊤ (p.peel (p.sealAt f)) x p.caps A := /-impl-/ by
  by_cases hx : Ev (x ∈ p.box)
  · exact (hf.seal hp).env x hx
  · refine Sym.zero.congr ?_
    evt [hp.seal_off (f := f) hx] with he
    filter_upwards [he] with y hy
    rw [peel, hy, Pi.zero_apply, smul_zero]

theorem Envelope.seal_tail (hf : Envelope p f A) (hp : Shape p) (x : ℋ (X 3))
    (ht : ¬ Heart p x) :
    Dust (p.sealAt f x) A := /-impl-/ by
  by_cases hx : Ev (x ∈ p.box)
  · exact (hf.seal hp).tail x hx ht
  · exact Dust.zero.congr (by evt [hp.seal_off (f := f) hx] with he; exact he.eq_of_nhds.symm)

namespace Packed

/-- Forget phase/envelope: packed implies ordinary `Sym` at the tone caps. -/
theorem sym (hf : Packed p f A) (hp : Shape p) (hx : Ev (x ∈ p.box)) :
    K.g.Sym ⊤ f x (fun _ => p.tone) A := /-impl-/
  hf.envelope.sym hp hx

theorem congr (hf : Packed p f A) (hp : Shape p)
    (he : Ev (∀ x ∈ p.box, f =ᶠ[𝓝 x] g)) :
    Packed p g A := /-impl-/ by
  refine (hf.envelope.congr he).of_dust hp hf fun y hy => Dust.of_eq ?_
  evt [he, hy]
  exact (he _ hy).eq_of_nhds.symm

theorem dust_seal (hf : Packed p f A) (hp : Shape p) (hx : Ev (x ∈ p.box)) :
    Dust (p.sealAt f x - f x) A := /-impl-/
  hf.envelope.dust_seal hp hx

theorem «seal» (hf : Packed p f A) (hp : Shape p) :
    Packed p (p.sealAt f) A := /-impl-/
  (hf.envelope.seal hp).of_dust hp hf (fun _ => hf.dust_seal hp)

end Packed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
