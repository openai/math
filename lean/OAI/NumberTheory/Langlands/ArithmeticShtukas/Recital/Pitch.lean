module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Veil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck
public import OAI.NumberTheory.Langlands.CellInterp
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-! # Row treble mood via stripe approximation -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open CategoryTheory.Langlands

open Cyc Treble Jensen BLine

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  [GenericKit.{0}] [LMS.CompletionTheory.{0}]
variable {p : Nat.Primes}

variable [VelocityKit.{0}] [Subsingleton (Eval C)]
variable {A : FB C}

/-- Isotropic regularity of the row rays. -/
structure Pitch (u : Tour p C) (σ : K p → Treble A) : Prop where
  law {y z : K p} {T : ℝ} : Good y → Good z → 0 < T →
    displacement 0 (sing (σ y) T) = displacement 0 (sing (σ z) T)
  sustain (T : ℝ) : 0 < T → ∃ R > (1 : ℝ), ∀ {y z}, Good z → Near (R * v z) y z →
    sing (σ y) (T * v z) = sing (σ z) (T * v z)
  mark {S U} : Guitar S U → Annular U → ∀ (a : ℤ_[p.val]ˣ) {T : ℝ}, 0 < T →
    CellMarkOn U (u.raw S U) (fun z => sing (σ (pow a z)) T)

omit [GenericKit] [LMS.CompletionTheory] [VelocityKit] in
lemma harm_const {U : Set (BLine (K p))} {f : K p → ℝ} (hU : IsOpen U)
    (c : ℝ) (h : ∀ z, pt z ∈ U → f z = c) : HarmOn U f := by
  apply (harmOn_const c).congr
  intro x hx
  exact ⟨U, hU.mem_nhds hx, fun z hz => (h z hz).symm⟩

omit [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory] [Subsingleton (Eval C)] in
lemma embed_lamp (x : Sb (gen C A)) {d : ℝ} (hd : 0 ≤ d) :
    (LForm.baseChart A).embed (lamp x d) = shift (stand x d) (-d) := by
  rw [stand, shine_ind x hd, glint, ← LForm.Chart.embed_shift]
  change _ = (LForm.baseChart A).embed (shift (shift (lamp x d) d) (-d))
  simp

namespace Pitch

variable [Rack.NatTransferWorks.{0,0}]
variable {u : Tour p C} {σ : K p → Treble A} (h : Pitch u σ)
include h

lemma mark_stand {S U} (g : Guitar S U) (ann : Annular U) (a : ℤ_[p.val]ˣ)
    (t : ℝ) {d : ℝ} (hd : 0 < d) :
    CellMarkOn U (u.raw S U) (fun z => stand ((σ (pow a z)).ge t) d) := by
  let s := σ (base p 0)
  have law {T : ℝ} (hT : 0 < T) {z} (hz : pt z ∈ U) :
      displacement 0 (sing (σ (pow a z)) T) = displacement 0 (sing s T) :=
    h.law ((pt_mem_punct.mp (g.punct_sub hz)).pow a) (good_base p 0) hT
  refine .of_approx g.isOpen fun b hb ε he => ?_
  obtain ⟨T,hT,k⟩ := approximates s t hd he
  refine ⟨fun z => band (σ (pow a z)) t d T, CellMarkOn.mono ?_ hb,
    fun z hz => by simpa only [mul_one] using k _ (cut_rank (law one_pos (hb hz))) 1 one_pos⟩
  unfold Treble.band
  refine CellMarkOn.shift ?_ (harmOn_const _)
  have top := (CellSignedOn.sup (.const (shift 0 (T*t-d))) ((h.mark g ann a hT).signed .pos)).mark
    (harm_const g.isOpen _ fun _ hz => cap_rank (law hT hz) _)
  exact ((top.signed .neg).inf (.const _)).mark
    (harm_const g.isOpen _ fun _ hz => shade_rank (law hT hz) (sub_le_self _ hd.le))

variable [Rack.TransferAPI.{0,0}]

lemma mark_var [CAT0 (LForm.base A).Cell] {S U} (g : Guitar S U) (ann : Annular U) (a : ℤ_[p.val]ˣ)
    (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    CellMarkOn U (u.raw S U) (fun z => stand ((σ (pow a z)).ge t) (d * v z)) := by
  obtain ⟨_,c,_,hc,bd⟩ := id ann
  let D := d * c + 1
  have hD : 0 < D := by unfold D; positivity
  have pos {z} (hz : pt z ∈ U) := pt_mem_punct.mp (g.punct_sub hz)
  have hb {z} (hz : pt z ∈ U) : d * v z ∈ Set.Icc 0 D :=
    ⟨mul_nonneg hd (pos hz).vpos.le,
      (mul_le_mul_of_nonneg_left (bd z hz).2 hd).trans (le_add_of_nonneg_right one_pos.le)⟩
  refine (CellMarkOn.interp (.const 0) (h.mark_stand g ann a t hD)
    (t:=fun z => d * v z / D) ?_ ?_ ?_).congr g.isOpen ?_
  · simp only [div_eq_inv_mul]
    exact (((harmOn_v.mono g.punct_sub).const_mul d).const_mul _)
  · exact fun z hz => ⟨div_nonneg (hb hz).1 hD.le, (div_le_one hD).mpr (hb hz).2⟩
  · apply harm_const g.isOpen (D^2 * rk ((σ (base p 0)).ge t))
    intro z hz
    rw [stand_sq _ hD.le, cut_rank (h.law ((pos hz).pow a) (good_base p 0) one_pos)]
  · intro z hz
    simp only [stand, ← ray_scale]
    exact Tits.interp_ray_div _ _ (hb hz).1 (hb hz).2

theorem mood (hu : u.Valid) (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    u.mixer.Mood (fun z => lamp ((σ z).ge t) (d * v z)) where
  mark hw a r := by
    refine hu.mark (fun S U g ann => cellMarkOn_asCell.mp ?_) hw
    have : CAT0 (LForm.base A).Cell := (LForm.baseCoord r.row).cat
    refine ((h.mark_var g ann a t hd).shift ((harmOn_v.mono g.punct_sub).const_mul d).neg).congr
      g.isOpen ?_
    intro z hz
    have hk := mul_nonneg hd (pt_mem_punct.mp (g.punct_sub hz)).vpos.le
    rw [r.row.asCell_point, Function.comp_apply, v_pow, embed_lamp _ hk]
  modest := by
    refine ⟨d, fun z hz => ?_⟩
    have hk := mul_nonneg hd hz.vpos.le
    exact ⟨BL.le_ofSb hk _, (BL.ofSb_le _).trans (le_shift _ hk)⟩
  tuneful ε he := by
    obtain rfl|hd' := hd.eq_or_lt
    · refine ⟨2, by norm_num, fun z hz y _ => ?_⟩
      have base (x : Sb (gen C A)) : lamp x 0 = BL.base A := by
        exact le_antisymm (BL.ofSb_le _) (by simpa [lamp] using BL.le_ofSb le_rfl (genRed 0 x))
      change rdist (lamp ((σ y).ge t) (_ * v y)) (lamp ((σ z).ge t) (_ * v z)) ≤ _
      rw [zero_mul, zero_mul, base, base, rdist_self]
      exact mul_nonneg he.le hz.vpos.le
    obtain ⟨T,hT,k⟩ := hear_gate (σ (base p 0)) t hd' he
    obtain ⟨R,hR,r⟩ := h.sustain T hT
    refine ⟨R,hR,fun z hz y hy => ?_⟩
    have hb := lt_mul_of_one_lt_left hz.vpos hR
    change rdist (lamp ((σ y).ge t) (_ * v y)) (lamp ((σ z).ge t) (_ * v z)) ≤ _
    rw [hy.v_eq hz hb]
    rw [rdist, ← (LForm.baseChart A).gap_embed, ← (LForm.baseChart A).gap_embed, ← rdist,
      embed_lamp _ (mul_nonneg hd hz.vpos.le), embed_lamp _ (mul_nonneg hd hz.vpos.le),
      rdist_shift_shift]
    exact k _ _ (h.law (hy.good hz hb) (good_base p 0) one_pos)
      (h.law hz (good_base p 0) one_pos) _ hz.vpos (r hz hy)

end Pitch
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
