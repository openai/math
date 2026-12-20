module
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Desk
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
open Mix Sheet LitMult

variable {W : Coh}

section
open OAI.NumberTheory.HeckeWeil.AR Arr


lemma slope {A B : W.C.Ob} {s : ℝ} {f : W.C.Arr}
    (h : W.Semi A s) (b : W.Bundle B) (hf : f :ₒ A ⟶ B) (e : (W.η.arr f).Epi) :
    s * W.r B ≤ W.d B := by
  have u : W.η.arr f :ₒ W.η.ob A ⟶ W.η.ob B := by wt
  have k := h.bundle.reg_ker hf.src
  have v := W.map_supermod hf h.bundle.reg_full b.reg_bot
  rw [comap_bot, bot_sup_eq, inf_of_le_right k.le, map_full u.src, e.im,
    u.tgt, W.deg_full, b.deg_bot, W.deg_full, h.eq, add_zero] at v
  have r : W.r B + len (W.η.arr f).ker = W.r A := by
    have := (W.η.arr f).len_add_ker
    rwa [e.len_eq, u.src, u.tgt] at this
  rw [← r, mul_add] at v
  linarith only [v, h.le k]


/-- Given a column (f₀,f₁) and its cokernel p, if generic
maps gᵢ satisfy compatibility, are jointly spanning, and integral,
then the row (g₁,-g₀) induces an integral generic epi from the
cokernel. -/
lemma factor [W.Strict] {X Y B : W.C.Ob} {f₀ f₁ p : W.C.Arr} {g₀ g₁ : W.G.Arr}
    (a : f₀ :ₒ X ⟶ Y) (b : f₁ :ₒ X ⟶ Y)
    (ex : ShortExact (f₀.pair f₁) p)
    (ha : W.Integral Y B g₀) (hb : W.Integral Y B g₁)
    (cross : g₀ ⊚ W.η.arr f₁ = g₁ ⊚ W.η.arr f₀)
    (cover : (W.η.ob B).full ≤ g₀.im ⊔ g₁.im) :
    ∃ u, (u :ₒ p.tgt ⟶ B) ∧ (W.η.arr u).Epi := by
  obtain ⟨x,hx,rfl⟩ := ha.lift
  obtain ⟨y,hy,rfl⟩ := hb.lift
  have heq : x ⊚ f₁ = y ⊚ f₀ := by
    refine ha.right.ext (A := X) (by wt) (by wt) ?_
    rwₒ [W.η.arr_compT, W.η.arr_compT, cross]
  let r := y.copair (-x)
  have hr : r :ₒ Y ⊞ Y ⟶ B := by unfold r; wt
  have hm : (f₀.pair f₁).tgt = r.src := by wt
  have hk : p.ker ≤ r.ker := by
    rw [← ex.eq, ← comp_eq_zero_iff hm]
    unfold r

    rwₒ [copair_pair, neg_comp, heq, add_neg_arr]
    congr 1
  obtain ⟨u,hu,eu⟩ := (exists_eq_comp_iff ex.epi (hm.symm.trans ex.mid)).mpr hk
  rw [hr.tgt] at hu
  refine ⟨u,hu,Epi.of_comp (f := W.η.arr p) ?_⟩
  rwₒ [← W.η.arr_compT, eu]
  refine le_antisymm (im_le_full _) ?_
  rw [W.η.tgt_arr, hr.tgt]
  unfold r
  rwₒ [W.η.arr_copairT, W.η.arr_negT, im_copair, im_neg, sup_comm]
  exact cover

end


variable {a : ℕ} {T : Tower} {M : Mix T W a}
variable [T.Bridge] {ι : Type} [Fintype ι]
variable {b : Frame a} {A L : HMat ℕ} {d : ι → HMat ℕ} {m : ι → LitMult T.E} {h C : ℝ}
variable {t : Ticket M b A h} {k : Pair T (A.onSet b.mark) L d m C}

structure Rig (t : Ticket M b A h) (k : Pair T (A.onSet b.mark) L d m C) : Prop where
  step : L.Step
  width : L.Width b.mark
  space : b.Fits A ((4:ℚ) • L)
  support : ∀ i, t.Support (d i) (m i)

namespace Rig

-- Keep the rig parameter uniform.
set_option linter.unusedSectionVars false

open Sheet.Arr
local notation "π" => W.η.arr t.p
local notation "pen" => M.pen b
local notation "τ" => k.τ
local notation "φ" => k.φ
local notation "ψ" => fun i => rep T L (k.φ i)
local notation "Δ" => dbl L

variable (r : Rig t k)
include r

lemma two : (Δ).Step := by
  rw [dbl, ← two_smul ℚ]
  exact r.step.rat_smul (by norm_num)

lemma twice : (Δ).Width b.mark := r.width.add r.width

lemma fits {q : ℚ} (hq : q ≤ 4) : b.Fits A (q • L) :=
  r.space.mono (r.width.rat_smul _) (smul_le_smul_of_nonneg_right hq r.step.nonneg)

lemma f1 : b.Fits A L := by simpa using r.fits (show 1 ≤ 4 by norm_num)

lemma f2 : b.Fits A Δ := by
  simpa only [dbl, two_smul] using r.fits (show 2 ≤ 4 by norm_num)

lemma f3 : b.Fits A (L+Δ) := by
  rw [show L+Δ = (3:ℚ) • L by unfold dbl; module]
  exact r.fits (by norm_num)

lemma f12 : b.Fits (A-L) Δ :=
  ⟨r.f1.sub, by rw [sub_sub]; exact r.f3.sub, r.twice.on⟩

lemma ok4 : b.OK ((A-Δ)-Δ) := by
  rw [sub_sub, show Δ+Δ = (4:ℚ) • L by unfold dbl; module]
  exact r.space.sub

lemma ok : b.OK (A+L) := t.ok.add_nonneg (r.width.mono b.mark_sub) r.step.nonneg

lemma mem (i) : φ i ∈ T.H Δ :=
  match i with
  | false => k.pen.left
  | true => k.pen.right

lemma admτ (i) : Adm L (τ i) := (k.good i).adm
lemma admψ [Tower.BaseMultAPI] [T.Levels] (i) : Adm Δ (ψ i) :=
  T.adm_baseMult r.twice.allowed (r.mem i)


variable [W.Coords] [M.Core]

lemma ex {S} (ho : b.OK S) : (pen).ExAt S Δ (φ false) (φ true) :=
  (M.ex ho.valid).exAt (ho.mem M)
    ((M.supp ho.valid).symm ▸ (r.twice.mono b.mark_sub).on) r.two k.pen

lemma stationary {S} (hs : b.Fits S Δ) (i) :
    M.mult b S Δ (ψ i) = W.η.arr ((pen).map (S-Δ) S (φ i)) :=
  M.mult_baseMult hs (r.mem i)

/-- Marker maps span at the quotient width. -/
lemma span :
    (W.η.ob (M.obj b A)).full =
      (M.mult b A Δ (ψ true)).im ⊔ (M.mult b A Δ (ψ false)).im := by
  rw [r.stationary r.f2, r.stationary r.f2]
  have e := (r.ex r.ok4).epi
  rw [Pen.row, sub_add_cancel, sub_add_cancel] at e
  have h := (W.η.epi_arrT e).im
  rwₒ [W.η.tgt_arr, W.η.arr_copairT, W.η.arr_negT, im_copair, im_neg] at h
  simpa using h.symm

local notation "g" => fun i => π ⊚ M.mult b A L (k.τ i)
lemma integral (i) :
    W.Integral (M.obj b (A-L)) ((W.place none).shift C t.B) (g i) :=
  ((W.place none).integral_shift C |>.mpr
    (W.integral_eta (M.bundle t.ok) t.bundle t.on)).comp
    (M.integral r.f1 (k.good i))


variable [M.Transfer] [Tower.BaseMultAPI] [T.Levels]

lemma cover_one (i) :
    (M.mult b A Δ (ψ i)).im ≤ (M.mult b A L (τ i)).im ⊔ (π).ker := by
  have ff : ∀ j, b.Fits A (also d L j)
    | none => r.f1
    | some j => (r.support j).fits
  have aa : ∀ j, Adm (also d L j) (also m (τ i) j)
    | none => r.admτ i
    | some j => (r.support j).adm
  refine (M.im_le r.f2 (r.admψ i) ff aa (k.cover i)).trans (Finset.sup_le ?_)
  rintro (_|j) -
  · exact le_sup_left
  · exact (r.support j).kill.trans le_sup_right

lemma cover :
    (W.η.ob ((W.place none).shift C t.B)).full ≤ (g false).im ⊔ (g true).im := by
  have e : (π).map (W.η.ob (M.obj b A)).full = (W.η.ob t.B).full := by
    rw [map_full (by rw [W.η.src_arr, t.on.src]),
      (W.η.epi_arrT t.epi).im, W.η.tgt_arr, t.on.tgt]
  rw [(W.place none).eta_shift, ← e, r.span, Arr.map_sup, sup_comm]
  suffices ∀ i, (π).map (M.mult b A Δ (ψ i)).im ≤ (g i).im from sup_le_sup (this _) (this _)
  intro i
  refine ((π).map_mono (r.cover_one i)).trans ?_
  rw [Arr.map_sup, map_ker, sup_bot_eq, im_comp]

/-- The determinant image inclusion, in additive-difference form. -/
lemma vanishing {x y : LitMult T.E}
    (hx : Adm (L+Δ) x) (hy : Adm (L+Δ) y)
    (hv : ImgLE (A.onSet b.mark) (L+Δ) (x-y) d m) :
    π ⊚ M.mult b A (L+Δ) x = π ⊚ M.mult b A (L+Δ) y := by
  have hl : (M.mult b A (L+Δ) (x-y)).im ≤ (π).ker :=
    (M.im_le r.f3 (hx.sub hy)
      (fun i => (r.support i).fits) (fun i => (r.support i).adm) hv).trans
      (Finset.sup_le fun i _ => (r.support i).kill)
  have hz := (comp_eq_zero_iff (by rw [tgt_mult, W.η.src_arr, t.on.src])).mpr hl
  rw [show x = y + (x-y) by abel,
    M.mult_add r.f3 hy (hx.sub hy),
    comp_add _ ⟨by simp, by simp⟩,
    hz, add_zero_arr]

local notation "u" => A-L-Δ
lemma expand (i j) :
    π ⊚ M.mult b A (L+Δ) (τ i * ψ j) =
      g i ⊚ W.η.arr ((pen).map u (A-L) (φ j)) := by
  rw [M.mult_mul r.f1 r.f12 (r.admτ i) (r.admψ j), r.stationary r.f12, comp_assoc]

lemma cross :
    g false ⊚ W.η.arr ((pen).map u (A-L) (φ true)) =
      g true ⊚ W.η.arr ((pen).map u (A-L) (φ false)) := by
  rw [← r.expand, ← r.expand]
  exact r.vanishing ((r.admτ _).mul (r.admψ _))
    ((r.admτ _).mul (r.admψ _)) k.vanish

/-- Apply two-map factorization at the higher Koszul complex. -/
lemma lift :
    ∃ f, (f :ₒ M.obj b (A+L) ⟶ (W.place none).shift C t.B) ∧ (W.η.arr f).Epi := by
  let p := (pen).row u Δ (φ false) (φ true)
  have hex : ShortExact (((pen).map u (A-L) (φ false)).pair
      ((pen).map u (A-L) (φ true))) p := by
    have v := r.ex r.f12.sub
    rwa [Pen.ExAt, Pen.col, sub_add_cancel] at v
  have e : p.tgt = M.obj b (A+L) := by
    unfold p
    rw [Pen.tgt_row, sub_add_cancel, show A-L+Δ = A+L by unfold dbl; abel]
  rw [← e]
  exact factor ((pen).map_on ..) ((pen).map_on ..) hex
    (r.integral false) (r.integral true) r.cross r.cover

lemma bound [M.Energy] : b.energy (A+L) ≤ h+C := by
  obtain ⟨f,hf,he⟩ := r.lift
  have hl := slope (M.semi r.ok) (r.integral false).right hf he
  rw [Coh.Place.r_shift, Coh.Place.d_shift, W.place_weight, one_mul] at hl
  refine (mul_le_mul_iff_left₀ t.pos).mp (hl.trans ?_)
  rw [add_mul]
  exact add_le_add t.low le_rfl

end Rig

public theorem descent [Tower.BaseMultAPI] : Descent where
  bound t k hs hw h4 hf :=
    Rig.bound (show Rig t k from ⟨hs,hw,h4,hf⟩)

end OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
