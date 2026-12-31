module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.MixedLower
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.TariffLower
public import OAI.NumberTheory.Langlands.BlochKato.Spectrum

/-!
# Comparing spectral changes

Two moves within the same short relative slot cap satisfy a Lipschitz
comparison in spectral testing against a remote age, with L¹ distance
of gauge readings, up to a bounded horizontal multiple.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


open Gauge TimeGroup Surface
open scoped RealInnerProductSpace

variable {M N : F.Model} [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]

lemma stamp_move (a : HasSpectra F) {d e} (h : Hop d M N) (disj : d ⊓ e = 0) :
    Stamp N.val (M.val ⊔ (twist (-e) N).val) 0 0
      (polar (N.charges - M.charges) (B.D.deg e) -
        ⟪N.spectral ⊤ - M.spectral ⊤,B.cls e⟫) := by
  have down (X : F.Model) : twist (-e) X ≤ X :=
    le_twist_iff.mp (twist_ge (disj.symm.trans_le inf_le_right) X)
  have hm := h.left.adm
  have hn := h.right.adm
  have meet : M ⊓ twist (-e) N = twist (-e) M := by
    apply (twist e).injective
    rw [OrderIso.map_inf,twist_neg',twist_neg',h.near.twist_inf h.le disj]
  have s := stamp_mixed hn.finite hm.finite
    (a.twist hn (-e)).finite (a.twist hm (-e)).finite
    (F.rr.regular_bot.cell F.rr.regular_top bot_le)
    h.le (down _) (down _)
    (by simp only [F.ax.sect_all, ← val_inf,meet])
    (by simp [charges_all,F.ax.charges_twist])
  simp only [F.ax.sect_all,euler] at s
  refine s.cast rfl rfl ?_
  rw [← chi,← chi,← chi,← chi,a.chi_twist hm,a.chi_twist hn,map_neg,map_neg,inner_sub_left,
      inner_neg_right,inner_neg_right]
  simp only [polar,Pi.neg_apply, Pi.sub_apply]
  ring

namespace Deck

open Analysis.Langlands

local notation "κ" => kappa G

variable {R : Radar F} {c : Corners F} {a b : ℝ} {f g : Age G}

variable [SecondCountableTopology G]
  [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]

variable (k : Deck c R) (sp : HasSpectra F) (pr : ProjectionLaws R)
include k sp pr


lemma charge_tier (h : Hop (B.rel f) M N) (hf : Short a f)
    (hg : Remote a b g) (s : Finset B.good) :
    tariff B a b g s (delta R.rel M N) ≤
      (∫ y, delta R.rel M N y ∂κ) * Age.V g +
        (N.charges true - M.charges true) * Age.H g -
          ⟪N.spectral ⊤ - M.spectral ⊤,B.score.vec g⟫ := by
  have st := stamp_move sp h (hg.disj hf)
  simp only [B.cls_rel,polar,Pi.sub_apply,B.deg_rel,moment_h,moment_v] at st
  rw [k.cal.relFit.bill h.near]
  refine st.collect k.jet s _ (fun p => fee_int _ _ _ _ (k.cal.relFit.delta_int M N)) fun p => ?_
  filter_upwards [k.mixed_lower p.property pr h.toMove hg.cap,
    k.cal.incr_rel p.property h hf] with z lo eq
  apply le_trans _ (lo (splitRay_pos a))
  rw [fee,hg.tag,eq]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private lemma lower (h : Hop (B.rel f) M N) (hf : Short a f)
    (hg : Remote a b g) (s : Finset B.good) {C}
    (c : B.score.I f g ≤ C * Age.H g + tariff B a b g s f) :
    (∫ y, delta R.rel M N y ∂κ) * Age.V g - tariff B a b g s (delta R.rel M N) -
      C * Age.H g ≤ ⟪N.spectral ⊤ - M.spectral ⊤,B.score.vec g⟫ := by
  have z := k.charge_tier sp pr (h.rest k.adm) hf hg s
  have eq : delta R.rel N (twist (B.rel f) M) =ᵐ[κ] ⇑f - delta R.rel M N := by
    filter_upwards [k.cal.relFit.delta_twist (B.rel f) M] with y hy
    rw [Pi.sub_apply,eq_sub_iff_add_eq',delta_trans,hy,B.age_rel]
  have ix := k.cal.relFit.delta_int M N
  rw [tariff_congr _ _ _ _ _ eq, integral_congr_ae eq, integral_sub' f.integrable ix,
    ← Age.H_def, tariff_sub _ _ _ _ _ f.integrable ix,
    F.ax.charges_twist,Pi.add_apply,B.deg_rel,moment_v,
    sp.shifted h.left.adm _ F.rr.regular_top,F.basic.rk_top,one_smul,B.cls_rel,
    inner_sub_left,inner_add_left] at z
  rw [inner_sub_left]
  rw [Age.Score.I_def] at c
  linarith only [z,c,mul_le_mul_of_nonneg_right (F.ax.charges_mono h.le true)
    (Age.H_nonneg hg.nn)]

lemma compare (hd : B.score.Distant) (hk : B.goodᶜ.Finite) (cover : Covers B)
    (hf : Short a f) :
    ∃ C, ∀ b g, Remote a b g → ∃ D, ∀ M N U V : F.Model,
      Hop (B.rel f) M N → Hop (B.rel f) U V →
        |⟪(N.spectral ⊤ - M.spectral ⊤) - (V.spectral ⊤ - U.spectral ⊤),B.score.vec g⟫| ≤
          C * Age.H g + D * ∫ y, |delta R.rel M N y - delta R.rel U V y| ∂κ := by
  obtain ⟨C,hC⟩ := ledger hd hk cover hf
  refine ⟨C + Age.V f,fun b g hg => ?_⟩
  obtain ⟨s,c⟩ := hC b g hg
  obtain ⟨D,hD⟩ := tariff_bound B a b g s
  have up {M N U V : F.Model} (h : Hop (B.rel f) M N) (u : Hop (B.rel f) U V) :
      ⟪N.spectral ⊤ - M.spectral ⊤,B.score.vec g⟫ -
        ⟪V.spectral ⊤ - U.spectral ⊤,B.score.vec g⟫ ≤
          (C + Age.V f) * Age.H g +
            (D + Age.V g) * ∫ y, |delta R.rel M N y - delta R.rel U V y| ∂κ := by
    have c₁ := k.charge_tier sp pr h hf hg s
    have c₂ := k.lower sp pr u hf hg s c
    have v := mul_le_mul_of_nonneg_right (F.ax.charges_mono h.bound true) (Age.H_nonneg hg.nn)
    simp only [F.ax.charges_twist,Pi.add_apply,B.deg_rel,moment_v] at v
    have ih := k.cal.relFit.delta_int M N
    have iu := k.cal.relFit.delta_int U V
    have t := (abs_le.mp (hD _ (ih.sub iu))).1
    rw [tariff_sub _ _ _ _ _ ih iu] at t
    simp only [Pi.sub_apply] at t
    have z := mul_le_mul_of_nonneg_right
      ((le_abs_self (∫ y, delta R.rel M N y - delta R.rel U V y ∂κ)).trans
        abs_integral_le_integral_abs)
      (Age.V_nonneg hg.nn)
    rw [integral_sub ih iu] at z
    linarith only [c₁,c₂,v,t,z]
  refine ⟨D + Age.V g,fun M N U V h u => ?_⟩
  rw [inner_sub_left]
  refine abs_sub_le_iff.mpr ⟨up h u,?_⟩
  simp_rw [abs_sub_comm (delta R.rel M N _)]
  exact up u h

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Transverse
