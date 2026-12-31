module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Locus
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Curve
import OAI.NumberTheory.Langlands.Score.Bounds
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine
public import OAI.NumberTheory.Langlands.BlochKato.Section.RRAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.FramePaint

/-!
# Euler law in a transverse surface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Descent Trace
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Section.Fam.Affine

variable [BasicAPI] [AxisAPI] [RRAPI] [F.Sound]
variable (A : F.Affine)
include A

lemma full {m : F.Model} (h : m.Admissible) (d) :
    inc χ d m =
      B.form d + polar m.charges (B.D.deg d) - ⟪m.spectral ⊤, B.cls d⟫ := by
  have ch : m.chargesOn ⊥ ⊤ = m.charges := by
    ext i
    rw [Model.chargesOn,F.ax.charge_bot,← F.ax.charge_top]
    simp
  unfold inc χ Model.chi
  rw [A.formula h ⟨bot_le,F.rr.regular_bot,F.rr.regular_top⟩ d,A.spectral_bot h,sub_zero,ch]
  rw [F.basic.rk_top,rk_bot]
  ring

lemma line (d) : χ (F.line d) = B.form d := by
  have h := A.full A.free d
  rw [F.ax.charges_free,A.spectral_free,inc] at h
  rw [show χ F.free = 0 by simp [χ,F.ax.chi_free]] at h
  unfold Fam.free at h
  rw [F.line_twist,zero_add] at h
  simpa [polar] using h

lemma euler : EulerLaw (Model.Admissible (F:=F)) χ where
  sup := A.sup
  inf := A.inf
  tw := A.twist
  supermod {m n} hm hn := by
    unfold χ
    rw [add_comm (a := (m ⊓ n).chi.toReal),
      ← EReal.toReal_add (F.ax.chi_ne_top _) hm.finite (F.ax.chi_ne_top _) hn.finite,
      ← EReal.toReal_add (F.ax.chi_ne_top _) (A.sup hm hn).finite (F.ax.chi_ne_top _) (A.inf hm hn).finite]
    exact EReal.toReal_le_toReal (F.ax.chi_super m n) (by simp; exact ⟨hm.finite,hn.finite⟩)
      (EReal.add_ne_top (F.ax.chi_ne_top _) (F.ax.chi_ne_top _))
  homog {m n} hm hn t d := by
    simp only [A.full hm,A.full hn,map_smul, polar, inner_smul_right, Pi.smul_apply,smul_eq_mul]
    ring

end Section.Fam.Affine

open Section.Fam

namespace Section.Fam.Model.Admissible

lemma of_floor (m : F.Model)
    (h : ∃ n : F.Model, n.Admissible ∧ ∀ d, (twist d n).chi ≤ (twist d m).chi) :
    m.Admissible := by
  obtain ⟨_,ha,hle⟩ := h
  intro r
  obtain ⟨c,hc⟩ := ha r
  exact ⟨c, fun d hd hr => (hc d hd hr).trans (hle d)⟩

lemma of_sum [AxisAPI] [F.Sound] {ι : Type*} [Fintype ι] {n : ι → F.Model}
    {p : ι → ℝ} {m : F.Model}
    (hn : ∀ i, (n i).Admissible) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ d, (↑(∑ i, p i * χ (twist d (n i))) : EReal) ≤ (twist d m).chi) :
    m.Admissible := by
  intro r
  choose c hc using fun i => hn i r
  refine ⟨∑ i, p i * c i, fun d hd hr => le_trans ?_ (h d)⟩
  apply EReal.coe_le_coe_iff.mpr
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hp i)
  simpa [χ] using EReal.toReal_le_toReal (hc i d hd hr) (by simp) (F.ax.chi_ne_top _)

end Section.Fam.Model.Admissible

namespace Descent

open ArithmeticIntersections.Packet

variable [Scene F] {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E] [CutOK E]
variable {X : External F E}

def hearth (X : External F E) (d : B.D) : Locus F.Model where
  d := d
  Pt := Score2 E
  hit x m := x.1.FiniteStep ∧ Glow X d x.1 m
  solo := B.form d
  coeff e := Real.sqrt (B.cross d e)

variable {d : B.D}

namespace Glow

variable [BasicAPI] [F.Sound] (hd : 0 ≤ d)
include hd

omit [CutOK E] in
lemma zero : Glow X d 0 F.free := by
  intro e
  rw [Fam.free,F.line_twist,zero_add]
  have eq : (⨆ t : ℝ, X.block (t • d + e) ((Score.constant (L:=E) 0).ge t)) = (F.line e).val := by
    apply le_antisymm
    · apply iSup_le
      intro t
      by_cases h : t ≤ 0
      · exact inf_le_left.trans (F.line_mono (add_le_of_nonpos_left (smul_nonpos_of_nonpos_of_nonneg h hd)))
      · simp [h]
    · exact le_iSup_of_le 0 (by simp [External.block])
  change _ = F.bd (⨆ t : ℝ, X.block (t • d + e) ((Score.constant (L:=E) 0).ge t))
  rw [eq]
  exact (F.bd_scalar _).symm

variable {x : Score E} {m : F.Model}

omit hd in
lemma nil (fx : x.FiniteStep) : Glow X 0 x F.free := by
  intro e
  obtain ⟨a,_,ha,_⟩ := fx.bounded
  have at_a : x.ge a = ⊤ := top_unique (by simpa using ha a)
  simp only [smul_zero,zero_add]
  have eq : (⨆ t, X.block e (x.ge t)) = (F.line e).val :=
    le_antisymm (iSup_le fun _ => inf_le_left) (le_iSup_of_le a (by simp [at_a,External.block]))
  rw [eq,Fam.free,F.line_twist,zero_add]
  exact (F.bd_scalar _).symm

lemma near (H : External.Standard E) (fx : x.FiniteStep) (h : Glow X d x m) :
    Near d F.free m :=
  (nil fx).near_add H le_rfl hd fx (by simpa using h)

variable [AxisAPI]

lemma admissible (A : F.Affine) (H : Crisp X) (fx : x.FiniteStep) (h : Glow X d x m) :
    m.Admissible := by
  obtain ⟨_,_,_,_,_,G,f,_,hf,-⟩ := finite_pair fx fx
  refine Model.Admissible.of_sum (n:= fun a => F.line (f a • d)) (p:= fun a => G.law.real {a})
    (fun a => ?_) (fun _ => ENNReal.toReal_nonneg) fun e => ?_
  · have b := A.twist A.free (f a • d)
    rwa [Fam.free,F.line_twist,zero_add] at b
  · simp_rw [F.line_twist]
    exact ((h.trace H hd hf e).chi (fun _ => F.ax.finiteChi_line _)).symm.le

end Glow

variable [AxisAPI] [BasicAPI] [RRAPI] [F.Sound]
variable (A : F.Affine) (H : Crisp X) (hd : 0 ≤ d)
include A H hd

lemma hearth_law : (hearth X d).Law Model.Admissible F.free χ where
  zero := ⟨Score.finiteStep_constant _,Glow.zero hd⟩
  patch h := ⟨h.2.admissible hd A H h.1, h.2.near hd H.toStandard h.1⟩
  value h := (Trace.solo A.line H hd h.1 h.2 (fun _ => B.form_smul ..)).trans (mul_comm ..)
  nonneg e := Real.sqrt_nonneg _
  radius h k _ _ := Trace.radius_eq A.line H hd (fun t => by simp [B.form_add,mul_comm])
    h.1 k.1 h.2 k.2

lemma hearth_rate {c e : B.D} (hc : 0 ≤ c) {x : Score2 E} {m n : F.Model}
    (h : (hearth X c).hit x m) (k : (hearth X (c+d)).hit x n) :
    Near d m n ∧ EulerLaw.radius χ d e m n = (hearth X d).coeff e * dist x 0 :=
  ⟨h.2.near_add H.toStandard hc hd h.1 k.2, h.2.radius_add hc hd H A.line h.1 k.2
    (fun y t => by simp [B.form_add]; ring)⟩

end Descent

end OAI.NumberTheory.Langlands.BlochKato
