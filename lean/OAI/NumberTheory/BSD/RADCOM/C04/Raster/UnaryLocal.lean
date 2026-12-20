module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Sector
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic

/-!
# Unary local properties

After choosing a residual row, the sector tests for unary cuts reduce to
local laws in a component, place by place. This includes period and label
independence.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter OAI.NumberTheory.HeckeWeil.AR Jet FA First

variable {F : NF} {p : Nat.Primes} {z : ℝ} {B : Box}

lemma period_mass {w t : ℝ} {ι : Type} [Finite ι] {f : ι → Box}
    (hw : t * logPrime p ≤ w) (hf : Box.Period p t f) (l : ι) :
    (f l).mass ≤ w :=
  ((f l).mass_le_period p).trans (by rw [hf.thick]; exact hw)

private lemma factor_pos (p : Nat.Primes) (I J) : 0 < FA.factor p I J :=
  mul_pos (logPrime_pos _) (lt_min I.nuLo_pos J.nuLo_pos)

/-- Source window after shrinking for a test of duration `z`. -/
private structure Shrunk (p : Nat.Primes) (w t m z : ℝ) (A : Box) : Prop where
  width : A.h * logPrime p ≤ w
  thick : A.h ≤ t
  enough : A.h ≠ 0 → z = m * (t - A.h)

section
variable {w t m : ℝ}

private lemma Shrunk.mass (h : Shrunk p w t m z B) : B.mass ≤ w :=
  (B.mass_le_period _).trans h.width

private lemma shrunk (ht : 0 ≤ t) (hw : t * logPrime p ≤ w) (hm : 0 < m)
    (hz : 0 < z) (I : Band) :
    Shrunk p w t m z (I.box (t - z/m)) := by
  have hl := max_le (sub_le_self t (div_pos hz hm).le) ht
  refine ⟨(mul_le_mul_of_nonneg_right hl (logPrime_pos _).le).trans hw, hl, ?_⟩
  rw [Band.h_box]
  rcases max_choice (t - z/m) 0 with he | he
  · intro _
    rw [he, sub_sub_cancel, mul_div_cancel₀ _ hm.ne']
  · simp [he]

end

namespace Study
variable (s : Study)

lemma unram (hp : s.E.PGood p) (i) : OAI.NumberTheory.RankCircuits.Unram (s.tape i).K p := by
  rw [tape, s.field]
  exact hp.2 _

lemma eventual_rational {P : s.Pt} (hP : P ∈ s.E.labels) :
    ∀ᶠ i in s.U, P ∈ s.E.rational (s.tape i).K := by
  obtain ⟨k, hk⟩ := hP
  exact (s.field_const k).mono fun _ hi => s.E.rational_mono hi hk

end Study

namespace Hatch
variable {s : Study} {x : TI} (h : Hatch s x)
variable {ι : Type} [Finite ι]

private lemma packet_slots (B : Box) (i) :
    h.packet B i = ⨆ g, (s.tape i).slot (h.page i).dim (s.p.w x) B g := by
  simp [packet, Page.packet]

lemma indep_packet {t} {f : ι → Box}
    (hw : t * logPrime p ≤ s.p.w x) (hf : Box.Period p t f) (i) :
    iSupIndep (fun l => h.packet (f l) i) := by
  simp_rw [packet_slots]
  exact ((s.tape i).indep_slot_period (h.page i).dim hf hw).prod_left

variable [AngleAPI.{1,0}] (hp : s.E.PGood p)
include hp

lemma indep_packet_red {t} {f : ι → Box}
    (hw : t * logPrime p ≤ s.p.w x) (hf : Box.Period p t f)
    {i} (σ : PrimeEmb (s.tape i).big p) (z) :
    iSupIndep (fun l => h.red σ z (h.packet (f l) i)) := by
  simp_rw [packet_slots]
  exact indep_red_slot_bare _ _ (atEmb σ) (s.unram hp _) hf hw z

lemma loc [LocalAPI] {i} (σ : PrimeEmb (s.tape i).big p) (j) :
    (h.page i).Local (s.p.w x) (atEmb σ) j :=
  LocalAPI.laws (h.valid i) _ _ hp (s.unram hp _) j

variable [GeometryAPI]

omit hp in
private lemma red_zero (hb : B.mass ≤ s.p.w x) (hh : B.h = 0)
    {i} (σ : PrimeEmb (s.tape i).big p) (z) :
    h.red σ z (h.packet B i) = ⊥ := by
  have hp' : h.packet B i = ⊥ := by
    rw [← len_eq_zero, packet, (h.valid i).geo.len_packet hb, Box.mass, hh, zero_mul, mul_zero]
  rw [hp']
  exact (h.ar i).red_bot ..

variable [ProjectionAPI] (v : Sector F (some p))
include h

private lemma period {t} {f : ι → Box}
    (hw : t * logPrime p ≤ s.p.w x) (hf : Box.Period p t f) :
    (s.arena x).Free v ((s.D.root x).bare ∘ f) := by
  simp only [Function.comp_def, h.bare (period_mass hw hf _)]
  apply h.free
  intro l z _
  refine .of_forall fun i σ => ?_
  have hI := h.indep_packet_red hp hw hf σ z
  have e : h.red σ z (⨆ j, ⨆ (_ : j ≠ l), h.packet (f j) i) =
      ⨆ j, ⨆ (_ : j ≠ l), h.red σ z (h.packet (f j) i) := by
    rw [iSup_subtype', iSup_subtype']
    exact (h.ar i).red_iSup _ (hI.comp Subtype.val_injective)
  rw [e]
  exact hI l

private lemma flows_digit (I : Band) {r : ℝ} (hr : 0 < r) (hw : r < s.p.w x) :
    (s.arena x).Flows v (s.D.root x).bare I (r / logPrime p) (logPrime p * I.nuLo)
      ((s.arena x).digit p r) := by
  intro z hz
  have hl := logPrime_pos p
  have ht : r / logPrime p * logPrime p ≤ s.p.w x := by
    rw [div_mul_cancel₀ _ hl.ne']
    exact hw.le
  have hs := shrunk (div_pos hr hl).le ht (mul_pos hl I.nuLo_pos) hz I
  let A := I.box (r / logPrime p - z / (logPrime p * I.nuLo))
  dsimp only
  rw [h.bare hs.mass, h.digit_read p hr.le]
  apply h.incident v hz
  refine .of_forall fun i σ _ => ?_
  by_cases he : A.h = 0
  · rw [h.red_zero hs.mass he]
    exact bot_le
  have hb : z = (r - A.h * logPrime p) * A.nuLo := calc
    z = logPrime p * I.nuLo * (r / logPrime p - A.h) := hs.enough he
    _ = (r - A.h * logPrime p) * I.nuLo := by field_simp [hl.ne']
  rw [packet_slots]
  exact red_slot_bare_le_pcut _ _ (atEmb σ) (s.unram hp _) hs.width hr.le hb.le

private lemma flows_bare {I : Band} {n : ℤ}
    (he : I.translate (n * logPrime p) = B.band)
    (hw : B.h * logPrime p ≤ s.p.w x) :
    (s.arena x).Flows v (s.D.root x).bare I B.h (FA.factor p I B.band) ((s.D.root x).bare B) := by
  intro z hz
  have hs := shrunk B.h_nonneg hw (factor_pos p I B.band) hz I
  dsimp only
  rw [h.bare hs.mass, h.bare ((B.mass_le_period p).trans hw)]
  apply h.incident v hz
  refine .of_forall fun i σ _ => ?_
  let A := I.box (B.h - z / FA.factor p I B.band)
  by_cases ha : A.h = 0
  · rw [h.red_zero hs.mass ha]
    exact bot_le
  rw [packet_slots, packet_slots]
  exact red_slot_bare_cross _ _ (atEmb σ) (s.unram hp _) hw he hs.thick (hs.enough ha).le

namespace Focus
variable [LocalAPI] {h} {j : s.Ax} {u : QRow ℕ} (hf : h.Focus j u)
include hf

lemma unaryLocal :
    UnaryLocal (s.arena x) (s.p.span x u) (s.D.root x) (s.D.shoot x u) v where
  period _ hw he := h.period hp v hw he
  flows_digit I {_} hr hw := h.flows_digit hp v I hr hw
  flows_bare _ he hw := h.flows_bare hp v he hw
  free := by
    intro κ _ P f I β hP hsep he hw hb hsum
    have hw' (l) := ((f l).mass_le_period p).trans (hw l)
    simp_rw [hf.shoot (hw' _) (hP _) hb]
    apply h.free
    intro l z _
    filter_upwards [eventually_all.mpr (fun i => s.eventual_rational (hP i))] with i hi
    intro σ
    exact (h.loc hp σ j).free hi hsep he hw hb (hsum.trans (hf.span_page i).ge) l z
  flows_cross := by
    intro I B n P Q β _ he hw hd hd' hc hb z hz
    have hP := s.E.dyadic_labels hd
    have hQ := s.E.dyadic_labels hd'
    have hs := shrunk B.h_nonneg hw (factor_pos p I B.band) hz I
    dsimp only
    rw [hf.shoot hs.mass hP hb, hf.shoot ((B.mass_le_period p).trans hw) hQ hb]
    apply h.incident v hz
    filter_upwards [s.eventual_rational hP, s.eventual_rational hQ] with i hi hi'
    intro σ hσ
    exact (h.loc hp σ j).cross he hw hi hi' (hc _ hσ) hb hz
  flows_contact := by
    intro B P Q l hw hP hQ hl hc z hz
    have hs := shrunk B.h_nonneg hw (mul_pos B.nuLo_pos hl) hz B.band
    dsimp only
    rw [hf.shoot hs.mass hP one_pos, hf.shoot ((B.mass_le_period p).trans hw) hQ one_pos]
    apply h.incident v hz
    filter_upwards [s.eventual_rational hP, s.eventual_rational hQ] with i hi hi'
    intro σ hσ
    exact (h.loc hp σ j).contact hw hi hi' hl (hc _ hσ) hz

end Focus
end Hatch

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
