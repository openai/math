module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HT
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Gales
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Switch

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open Real (exp)
open scoped Slices

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K]
  {f : RowSeq I (Seam K)} {g : RowSeq I ℝ}

lemma SeamFit.translate (hf : SeamFit f) (hg : TimeFit g) :
    SeamFit (fun n i => (f n i).translate (g n i)) where
  level := by
    obtain ⟨U,h⟩ := hf.level
    exact ⟨U,h.mono fun n hn i => (hn i).translate _⟩
  weight j := by
    apply ((RowQP.pow hg 4).mul (hf.weight j)).of_abs_le
    filter_upwards with n i
    rw [abs_of_nonneg (Seam.weight_nonneg ..), ← Real.exp_nat_mul]
    norm_num
    exact Seam.weight_translate ..

def HS.translate (x : HS I K) (t : HT I) : HS I K :=
  mk _ (x.fit.translate t.fit)

variable {x : HS I K} {t : HT I}

lemma Draw.translate (hx : Draw x f) (ht : Draw t g) :
    Draw (x.translate t) (fun n i => (f n i).translate (g n i)) :=
  (HS.draw_mk _ _).iff.mpr (by
    filter_upwards [hx.eventually,ht.eventually] with n hx ht i
    rw [hx,ht])

namespace Slices
@[scoped ultra_rule] lemma reel_translate (hx : Draw x f) (ht : Draw t g) :
    (reel hx).translate (reel ht) = reel (hx.translate ht) := rfl
end Slices

namespace HS
variable (x t)

lemma add_translate (y : HS I K) :
    (x+y).translate t = x.translate t + y.translate t := by
  ultra with n i; exact map_add ..

lemma turn_translate :
    turn (x.translate t) = (turn x).translate (-t) := by
  ultra with n i; exact Seam.flip_translate ..

@[simp] lemma translate_zero : x.translate 0 = x := by
  ultra with n i; simp

@[simp] lemma translate_translate (s : HT I) :
    (x.translate t).translate s = x.translate (t+s) := by
  ultra with n i; simp

lemma translate_le {x y : HS I K} (h : x ≤ y) : x.translate t ≤ y.translate t := by
  ultra [h] with n hn i; exact Seam.translate_mono _ (hn i)

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma mass_translate : (x.translate t).mass = t.down * x.mass := by
  ultra with n i; exact Seam.mass_translate ..

lemma turn_mass_translate : (turn (x.translate t)).mass = t.up * (turn x).mass := by
  rw [turn_translate,mass_translate]
  ultra with n i; rw [neg_div,neg_neg]

end HS

namespace Packets

variable {P : Packets K} (t)

lemma htranslate (h : x ∈ P.hnull I) : x.translate t ∈ P.hnull I := by
  ultra [h] with n hn i
  exact P.translate (hn i) _

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma HAllows.translate {a b} (h : P.HAllows x a b) :
    P.HAllows (x.translate t) (t.down * a) (t.up * b) := by
  obtain ⟨q,h,ha,hb⟩ := h
  refine ⟨fun j s => (q j s).translate t, ?_, ?_⟩
  · ultra [h] with n hn i; exact (hn i).translate _
  · have e : hboth (fun j s => (q j s).translate t) = (hboth q).translate t := by
      simp [hboth,harm,HS.add_translate]
    rw [e, HS.mass_translate, HS.turn_mass_translate]
    exact ⟨mul_le_mul_of_nonneg_left ha t.down_nonneg, mul_le_mul_of_nonneg_left hb t.up_nonneg⟩

end Packets

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
