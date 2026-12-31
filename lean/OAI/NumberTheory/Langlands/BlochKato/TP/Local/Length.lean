module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Split
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Stairs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Fraction
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import Mathlib.Basic.ENNReal.Real

/-! # Lengths of marker pieces -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Sweep

variable {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]

private theorem fin (hf : E.length V < ⊤) (M : Submodule E.R V) :
    E.length M ≠ ⊤ := ((E.length_submodule_le M).trans_lt hf).ne

private theorem add (hf : E.length V < ⊤) {M N : Submodule E.R V} (h : Disjoint M N) :
    (E.length ↥(M ⊔ N)).toReal = (E.length M).toReal + (E.length N).toReal := by
  have e := E.length_sup_add_length_inf M N
  rw [h.eq_bot,E.length_bot,add_zero] at e
  rw [e,ENNReal.toReal_add (fin hf M) (fin hf N)]

/-- Length continuity at each cut yields lack of atoms. -/
theorem Sweeping.smooth_of_linear {S : Sweep E.R V} {a : ℝ} (hs : Sweeping S a) (ha : 0 < a)
    (hst : E.Stone V) (hf : E.length V < ⊤)
    (hlen : ∀ t, 0 ≤ t → t ≤ a →
      (E.length (S.low t)).toReal = (E.length V).toReal * (t / a)) :
    S.Smooth := by
  intro t v lo hi
  let M := Submodule.span E.R {v}
  suffices hz : (E.length M).toReal ≤ 0 by
    have hz' : E.length M = 0 := by
      rw [← ENNReal.ofReal_toReal (fin hf M), ENNReal.ofReal_of_nonpos hz]
    rw [E.length_submodule] at hz'
    exact hst.reflect (Point.compact_singleton fun _ => smul_zero _) hz'
      (Submodule.mem_span_singleton_self v)
  apply interval_thin (t := t) (c := (E.length V).toReal) ha ENNReal.toReal_nonneg
  intro l u hl hlu hu hlt htu
  rw [← hlen _ hl (hlu.trans hu), ← hlen _ (hl.trans hlu) hu]
  have hm : M ≤ S.high l := (Submodule.span_singleton_le_iff_mem ..).mpr (by
    rcases hlt with rfl|hlt; exact hs.bot_apply le_rfl v
    exact hi _ hlt)
  have hm' : M ≤ S.low u := (Submodule.span_singleton_le_iff_mem ..).mpr (by
    rcases htu with rfl|htu; exact hs.top_apply le_rfl v
    exact lo _ htu)
  have hd : Disjoint M (S.low l) :=
    Submodule.disjoint_def.mpr fun _ hw hh => S.kill hh (hm hw)
  have le : M ⊔ S.low l ≤ S.low u := sup_le hm' (hs.low_mono hlu)
  rw [← add hf hd]
  exact ENNReal.toReal_mono (fin hf _) (E.length_mono le)

namespace PenLaws
variable {A : Type} [Zero A] [One A] {P : Pens A E.R V}
variable (hp : PenLaws P) (hf : E.length V < ⊤)

include hp hf

/-- Lengths for one marker in a stable submodule. -/
theorem len_part {x : ℕ} {M : Submodule E.R V} (hm : P.Stable x M)
    {t : ℝ} (ht : 0 ≤ t) (he : t ≤ aperture x) :
    (E.length ↥(M ⊓ (P.cut x).low t)).toReal = (E.length M).toReal * (t / aperture x) := by
  have hs := hp.cut x
  let f := fun t => (E.length ↥(M ⊓ (P.cut x).low t)).toReal
  have hx : f (aperture x) = (E.length M).toReal := by
    have e : M ≤ (P.cut x).low (aperture x) := fun _ _ => hs.top_apply le_rfl _
    unfold f
    rw [inf_eq_left.mpr e]
  rw [← hx]
  refine interval_linear (aperture_pos x) f (fun _ _ _ => ENNReal.toReal_nonneg) ?_ ht he
  intro l s hl hs' he
  obtain ⟨eq,hd⟩ := hs.split (le_add_of_nonneg_right (a := l) hs')
    (hm (.read 0 l))
  let e := hp.shift hm ⟨hl,hs',he⟩
  unfold f
  rw [← eq, add hf hd, ← E.length_equiv e]

theorem len_low {x : ℕ} {t : ℝ} (ht : 0 ≤ t) (he : t ≤ aperture x) :
    (E.length ((P.cut x).low t)).toReal = (E.length V).toReal * (t / aperture x) := by
  have hm : P.Stable x ⊤ := fun _ _ _ => trivial
  have h := hp.len_part hf hm ht he
  rwa [top_inf_eq, E.length_top] at h

theorem len_pair {x y : ℕ} {s t : ℝ} (h : x ≠ y)
    (hs : 0 ≤ s) (he : s ≤ aperture x) (ht : 0 ≤ t) (he' : t ≤ aperture y) :
    (E.length ↥((P.cut x).low s ⊓ (P.cut y).low t)).toReal =
      (E.length V).toReal * (s * t) / (aperture x * aperture y) := by
  have hm : P.Stable y ((P.cut x).low s) :=
    fun n _ => (hp.respects h.symm n 0).low
  rw [hp.len_part hf hm ht he', hp.len_low hf hs he]
  ring

theorem smooth (hst : E.Stone V) (x : ℕ) (b : A) : (P.read x b).Smooth := by
  apply (hp.sweep x b).smooth_of_linear (aperture_pos x) hst hf
  intro t ht he
  rw [hp.read_low_eq, hp.len_low hf ht he]

end PenLaws
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
