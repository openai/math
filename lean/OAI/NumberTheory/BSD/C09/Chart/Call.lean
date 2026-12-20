module

public import OAI.NumberTheory.BSD.Cat.Form.ChartBase
public import OAI.NumberTheory.BSD.Prob.Degree.Call

/-!
# Calls and puts in degree charts

The call of a subexpression identifies with the call restricted to
its image; similarly quotients. In a split short exact sequence calls
add by supermodularity.
No closedness required.
-/

public section

namespace OAI.NumberTheory.BSD.Chart

open ShaFiniteness Stage Obj HeckeWeil.AR

variable {G : Stage} [G.Full] {P : Palette G}
  {D : Chart P} {x y z : P.Expr} {f : P.obj x ⟶ₒ P.obj y}

namespace SatMono

variable (h : D.SatMono x y f)
include h

lemma call_eq : (D.d x).call = (D.d y).callOn f.range := by
  funext s
  apply le_antisymm
  · apply Degree.call_le
    intro U hu
    have := (D.d y).le_callOn (h.integral.reg_map hu) (f.map_le_range U) s
    rwa [h.d_map, Hom.len_map_of_injective h.injective] at this
  · apply Degree.callOn_le
    intro V hv hv'
    rw [← show f.map (f.comap V) = V by rw [Hom.map_comap, inf_eq_right.mpr hv'],
      h.d_map, Hom.len_map_of_injective h.injective]
    exact (D.d x).le_call (h.integral.reg_comap hv) s

private lemma len_eq : total (P.obj x).Cut = len f.range :=
  (Hom.len_map_of_injective h.injective ⊤).symm

lemma put_eq : (D.d x).put = (D.d y).putOn f.range := by
  funext s
  rw [Degree.put_eq, Degree.putOn_eq, h.call_eq, h.d_eq, h.len_eq]

lemma call_le (s : ℝ) : (D.d x).call s ≤ (D.d y).call s := by
  rw [h.call_eq]
  exact Degree.callOn_le_call ..

end SatMono

namespace StrictEpi

variable (h : D.StrictEpi x y f)
include h

private lemma len_diff (V : (P.obj y).Cut) : len (f.comap V) - len f.ker = len V := by
  apply sub_eq_iff_eq_add.mpr
  nth_rw 1 [← f.rank (f.comap V)]
  rw [Hom.map_comap_of_surjective h.surjective, inf_eq_right.mpr (f.ker_le_comap V)]

private lemma total_diff : len (⊤ : (P.obj x).Cut) - len f.ker = total (P.obj y).Cut := by
  have := h.len_diff ⊤
  rw [Hom.comap_top] at this
  exact this

lemma call_eq : (D.d y).call = (D.d x).callBetween f.ker ⊤ := by
  funext s
  apply le_antisymm
  · apply Degree.call_le
    intro V hv
    have := (D.d x).le_callBetween (h.integral.reg_comap hv) (f.ker_le_comap V) le_top s
    rwa [h.d_comap hv, h.len_diff, add_sub_cancel_left] at this
  · apply Degree.callBetween_le _ h.integral.reg_ker le_top
    intro U hu hu' _
    rw [← show f.comap (f.map U) = U by rw [Hom.comap_map, sup_eq_right.mpr hu'],
      h.d_comap (h.integral.reg_map hu), h.len_diff, add_sub_cancel_left]
    exact (D.d y).le_call (h.integral.reg_map hu) s

lemma put_eq : (D.d y).put = (D.d x).putBetween f.ker ⊤ := by
  funext s
  rw [Degree.put_eq, Degree.putBetween, h.total_diff, h.d_eq, h.call_eq, add_sub_cancel_left]

lemma put_le (s : ℝ) : (D.d y).put s ≤ (D.d x).put s := by
  rw [h.put_eq]
  exact Degree.putBetween_le_put _ h.integral.reg_ker _

end StrictEpi

namespace Isom

variable {e : P.obj x ≅ₒ P.obj y} (h : D.Isom x y e)
include h

lemma call_eq : (D.d x).call = (D.d y).call := by
  rw [h.satMono.call_eq, Hom.range_eq_top.mpr h.strictEpi.surjective]; rfl

lemma put_eq : (D.d x).put = (D.d y).put := by
  rw [h.satMono.put_eq, Hom.range_eq_top.mpr h.strictEpi.surjective]; rfl

end Isom

namespace SatMono

variable {g : P.obj y ⟶ₒ P.obj z}
  (hf : D.SatMono x y f) (hg : D.StrictEpi y z g) (he : f.range = g.ker)
include hf hg he

lemma ses_call (s : ℝ) : (D.d y).call s ≤ (D.d x).call s + (D.d z).call s := by
  rw [hf.call_eq, hg.call_eq, he]
  exact Degree.call_le_add _ hg.integral.reg_ker s

lemma ses_put (s : ℝ) : (D.d y).put s ≤ (D.d x).put s + (D.d z).put s := by
  rw [hf.put_eq, hg.put_eq, he]
  exact Degree.put_le_add _ hg.integral.reg_ker s

variable {r : P.obj z ⟶ₒ P.obj y} (hr : D.SatMono z y r)
  (hs : g.comp r = (P.obj z).id)
include hr hs

lemma split_call (s : ℝ) : (D.d y).call s = (D.d x).call s + (D.d z).call s := by
  apply le_antisymm (hf.ses_call hg he s)
  have hi : f.range ⊓ r.range = ⊥ := by
    rw [he]
    apply le_bot_iff.mp
    intro b hb
    obtain ⟨h1,h2⟩ := hb
    obtain ⟨a,-,rfl⟩ := h2
    have : a = 0 := by
      change (g.comp r) a = 0 at h1
      rwa [hs] at h1
    change r a = 0
    rw [this]
    exact map_zero r.toAdd
  rw [hf.call_eq, hr.call_eq]
  apply ((D.d y).callOn_supermod _ _ s).trans
  rw [hi, Degree.callOn_bot, zero_add]
  exact Degree.callOn_le_call ..

lemma split_put (s : ℝ) : (D.d y).put s = (D.d x).put s + (D.d z).put s := by
  have hlen : total (P.obj y).Cut = total (P.obj x).Cut + total (P.obj z).Cut := by
    rw [hf.len_eq, he, ← hg.total_diff, add_sub_cancel]; rfl
  rw [Degree.put_eq, Degree.put_eq, Degree.put_eq, hlen, hf.split_call hg he hr hs,
    hg.d_eq, hf.d_eq, he]
  ring

end BSD.Chart.SatMono
