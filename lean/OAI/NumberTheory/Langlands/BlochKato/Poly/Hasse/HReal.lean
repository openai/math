module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HProject
public import OAI.NumberTheory.Langlands.BlochKato.Poly.Real
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-! # Hasse: real places -/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Hasse

open Langlands

open Langlands.CFT
open scoped ComplexConjugate

abbrev cc : (algebraMap ℝ ℂ).Gal :=
  .mk _ Complex.conjAe.toRingEquiv Complex.conj_ofReal

lemma cc_sq : cc * cc = 1 := RingHom.Gal.ext fun x => Complex.conj_conj x

lemma cc_ne : cc ≠ 1 := by
  intro h
  have e := congrArg Complex.im (DFunLike.congr_fun h Complex.I)
  change (conj Complex.I).im = Complex.I.im at e
  norm_num at e

lemma cc_cases (a : (algebraMap ℝ ℂ).Gal) : a = 1 ∨ a = cc :=
  (Complex.real_algHom_eq_id_or_conj ((RingHom.galEquiv ℝ ℂ) a).toAlgHom).imp
    (fun h => RingHom.Gal.ext fun x => by have := DFunLike.congr_fun h x; exact this)
    (fun h => RingHom.Gal.ext fun x => by have := DFunLike.congr_fun h x; exact this)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]


lemma real_zero {X : FRep ℂ G} (p : Project (algebraMap ℝ ℂ) X)
    (ho : X.OpenKer) (hs : X.Simple) (no : ¬HasAlt X 1) :
    p.ob = 1 := by
  classical
  have := hs.nontrivial
  obtain ⟨y,hy⟩ := exists_ne (0:X)
  have hz : p.t cc y ≠ 0 := (map_ne_zero_iff _ (p.bij cc).1).mpr hy
  obtain ⟨t,ht,h⟩ := positive_of_no_alt hs ho.isContinuous.unitary no (p.t cc) ⟨_,hz⟩
    (p.comm cc)
  have val : (p.z.val cc cc : ℂ) = t := by
    have e := h y
    change p.t cc (p.t cc y) = _ at e
    rw [p.comp,cc_sq,p.one] at e
    exact smul_left_injective ℂ hy e
  let r : ℂˣ := .mk0 (Real.sqrt t : ℂ) (by exact_mod_cast (Real.sqrt_pos.mpr ht).ne')
  let d (a : (algebraMap ℝ ℂ).Gal) := if a = 1 then 1 else r
  refine (H2.mk_eq_one ..).mpr ⟨d, Subtype.ext (funext fun a => funext fun b => ?_)⟩
  rw [delta_apply]
  rcases cc_cases a with rfl|rfl
  · rw [one_mul,(p.normalized b).1, act_one, show d 1 = 1 by simp [d], one_mul,div_self']
  rcases cc_cases b with rfl|rfl
  · rw [mul_one,(p.normalized cc).2, show d 1 = 1 by simp [d], map_one,mul_one,div_self']
  rw [cc_sq,show d 1 = 1 by simp [d],div_one,show d cc = r by simp [d,cc_ne]]
  apply Units.ext
  rw [val]
  change (Real.sqrt t : ℂ) * conj (Real.sqrt t : ℂ) = _
  rw [Complex.conj_ofReal]
  exact_mod_cast Real.mul_self_sqrt ht.le

lemma real_square {E : Type} [Field E] [NumberField E] {s : Shadows E G}
    (hs : s.Consistent) (x : View E) {χ : FRep ℂ G}
    (S : Seed x.foot χ) (p : Project S.f S.X)
    (odd : ¬Even (s.mult x χ))
    (i : S.B →+* ℝ) (j : S.D →+* ℂ)
    (sq : j.comp S.f = (algebraMap ℝ ℂ).comp i) :
    brRes S.gal _ i j sq p.ob = 1 := by
  obtain ⟨q,h⟩ := p.extend S.gal sq
  rw [← h]
  obtain ⟨a,e⟩ := View.match_embeddings Cardinal.mk_complex (View.small _) S.d j
  have iso : (χ.map a.toRingHom).Iso (S.X.map j) :=
    (S.iso.symm.map _).trans ((S.X.map_map S.d a.toRingHom).trans (by rw [e]))
  have ho := S.openX.map j
  refine real_zero q ho (iso.simple.mp (S.simple.map _)) (fun alt => odd ?_)
  rw [← mult_review s x a χ]
  unfold Shadows.mult
  rw [mult_iso _ iso]
  exact hs.parity (i.comp S.i) _ _ ho alt

end Hasse
end OAI.NumberTheory.Langlands.BlochKato.Poly
