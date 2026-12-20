module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Length
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Cut
public import Mathlib.RingTheory.OrderOfVanishing.Basic
import OAI.NumberTheory.Transcendence.Geo.Log.Pole
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.QC.Push
public import OAI.NumberTheory.Transcendence.Geo.QC.LineDuality

/-!
# Effective lines on curves

A nonzero section computes degree via lengths.
-/

public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {k : Type} [Field k] {X : Scheme.{0}} {L : X.Line} {s t : X.Raw}

section Integral
variable [IsIntegral X]

lemma Reg.eq_of_generic (hs : L.Reg s) (ht : L.Reg t)
    (he : s (genericPoint X) = t (genericPoint X)) : s = t :=
  funext fun x => (L.vb x).eq_of_generic (hs x) (ht x) he

lemma Reg.eq_of_stalk (hs : L.Reg s) (ht : L.Reg t) {x : X} (he : s x = t x) : s = t := by
  have h := ((Sheets.RegAt.eventuallyEq (hs x) (ht x) he).filter_mono
    (genericPoint_specializes x)).self_of_nhds
  exact hs.eq_of_generic ht h

lemma Reg.ne_zero (hs : L.Reg s) (hne : s ≠ 0) (x : X) : s x ≠ 0 :=
  fun e => hne (hs.eq_of_stalk L.reg_zero e)

lemma Reg.isRegular (hs : L.Reg s) (hne : s ≠ 0) (x : X) : IsRegular (s x) := by
  exact IsRegular.of_ne_zero (hs.ne_zero hne x)

end Integral

lemma _root_.Ring.ord_eq_zero_iff {R : Type*} [CommRing R] (x : R) :
    Ring.ord R x = 0 ↔ IsUnit x := by
  rw [Ring.ord, Module.length_eq_zero_iff,
    Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]

private lemma stalk_length {R : Type} [CommRing R] {N : Type} [AddCommGroup N] [Module R N]
    (a : R) (g : R →ₗ[R] N) (hg : Function.Exact (a * ·) g) (sur : Function.Surjective g) :
    Module.length R N = Ring.ord R a := by
  have h : g.ker = Ideal.span {a} := by
    ext x
    rw [LinearMap.mem_ker, hg x, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  rw [← (g.quotKerEquivOfSurjective sur).length_eq, h]
  rfl

namespace Reg

variable (f : X ⟶ Sp k) [IsProper f] (hd : Order.krullDim X ≤ 1)
    (hs : L.Reg s)
include hd hs

section Cartier
variable (hr : ∀ x, IsRegular (s x))
include hr

private lemma cokernel :
    ∃ N : X.Mod, N.FP ∧ N.DimLT 1 ∧ L.degree f = N.euler f ∧
      ∀ x, N.length x = Ring.ord _ (s x) := by
  have := f.noetherian_dom
  let i := X.cutι s
  let M := X.𝒪.self.twist L
  let N := (M.pb i).fwd i
  have hu := M.isBC_unit i
  have se := hs.cut.shortExact_cut' (M := X.𝒪.self) hs (fun x => (hr x).1) hu
  have hl (x) : N.length x = Ring.ord _ (s x) :=
    stalk_length (s x) ((M.unit i).transpose x) (se.exact x) (se.surj x)
  have ho := X.𝒪.vb_self.fp
  have hn : N.FP := (hu.fp (ho.twist L)).pushMod i
  have e := se.euler_add f ho hn
  refine ⟨N, hn, ?_, ?_, hl⟩
  · intro x hx
    rw [← N.length_zero_iff, hl, Ring.ord_eq_zero_iff]
    by_contra nonunit
    obtain ⟨y,rfl⟩ := (hs.cut.mem_range_iff x).mpr nonunit
    apply hs.cut.not_isMax hr y
    intro z h
    by_contra h'
    have lt := Order.height_add_one_le (lt_of_le_not_ge h h')
    have hlower : (2 : ℕ∞) ≤ Order.height z :=
      (add_le_add_left hx 1).trans lt
    have hbad := ((WithBot.coe_le_coe.mpr hlower).trans (Order.height_le_krullDim z)).trans hd
    norm_num at hbad
  · rw [degree, euler, euler, ← twist_self, toMod_one]
    exact sub_eq_iff_eq_add'.mpr e

theorem degree_eq_ord :
    L.degree f = ∑ᶠ x, ((Ring.ord _ (s x)).toNat : ℤ) * f.pointDegree x := by
  obtain ⟨N, hn, dn, e, l⟩ := cokernel f hd hs hr
  rw [e, dn.euler f hn]
  simp only [l]

theorem pointDegree_le {x : X} (hx : ¬ IsUnit (s x)) :
    f.pointDegree x ≤ L.degree f := by
  obtain ⟨N, hn, dn, e, l⟩ := cokernel f hd hs hr
  rw [e]
  exact dn.pointDegree_le f hn (by rwa [l, ne_eq, Ring.ord_eq_zero_iff])

lemma degree_nonneg : 0 ≤ L.degree f := by
  rw [degree_eq_ord f hd hs hr]
  exact finsum_nonneg fun _ => by positivity

lemma degree_pos {x : X} (hx : ¬ IsUnit (s x)) : 0 < L.degree f := by
  obtain ⟨N, hn, dn, e, l⟩ := cokernel f hd hs hr
  rw [e]
  exact dn.euler_pos f hn (x := x) (by rwa [l, ne_eq, Ring.ord_eq_zero_iff])

lemma unit_of_degree_nonpos (h : L.degree f ≤ 0) : IsUnit s :=
  Pi.isUnit_iff.mpr (fun _ => by_contra fun hu => not_lt_of_ge h (degree_pos f hd hs hr hu))

lemma isomorphic_of_degree_nonpos (h : L.degree f ≤ 0) : L.Isomorphic 1 := by
  rw [← X.pic_eq_zero]
  obtain ⟨u,rfl⟩ := unit_of_degree_nonpos f hd hs hr h
  rw [hs.eq_principalLine, Scheme.pic_principalLine]

end Cartier

end Reg

lemma nontrivial_sections_iff (L : X.Line) :
    Nontrivial L.toMod.Sections ↔ ∃ s, L.Reg s ∧ s ≠ 0 := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := exists_ne (0 : L.toMod.Sections)
    refine ⟨_, L.reg_sections u, fun hz => hu ?_⟩
    ext x ⟨⟩
    exact congrFun hz x
  · rintro ⟨s,hs,hne⟩
    exact ⟨L.sectionOfReg s hs, 0,
      fun e => hne (funext fun x => congrArg (fun v => v x ()) e)⟩

lemma exists_section_of_h_pos {f : X ⟶ Sp k} (h : 0 < L.toMod.h f 0) :
    ∃ s, L.Reg s ∧ s ≠ 0 := by
  let := Module.compHom L.toMod.Sections f.spSections
  rw [← nontrivial_sections_iff]
  rw [← ModSh.finrank_sections] at h
  exact Module.nontrivial_of_finrank_pos h

variable {f : X ⟶ Sp k} [IsProper f] (hd : Order.krullDim X ≤ 1)
include hd

lemma exists_section_of_degree (h : -(1 : X.Line).euler f < L.degree f) :
    ∃ s, L.Reg s ∧ s ≠ 0 := by
  have := f.noetherian_dom
  rw [degree, lt_sub_iff_add_lt, neg_add_cancel, euler, ModSh.euler_dim_one _ _ hd] at h
  exact exists_section_of_h_pos (f := f) (by omega)

variable [IsIntegral X]

lemma subsingleton_sections (h : L.degree f < 0) : Subsingleton L.toMod.Sections := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_sections_iff]
  rintro ⟨s,hs,hne⟩
  exact not_le_of_gt h (hs.degree_nonneg f hd (hs.isRegular hne))

lemma h_eq_zero (h : L.degree f < 0) : L.toMod.h f 0 = 0 := by
  let := Module.compHom L.toMod.Sections f.spSections
  have := subsingleton_sections hd h
  rw [← ModSh.finrank_sections]
  exact Module.finrank_zero_of_subsingleton

end OAI.NumberTheory.Transcendence.LineBundle
