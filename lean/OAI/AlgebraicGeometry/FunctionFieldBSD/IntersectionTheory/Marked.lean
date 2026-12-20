module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Cut
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Ideal.Smooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Length
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-!
# Marked points of smooth curves

A section of a smooth separated curve cuts out a Cartier divisor,
of degree one over any field fiber.
-/

public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{0}}

lemma cartier_of_rdim (i : Y ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) [Smooth f] [Smooth (i ≫ f)]
    (hd : ∀ y, f.rdim (i y) = (i ≫ f).rdim y + 1) :
    i.ker.IsCartier := by
  refine ⟨fp_iff_fg_ker.mp (locallyOfFinitePresentation_of_comp_ft i f), fun x => ?_⟩
  by_cases hx : i.ker.stalk x = ⊤
  · exact ⟨1,one_mem _,by simp [hx]⟩
  · have h : x ∈ (i.ker.support : Set X) :=
      (i.ker.mem_support_iff_stalk_ne_top).mpr hx
    rw [support_ker, (IsClosedImmersion.isClosedEmbedding i).isClosed_range.closure_eq] at h
    obtain ⟨y,rfl⟩ := h
    have he := ((i ≫ f).smoothAt y).exists_coord_closed (f.smoothAt _)
    rw [hd y, Nat.add_sub_cancel_left] at he
    obtain ⟨t,ht,e⟩ := he
    refine ⟨t 0, ht.mem_nonZeroDivisors 0, ?_⟩
    rw [e, Set.range_unique, Subsingleton.elim (default : Fin 1) 0]

lemma cartier_section {f : X ⟶ S} [Smooth f] [AlgebraicGeometry.IsSeparated f]
    (hd : ∀ x, f.rdim x = 1) {i : S ⟶ X} (hi : i ≫ f = 𝟙 S) :
    i.ker.IsCartier := by
  have : IsClosedImmersion (i ≫ f) := by rw [hi]; infer_instance
  have := IsClosedImmersion.of_comp i f
  have : Smooth (i ≫ f) := by rw [hi]; infer_instance
  exact cartier_of_rdim i f (fun _ => by rw [hd, hi, rdim_of_etale, zero_add])

lemma IsHypersurface.regular {i : Y ⟶ X} {s : X.Raw} (h : i.IsHypersurface s)
    (hc : i.ker.IsCartier) (x : X) : IsRegular (s x) := by
  obtain ⟨a,ha,e⟩ := hc.exists_stalk x
  rw [h.stalk x] at e
  obtain ⟨_,rfl⟩ := show s x ∣ a from
    Ideal.mem_span_singleton.mp (by rw [e]; exact Ideal.mem_span_singleton_self _)
  exact (isRegular_iff_mem_nonZeroDivisors.mpr ha).of_mul_left

lemma cut_section {f : X ⟶ S} [Smooth f] [AlgebraicGeometry.IsSeparated f]
    (hd : ∀ x, f.rdim x = 1) {i : S ⟶ X} (hi : i ≫ f = 𝟙 S) :
    ∃ (L : X.Line) (s : X.Raw), L.Reg s ∧ (∀ x, IsRegular (s x)) ∧ i.IsHypersurface s := by
  have hc := cartier_section hd hi
  obtain ⟨L,s,hs,e⟩ := hc.exists_line
  have : IsClosedImmersion (i ≫ f) := by rw [hi]; infer_instance
  have h : i.IsHypersurface s := ⟨IsClosedImmersion.of_comp i f, e⟩
  exact ⟨L,s,hs,h.regular hc,h⟩

variable {k : Type} [Field k]

lemma IsHypersurface.degree_one {i : Sp k ⟶ X} {s : X.Raw} {L : X.Line}
    (h : i.IsHypersurface s)
    {f : X ⟶ Sp k} [IsProper f] (hi : i ≫ f = 𝟙 _)
    (hd : Order.krullDim X ≤ 1) (hs : L.Reg s) (hr : ∀ x, IsRegular (s x)) :
    L.degree f = 1 := by
  rw [h.degree_eq_euler hs hr f hd, hi, LineBundle.euler,
    LineBundle.toMod_one, ModSh.euler_self_sp]

lemma exists_degree_one [IsAlgClosed k] [ConnectedSpace X]
    (f : X ⟶ Sp k) [Smooth f] [IsProper f] (hd : Order.krullDim X = 1) :
    ∃ L : X.Line, L.degree f = 1 := by
  have d x : f.rdim x = 1 := by
    have e := f.rdim_eq_dim x
    rw [topologicalKrullDim_eq, hd] at e
    exact_mod_cast e
  have := f.noetherian_dom
  obtain ⟨x,_,hx⟩ := isClosed_univ.exists_closed_singleton (X := X) Set.univ_nonempty
  obtain ⟨L,s,hs,hr,h⟩ := cut_section d (pointOfClosedPoint_comp f x hx)
  exact ⟨L,h.degree_one (pointOfClosedPoint_comp ..) hd.le hs hr⟩

lemma IsHypersurface.degree_one_fiber {f : X ⟶ S} [Smooth f] [IsProper f]
    (hd : ∀ x, f.rdim x = 1) {i : S ⟶ X} (hi : i ≫ f = 𝟙 S)
    {s : X.Raw} {L : X.Line} (hs : L.Reg s) (h : i.IsHypersurface s)
    {a : Y ⟶ X} {g : Y ⟶ Sp k} {b : Sp k ⟶ S} (sq : IsPullback a g f b) :
    (a.lineMap L).degree g = 1 := by
  obtain ⟨j,hj,hg⟩ := sq.exists_lift (b ≫ i) (𝟙 _) (by simp [hi])
  have sq' : IsPullback b j i a := .of_bot (by
    rw [hg,hi]
    exact .of_vert_isIso ⟨by simp⟩) hj.symm sq
  have sm : Smooth g := MorphismProperty.of_isPullback sq inferInstance
  have pr : IsProper g := MorphismProperty.of_isPullback sq inferInstance
  have d y : g.rdim y = 1 := (rdim_baseChange sq y).trans (hd _)
  have hc := cartier_section d hg
  refine (h.pull sq').degree_one hg ?_ (hs.pull a) ((h.pull sq').regular hc)
  rw [Order.krullDim_eq_iSup_height]
  refine iSup_le fun y => ?_
  have := (g.smoothAt y).height_le
  rw [d y, Nat.cast_one] at this
  exact WithBot.coe_le_coe.mpr this

open Limits

lemma cut_diagonal (f : X ⟶ S) [Smooth f] [AlgebraicGeometry.IsSeparated f]
    (hd : ∀ x, f.rdim x = 1) :
    ∃ (L : (pullback f f).Line) (s : (pullback f f).Raw),
      L.Reg s ∧ (∀ x, IsRegular (s x)) ∧ (pullback.diagonal f).IsHypersurface s :=
  cut_section (fun x => (rdim_baseChange (IsPullback.of_hasPullback f f) x).trans (hd _))
    (pullback.diagonal_snd f)

end AlgebraicGeometry.Scheme.Hom
