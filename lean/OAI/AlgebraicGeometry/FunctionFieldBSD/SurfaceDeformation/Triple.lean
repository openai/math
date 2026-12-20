module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Plane
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Surface
public import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open Scheme Scheme.Hom

variable {k : Type} [Field k]

/-- Arbitrarily many sections in SNC position, by iterating Bertini. -/
theorem snc_sections {X : Scheme.{0}} [Infinite k]
    {f : X ⟶ Sp k} [Smooth f] [QuasiCompact f]
    {L : X.Line} (hL : L.IsVeryAmple f)
    (ι : Type) [Finite ι] :
    ∃ (I : ι → X.IdealSheafData) (s : ι → X.Raw), f.SNC I ∧
      (∀ i, L.Reg (s i)) ∧ ∀ i x, (I i).stalk x = Ideal.span {s i x} := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨I,s,h,r,g⟩ := ih
    exact ⟨_, s ∘ e.symm, h.restrict e.symm.injective, fun _ => r _, fun _ => g _⟩
  | h_empty =>
    exact ⟨PEmpty.elim, PEmpty.elim, snc_empty.mpr inferInstance, fun i => i.elim, fun i => i.elim⟩
  | h_option ih =>
    obtain ⟨I,s,h,r,g⟩ := ih
    obtain ⟨σ,fin,t,a,m⟩ := LineBundle.isVeryAmple_iff.mp hL
    let := Fintype.ofFinite σ
    obtain ⟨c,J,g',h'⟩ := (h.bertini (LineBundle.reg_zero _)
      a.reg (a.hasCoords.jetSeparatesAt f)).exists
    simp only [zero_add] at g'
    exact ⟨_, (Option.elim · _ s), h', fun
      | none => f.reg_sum_spCoord a.reg c
      | some i => r i, fun
      | none => g'
      | some i => g i⟩

open Plane

theorem Surface.triple {S : Surface k} [Infinite k] {L : S.X.Line} (h : L.IsVeryAmple S.s) :
    ∃ p : S.X ⟶ Plane (Sp k), p ≫ π (Sp k) = S.s ∧
      L.Isomorphic (flag p).H ∧ Smooth ((flag p).ι 1 ≫ S.s) ∧
      ∀ b, Smooth ((flag p).κι b 1 1 ≫ (flag p).ι 1 ≫ S.s) := by
  obtain ⟨I,t,h,r,g⟩ := snc_sections h Axis
  have gen : L.Generates t := by
    refine ⟨r, fun x => ?_⟩
    by_contra! hu
    have ha (i) : x ∈ (I i).support := by
      rw [IdealSheafData.mem_support_iff_stalk_ne_top, g, ne_eq, Ideal.span_singleton_eq_top]
      exact hu i
    obtain ⟨_,c,_⟩ := h.coord x
    have := c.card_le
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv ha), card_axis, S.rdim] at this
    contradiction
  let p := prod.lift S.s gen.hom
  have a : PSpace.HasCoords (p ≫ prod.snd) t := by simpa only [p, prod.lift_snd] using gen.hasCoords
  have c := flag_coords p
  refine ⟨p, prod.lift_fst .., (a.lineMap_isomorphic r).symm.trans
    (c.lineMap_isomorphic ((flag p).reg_coord rfl)), ?_⟩
  obtain ⟨u,hu⟩ := c.exists_scale a
  have g' (i x) : (I i).stalk x = Ideal.span {(flag p).coord i x} := by
    rw [g, ← hu, Pi.mul_apply,
      Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp u.isUnit x)]
  have e : ((flag p).ι 1).ker = I none := by
    refine IdealSheafData.ext_stalk fun x => ?_
    rw [g', ((flag p).reg_x.thick 1).stalk, pow_one, BFlag.coord_none]
  have hd := h.stratum_one none e
  refine ⟨hd.smooth, fun b =>
    (hd.stratum_one ⟨some b, by simp⟩ ?_).smooth⟩
  refine IdealSheafData.ext_stalk fun x => ?_
  rw [(((flag p).reg_axisD b 1).thick 1).stalk, pow_one, IdealSheafData.stalk_comap, g',
    Ideal.map_span, Set.image_singleton]
  rfl

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
