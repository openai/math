module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Lens
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction.StabilizeClosure

/-!
# Using the lens for interpolation and for indiscernibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

open Langlands

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

variable {A : Station G ι K} (T : K.Stabilization)

theorem Prep.sup (h : A.Prep) : A.SupLaw := fun n => (h n).sup

set_option backward.isDefEq.respectTransparency.types false in
theorem Prep.read (h : A.Prep) (p : Pack) : UnitPrep T.space p.size (A.read T p) := by
  refine ⟨(A.preForum T h.sup).slot_sup p, ?_, ?_, ?_⟩
  · rw [Station.read, placed, MP.zoom_zero, (h _).zero, RawPP.Hom.app_bot]
  · intro f g
    simp only [Station.read, placed, RawPP.Length.gap, ← RawPP.Hom.app_inf, T.len_put]
    have d := mul_le_mul_of_nonneg_left
      ((h p.level).short (f.zoom (packLens G p)) (g.zoom (packLens G p)))
      (scale_pos (packLens G p)).le
    rw [← mul_assoc, scale_lens, ← MP.zoom_sub, rescale] at d
    exact d
  · obtain ⟨c,r⟩ := (h p.level).pulse
    let z := packLens G p
    refine ⟨c.left z⁻¹, fun f hf hb => ?_⟩
    have m : (f.zoom (packLens G p)).mass ≤ stationSize p.level := by
      rw [← mul_le_mul_iff_right₀ (scale_pos (packLens G p)), scale_lens, rescale]
      exact hb
    rw [← min_eq_right hb, A.len_read_iff, min_eq_right m]
    refine r _ (fun i => ?_) m
    obtain ⟨a,e⟩ := hf i
    refine ⟨a / scale z, ?_⟩
    rw [MP.zoom_apply, e, strip_zoom, Cell.left_left,
        show packLens G p * z⁻¹ = 1 from mul_inv_cancel z, Cell.left_one]

theorem interpolation [PrepTheory] [T2Space G] [SecondCountableTopology G]
    (A : Station G ℤ K) (h : A.Prep) : A.MDS := by
  let T := K.stabilize
  have r : UnitMDS T.space (A.read T) :=
    PrepTheory.length (A.preForum T h.sup) (A.weak_preForum T h.sup) (h.read T)
  refine ⟨h.sup, fun n f => ?_⟩
  let p : Pack := ⟨n,default⟩
  have := (A.len_read_iff T p _).mp (r.len p (f.zoom (packLens G p)⁻¹))
  rw [MP.zoom_zoom, mul_inv_cancel, MP.zoom_one] at this
  exact this

variable (A)

private theorem term_read {κ : Type} {a} (t : PPTerm (SlotVar G κ) a) :
    ∃ t' : PPTerm (SlotVar G κ) a, ∀ e : κ → ι,
      t.eval (slotEval T.space.toRawPP (A.read T) e) =
        t'.eval (slotEval T.space.toRawPP (A.placed T) e) := by
  induction t with
  | var x =>
    cases x with
    | slot p f =>
      refine ⟨.var (.slot p (f.zoom (packLens G p))), fun _ => ?_⟩
      simp only [PPTerm.eval, slotEval, read, Finsupp.zoom]
      rw [Finsupp.mapDomain_mapRange]
      exact fun _ _ => Profile.zoom_add ..
  | top => exact ⟨.top, fun _ => rfl⟩
  | bot => exact ⟨.bot, fun _ => rfl⟩
  | sup _ _ ih jh =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := jh
    exact ⟨.sup v w, fun _ => by simp only [PPTerm.eval,hv,hw]⟩
  | inf _ _ ih jh =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := jh
    exact ⟨.inf v w, fun _ => by simp only [PPTerm.eval,hv,hw]⟩
  | map f _ ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨.map f v, fun _ => by simp only [PPTerm.eval,hv]⟩
  | pre f _ ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨.pre f v, fun _ => by simp only [PPTerm.eval,hv]⟩

theorem indisc_forum (m : A.MDS) (h : A.Indisc T) : (A.forum T m).Indisc := by
  change UnitIndisc T.space (A.read T)
  intro κ _ _ e e' he he' a t
  obtain ⟨v,hv⟩ := A.term_read T t
  rw [hv, hv]
  exact h e e' he he' v

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
