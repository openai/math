module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.PairedBasic
public import OAI.NumberTheory.BSD.RADCOM.C07.A.NetMap
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.MonoScale

/-!
# Specialization of events

An order-preserving map between two nets carrying laws, multiplying
lengths and compatible with the generators, preserves events exactly.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Net

universe u v w
variable {Λ : Type u} {L : Type v} {M : Type w}
  [Infinite Λ] [Lattice L] [InfSet L] [SupSet L] [Lattice M] [InfSet M] [SupSet M]
  {n : Net Λ L} {n' : Net Λ M} {B A : Box} {sh : Shape} {p : Pairing Λ}
  {rank : L → ℝ} {rank' : M → ℝ} {m k : ℝ} {f : L → M}

theorem Uniform.spec_anyRect {m' : ℝ}
    (h : n.Uniform B sh rank m) (h' : n'.Uniform B sh rank' m')
    (c : n.Carries n' B sh f)
    (hf : MonoScaleOn n.lo n.hi rank n'.lo n'.hi rank' f k)
    {R : Rect Λ} (hr : R.Valid B sh.axes) :
    f (n.anyRect R) = n'.anyRect R := by
  rw [anyRect, anyRect, hf.map_packetRect h.isRank.toIsValOn h'.isRank.toIsStrictOn
    h.fans (fun _ hi => h'.fan hi) c.packet (h.stable hr.sub) hr.axes, c.box hr.sub]

namespace Law

variable (h : n.Law B sh rank m p) (h' : n'.Law B sh rank' (k * m) p)
  (c : n.Carries n' B sh f)
  (hf : MonoScaleOn n.lo n.hi rank n'.lo n'.hi rank' f k)
include h h' c hf

theorem spec_rect {s : Finset ℕ} {r : Grant Λ} (hs : s ⊆ p.s) (hr : r.Valid B s) :
    f (n.rect p s r) = n'.rect p s r := by
  rw [h.rect_eq hs, h'.rect_eq hs]
  exact h.spec_anyRect h'.toUniform c hf (hr.toRect h.pairing hs)

variable [IsModularLattice L] [IsModularLattice M] [PairedThm.{u,v}] [PairedThm.{u,w}]

theorem spec_event {e : Event} (he : e.Valid B p.s) :
    f (n.event B p e) = n'.event B p e := by
  have mem := h.event_mem he
  have hm := hf.mem mem
  refine h'.isRank.eq_of_le hm (h'.event_mem he) ?_ ?_
  · refine h'.le_event (Finset.Subset.refl _) he hm.2 ?_
    intro r hr
    rw [← h.spec_rect h' c hf (Finset.Subset.refl _) hr.1]
    exact hf.mono mem (h.rect_mem (Finset.Subset.refl _) hr.1)
      (h.event_le_rect (Finset.Subset.refl _) he hr)
  · rw [← sub_le_sub_iff_left (rank' n'.hi), hf.coscale mem,
      h.paired.event_rank he, h'.paired.event_rank he, mul_assoc]

theorem spec_cone {t : Test} (ht : t.Valid B p.s) :
    f (n.cone B p t) = n'.cone B p t :=
  h.spec_event h' c hf (Event.valid_cone.mpr ht)

theorem spec_subbox {t : Test} (ht : t.Valid B p.s) (hA : A ≤ B) :
    f (n.cone A p t) = n'.cone A p t := by
  rw [h.cone_subbox ht hA, h'.cone_subbox ht hA]
  exact h.spec_event h' c hf ((Event.valid_cone.mpr ht).inf (Event.valid_box.mpr hA))

end Law
end OAI.NumberTheory.BSD.RADCOM.Cones.Net
