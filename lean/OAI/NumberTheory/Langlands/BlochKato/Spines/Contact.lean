module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Hinge
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Panel

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotDivisor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic

/-!
# Contact via shifted aperture

If a panel mask specialized to the tangent agrees with its period
shifts there, then strict phase contact gives a rectangle inclusion
for its divisors. First cover the two patches (at appropriate relative
phase) by finitely many strips mutually satisfying the slot test.
In ambient slots we thus have an inclusion in the triangle. After
specialization it holds on fresh slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet

variable {G ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S T U : Space}
  {A : Slots G ι S} {B : Slots G κ T} {C : Slots G ι U}
  {j : ι → κ} {e : S.NomEmb T} {i : S.NomEmb U} {c : Glint T U}

lemma apart_slot (h : A.Scene) {P Q : Chart G ι} (d : P.wire ≠ Q.wire) (X Y) :
    Apart (A.slot P X) (A.slot Q Y) :=
  ⟨_,_,.singleton _,.singleton _, h.mobile.supports_slot _ _, h.mobile.supports_slot _ _, by simpa⟩

lemma rect_left (h : A.Scene) {P Q : Chart G ι} (d : P.wire ≠ Q.wire)
    (k : ι) (Y : MP G ι) {F : Cut S} (lo : (A.box P Q).lo ≤ F)
    (s : Finset (Strip G)) (hs : ∀ t ∈ s, A.rect P Q (.single k t.profile) Y ≤ F) :
    A.rect P Q (.single k (s.sup Strip.profile)) Y ≤ F := by
  classical
  unfold Slots.rect at *
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, show (⊥ : Profile G) = 0 from rfl, Finsupp.single_zero, A.slot_zero,
      Ivl.rect_lo_left _ (h.mds.has_slot ..)]
    exact lo
  | @insert t s _ ih =>
    rw [Finset.sup_insert, MP.single_sup, h.mds.slot_sup,
      Ivl.rect_sup_left _ _ ((A.bare_obj Q).has (h.mds.has_slot ..))
        (apart_slot h d.symm ..) (apart_slot h d.symm ..)]
    exact sup_le (hs _ (by simp)) (ih fun _ hm => hs _ (by simp [hm]))

lemma rect_patch [T2Space G] [SecondCountableTopology G]
    (h : A.Scene) (k : ι) {p : Nat.Primes} {φ : G} {f : Profile G}
    {s t : Set (Phase G p)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : ContactZone φ f s t a b) :
    ∃ n : ℤ, ∀ {P Q : Chart G ι}, P.wire ≠ Q.wire →
      A.rect P Q (.single k (Panel.paint (Mask.patch ht b)))
        (.single k ((Panel.paint (Mask.patch hs a)).right (phaseStep p φ ^ n)))
        ≤ A.tri P Q f := by
  obtain ⟨n,u,v,hu,hv,w⟩ := strict_paint hs ht ha hb hz
  refine ⟨n, fun {P Q} d => ?_⟩
  refine le_trans (Ivl.rect_mono _ _
    (h.mds.slot_mono P (Finsupp.single_le_single.mpr hv))
    (h.mds.slot_mono Q (Finsupp.single_le_single.mpr hu))) ?_
  have lo : (A.box P Q).lo ≤ A.tri P Q f := le_sup_left
  apply rect_left h d k _ lo v
  intro y hy
  rw [Slots.rect,Ivl.rect_comm]
  apply rect_left h d.symm k
  · rw [Slots.box,Ivl.tensor_comm]; exact lo
  · intro x hx
    rw [Slots.rect,Ivl.rect_comm]
    exact A.tile_le_tri _ _ k (w x hx y hy)

variable [T2Space G] [SecondCountableTopology G] [Uncountable ι] [Uncountable κ]
  [Zoom] [ZoomGeometry] [FaceTheory] [B.DivisorAlgebra]

namespace Hinge

variable (h : Hinge A B j e C i c) (k : κ)

def ray (f : Profile G) : C.Divisor :=
  h.special.specialize (B.slotDivisor (.single k f))

lemma ray_eval (f P) :
    h.ray k f P = c.cut (B.slot (P.reindex j) (.single k f)) := by
  rw [ray, Special.evaluate, B.slotDivisor_apply]
  rfl

lemma ray_deg (f) : (h.ray k f).deg = f.mass := by
  simp [ray]

lemma ray_mono : Monotone (h.ray k) := fun _ _ hx =>
  h.special.monotone (h.anchor.ambient.mds.slotDivisor_mono (Finsupp.single_le_single.mpr hx))

lemma ray_add [DivisorTheory] (f g) :
    h.ray k (f + g) = h.ray k f + h.ray k g := by
  have := h.tangent.target.divisorAlgebra
  unfold ray
  rw [Finsupp.single_add, h.anchor.ambient.mds.slotDivisor_add, Special.add]

lemma ray_contact {P Q : Chart G ι} (d : P.wire ≠ Q.wire)
    {p : Nat.Primes} {φ : G} {f : Profile G}
    {s t : Set (Phase G p)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : ContactZone φ f s t a b)
    (shift : ∀ n : ℤ, h.ray k ((Panel.paint (Mask.patch hs a)).right (phaseStep p φ ^ n)) =
      h.ray k (Panel.paint (Mask.patch hs a))) :
    (C.obj P).rect (C.obj Q) (h.ray k (Panel.paint (Mask.patch ht b)) P)
      (h.ray k (Panel.paint (Mask.patch hs a)) Q) ≤ C.tri P Q f := by
  have hh := h.anchor.ambient
  obtain ⟨n,hn⟩ := rect_patch hh k hs ht ha hb hz
  have d' : (P.reindex j).wire ≠ (Q.reindex j).wire := d
  rw [← shift n, ray_eval, ray_eval]
  refine sup_le ?_ le_sup_left
  rw [← c.tensor ((B.bare_obj _).has (hh.mds.has_slot ..)) (apart_slot hh d' _ _),
    ← h.transfer.tri, hh.tri_reindex h.anchor.inj d]
  exact c.cut_mono (le_trans le_sup_left (hn d'))

end Hinge

end OAI.NumberTheory.Langlands.BlochKato.Spines
