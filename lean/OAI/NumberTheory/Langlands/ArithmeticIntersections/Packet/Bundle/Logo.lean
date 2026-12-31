module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bundle.InterpolationBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameWk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FramePack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSlot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack

/-!
# Obtaining the identical blocks

The unit decomposes as d copies of E by a frame in a helper, independent
of the physical packet P. Then P = P ⊗ unit is d copies of P ⊗ E; this
last is isomorphic to d copies of E, so to the unit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Cut
namespace Bundle

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}
variable {x : Pack → MP G ι → Cut S}

theorem Physical.supports (h : Physical x) (p f) : Supports {p.wire} (x p f) := by
  intro g d
  rw [h.mobile, p.supports g d]

theorem supports_full (p : Pack) : Supports {p.wire} (full S p) := p.supports_axis.ivlI

theorem bare_full (p : Pack) : (full S p).Bare :=
  (Cut.le_axis.mp le_rfl).mono fun _ hk => p.snd_of_mem_keys hk

private theorem place_of_unit {X : Cut S} (le : X ≤ Cut.unit) :
    ∃ q : S.pred Mat.one, X = place (.single 0) q :=
  ⟨_, (place_shadow ((place_in ..).of_le le)).symm⟩

private theorem apart_of {X Y : Type*} [SMul Sym X] [SMul Sym Y]
    {p : Pack} {u : X} {v : Y} (h : Supports {p.wire} u) (k : Supports {helper p} v) :
    Apart u v :=
  ⟨_, _, .singleton _, .singleton _, h, k, by simp [ne_helper]⟩

private theorem split (h : Physical x) (p : Pack) :
    ∃ (E : Ivl S) (F : FrameSum S (Fin p.width)), E.Bare ∧
      Supports {helper p} (E, F) ∧ F.Good Cut.unit.ivl (fun _ => E) := by
  obtain ⟨C, X, s, r, spans, P⟩ := h.pieces p
  let i₀ : Fin p.width := ⟨0, p.width_pos⟩
  have : Nonempty (Fin p.width) := ⟨i₀⟩
  let E : Ivl S := ⟨C, Cut.unit, le_sup_left.trans (P i₀).2.2.le⟩
  have t : Supports {helper p} E := E.supports_iff.mpr ⟨s, .unitK⟩
  have q : E.IsQuot Ivl.unit := ⟨bot_le, rfl⟩
  choose R a b k _ using fun i => Ivl.unit_section q (P i).2.1 (P i).2.2 t (P i).1
  refine ⟨E, _, Cut.bare_unit, t.prod (.frame_ofInc (fun _ => t) b),
    FrameSum.good_ofInc a ?_ ?_⟩
  · simpa only [k, Ivl.ivl_hi] using spans
  · have rk : E.rk = 1 / p.size := by
      change (Cut.unit : Cut S).rk - C.rk = _
      rw [Cut.rk_unit, r, sub_sub_cancel]
    simp [rk, Pack.size, (show (p.width : ℝ) ≠ 0 from p.size_pos.ne')]

theorem Physical.logo (h : Physical x) (p : Pack) : ∃ y, Logo x p y := by
  obtain ⟨E, F, bare, sup, hf⟩ := split h p
  let U : Ivl S := Cut.unit.ivl
  let P := full S p
  let A := p.axial (S := S)
  let H := A.wk P (fun _ => U) E
  let G := F.wk U (fun _ => E) P
  have : Nonempty (Fin p.width) := ⟨⟨0, p.width_pos⟩⟩
  have ha : A.Good P (fun _ => U) := p.good_axial
  obtain ⟨se, sf⟩ := supports_prod.mp sup
  have sp : Supports {p.wire} P := supports_full p
  have su (t) : Supports t U := Supports.unitK.ivlI
  have sa : Supports {p.wire} A :=
    Supports.frame_axial (fun i => p.key_zone i) p.keys_zone
  have sh : Supports (duo p) H :=
    (sa.mono (principal p)).frame_wk (sp.mono (principal p)) (fun _ => su _) (se.mono (other p))
  have sg : Supports (duo p) G :=
    (sf.mono (other p)).frame_wk (su _) (fun _ => se.mono (other p)) (sp.mono (principal p))
  have hh : H.Good (P ⊗ᵥ E) (fun _ => E) := by
    have d := apart_of (sp.prod ((supports_pi.mpr (fun _ : Fin p.width => su _)).prod sa)) se
    simpa only [U, Ivl.unit_tensor] using ha.wk bare d.symm
  have hs : Supports {helper p} (U, (fun _ : Fin p.width => E), F) :=
    (su _).prod ((supports_pi.mpr (fun _ => se)).prod sf)
  have hg : G.Good P (fun _ => P ⊗ᵥ E) := by
    simpa only [Ivl.tensor_unit] using hf.wk' (bare_full p) (apart_of sp hs)
  -- Match d copies of E to d copies of E
  let W := H.zipRel F (fun _ => E.ident)
  have sw : Supports (duo p) W :=
    sh.zipRelK (sf.mono (other p)) (fun _ => (se.mono (other p)).identK)
  have hw : W.Iso (P ⊗ᵥ E) U :=
    hh.iso_zipRel hf (fun _ => E.iso_ident)
  -- In the decomposition given by G all blocks are identical.
  let block f := P.cyl E (x p f)
  have slot f : G.zip (fun _ => block f) = x p f := by
    have d := apart_of (sp.prod (h.supports p f)) hs
    exact (hf.zip_wk_cyl (h.has p f) (bare_full p) d).trans (Ivl.cyl_unit (h.has p f))
  choose y hy using (fun f => place_of_unit (hw.rel.has_image (block f)).2)
  refine ⟨y, G.zipRel A (fun _ => W), sg.zipRelK (sa.mono (principal p)) (fun _ => sw),
    hg.iso_zipRel ha (fun _ => hw), fun f => ?_⟩
  rw [← slot f, hg.image_zipRel ha (fun _ => hw.rel) (fun _ => (h.has p f).cyl E)]
  change A.zip (fun _ => W.image (block f)) = _
  rw [hy]
  exact p.zip_axial_place _

private theorem inj (p : Pack) : Function.Injective (copies (S := S) p.keys) := by
  let i : Fin p.width := ⟨0, p.width_pos⟩
  have : Nonempty (Fin p.width) := ⟨i⟩
  have q (z : S.pred Mat.one) : (Cut.unit.ivl).Has (place (.single 0) z) :=
    ⟨bot_le, place_le_place.mpr le_top⟩
  intro v w h
  rw [← p.zip_axial_place, ← p.zip_axial_place] at h
  exact place_inj.mp ((p.good_axial.zip_inj (fun _ => q v) (fun _ => q w)).mp h i)

theorem logo_supports (h : Physical x) {p y} (l : Logo x p y) (f) :
    Supports (duo p) (y f) := by
  obtain ⟨a, s, _, e⟩ := l
  have t := s.imageK ((h.supports p f).mono (principal p))
  rw [e] at t
  intro g d
  have u := t g d
  rw [Cut.smul_copies, p.rename_keys, p.supports.mono (principal p) g d] at u
  exact inj p u

theorem rotate (h : Physical x) {p y} (l : Logo x p y) (g : Sym) :
    Logo x (g • p) (fun f => diagonal g • y f) := by
  obtain ⟨a, s, i, e⟩ := l
  have z : diagonal g • p = g • p := rfl
  have t : diagonal g • full S p = full S (g • p) := by
    rw [full, Ivl.smul_ivl, Cut.smul_axis_pack, z, full]
  refine ⟨diagonal g • a, ?_, ?_, fun f => ?_⟩
  · rw [duo_smul]
    exact s.smul _
  · rw [← t]
    exact i.smul _
  · rw [← z, ← h.mobile, ← Cut.smul_image, e, Cut.smul_copies, p.rename_keys]

theorem Physical.mds (h : Physical x) {A : Slots G ι S}
    (L : ∀ p, Logo x p (A.core p)) : A.MDS where
  sup p f g := by
    obtain ⟨a, _, i, e⟩ := L p
    apply inj p
    rw [Cut.copies_sup, ← e, h.join, i.image_sup (h.has p f), e, e]
  len p f := by
    obtain ⟨a, _, i, e⟩ := L p
    have r := i.size_image (h.has p f)
    rw [e] at r
    simpa [full, Ivl.size, Cut.rk_copies, Pack.size, h.rank] using r

/-- Choose coordinatizations, equivariantly up to the diagonal symmetry. -/
theorem Physical.atlas (h : Physical x) :
    ∃ A : Slots G ι (space S), A.Mobile ∧ A.MDS ∧ ∀ p, Logo x p (A.core p) := by
  classical
  let first (n : ℕ) : Pack := ⟨n, ∅⟩
  choose y l using (fun n => h.logo (first n))
  let turn (p : Pack) : Sym := fun _ => Equiv.swap ∅ p.copy
  have t (p : Pack) : turn p • first p.level = p :=
    Pack.ext rfl (Equiv.swap_apply_left ..)
  let z p f := diagonal (turn p) • y p.level f
  have L p : Logo x p (z p) := by
    have a := rotate h (l p.level) (turn p)
    rwa [t] at a
  refine ⟨⟨z⟩, ?_, h.mds (A := ⟨z⟩) L, L⟩
  intro g p f
  change diagonal g • diagonal (turn p) • y p.level f =
    diagonal (turn (g • p)) • y p.level f
  rw [← mul_smul, ← map_mul]
  apply (logo_supports h (l p.level) f).smul_eq
  intro w m
  refine Wire.ext rfl ?_
  have e : (g * turn p) • root w = turn (g • p) • root w := by
    rw [root_of_mem _ m, ← Pack.smul_wire, ← Pack.smul_wire, mul_smul, t]
    exact congrArg Pack.wire (t (g • p)).symm
  have k := congrArg Wire.copy e
  exact k

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
