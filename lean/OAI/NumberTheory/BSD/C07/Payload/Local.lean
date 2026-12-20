module

public import OAI.NumberTheory.BSD.C07.Payload.Images
public import OAI.NumberTheory.BSD.C07.Payload.Regular
public import OAI.NumberTheory.BSD.Central.Point.RegularTensor
public import OAI.NumberTheory.BSD.Central.Point.LabelSpec
public import OAI.NumberTheory.BSD.C07.Payload.Cogen
import OAI.NumberTheory.BSD.C03.LabelSpec

/-!
# Specializing mosaics

With special masks, our projector specializes cleanly at any allowed
point, and same for masked cones. In split coordinates the specialization
of the through cut is again preimage under the projector.
-/

public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z' J : Scope}
variable (W : Studio κ η Y Z' J) (D : Kit S E G κ)

@[expose] def Kit.DiagSpecial : Prop :=
  ∀ a : κ → ℚ, (∀ i, 0 < a i) → (D.mask (.diag a)).Special (S.goodEnv E)

namespace Studio

/-- Mask projector on reduced Board. -/
@[expose] def boardProjAt (P : S.A.Point) (s : Set (Z G)) (a : κ → ℚ) (c : η → ℚ) :
    P.obj ((W.pair D).board a c).obj ⟶ₒ P.obj ((W.pair D).board a c).obj :=
  P.tensHom ((((D.mask (.diag a)).label W.B W.w).atPoint P _).proj s)
    (P.obj ((W.pair D).board a c).horiz).id

theorem sync_boardProj (hs : D.DiagSpecial) {P : S.A.Point}
    (hp : P.Good (S.goodEnv E).place) (s) {a : κ → ℚ} (ha : ∀ i, 0 < a i)
    (c : η → ℚ) :
    P.Sync _ _ (W.boardProj D s a c) (W.boardProjAt D P s a c) :=
  (hp.atPoint (fun p => (hs a ha).split_spec p W.B W.w)).sync_proj s |>.tens (P.sync_id _)

theorem regular_proj_eval [AmbientAPI] (m : W.MosaicLaw D) (hs : D.DiagSpecial)
    {P : S.A.Point} (hp : P.Good (S.goodEnv E).place) (s)
    {a c} (hf : (W.pair D).Fit a c) :
    P.Regular ((W.pair D).F.eval ((W.pair D).wt a c))
      ((W.pair D).F.eval ((W.pair D).wt a c)) ((W.proj D s).eval ((W.pair D).wt a c)) := by
  let e := m.valid.split hf
  rw [show (W.proj D s).eval _ = e.fiber.conj.symm _ from
    (RingEquiv.eq_symm_apply e.fiber.conj).mpr (m.conj_proj s hf)]
  exact (P.regular_fiber e.symm.hom).comp
    ((W.sync_boardProj D hs hp s hf.vert.pos c).regular.comp (P.regular_fiber e.hom))

end Studio

class LocalMosaicAPI : Prop where
  regular_proj {S : ArithSys} {E : Geo} {G : PhaseGroup} {κ η : Type}
    [Finite κ] [Finite η] {Y Z' J : Scope} {W : Studio κ η Y Z' J}
    {D : Kit S E G κ} (m : W.MosaicLaw D) (hs : D.DiagSpecial)
    {P : S.A.Point} (hp : P.Good (S.goodEnv E).place) (s) :
    (W.pair D).F.HomRegular _ P (W.proj D s)

theorem localMosaicAPI [AmbientAPI] [LexRedAPI] [LexCogenAPI]
    [AG.stage.GradeAPI] [AG.stage.SetupAPI] :
    LocalMosaicAPI where
  regular_proj m hs _ hp s := by
    have tail := m.valid.fit_isTail
    obtain ⟨_,_,hf⟩ := tail.nonempty
    refine BLex.HomRegular.of_cogen (BLex.canRed _ _ (m.valid.good hf))
      _ ((tail.grid m.valid).cogen _) ?_
    rintro ⟨_,a,c,hac,rfl⟩
    exact Studio.regular_proj_eval _ _ m hs hp s hac

alias Studio.MosaicLaw.regular_proj := LocalMosaicAPI.regular_proj

namespace Studio.PictureAt

variable [AmbientAPI]
variable {W D} {a : κ → ℚ} {c : η → ℚ} {Θ : Width}
variable {X : (W.pair D).F.gen.Cut} {U : ((W.pair D).board a c).obj.DCut}
variable (h : W.PictureAt D a c Θ X U) (hs : D.DiagSpecial)
variable {P : S.A.Point}

include h hs

theorem stableAt (hp : P.Good (S.goodEnv E).place) (s) :
    (W.boardProjAt D P s a c).Stable (ofDual (P.dspec _ U)) :=
  (W.sync_boardProj D hs hp s h.fit.vert.pos c).respect (h.stable s)

variable [LocalMosaicAPI] [LexRedAPI]

theorem shows_through (s) :
    (W.pair D).F.Shows (fun P => P.Good (S.goodEnv E).place)
      ((W.pair D).splitMap' a c Θ) (W.through D s X)
      ((W.boardProj D s a c).dmap U) where
  ambient := h.ambient
  bijective := h.bijective
  map := h.map_through s
  good := h.good_through s
  clean hp := ((h.clean hp).comap (h.mosaic.regular_proj hs hp s)
    (h.mosaic.idem s) (h.preserved s)).clean

theorem clean_through (hp : P.Good (S.goodEnv E).place) (s) :
    (W.pair D).F.Clean P (W.through D s X) Θ :=
  (h.shows_through hs s).clean hp

/-- Through at a good point, in board coordinates. -/
theorem redCut_through (hp : P.Good (S.goodEnv E).place) (s) :
    (h.redIso P).cut (((W.pair D).F.specCut P (W.through D s X)).eval Θ) =
      (W.boardProjAt D P s a c).comap (ofDual (P.dspec _ U)) :=
  ((h.shows_through hs s).redCut hp).trans <|
    (W.sync_boardProj D hs hp s h.fit.vert.pos c).spec_comap_idem
      (Board.maskProj_sq ..) ((Hom.gc _ _ _).mp (h.stable s))

end Studio.PictureAt
end OAI.NumberTheory.BSD.C07
