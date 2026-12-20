module

public import OAI.NumberTheory.BSD.C07.Payload.MosaicAPI
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Cap
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Act

/-!
# Mosaic display

`Picture`: a displayed cut preserved by masks. Includes both generic
projection laws and (unmasked) specialization properties. Diagonal and
cone cuts give pictures at fitted widths, under the cap and usual slope
conditions.

Portrait applications: at base `wt d c`, cone display and mask projection.
Also splitting isomorphisms and action comparison for all positive d,c.
-/

public section
noncomputable section

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z' J : Scope}
variable (W : Studio κ η Y Z' J) (D : Kit S E G κ)

open OrderDual
namespace Studio

/-- A displayed and mask-preserved cut at a fitted width Θ. -/
structure PictureAt (a : κ → ℚ) (c : η → ℚ) (Θ : Width)
    (X : (W.pair D).F.gen.Cut) (U : ((W.pair D).board a c).obj.DCut) : Prop
    extends (W.pair D).F.Shows (fun P => P.Good (S.goodEnv E).place)
      ((W.pair D).splitMap' a c Θ) X U where
  mosaic : W.MosaicLaw D
  fit : (W.pair D).Fit a c
  wt : Θ = (W.pair D).wt a c
  preserved : W.Preserved D X

/-- At the default paired weight. -/
abbrev Picture (a : κ → ℚ) (c : η → ℚ) :=
  W.PictureAt D a c ((W.pair D).wt a c)

variable {W D}
variable {a : κ → ℚ} {c : η → ℚ}

section

variable {Θ : Width} {X : (W.pair D).F.gen.Cut} {U : ((W.pair D).board a c).obj.DCut}

theorem Picture.atWt (h : W.Picture D a c X U) (he : Θ = (W.pair D).wt a c) :
    W.PictureAt D a c Θ X U := by
  subst Θ
  exact h

theorem Picture.display (h : W.Picture D a c X U) :
    (W.pair D).Display a c X U := h.toShows

namespace PictureAt

variable (h : W.PictureAt D a c Θ X U) (s : Set (Z G))

include h

theorem good_gen : (W.pair D).F.gen.Good Θ := BLex.Good.gen h.ambient

theorem split_proj :
    ((W.pair D).splitMap' a c Θ).fiber ∘ₒ (W.proj D s).eval Θ =
      W.boardProj D s a c ∘ₒ ((W.pair D).splitMap' a c Θ).fiber :=
  h.mosaic.split_proj' s h.fit h.wt

theorem conj_proj :
    h.toShows.iso.fiber.conj ((W.proj D s).eval Θ) = W.boardProj D s a c :=
  Iso.conj_eq_iff.mpr (h.split_proj s)

variable [AmbientAPI]

theorem stable : (W.boardProj D s a c).Stable (ofDual U) := by
  obtain rfl := h.wt
  exact h.mosaic.stable s h.fit h.preserved h.map

theorem good_cell : (W.cell D s).Good Θ :=
  h.mosaic.good_cell s h.good_gen

theorem good_clip : (W.clip D s X).Good Θ :=
  h.mosaic.good_clip s h.preserved h.good

theorem good_through : (W.through D s X).Good Θ :=
  h.mosaic.good_through s h.preserved h.good_gen h.good

theorem map_cell :
    ((W.pair D).splitMap' a c Θ).fiber.map ((W.cell D s).eval Θ) =
      (W.boardProj D s a c).range := by
  obtain rfl := h.wt
  exact h.mosaic.split_cell s h.fit

theorem map_clip :
    ((W.pair D).splitMap' a c Θ).fiber.map ((W.clip D s X).eval Θ) =
      ofDual U ⊓ (W.boardProj D s a c).range := by
  obtain rfl := h.wt
  exact h.mosaic.split_clip s h.fit h.map

theorem map_through :
    ((W.pair D).splitMap' a c Θ).fiber.map ((W.through D s X).eval Θ) =
      (W.boardProj D s a c).comap (ofDual U) := by
  obtain rfl := h.wt
  exact h.mosaic.split_through s h.fit h.map

/-- The dual through cut in split coordinates is the dual image. -/
theorem through_eq_dmap :
    toDual ((W.through D s X).eval Θ) =
      ((W.pair D).splitMap' a c Θ).fiber.dmap ((W.boardProj D s a c).dmap U) :=
  congrArg toDual <| by
    change _ = ((W.pair D).splitMap' a c Θ).fiber.comap ((W.boardProj D s a c).comap _)
    rw [← h.map_through]
    exact (Hom.comap_map_of_injective h.toShows.iso.fiber.injective _).symm

open HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

theorem dlen_through :
    len (toDual ((W.through D s X).eval Θ)) = len ((W.boardProj D s a c).dmap U) := by
  rw [h.through_eq_dmap]
  exact h.toShows.iso.fiber.len_dmap _

end PictureAt
end

namespace MosaicLaw

variable [AmbientAPI] (m : W.MosaicLaw D)

include m

theorem picture_of_larger (hf : (W.pair D).Fit a c)
    {X : (W.pair D).F.gen.Cut} (U : ∀ b d, ((W.pair D).board b d).obj.DCut)
    (hd : ∀ {b d}, (W.pair D).Fit b d → a ≤ b → c ≤ d →
      (W.pair D).Display b d X (U b d))
    (hs : ∀ b d s, (W.boardProj D s b d).Stable (ofDual (U b d))) :
    W.Picture D a c X (U a c) := by
  refine ⟨hd hf le_rfl le_rfl, m, hf, rfl, m.preserved_of_board hf.isTail ?_⟩
  rintro b d ⟨hb, hab, hcd⟩ s
  rw [(hd hb hab hcd).map]
  exact hs ..

variable [CoupledCutsAPI]

theorem picture_diag (hf : (W.pair D).Fit a c)
    (i : κ) (j : η) (τ : Dyad) {l e} (hl : W.B.band.upper ≤ l)
    (he : e ≤ (W.pair D).cap a c i j) :
    W.Picture D a c ((W.pair D).diag i j τ l e)
      (((W.pair D).board a c).diag (.axis i) j τ l e) :=
  m.picture_of_larger hf (fun b d => ((W.pair D).board b d).diag (.axis i) j τ l e)
    (fun hb hab hcd => (m.valid.cuts hb).diag i j τ hl (he.trans (hf.cap_mono hab hcd i j)))
    (fun b d s => (m.masked b d).stable_diag s (.axis i) j τ l e)

variable {ι : Type} {i : ι → κ} {j : ι → η}

theorem picture_diags [Finite ι] (hf : (W.pair D).Fit a c)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (τ) {l e : ι → ℝ} (hl : ∀ t, W.B.band.upper ≤ l t)
    (he : ∀ t, e t ≤ (W.pair D).cap a c (i t) (j t)) :
    W.Picture D a c ((W.pair D).diags i j τ l e)
      (((W.pair D).board a c).diags (fun t => .axis (i t)) j τ l e) :=
  m.picture_of_larger hf (fun b d =>
    ((W.pair D).board b d).diags (fun t => .axis (i t)) j τ l e)
    (fun hb hab hcd => (m.valid.cuts hb).diags hi hj τ hl
      (fun t => (he t).trans (hf.cap_mono hab hcd _ _)))
    (fun b d s => (m.masked b d).stable_diags s _ j τ l e)

theorem picture_cone [Fintype ι] [Nonempty ι] (hf : (W.pair D).Fit a c)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (τ) {l e} (hl : W.B.band.upper ≤ l)
    (he : ∀ t, e ≤ (W.pair D).cap a c (i t) (j t)) :
    W.Picture D a c ((W.pair D).cone i j τ l e)
      (((W.pair D).board a c).cone (fun t => .axis (i t)) j τ l e) :=
  m.picture_of_larger hf (fun b d =>
    ((W.pair D).board b d).cone (fun t => .axis (i t)) j τ l e)
    (fun hb hab hcd => (m.valid.cuts hb).cone hi hj τ hl
      (fun t => (he t).trans (hf.cap_mono hab hcd _ _)))
    (fun b d s => (m.masked b d).stable_cone s _ j τ l e)

end MosaicLaw
end Studio

theorem Coupled.splitMap'_act {E' cv ch} (C : Coupled S E E' cv ch κ η Y Z' J)
    {a c b d Θ Θ'} (he : Θ = C.wt a c) (he' : Θ' = C.wt b d)
    {f : (C.board a c).obj ⟶ᵦ (C.board b d).obj} {s}
    (h : C.splitMap b d ∘ᵦ C.F.act _ _ s = f ∘ᵦ C.splitMap a c) :
    C.splitMap' b d Θ' ∘ᵦ C.F.act Θ Θ' s = f ∘ᵦ C.splitMap' a c Θ := by
  subst Θ Θ'
  exact h

namespace Portrait

variable (T : Portrait κ) (D : Kit S E G κ)

/-- Portrait picture. -/
abbrev Picture (d c : ℚ) :=
  T.studio.PictureAt D (T.fill d) (fun _ => c) (wt d c) (T.diag D) (T.boardDiag D d c)

theorem pair_cap (d c : ℚ) :
    (T.pair D).cap (T.fill d) (fun _ => c) T.i () =
      harm (T.B.band.lower * d) c := by
  rw [Coupled.cap, fill_i]
  rfl

theorem pair_zaxis (j) : (T.pair D).zaxis j = hAxis .E :=
  congrArg Subtype.val (T.z_studio j)

omit [RFClosed] [Finite κ] in
theorem fill_step (d d' : ℚ) : AxisStep T.i (T.fill d) (T.fill d') :=
  fun _ hk => (T.fill_of_ne d hk).trans (T.fill_of_ne d' hk).symm

@[expose] section

/-- Action on board, vertical. -/
abbrev yOp (d d' c : ℚ) (s : MarkVal) : (T.board D d c).obj ⟶ᵦ (T.board D d' c).obj :=
  (D.act.arrow (vAxis .E) T.i (T.fill d) (T.fill d') s).rf.slot T.B T.w ⊗ₕᵦ
    (T.board D d c).horiz.id

/-- Action on board, horizontal. -/
abbrev zOp (d c c' : ℚ) (s : MarkVal) : (T.board D d c).obj ⟶ᵦ (T.board D d c').obj :=
  (T.board D d c).vert.id ⊗ₕᵦ
    horizOp S.coord E (hAxis .E) () (fun _ => c) (fun _ => c') s

end

theorem pair_yOp (d d' c : ℚ) (s) :
    (T.pair D).yOp ⟨vAxis .E, by simp⟩ (T.fill d) (T.fill d') (fun _ => c) s =
      T.yOp D d d' c s := rfl

theorem pair_zOp (d c c' : ℚ) (s) :
    (T.pair D).zOp () (T.fill d) (fun _ => c) (fun _ => c') s =
      T.zOp D d c c' s := by
  rw [Coupled.zOp, Coupled.plainOp, pair_zaxis]

namespace Valid

variable {T D} {K} (ht : T.Valid) (hD : D.Valid K) {d c : ℚ}

include ht hD

theorem mosaic [MosaicAPI] : T.studio.MosaicLaw D :=
  ht.studio.mosaic hD

theorem split_y [CoupledActAPI] {d'} (hd : 0 < d) (hd' : 0 < d') (hc : 0 < c)
    {s} (hs : s ∈ marks E ((vAxis .E).w (d' - d))) :
    T.split D d' c ∘ᵦ (T.pair D).F.act _ _ s = T.yOp D d d' c s ∘ᵦ T.split D d c := by
  apply (T.pair D).splitMap'_act (T.pair_wt_fill D d c).symm (T.pair_wt_fill D d' c).symm
  rw [← pair_yOp]
  apply (ht.pair hD).acts.y (ht.fit_fill D hd hc) (ht.fit_fill D hd' hc) (T.fill_step d d')
  change s ∈ marks E ((vAxis .E).w (T.fill d' T.i - T.fill d T.i))
  rwa [fill_i, fill_i]

theorem split_z [CoupledActAPI] {c'} (hd : 0 < d) (hc : 0 < c) (hc' : 0 < c')
    {s} (hs : s ∈ marks E ((hAxis .E).w (c' - c))) :
    T.split D d c' ∘ᵦ (T.pair D).F.act _ _ s = T.zOp D d c c' s ∘ᵦ T.split D d c := by
  apply (T.pair D).splitMap'_act (T.pair_wt_fill D d c).symm (T.pair_wt_fill D d c').symm
  rw [← pair_zOp]
  apply (ht.pair hD).acts.z (ht.fit_fill D hd hc) (ht.fit_fill D hd hc')
    (fun _ hn => (hn (Subsingleton.elim ..)).elim)
  rwa [pair_zaxis]

theorem split_proj [MosaicAPI] (hd : 0 < d) (hc : 0 < c) (s) :
    (T.split D d c).fiber ∘ₒ (T.proj D s).eval (wt d c) =
      T.boardProj D s d c ∘ₒ (T.split D d c).fiber :=
  (ht.mosaic hD).split_proj' s (ht.fit_fill D hd hc) (T.pair_wt_fill D d c).symm

variable [AmbientAPI]

theorem good (hd : 0 < d) (hc : 0 < c) : (T.pair D).F.Good (wt d c) := by
  rw [← T.pair_wt_fill D d c]
  exact (ht.pair hD).good (ht.fit_fill D hd hc)

theorem good_gen (hd : 0 < d) (hc : 0 < c) : (T.pair D).F.gen.Good (wt d c) :=
  BLex.Good.gen (ht.good hD hd hc)

@[expose] def splitIso (hd : 0 < d) (hc : 0 < c) :
    (T.pair D).F.eval (wt d c) ≅ᵦ (T.board D d c).obj :=
  (ht.pair hD).split' (ht.fit_fill D hd hc) (T.pair_wt_fill D d c).symm

theorem splitIso_hom (hd : 0 < d) (hc : 0 < c) :
    (ht.splitIso hD hd hc).hom = T.split D d c := rfl

variable [MosaicAPI] [CoupledCutsAPI]

theorem picture (hf : T.Fit d c) : T.Picture D d c :=
  ((ht.mosaic hD).picture_diag (ht.fit_fill D hf.d_pos hf.c_pos) T.i () T.τ ht.slope
    ((T.pair_cap D d c).symm ▸ hf.cap)).atWt (T.pair_wt_fill D d c).symm

theorem preserved : T.studio.Preserved D (T.diag D) := by
  obtain ⟨_,hf⟩ := T.exists_fit
  exact (ht.picture hD hf).preserved

end Valid
end Portrait
end OAI.NumberTheory.BSD.C07
