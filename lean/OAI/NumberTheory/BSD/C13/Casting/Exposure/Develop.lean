module

public import OAI.NumberTheory.BSD.C13.Casting.Exposure.Lift
public import OAI.NumberTheory.BSD.C13.Casting.Exposure.Freeze
public import OAI.NumberTheory.BSD.C07.Payload.Idem
public import OAI.NumberTheory.BSD.C07.Payload.Residual
public import OAI.NumberTheory.BSD.C12.Test.Short

import OAI.NumberTheory.BSD.C12.BLex.Linear

/-!
# Calibrate good-gate cones

We:
* develop the mask balance properties abstractly for any raster of
  masks (thinking of either the total or raw system), in particular
  deriving small residuals from moment calibration on a nested cut;
* prepare transport across a reel of isomorphisms;
* isolate raw calibration data and derive raw mask balance;
* put together, transporting to the total system.
-/

/-!
## Mask balance

In this section we prepare the two single-pair calibration checks for
`Inlay.Admissible`, at one width. We work here **independent**
of which system we're checking: we only need the *masks*, i.e.,
idempotents with phase labels on a generic module
(no rational structure, filtration, or other data).

The main lemma takes such a system and two nested stable cuts,
modeling the many-pair cone and the associated singleton
respectively. If we have the quaternionic calibration on the latter,
then we obtain the small-residual check on the former.

The check itself knows nothing about the singleton or the measure;
thus we can later transport these two checks to the total module
without having to transport any singleton cone.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C13.Casting

open ShaFiniteness Stage RankCircuits.EC Filter Topology
open scoped Quaternion

variable {E : Geo} {J : Scope} {C : Stage}

/-- Masks by tiles, without other data. -/
structure Raster (T : Tiles) (F : LexMod (widthChart E J) C) where
  mask : ∀ n, T.α n → F.Hom F
  idem : ∀ n i, (mask n i).Idem

namespace Raster

variable {T : Tiles} {F : LexMod (widthChart E J) C}
    (r : Raster T F)

/-- The vanishing cut on preimage by mask. -/
def through (X : F.Cut) (n) (i : T.α n) : F.Cut :=
  (r.mask n i).comap X

def Stable (X : F.Cut) : Prop := ∀ n i, X ≤ r.through X n i

/-- Masked packet length (colength of through). -/
def R (X : F.Cut) (n) (i : T.α n) (W) := HeckeWeil.AR.qlen ((r.through X n i).eval W)

variable [C.Tensor]

/-- Masked packet form. -/
def H (P : Probes E C) (X : F.Cut) (n) (i : T.α n) (W : Width) : QPair :=
  P.H F W - P.H (r.through X n i).sub W

def Small (P : Probes E C) (X : F.Cut) (W : Width) (y z : Axis) : Prop :=
  Tendsto (fun n => ∑ i, (r.H P X n i W).diag (y.qrow - T.rep n i • z.qrow)) atTop (𝓝 0)

/-- Mask balance at one pair with widths a,c. -/
structure Balance (P : Probes E C) (X : F.Cut) (W : Width)
    (y z : Axis) (a c : ℚ) : Prop where
  length (n i) : r.R X n i W =
    a * (r.R X n i (W + y.sq) - r.R X n i W) +
    c * (r.R X n i (W + z.sq) - r.R X n i W)
  residual : r.Small P X W y z

variable {r} {P : Probes E C} {X Y : F.Cut} {W : Width} {y z : Axis}

omit [C.Tensor] in
theorem Stable.good (s : r.Stable X) (gF : F.Good W) (gX : X.Good W) (n i) :
    (r.through X n i).Good W :=
  (r.idem n i).good_comap gF gX (s n i)

variable [C.TensorFlat] [C.TensorVol] [Probes.ShortAPI]
    {k : C.KLin Kalg} (hp : P.Good k) (lin : F.IsLinear k.toScalars) (gF : F.Good W)
include hp lin gF

theorem H_pos (gX : X.Good W) (s : r.Stable X) (n i) :
    (r.H P X n i W).Pos :=
  hp.H_pos_diff (r.through X n i).incl (r.through X n i).incl_injective lin
    (s.good gF gX n i) gF

/-- Larger vanishing means smaller masked packet form. -/
theorem H_mono (gY : Y.Good W) (gX : X.Good W)
    (sY : r.Stable Y) (sX : r.Stable X) (h : Y ≤ X) (n i) :
    (r.H P Y n i W - r.H P X n i W).Pos := by
  rw [H, H, sub_sub_sub_cancel_left]
  have hi : r.through Y n i ≤ r.through X n i := (r.mask n i).comap_mono h
  exact hp.H_pos_diff ((r.through Y n i).inclusion _ hi)
    ((r.through Y n i).inclusion_injective _ hi)
    ((r.through X n i).isLinear lin) (sY.good gF gY n i) (sX.good gF gX n i)

/-- Small residual on X, using calibration on Y. -/
theorem small {G : PhaseGroup} {L : LayerLaw G} {B : Box} {l e d : ℝ}
    (gY : Y.Good W) (gX : X.Good W) (sY : r.Stable Y) (sX : r.Stable X) (h : Y ≤ X)
    (D : T.Partition B G) (hd : 0 ≤ d)
    (hY : ∀ n i, C07.MaskMoments (fun g => g) (L.coneMoment B l e) d
      (D.ev n i) (r.H P Y n i W) y z) : r.Small P X W y z := by
  refine C07.MaskMoments.squeeze T.tendsto_tol ?_ hd D.measurableSet D.pairwiseDisjoint
    ?_ hY (H_pos hp lin gF gX sX) (H_mono hp lin gF gY gX sY sX h)
  · fun_prop
  · simpa only [Z.scale_val, ← dist_eq_norm_sub] using D.near

end Raster

variable {T : Tiles} {A : AC} {F : BLex (widthChart E J) A}
    {S : Split J} {L : Light S F}

/-- Masks of the total system. -/
def stencil (I : Inlay T L) : Raster T F.gen where
  mask := I.mask
  idem n i := (I.diag n).idem i

end OAI.NumberTheory.BSD.C13.Casting

end

/-!
## Transport of mask balance

We isolate a generic situation. On a reel:
* two modules compare by β; F on the total axes, G on markers;
* each has a raster of masks, and β respects these;
* X on F traces Y on G.

With markers-only detection on F and isomorphism extension on
shrinking, mask stability and balance on Y at a diagonal width W
imply the same on X (under goodness assumptions on both modules and
both cuts). Thus we can check balance pointwise (W).
The isomorphisms and mask intertwining themselves must be available
throughout the reel for H transport.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C13.Casting.Reel

open ShaFiniteness Stage RankCircuits.EC
open scoped Quaternion

variable {E : Geo} {C : Stage} {J J' : Scope}
    {F : LexMod (widthChart E J') C} {G : LexMod (widthChart E J) C}

/-- Detection of cuts by probes. -/
def Detects (c : Reel J) (F : LexMod (widthChart E J') C) : Prop :=
  ∀ ⦃U V : F.Cut⦄, (∀ i, U.eval (c.w i) ≤ V.eval (c.w i)) → U ≤ V

variable [C.Tensor] {K : C.Obj} {T : Tiles}

/-- A compatible comparison, with masks intertwined and cuts traced. -/
structure Replay (c : Reel J) (p : Raster T F) (q : Raster T G)
    (K : C.Obj) (X : F.Cut) (Y : G.Cut) extends c.Compare F G K where
  rank : K.vol = 1
  trace (i) : Tracks (iso i) (X.eval _) (Y.eval _)
  mask (n j i) : (iso i).hom ∘ₒ (p.mask n j).eval _ =
    ((q.mask n j).eval _ ⊗ₕ K.id) ∘ₒ (iso i).hom

namespace Replay

private theorem diag_eq {H L : QPair} {y z : Axis}
    (h : ∀ ⦃i j⦄, i ∈ J → j ∈ J → H.entry i j = L.entry i j)
    (hy : y ∈ J) (hz : z ∈ J) (r : ℍ) :
    H.diag (y.qrow - r • z.qrow) = L.diag (y.qrow - r • z.qrow) := by
  rw [C07.MaskMoments.expand, C07.MaskMoments.expand]
  change (H.entry y y).re - _ + _ * (H.entry z z).re = _
  rw [h hy hy, h hy hz, h hz hz]
  rfl

variable [C.TensorFlat] {c : Reel J}
    {p : Raster T F} {q : Raster T G} {X : F.Cut} {Y : G.Cut}
    (e : c.Replay p q K X Y)
include e

theorem through (n j i) :
    Tracks (e.iso i) ((p.through X n j).eval _) ((q.through Y n j).eval _) :=
  (e.trace i).pull (e.mask n j i)

theorem stable (det : c.Detects F) (sY : q.Stable Y) : p.Stable X :=
  fun n j => det fun i => (e.trace i).mono (e.through n j i) (sY n j _)

variable [C.TensorVol] {W : Width}

theorem R_eq (hw : W ∈ Set.range c.w) (n j) : p.R X n j W = q.R Y n j W := by
  obtain ⟨i, rfl⟩ := hw
  exact (e.through n j i).qlen_eq e.rank

variable [_root_.OAI.NumberTheory.BSD.Probes.API] [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI]
  [_root_.OAI.NumberTheory.BSD.Probes.SubstAPI]
variable {P : Probes E C} {k : C.KLin Kalg}
    {inc : J ⊆ J'} (ext : c.Extends E K inc)
    (hp : P.Good k) (lf : F.IsLinear k.toScalars) (lg : G.IsLinear k.toScalars)
    (gf : F.Good W) (gx : X.Good W) (sx : p.Stable X)
    (gg : G.Good W) (gy : Y.Good W) (sy : q.Stable Y)
include ext hp lf lg gf gx sx gg gy sy

/-- Masked packet form on markers agrees. -/
theorem H_eq (n j) {a b} (ha : a ∈ J) (hb : b ∈ J) :
    (p.H P X n j W).entry a b = (q.H P Y n j W).entry a b := by
  obtain ⟨d⟩ := e.sub (e.through n j)
  simp only [Raster.H, QPair.entry, QPair.sub_apply]
  exact congrArg₂ (· - ·) (e.entry e.rank ext hp lf gf lg gg ha hb)
    (d.entry e.rank ext hp ((p.through X n j).isLinear lf) (sx.good gf gx n j)
      ((q.through Y n j).isLinear lg) (sy.good gg gy n j) ha hb)

/-- Transport balance. -/
theorem balance {y z : Axis} (hy : y ∈ J) (hz : z ∈ J) {a d : ℚ}
    (hw : W ∈ Set.range c.w) (hwy : W + y.sq ∈ Set.range c.w)
    (hwz : W + z.sq ∈ Set.range c.w)
    (hY : q.Balance P Y W y z a d) : p.Balance P X W y z a d where
  length n j := by rw [e.R_eq hw, e.R_eq hwy, e.R_eq hwz]; exact hY.length n j
  residual := by
    refine Filter.Tendsto.congr (fun n => ?_) hY.residual
    exact Finset.sum_congr rfl (fun j _ =>
      (diag_eq (fun _ _ => e.H_eq ext hp lf lg gf gx sx gg gy sy n j) hy hz _).symm)

end Replay
end OAI.NumberTheory.BSD.C13.Casting.Reel

end

/-!
## Calibrated plate

`Plate`: the raw mask data used, with two calibrations:
* lengths for many-pair cone, in Euler identity form;
* quaternionic moments for each single-pair cone.
We deduce the mask balance conditions on raw modules using PSD
domination of many by single.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting
open C07 ShaFiniteness Stage

variable [RFClosed] {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup} {B : Box}
    (L : Layout X d) (D : Kit S X.E G (Fin d)) {T : Tiles}

local notation "C" => L.coupled B D

/-- Raw mask input for one gate and label, at all widths above. -/
structure Plate (P : Probes X.E S.A.G) (cells : T.Partition B G)
    (g : Gate B) (σ : Label d) where
  raster : Raster T (C).F.gen
  aligns {a c} (h : g.Above a c) (n j) :
    ((C).splitMap a c).fiber ∘ₒ (raster.mask n j).eval _ =
      ((C).board a c).maskProj (D.mask _) (cells.ev n j) ∘ₒ ((C).splitMap a c).fiber
  stable : raster.Stable (many L D g σ)
  singleStable (i) : raster.Stable (single L D g σ i)
  euler {a c} (h : g.Above a c) (i : Fin d) (n j) :
    let R := raster.R (many L D g σ) n j
    let W := L.wt a c
    R W = a i * (R (W + (y X i).sq) - R W) +
      c i * (R (W + (L.z i).sq) - R W)
  moments {a c} (h : g.Above a c) (i : Fin d) (n j) :
    MaskMoments (fun g => g) (D.law.coneMoment B g.l g.e)
      (widthMinor a i * widthMinor c i) (cells.ev n j)
      (raster.H P (single L D g σ i) n j (L.wt a c)) (y X i) (L.z i)

variable [Probes.ShortAPI] [CoupledCutsAPI] [AmbientAPI]
    {L D} {P : Probes X.E S.A.G} {cells : T.Partition B G} {g : Gate B} {σ : Label d}

theorem Plate.balance (Q : Plate L D P cells g σ)
    (hd : 0 < d) (ok : (C).Valid) (hp : P.Good S.k.G)
    {a c} (h : g.Above a c) (i : Fin d) :
    Q.raster.Balance P (many L D g σ) (L.wt a c) (y X i) (L.z i) (a i) (c i) where
  length := Q.euler h i
  residual :=
    Raster.small hp ok.linear.gen (ok.good_gen (h.fit L D))
      (h.single_display L D σ ok i).good (h.cone_display L D σ ok hd).good
      (Q.singleStable i) Q.stable (single_le L D g σ i) cells
      (mul_pos (widthMinor_pos (fun t _ => h.v_pos t))
        (widthMinor_pos (fun t _ => h.h_pos t))).le
      (Q.moments h i)

end OAI.NumberTheory.BSD.C13.Casting

end

/-!
## Develop mask balance

A calibrated raw plate and a developed cut give a replay on
the high diagonal reel: the α and β compatibilities imply the
intertwining and tracing conditions of `Replay`. We thus deduce mask
stability and balance of the developed cut by transport along β,
equally for every high diagonal and every pair.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting.Bin
open C07 ShaFiniteness Stage AG

variable [RFClosed] [AmbientAPI]
variable {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup} {B : Box}
    {L : Layout X d} {D : Kit S X.E G (Fin d)}
    {F : BLex (widthChart X.E L.total) S.A} {T : Tiles} {lg : Light L.totalSplit F}
    {I : Inlay T lg} {p : Pattern d F.gen.Cutᵒᵈ}
    {N : Negative L B D I p}
    {P : Probes X.E S.A.G} {g : Gate B} {σ : Label d} {U : F.gen.Cut}
    (b : Bin N g σ U)
    (Q : Plate L D P N.cells g σ)
    (ok : (L.coupled B D).Valid)

include b Q ok

omit b in
theorem aligns_beta {a c} (h : g.Above a c) (n j) :
    (N.beta h.v_pos h.h_pos).fiber.hom ∘ₒ (I.mask n j).eval _ =
      ((Q.raster.mask n j).eval _ ⊗ₕ N.K.fiber.id) ∘ₒ (N.beta h.v_pos h.h_pos).fiber.hom :=
  mask_square (ok.split (h.fit L D)).fiber (N.eq_gen h.v_pos h.h_pos)
    (N.mask _ _ n j) (Q.aligns h n j)

theorem replay :
    Nonempty ((reel g L).Replay (stencil I) Q.raster N.K.fiber U (many L D g σ)) :=
  ⟨{ iso := fun i => (N.beta i.above.v_pos i.above.h_pos).fiber
     nat := fun _ _ => N.nat _ _ _ _
     rank := N.rank
     trace := fun i => b.trace i.above
     mask := fun n j i => aligns_beta Q ok i.above n j }⟩

variable [SplitRank] (blind : F.gen.Blind L.totalSplit)
include blind

theorem stable : (stencil I).Stable U := by
  obtain ⟨e⟩ := b.replay Q ok
  exact e.stable (fun _ _ => g.reel_le L blind) Q.stable

variable [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.SetupAPI] [_root_.OAI.NumberTheory.BSD.LexCogenAPI]
  [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI] [_root_.OAI.NumberTheory.BSD.MarkAPI]
  [_root_.OAI.NumberTheory.BSD.Probes.API] [_root_.OAI.NumberTheory.BSD.Probes.SubstAPI]
  [_root_.OAI.NumberTheory.BSD.Probes.ShortAPI]
variable [CoupledCutsAPI]

theorem balance (hd : 0 < d) (hp : P.Good S.k.G) (lin : F.gen.IsLinear S.k.G.toScalars)
    {a c} (h : g.Above a c) (good : F.gen.Good (L.wt a c)) (i : Fin d) :
    (stencil I).Balance P U (L.wt a c) (y X i) (L.z i) (a i) (c i) := by
  obtain ⟨e⟩ := b.replay Q ok
  exact e.balance ((reel g L).extension _ _ L.totalSplit.m_sub) hp
    lin ok.linear.gen good (b.good (h.tail_wt L)) (b.stable Q ok blind)
    (ok.good_gen (h.fit L D)) (h.cone_display L D σ ok hd).good Q.stable
    (L.pairs.y_mem i) (L.pairs.z_mem i)
    (h.wt_mem L) (h.advance_v L i) (h.advance_h L i)
    (Q.balance hd ok hp h i)

end OAI.NumberTheory.BSD.C13.Casting.Bin

end
