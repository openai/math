module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Comparison
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Marker

/-!
# Naturality through marker transfer

For comparisons of marked systems preserving the marker at stages,
the maps between the narrow limits preserve the transferred marker.

Even for a comparison from an unmarked system, if at stages the
marker preserves images, then so does the transferred marker.

Besides narrow limits, we go through the frozen limits at wider
widths. Crucially we check the commutations *before* taking limits;
some intermediate objects need not be bounded.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open Sheet Sheet.Arr WallDom
local notation "R" => WallDom.rat

variable [UPTheory] {C C' D : Sheet} [C.Length] [C'.Length] [D.Length]
  {U : Ultrafilter ℕ}
  {g : Chart} {p p' : Finset ℕ}
  {W : ℕ → WallRep C ℤ} {W' : ℕ → WallRep C' ℤ}
  {B : Batch g p W} {B' : Batch g p' W'}
  {A H : HMat ℕ}
  {T : Tower} {u : T.A}
  {m : ℕ → MarkMap T C} {m' : ℕ → MarkMap T C'}

namespace Port

/-- Stage probe: action before freezing (renamed), followed by the
map to frozen objects. Target is no longer at a narrow width! -/
def probe (S : Port U C D) (B : Batch g p W) (m : ℕ → MarkMap T C)
    (A H : HMat ℕ) (u : T.A) (i : ℕ) : D.Arr :=
  S.F.arr (B.q i (g.strip A i + H.pull g.P)) ⊚
    S.F.arr (m i (H.pull g.P) (g.strip A i) (T.pull g.P u))

/-- Limit probe. -/
def readout (S : Port U C D) (B : Batch g p W) (m : ℕ → MarkMap T C)
    (A H : HMat ℕ) (u : T.A) : (Limit U D).Arr :=
  UP.arr U (S.probe B m A H u)

variable [C.Linear KB] [T.BasicLaws] [FreeUl U]
    (S : Port U C D) (I : B.Ink m)
include I

omit [FreeUl U] in
private theorem probe_eq (ha : (R p).Valid A) (h : (R g.r).Valid H)
    (hu : u ∈ T.H H) :
    S.probe B m A H u =
      fun i => S.F.arr (I.raw i H (g.strip A i) u) ⊚ S.F.arr (B.q i (g.strip A i)) := by
  funext i
  have hx := g.strip_valid ha i
  have hy := g.p_valid h
  have hv := T.pull_mem g.allowed hu
  have v := (I.orig i).laws.on hx hy hv
  have w := (B.frozen i).hom.on ((g.leftClosed p).valid hx hy)
  have x := (B.frozen i).hom.on hx
  have y := I.raw_on hx h hu i
  unfold probe
  rwₒ [← S.F.arr_compT, ← S.F.arr_compT, I.comm i hx hy hv]
  rfl

theorem fits_probe (ha : (R p).Valid A) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    UP.FitsArr U (S.probe B m A H u) := by
  rw [S.probe_eq I ha h hu]
  exact (S.fit (I.fits_raw U (B.scope.strip ha) h hu)).comp (S.fit (B.fits_q U ha))

private theorem readout_eq (ha : (R p).Valid A) (h : (R g.r).Valid H)
    (hu : u ∈ T.H H) :
    S.readout B m A H u =
      S.G.arr (I.stamp U H (g.strip A) u ⊚ B.proj U A) := by
  have hx := B.scope.strip ha
  have xf := I.fits_raw U hx h hu
  have yf := B.fits_q U ha
  rw [readout, S.probe_eq I ha h hu, UP.arr_comp (S.fit xf) (S.fit yf),
    ← S.lift.arr xf, ← S.lift.arr yf]
  exact (S.G.arr_compT
    ((B.proj_on U ha).tgt.trans (I.stamp_on U hx h hu).src.symm)).symm

theorem factor [C.Ab] [C.Ranked] [WallRayTheory]
    (ha : (R p).Valid A) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    S.G.arr (B.proj U (A + H)) ⊚ S.G.arr (I.transfer U H A u) =
      S.G.arr ((B.correct U H).run (g.strip A + g.left H)) ⊚ S.readout B m A H u := by
  have v := (I.acts_transfer U).laws.on ha h hu
  have w := B.proj_on U (ha.add (h.mono B.scope.lower))
  have x := B.proj_on U ha
  have y := I.stamp_on U (B.scope.strip ha) h hu
  have z := B.correct_on U ha h
  rwₒ [S.readout_eq I ha h hu, ← S.G.arr_compT, ← S.G.arr_compT, I.transfer_comm U ha h hu]

end Port

namespace Comparison

variable (P : Comparison U D B B')

/-- Intertwining markers at stages (only need the relation at
left-thin source widths). -/
def Intertwines (m : ℕ → MarkMap T C) (m' : ℕ → MarkMap T C') : Prop :=
  ∀ i ⦃A H u⦄, (R p).Valid A → (R g.l).Valid H → u ∈ T.H H →
    P.f i (g.strip A i + H) ⊚ P.l.F.arr (m i H (g.strip A i) u) =
      P.r.F.arr (m' i H (g.strip (P.z + A) i) u) ⊚ P.f i (g.strip A i)

/-- Image preservation at stages. -/
def Keeps (m' : ℕ → MarkMap T C') : Prop :=
  ∀ i ⦃A H u⦄, (R p).Valid A → (R g.l).Valid H → u ∈ T.H H →
    (P.r.F.arr (m' i H (g.strip (P.z + A) i) u)).map (P.f i (g.strip A i)).im ≤
      (P.f i (g.strip A i + H)).im

private theorem probe_comm [T.BasicLaws] (e : P.Intertwines m m') (ha : (R p).Valid A)
    (h : (R g.r).Valid H) (hu : u ∈ T.H H) (i) :
    P.lift i (g.strip A i + H.pull g.P) ⊚ P.l.probe B m A H u i =
      P.r.probe B' m' (P.z + A) H u i ⊚ P.f i (g.strip A i) := by
  have hv := g.p_valid h
  have hy := (g.leftClosed p).valid (g.strip_valid ha i) hv
  unfold Port.probe

  rw [← comp_assoc, P.lift_comm i hy, comp_assoc,
    e i ha hv (T.pull_mem g.allowed hu), ← comp_assoc, ← add_assoc, P.offset]

private theorem probe_im [T.BasicLaws] (k : P.Keeps m') (ha : (R p).Valid A)
    (h : (R g.r).Valid H) (hu : u ∈ T.H H) (i) :
    (P.r.probe B' m' (P.z + A) H u i).map (P.f i (g.strip A i)).im ≤
      (P.lift i (g.strip A i + H.pull g.P)).im := by
  have hv := g.p_valid h
  have e := P.lift_comm i ((g.leftClosed p).valid (g.strip_valid ha i) hv)
  rw [← add_assoc, P.offset] at e
  rw [Port.probe, map_comp]
  refine (map_mono _ (k i ha hv (T.pull_mem g.allowed hu))).trans ?_
  rw [← im_comp, ← e]
  exact im_comp_le_im ..

section

variable [FreeUl U] [T.BasicLaws] [C'.Linear KB]

private theorem readout_comm [C.Linear KB] (I : B.Ink m) (I' : B'.Ink m')
    (e : P.Intertwines m m') (ha : (R p).Valid A) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    P.wide (g.strip A + g.left H) ⊚ P.l.readout B m A H u =
      P.r.readout B' m' (P.z + A) H u ⊚ P.thinMap A := by
  have fl := P.fits_lift ((B.scope.strip ha).add (g.good_left p h))
  have fx := P.l.fits_probe I ha h hu
  have fy := P.r.fits_probe I' (P.valid_add ha) h hu
  unfold wide Port.readout thinMap
  rw [← UP.arr_comp fl fx, ← UP.arr_comp fy (P.fits ha)]
  exact UP.arr_congr (.of_forall (P.probe_comm e ha h hu))

private theorem readout_im (I' : B'.Ink m')
    (k : P.Keeps m') (ha : (R p).Valid A) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    (P.r.readout B' m' (P.z + A) H u).map (P.thinMap A).im ≤
      (P.wide (g.strip A + g.left H)).im := by
  have fl := P.fits_lift ((B.scope.strip ha).add (g.good_left p h))
  have fy := P.r.fits_probe I' (P.valid_add ha) h hu
  rw [thinMap, Port.readout, wide, ← UP.cut_im (P.fits ha), ← UP.cut_im fl,
    ← UP.cut_map fy (P.fits ha).im]
  exact UP.cut_mono fl.im (.of_forall (P.probe_im k ha h hu))

end

variable [C.Ranked] [C'.Ranked] [FreeUl U] [WallRayTheory]

private theorem correct_comm (ha : (R p).Valid A) (h : (R g.r).Valid H) :
    P.wide (g.strip (A + H)) ⊚ P.l.G.arr ((B.correct U H).run (g.strip A + g.left H)) =
      P.r.G.arr ((B'.correct U H).run (g.strip (P.z + A) + g.left H)) ⊚
        P.wide (g.strip A + g.left H) := by
  have e := (P.match_correct H).sq ((B.scope.strip ha).add (g.good_left p h))
  rw [B.correct_degree U h, add_assoc, add_comm (g.left H), sub_add_cancel,
    ← add_assoc (fixed P.z), ← g.strip_left, ← g.strip_add A H] at e
  exact e

variable [C'.Linear KB] [C'.Ab] [T.BasicLaws]

/-- Intertwining at stages implies intertwining the transferred markers. -/
theorem transfer_comm [C.Linear KB] [C.Ab]
    (I : B.Ink m) (I' : B'.Ink m')
    (e : P.Intertwines m m') (ha : (R p).Valid A) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    P.thinMap (A + H) ⊚ P.l.G.arr (I.transfer U H A u) =
      P.r.G.arr (I'.transfer U H (P.z + A) u) ⊚ P.thinMap A := by
  have hv := ha.add (h.mono B.scope.lower)
  have ha' := P.valid_add ha
  have y := P.thinMap_on hv
  have w := P.r.G.arr_on ((I'.acts_transfer U).laws.on ha' h hu)
  rw [add_assoc] at w
  have z := P.r.G.arr_on (B'.proj_on U (P.valid_add hv))
  apply (P.r.G.iso_arrT (B'.proj_iso U (P.valid_add hv))).mono.cancel
    (by rw [tgt_comp, y.tgt, z.src]) (by rw [tgt_comp, w.tgt, z.src])
  rw [← comp_assoc, ← P.square hv, comp_assoc, P.l.factor I ha h hu,
    ← comp_assoc, P.correct_comm ha h, comp_assoc, P.readout_comm I I' e ha h hu,
    ← comp_assoc, ← P.r.factor I' ha' h hu, add_assoc, comp_assoc]

/-- Image preservation at stages passes to transferred markers. -/
theorem transfer_im (I' : B'.Ink m')
    (k : P.Keeps m') (ha : (R p).Valid A) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    (P.r.G.arr (I'.transfer U H (P.z + A) u)).map (P.thinMap A).im ≤
      (P.thinMap (A + H)).im := by
  have hv := ha.add (h.mono B.scope.lower)
  have ha' := P.valid_add ha
  have hv' := ha'.add (h.mono B'.scope.lower)
  have w := P.r.G.arr_on ((I'.acts_transfer U).laws.on ha' h hu)
  have z := P.r.G.arr_on (B'.proj_on U hv')
  apply ((P.r.G.iso_arrT (B'.proj_iso U hv')).mono.map_le_map_iff
    (by rw [z.src, ← w.tgt]; exact map_le_full ..)).mp
  rw [← map_comp, P.r.factor I' ha' h hu, map_comp]
  refine (map_mono _ (P.readout_im I' k ha h hu)).trans ?_
  rw [← im_comp, ← P.correct_comm ha h]
  refine (im_comp_le_im ..).trans ?_
  rw [← im_comp, add_assoc, ← P.square hv,
    (P.l.G.iso_arrT (B.proj_iso U hv)).epi.im_comp]
  exact (P.l.G.arr_on (B.proj_on U hv)).tgt.trans
    (P.wide_on (B.scope.strip hv)).src.symm

end Comparison
end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
