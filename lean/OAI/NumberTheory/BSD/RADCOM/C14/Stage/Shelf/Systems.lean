module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf.Pure
public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf.Cylinder
public import OAI.NumberTheory.BSD.RADCOM.Mix.TensorPackets
public import OAI.NumberTheory.BSD.RADCOM.Mix.Register
public import OAI.NumberTheory.BSD.RADCOM.Mix.Displace

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
open Sheet OAI.NumberTheory.ShaFiniteness Mix Terrain OAI.NumberTheory.HeckeWeil.AR
open Finset (univ)

variable {T : Tower} [T.Laws] [T.CoreBridge] {W : Coh} [W.Coords]
  {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer]
  [BackAPI] [Mix.PacketAPI]
  (p : Param) {k : Fin p.d → Post a}

def tag (k : Fin p.d → Post a) (i : Fin p.d) : ℝ := spike k i

def diag (k : Fin p.d → Post a) (w : ℚ) : HMat ℕ :=
  w • HMat.diagId (frames k).mark

theorem backdrop_pure [Mix.MarkerAPI] (hk : Spread k) {w : ℚ} (hw : 0 < w) :
    backdrop M k (marks k) (diag p k w) = pure W p T.E (tag p k) w := by
  dsimp only [backdrop, pure, diag, tag, spike]
  rw [M.obj_marks hk hw]
  refine congrArg (Duo.Hz.mk _) (funext fun g => funext fun x => ?_)
  rw [Coh.HostTen.obj]
  refine Cut.fmeet_cylinders (fun i _ => Ob.perp_le ..) _ (fun i _ => ?_)
  rw [M.bpacket_marks hk hw]
  exact Finset.ten_congr' fun j _ => by
    split
    · subst i; rfl
    · rfl

omit [BackAPI] [PacketAPI] in
theorem AposQ : 0 < (p.A0 : ℚ) := Nat.cast_pos.mpr p.A0_pos

theorem actual_sectors (hk : Spread k) (t) :
    sectors p T.E (actual M p k t) = M.stageZ p k t := by
  dsimp only [sectors, actual, backdrop, Mix.stageZ, Mix.host, spike]
  rw [M.obj_rays t hk (AposQ p)]
  refine congrArg (Sector.mk _) (funext fun r => ?_)
  rw [Coh.HostTen.obj]
  refine Cut.fmeet_cylinders (fun i _ => M.dualPacket_le ..) _ (fun i _ => ?_)
  rw [M.packets.bpacket_rays hk t (AposQ p)]
  exact Finset.ten_congr' fun j _ => by
    dsimp only
    split
    · subst i; rfl
    · rfl

omit [T.Laws] [M.Transfer] [BackAPI] [PacketAPI] in
theorem actual_good (hk : Spread k) (t) : (actual M p k t).Good where
  le _ _ := by dsimp only [actual, backdrop]; exact fmeet_le_self ..
  reg := by
    dsimp only [actual, backdrop]
    rw [M.obj_rays t hk (AposQ p)]
    exact Coh.HostTen.register (fun i _ => M.register_ray _ _ (AposQ p))

theorem actual_regular (hk : Spread k) (t) :
    let Z := sectors p T.E (actual M p k t)
    ∀ r, W.Regular Z.E (Z.part r) := by
  rw [actual_sectors M p hk]
  exact fun _ => Coh.HostTen.regular (fun i _ =>
    M.packets.regular_dualPacket ((k i).ok_ray _ (AposQ p)).ok (k i).row)

/-- A generic isomorphism (also on reductions) from the source
system times an extra factor to the destination system, preserving
rectangles when read in Back. -/
structure Transport {V : Coh} [V.Here] {p : Param} {Λ : Type}
    (H J : Hz V p Λ) (B : V.C.Ob) (f : V.G.Arr) : Prop where
  aux : V.Bundle B
  spec : V.SpecIso V.place J.E (H.E * B) f
  rect g x : f.back.map (H.rect g x * (V.H B).full) = J.rect g x

omit [BackAPI] [Mix.PacketAPI] in
private theorem move_meet {C : Sheet} [C.Tensor] [C.Rectangle] [C.PureRects]
    {ι : Type} [Fintype ι] {X B Y : C.Ob} {f : C.Arr} {U V : ι → C.Cut}
    (onf : f :ₒ (X * B) ⟶ Y) (iso : f.Iso)
    (h : ∀ i, U i ≤ X.full) (k : ∀ i, f.map (U i * B.full) = V i) :
    f.map (fmeet X.full univ U * B.full) = fmeet Y.full univ V := by
  have mv := map_fmeet_of_mem (· * B.full)
    (fun _ _ a b => Cut.inf_mul_cut a b le_rfl)
    (fun _ _ a _ => inf_le_left.trans a) le_rfl
    (s := univ) (fun i _ => h i)
  rw [mv, map_fmeet _ iso.mono.map_inf, ← Ob.full_mul, Arr.map_full onf.src,
      iso.epi.im, onf.tgt]
  exact fmeet_congr (fun i _ => k i)

theorem exists_transport [Mix.DisplaceAPI] [Mix.MarkerAPI]
    (sat : W.IsoSat W.place) (hk : Spread k) (t) :
    ∃ B f, Transport (pure W p T.E (tag p k) (A p)) (actual M p k t) B f := by
  let w : ℚ := p.A0
  have hw : 0 < w := AposQ p
  rw [show A p = (w : ℝ) from (Rat.cast_natCast _).symm, ← backdrop_pure M p hk hw]
  let Q := diag p k w
  have dOK : (frames k).OK Q := (frames_valid k).ok_diag.rat_smul hw
  have mem i : spike k i ∈ (frames k).mark :=
    (mark_eq k).symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨f, pf⟩ := M.displace sat (hk.ok t hw) dOK ⟨_, mem ⟨0, p.d_pos⟩⟩
    (by unfold Q diag; rw [← hk.rays_mark t w, HMat.onSet_idem])

  -- Split the frame and shape of the displaced system.
  let c : Frame a := ⟨∅, (frames k).slots⟩
  have apart : (marks k).Apart c := (frames_valid k).split
  have split : marks k ⊔ c = frames k := (frames k).split
  have ok : (marks k).OK Q := (valid_marks k).ok_diag.rat_smul hw
  have aux : c.OK 0 := Frame.ok_mk_aux.mpr .zero
  have obj := M.obj_add apart ok aux
  rw [split, add_zero] at obj
  refine ⟨_, f, M.bundle aux, obj ▸ pf.toSpecIso, ?_⟩
  intro g x
  dsimp only [actual, backdrop, Mix.bpacket]
  have onf : f.back :ₒ (W.H (M.obj (marks k) Q) * W.H (M.obj c 0)) ⟶
      W.H (M.obj (frames k) (rays k t w)) := by
    rw [← W.H_mul, ← obj]
    exact pf.on.back
  refine move_meet onf ((Arr.iso_back _).mpr pf.iso) (fun i => M.dualPacket_le ..) ?_
  intro i
  have cyl := M.packets.dualPacket_add_left (P := g i) (r := x i) apart ok aux
    ((valid_marks k).row_unitRow (mem i))
  rw [split, add_zero] at cyl
  exact (congrArg f.back.map cyl.symm).trans
    (pf.dualPacket ((frames_valid k).row_unitRow (mem i)) _ _)

end OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
