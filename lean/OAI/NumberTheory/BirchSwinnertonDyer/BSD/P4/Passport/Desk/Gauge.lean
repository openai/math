module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Rungs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Finite

/-!
# Gauges for changing sector

Use paths-to-poses to install loop coordinates on any set of paths out.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Module Filter
open scoped Topology

namespace BSD.P4.Passport.Desk

open Common TruncPath
open scoped Analytic

variable (D : Desk)
  {v : D.XΩ.pts Ω} {γ τ σ : ArchSector} {x y z : D.Pose}

section
variable (R : Type) [CommRing R] (hx : x.proj = D.spot γ v)

include hx in
lemma aimed : D.sect γ x.proj = D.XΩ.geometric (em γ) v := by
  rw [hx, sect_spot]

/-- The arc of `g • x`, in the sector scheme. -/
@[expose] def cross (x : D.Pose) (hx : x.proj = D.spot γ v) (g : Loop D.src) :
    SectArc D.XΩ D.aΩ v (em γ) :=
  send (D.sect γ) (D.sect_src γ) (D.aimed hx) ((Loop.arc g).trans x.q)

def board (hx : x.proj = D.spot γ v) :
    D.L R ≃ₗ[R] SectP D.XΩ R D.d D.aΩ v (em γ) :=
  (append x.q).trans <| mapEquiv _ (D.sect_src γ) (D.aimed hx)

lemma board_apply (u) :
    D.board R hx u = mapTo (D.sect γ) (D.sect_src γ) (D.aimed hx) (append x.q u) := by
  rw [board, LinearEquiv.trans_apply, mapEquiv_apply]

lemma board_atroot (u) :
    D.board R (D.root_spot γ) u = mapTo (D.sect γ) (D.sect_src γ) (D.sect_src γ) u := by
  rw [board_apply]
  simp only [root, append_apply, cls_refl, comp_one]

lemma board_cls (g) : D.board R hx (cls _ _ (Loop.arc g)) = cls _ _ (D.cross x hx g) := by
  rw [board_apply, append_apply, comp_cls, mapTo_cls, cross]

lemma board_append (g : Loop D.src) (u) :
    D.board R hx (append (Loop.arc g) u) =
      comp (D.board R (D.root_spot γ) u) (cls _ _ (D.cross x hx g)) := by
  rw [← board_cls]
  rw [board_atroot, board_apply, board_apply]
  simp only [append_apply, comp_assoc]
  rw [← mapTo_comp]

lemma board_root :
    D.board R (D.root_spot γ) 1 = 1 := by
  rw [board_atroot, mapTo_one]

end

variable (m : ℕ) [NeZero m]

def move (hx : x.proj = D.spot γ v) (hy : y.proj = D.spot τ v) :
    D.L (ZMod m) →ₗ[ZMod m] D.L (ZMod m) :=
  (D.board _ hy).symm.toLinearMap.comp <|
    (galM ..).comp (D.board _ hx).toLinearMap

/-- Gauge. -/
@[expose] def H (hx : x.proj = D.spot γ v) (hy : y.proj = D.spot τ v) : Matrix D.ι D.ι (ZMod m) :=
  D.display (D.move m hx hy)

variable (hx : x.proj = D.spot γ v) (hy : y.proj = D.spot τ v)

lemma board_move (u) :
    D.board _ hy (D.move m hx hy u) =
    galM _ _ _ _ _ _ _ (D.board _ hx u) :=
  (D.board _ hy).apply_symm_apply _

lemma move_trans (hz : z.proj = D.spot σ v) :
    (D.move m hy hz).comp (D.move m hx hy) = D.move m hx hz := by
  apply LinearMap.ext; intro u
  apply (D.board _ hz).injective
  rw [LinearMap.comp_apply, board_move, board_move, board_move, galM.trans]

lemma H_unit : IsUnit (D.H m hx hy) := by
  have hr {γ} {x : D.Pose} (hx : x.proj = D.spot γ v) : D.move m hx hx = .id := by
    apply LinearMap.ext; intro u
    apply (D.board _ hx).injective
    rw [board_move, galM.refl, LinearMap.id_apply]
  refine isUnit_iff_exists_inv.mpr ⟨D.H m hy hx, ?_⟩
  rw [H, H, display_mul, move_trans, hr, display_id]

lemma H_root (i) :
    D.H m (D.root_spot γ) (D.root_spot τ) D.height.base i =
      if D.height.base = i then 1 else 0 := by
  rw [H, display_apply]
  have : D.move m (D.root_spot γ) (D.root_spot τ) (D.basis _ D.height.base)
      = D.basis _ D.height.base := by
    apply (D.board _ (D.root_spot τ)).injective
    rw [board_move, basis_base, board_root, board_root, galM.one]
  rw [this, Basis.repr_self, Finsupp.single_apply]

/-- Law for a pair of labels, from agreement of their sector arc classes. -/
lemma H_frame (g g' : Loop D.src)
    (h : galM _ D.d m _ _ _ _ (cls _ _ (D.cross x hx g)) = cls _ _ (D.cross y hy g')) :
    D.H m (D.root_spot γ) (D.root_spot τ) * (D.frame g').mat.castInt (ZMod m) =
      (D.frame g).mat.castInt (ZMod m) * D.H m hx hy := by
  rw [H, H, frame_cast, frame_cast, display_mul, display_mul]
  apply congrArg D.display
  apply LinearMap.ext; intro u
  apply (D.board _ hy).injective
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, board_append, board_move, board_move, board_append, galM.comp_eq, h]

lemma H_congr {v' : D.XΩ.pts Ω} {x' y' : D.Pose}
    (hx' : x'.proj = D.spot γ v') (hy' : y'.proj = D.spot τ v')
    (ev : v = v') (ex : x = x') (ey : y = y') :
    D.H m hx hy = D.H m hx' hy' := by
  subst_vars; rfl

-- Combine sending and the walk square before instantiating
-- sector homeomorphisms (helps defeq performance).
private lemma walk_tilt
    {X : Sch Ω} [X.IsAffineCurve] (C : Cover X)
    {a b : X.pts Ω} {e f : Ω →+* ℂ}
    (i : X.pt e ≃ₜ X.pt f) (j : C.Y.pt e ≃ₜ C.Y.pt f)
    (eq : ∀ x, C.f.app _ (j x) = i (C.f.app _ x))
    (r : C.fiber a)
    (hr : j (C.Y.geometric e r) = C.Y.geometric f r)
    (hs : ∀ s : C.fiber b, j (C.Y.geometric e s) = C.Y.geometric f s)
    {Z : Type} [TopologicalSpace Z] {a' b' : Z}
    (g : Z ≃ₜ X.pt e) (h : Z ≃ₜ X.pt f)
    (gh : ∀ z, i (g z) = h z)
    (ag : g a' = X.geometric e a)
    (bg : g b' = X.geometric e b)
    (ah : h a' = X.geometric f a)
    (bh : h b' = X.geometric f b)
    (p : Arc a' b') :
    C.walk (send g ag bg p : SectArc X a b e) r = C.walk (send h ah bh p : SectArc X a b f) r := by
  have ha : i (X.geometric e a) = X.geometric f a := by rw [← ag, gh, ah]
  have hb : i (X.geometric e b) = X.geometric f b := by rw [← bg, gh, bh]
  have w := C.walk_square (e:=e) (f:=f) (a:=a) (b:=b) (a':=a) (b':=b) (y:=r) (y':=r) C i j
    eq ha hb (p := send g ag bg p) rfl hr (hs (C.walk (send g ag bg p : SectArc X a b e) r))
  exact w.symm.trans (congrArg (C.walk · r) (send_comp gh p))

private lemma cross_sync (C : Cover D.XΩ) (r : C.fiber D.aΩ) :
    ∀ᶠ σ in 𝓝 γ, ∀ (hx' : x.proj = D.spot σ v) (g),
      C.walk (D.cross x hx g) r = C.walk (D.cross x hx' g) r := by
  have fp := Sch.fp_of_ft C.Y
  have endp : ∀ᶠ σ in 𝓝 γ, ∀ s : C.fiber v, ∀ j : C.Y.Close (em γ) (em σ),
      slide j (C.Y.geometric (em γ) s) = C.Y.geometric (em σ) s :=
    eventually_all.mpr fun _ => slide_pt (near_em γ) fp _
  filter_upwards [fp.eventually_close (near_em γ), D.fp.eventually_close (near_em γ),
    D.slide_sect (near_em γ), slide_nat (near_em γ) fp D.fp C.f,
    slide_pt (near_em γ) fp r.val, endp] with σ j i hs hn hr he hx' g
  exact walk_tilt C (slide i) (slide j) (hn j i) r (hr j) (fun s => he s j)
    (D.sect γ) (D.sect σ) (hs i) (D.sect_src γ) (D.aimed hx)
    (D.sect_src σ) (D.aimed hx') _

lemma move_near :
    ∀ᶠ σ in 𝓝 γ, ∀ hx' : x.proj = D.spot σ v,
      D.move m hx hx' = .id := by
  obtain ⟨C, r, _, hC⟩ := Cover.exists_detector D.XΩ D.d m D.aΩ (em γ)
  filter_upwards [D.cross_sync hx C r] with σ h hx'
  apply TruncPath.ext
  intro u
  rw [LinearMap.id_apply]
  apply (D.board _ hx').injective
  obtain ⟨g,rfl⟩ := Loop.arc.surjective u
  rw [board_move, board_cls, board_cls]
  apply (galM_spec _ _ _ _ _ _ _).of_walk (hC.all _)
  exact h hx' g

lemma H_tip_lc (p : D.Way) :
    IsLocallyConstant fun τ => D.H m (D.tip_spot p 1) (D.tip_spot p τ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun τ => ?_
  filter_upwards [D.move_near m (D.tip_spot p τ)] with σ h
  unfold H
  rw [← D.move_trans m _ (D.tip_spot p τ) (D.tip_spot p σ), h, LinearMap.id_comp]

end BSD.P4.Passport.Desk

end OAI.NumberTheory.BirchSwinnertonDyer
