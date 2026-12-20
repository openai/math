module
public import OAI.NumberTheory.BSD.C05.Var.Term
public import OAI.NumberTheory.BSD.C05.Grid.Pair.FaceLift

/-!
# Change of scope

Weaken hypotheses for good bundles/arrows/PP by increasing scope.
Also: pull (precompose with addition of a fixed offset; increase
scope so that this is possible).

Uses the associative law for merging vertices along nested inclusions.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C05

variable {ι κ ν : Bool → Type}

namespace DFace

section
variable {f g f' g' : DFace ι}

theorem Apart.symm (h : f.Apart g) : g.Apart f :=
  fun b => (h b).symm

@[simp] theorem apart_bot (f : DFace ι) : f.Apart ⊥ :=
  fun _ => by simp

@[simp] theorem bot_apart (f : DFace ι) : Apart ⊥ f :=
  (apart_bot f).symm

theorem Apart.merge_apply (h : f.Apart g) (b : Bool) :
    f.merge g b = (f b).union (g b) (h b) := by
  unfold merge
  rw [dite_eq_left h]

theorem Apart.thick_merge (h : f.Apart g) (w : DWall ι) :
    (f.merge g).thick w = f.thick w + g.thick w := by
  unfold thick
  rw [h.merge_apply, Face.union_apply]

theorem merge_comm (f g : DFace ι) : f.merge g = g.merge f := by
  by_cases h : f.Apart g
  · exact ext fun w => by rw [h.thick_merge, h.symm.thick_merge, add_comm]
  · unfold merge
    rw [dite_eq_right h, dite_eq_right (mt Apart.symm h)]

@[simp] theorem merge_bot (f : DFace ι) : f.merge ⊥ = f :=
  ext fun w => by rw [(apart_bot f).thick_merge, thick_bot, _root_.add_zero]

@[simp] theorem bot_merge (f : DFace ι) : merge ⊥ f = f := by
  rw [merge_comm, merge_bot]

theorem merge_mono (h : f.Apart g) (h' : f'.Apart g') (hf : f ≤ f') (hg : g ≤ g') :
    f.merge g ≤ f'.merge g' := fun b => by
  rw [h.merge_apply, h'.merge_apply]
  exact Face.union_mono _ _ (hf b) (hg b)

theorem Apart.subset_merge (h : f.Apart g) : f.Subset (f.merge g) :=
  subset_iff.mpr fun b => by
    rw [h.merge_apply]
    exact Face.subset_union_left _

theorem Cuts.merge {w : DWall ι} {t : ℝ}
    (c : f.Cuts f' w t) (h : f.Apart g) (h' : f'.Apart g) :
    (f.merge g).Cuts (f'.merge g) w t := by
  refine Cuts.iff_erase.mpr ⟨h'.subset_merge.support c.mem, ext fun v => ?_,
    (h'.subset_merge _ c.mem).trans c.thick⟩
  by_cases e : v = w
  · subst v
    have eq := h'.thick_merge w
    rw [h'.subset_merge _ c.mem] at eq
    rw [erase_self, h.thick_merge, c.free.thick_zero, zero_add]
    exact (add_eq_left.mp eq.symm).symm
  · rw [erase_of_ne _ e, h'.thick_merge, h.thick_merge]
    rw [← c.erase, erase_of_ne _ e]

end

variable [∀ b, Finite (ι b)] {d : DInc ι κ}

@[simp] theorem away_bot (d : DInc ι κ) : Away ⊥ d := fun _ => by simp

theorem Away.of_le {f g : DFace κ} (h : g.Away d) (l : f ≤ g) :
    f.Away d :=
  fun b => (h b).mono_left (Face.span_mono (Face.support_subset (l b)))

variable [∀ b, Finite (κ b)]

@[simp] theorem carry_refl (f : DFace ι) : f.carry (.refl ι) = f :=
  funext fun b => Face.lift_id (f b)

@[simp] theorem carry_bot (d : DInc ι κ) : carry ⊥ d = ⊥ :=
  funext fun b => Face.lift_bot (d.toEmb b)

theorem carry_mono {f g : DFace ι} (h : f ≤ g) (d : DInc ι κ) :
    f.carry d ≤ g.carry d :=
  fun b => Face.lift_mono _ (h b)

theorem Away.apart {f : DFace κ} (h : f.Away d) (g : DFace ι) :
    f.Apart (g.carry d) :=
  fun b => (h b).mono_right (Face.span_lift_le _ _)

theorem Apart.carry {f g : DFace ι} (h : f.Apart g) (d : DInc ι κ) :
    (f.carry d).Apart (g.carry d) :=
  fun b => Face.lift_disjoint (h b) _

theorem Apart.carry_merge {f g : DFace ι} (h : f.Apart g) (d : DInc ι κ) :
    (f.merge g).carry d = (f.carry d).merge (g.carry d) := by
  funext b
  rw [(h.carry d).merge_apply]
  unfold DFace.carry
  rw [h.merge_apply]
  exact Face.lift_union ..

variable {e : DInc κ ν}

private theorem space_trans (d : DInc ι κ) (e : DInc κ ν) (b : Bool) [Fintype (κ b)] :
    ((d.trans e).toEmb b).space = (d.toEmb b).space.map (e.toEmb b).mat.mulVecLin := by
  let := Fintype.ofFinite (ι b)
  rw [QEmb.space_eq, QEmb.space_eq, DInc.trans_toEmb, DEmb.comp_apply, QEmb.mat_comp,
    Matrix.mulVecLin_mul, LinearMap.range_comp]

theorem space_trans_le (d : DInc ι κ) (e : DInc κ ν) (b : Bool) :
    ((d.trans e).toEmb b).space ≤ (e.toEmb b).space := by
  let := Fintype.ofFinite (κ b)
  rw [space_trans, (e.toEmb b).space_eq]
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

theorem Away.mono {g : DFace ν} (h : g.Away e) (d : DInc ι κ) :
    g.Away (d.trans e) :=
  fun b => (h b).mono_right (space_trans_le ..)

variable [∀ b, Finite (ν b)]
variable {f : DFace κ} {g : DFace ν}

theorem carry_carry (x : DFace ι) (d : DInc ι κ) (e : DInc κ ν) :
    (x.carry d).carry e = x.carry (d.trans e) := by
  unfold carry
  rw [DInc.trans_toEmb]
  exact funext fun _ => Face.lift_lift ..

theorem Away.carry (h : f.Away d) (e : DInc κ ν) : (f.carry e).Away (d.trans e) := by
  intro b
  let := Fintype.ofFinite (κ b)
  rw [space_trans]
  unfold DFace.carry
  rw [Face.span_lift]
  exact Submodule.disjoint_map (e.toEmb b).mat_injective (h b)

theorem Away.merge (hg : g.Away e) (hf : f.Away d) :
    (g.merge (f.carry e)).Away (d.trans e) := by
  intro b
  rw [(hg.apart f).merge_apply, Face.span_union]
  exact (hf.carry e b).disjoint_sup_left_of_disjoint_sup_right <|
    (hg b).mono_right (sup_le (Face.span_lift_le ..) (space_trans_le ..))

theorem merge_carry_assoc (hg : g.Away e) (hf : f.Away d) (x : DFace ι) :
    (g.merge (f.carry e)).merge (x.carry (d.trans e)) =
    g.merge ((f.merge (x.carry d)).carry e) := by
  refine ext fun w => ?_
  rw [((hg.merge hf).apart x).thick_merge, (hg.apart f).thick_merge,
    (hg.apart _).thick_merge, (hf.apart x).carry_merge,
    ((hf.apart x).carry e).thick_merge, carry_carry, add_assoc]

omit [∀ b, Finite (ν b)] in
theorem disjoint_DInc (u : DInc (DSum ι κ) ν) (b : Bool) :
    Disjoint (u.left.toEmb b).space (u.right.toEmb b).space := by
  change Disjoint ((DInc.inl.trans u).toEmb b).space ((DInc.inr.trans u).toEmb b).space
  rw [DInc.trans_toEmb, DInc.trans_toEmb]
  exact (u.toEmb b).disjoint_space

theorem away_right (u : DInc (DSum ι κ) ν) (f : DFace κ) :
    (f.carry u.right).Away u.left :=
  fun b => (disjoint_DInc u b).symm.mono_left (Face.span_lift_le ..)

theorem away_left (u : DInc (DSum ι κ) ν) (x : DFace ι) :
    (x.carry u.left).Away u.right :=
  fun b => (disjoint_DInc u b).mono_left (Face.span_lift_le ..)

theorem away_inr (f : DFace κ) :
    (f.carry (κ := DSum ι κ) DInc.inr).Away DInc.inl :=
  away_right (DInc.refl _) f

theorem away_inl (x : DFace ι) :
    (x.carry (κ := DSum ι κ) DInc.inl).Away DInc.inr :=
  away_left (DInc.refl _) x

end DFace

namespace DWidth

variable [∀ b, Finite (ι b)]

@[simp] theorem carry_refl (x : DWidth ι) : x.carry (.refl ι) = x :=
  funext fun b => (x b).lift_id

@[simp] theorem carry_zero (d : DInc ι κ) : carry 0 d = 0 :=
  funext fun _ => Herm.lift_zero _

theorem carry_add (x y : DWidth ι) (d : DInc ι κ) :
    (x+y).carry d = x.carry d + y.carry d :=
  funext fun _ => Herm.lift_add ..

theorem carry_carry [∀ b, Finite (κ b)] (x : DWidth ι) (d : DInc ι κ) (e : DInc κ ν) :
    (x.carry d).carry e = x.carry (d.trans e) := by
  unfold carry
  rw [DInc.trans_toEmb]
  exact funext fun _ => Herm.lift_lift ..

end DWidth

namespace DWallPos

variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]

@[simp] theorem carry_refl (p : DWallPos ι) : p.carry (.refl ι) = p :=
  funext fun b => WallPos.lift_id (p b)

@[simp] theorem weight_carry (p : DWallPos ι) (d : DInc ι κ) :
    (p.carry d).weight = p.weight.carry d :=
  funext fun _ => WallPos.weight_lift ..

theorem carry_carry [∀ b, Finite (ν b)] (p : DWallPos ι) (d : DInc ι κ) (e : DInc κ ν) :
    (p.carry d).carry e = p.carry (d.trans e) := by
  unfold carry
  rw [DInc.trans_toEmb]
  exact funext fun _ => WallPos.lift_lift ..

end DWallPos

open Term

namespace FVtx

@[simp] theorem merge_face (x y : Vtx ι) :
    (x.merge y).face.val = x.face.val.merge y.face.val := rfl

@[simp] theorem merge_width (x y : Vtx ι) :
    (x.merge y).width = x.width + y.width := rfl

theorem merge_comm (x y : Vtx ι) : x.merge y = y.merge x :=
  FVtx.ext (Subtype.ext (DFace.merge_comm ..)) (add_comm ..)

@[simp] theorem merge_vx_bot (x : Vtx ι) (d : DWidth ι) :
    x.merge (vx ⊥ d) = ⟨x.face, x.width + d⟩ :=
  FVtx.ext (Subtype.ext (DFace.merge_bot _)) rfl

variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (ν b)]

@[simp] theorem carry_face (x : Vtx ι) (d : DInc ι κ) :
    (x.carry d).face.val = x.face.val.carry d := rfl

@[simp] theorem carry_width (x : Vtx ι) (d : DInc ι κ) :
    (x.carry d).width = x.width.carry d := rfl

theorem carry_vx (f : DFace ι) (A : DWidth ι) (d : DInc ι κ) :
    (vx f A).carry d = vx (f.carry d) (A.carry d) := rfl

@[simp] theorem carry_refl (x : Vtx ι) : x.carry (.refl ι) = x :=
  FVtx.ext (Subtype.ext (DFace.carry_refl _)) (DWidth.carry_refl _)

theorem carry_carry (x : Vtx ι) (d : DInc ι κ) (e : DInc κ ν) :
    (x.carry d).carry e = x.carry (d.trans e) :=
  FVtx.ext (Subtype.ext (DFace.carry_carry ..)) (DWidth.carry_carry ..)

theorem merge_carry_assoc {z : Vtx ν} {e : DInc κ ν} (hz : z.face.val.Away e)
    {y : Vtx κ} {d : DInc ι κ} (hy : y.face.val.Away d) (x : Vtx ι) :
    (z.merge (y.carry e)).merge (x.carry (d.trans e)) =
    z.merge ((y.merge (x.carry d)).carry e) := by
  refine FVtx.ext (Subtype.ext (DFace.merge_carry_assoc hz hy x.face.val)) ?_
  simp [DWidth.carry_add, DWidth.carry_carry, add_assoc]

end FVtx

namespace Term

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
variable {s t : Scope}
variable {X Y : Bundle W}
variable {σ τ : Site}

namespace Site

theorem On.inc_mono (h : σ.On t) (l : s ≤ t) :
    (h.mono l).inc = (subaxes l).trans h.inc :=
  h.emb_mono l

theorem Via.inc {d : DInc (idx s) σ.ax} (h : σ.Via s d) : h.on.inc = d :=
  h.emb_on

theorem Via.ok {d : DInc (idx s) σ.ax} (h : σ.Via s d)
    {f} (k : DFace.Away f d) : σ.OK s f :=
  ⟨h.on, h.inc.symm ▸ k⟩

theorem On.ok (h : σ.On s) : σ.OK s ⊥ :=
  ⟨h, DFace.away_bot _⟩

theorem OK.mono {f} (h : σ.OK t f) (l : s ≤ t) : σ.OK s f :=
  ⟨h.on.mono l, by rw [h.on.inc_mono l]; exact h.away.mono _⟩

theorem OK.of_le {f g} (h : σ.OK s g) (l : f ≤ g) : σ.OK s f :=
  ⟨h.on, h.away.of_le l⟩

theorem On.width (h : σ.On s) (d : DWidth (idx s)) : σ.width d = d.carry h.inc :=
  dite_eq_left h

theorem On.walls (h : σ.On s) (p : DWallPos (idx s)) : σ.walls p = p.carry h.inc :=
  dite_eq_left h

theorem On.shift (h : σ.On s) (a : Vtx (idx s)) (x : Vtx σ.ax) :
    shift a σ x = x.merge (a.carry h.inc) :=
  dite_eq_left h

variable {d : DInc (idx s) σ.ax}

theorem Via.width (h : σ.Via s d) (D : DWidth (idx s)) : σ.width D = D.carry d := by
  rw [h.on.width, h.inc]

theorem Via.walls (h : σ.Via s d) (p : DWallPos (idx s)) : σ.walls p = p.carry d := by
  rw [h.on.walls, h.inc]

theorem Via.shift (h : σ.Via s d) (a : Vtx (idx s)) (x : Vtx σ.ax) :
    shift a σ x = x.merge (a.carry d) := by
  rw [h.on.shift, h.inc]

theorem via_own (s : Scope) : (own s).Via s (DInc.refl (idx s)) :=
  own_via s

theorem width_own (d : DWidth (idx s)) : (own s).width d = d :=
  ((via_own s).width d).trans d.carry_refl

theorem walls_own (p : DWallPos (idx s)) : (own s).walls p = p :=
  ((via_own s).walls p).trans p.carry_refl

theorem shift_own (a x : Vtx (idx s)) : shift a (own s) x = x.merge a :=
  ((via_own s).shift a x).trans <| congrArg x.merge a.carry_refl

end Site

theorem World.Valid.mono {w : World} (h : w.Valid t) (l : s ≤ t) : w.Valid s :=
  Site.OK.mono h l

theorem Align.via {e : DInc σ.ax τ.ax} (h : Align s σ τ e)
    {d : DInc (idx s) σ.ax} (v : σ.Via s d) : τ.Via s (d.trans e) := by
  rw [← v.inc, h.comm]
  exact h.right.via

theorem Align.mk_via {e : DInc σ.ax τ.ax} {d : DInc (idx s) σ.ax}
    (l : σ.Via s d) (r : τ.Via s (d.trans e)) : Align s σ τ e :=
  ⟨l.on, r.on, by rw [l.inc, r.inc]⟩

theorem Align.mono {e : DInc σ.ax τ.ax} (h : Align t σ τ e) (l : s ≤ t) : Align s σ τ e :=
  ⟨h.left.mono l, h.right.mono l, by
    rw [h.left.inc_mono l, h.right.inc_mono l, DInc.trans_assoc, h.comm]⟩

theorem Align.walls {e : DInc σ.ax τ.ax} (h : Align s σ τ e)
    (p : DWallPos (idx s)) : (σ.walls p).carry e = τ.walls p := by
  rw [h.left.walls, h.right.walls, DWallPos.carry_carry, h.comm]

theorem Align.ok {E : Extension σ.ax τ.ax} (h : Align s σ τ E.inc)
    {x : Vtx σ.ax} (hx : σ.OK s x.face.val) : τ.OK s (E.vtx x).face.val := by
  refine ⟨h.right, ?_⟩
  rw [← h.comm, Extension.vtx, FVtx.merge_comm]
  exact E.away.merge hx.away

variable {J : Join W σ.ax τ.ax} {x : Vtx σ.ax} {z : Vtx τ.ax}

theorem Runs.ok' (h : Runs s σ τ J x z) : τ.OK s z.face.val :=
  h.eqn ▸ h.align.ok h.ok

theorem Runs.mono (h : Runs t σ τ J x z) (l : s ≤ t) : Runs s σ τ J x z :=
  ⟨h.ok.mono l, h.align.mono l, h.eqn⟩

variable {r r' : Warp}

namespace Warp

def comp (r r' : Warp) : Warp :=
  fun σ x => r σ (r' σ x)

theorem Offset.mono {a : Vtx (idx s)} (h : r.Offset a) (l : s ≤ t) :
    r.Offset (a.carry (subaxes l)) := fun σ x hx => by
  rw [h σ x (hx.mono l), FVtx.carry_carry]
  exact congrArg (fun e => x.merge (a.carry e)) (hx.on.inc_mono l)

theorem Offset.vtx {a : Vtx (idx s)} (h : r.Offset a) {E : Extension σ.ax τ.ax}
    (k : Align s σ τ E.inc) (hx : σ.OK s x.face.val) :
    E.vtx (r σ x) = r τ (E.vtx x) := by
  rw [h σ x hx, h τ _ (k.ok hx), ← k.comm]
  unfold Extension.vtx
  rw [FVtx.merge_comm _ E.extra, ← FVtx.merge_carry_assoc E.away hx.away,
    FVtx.merge_comm E.extra]

theorem Offset.eqn {a : Vtx (idx s)} (h : r.Offset a) (k : Runs s σ τ J x z) :
    J.vtx (r σ x) = r τ z :=
  (h.vtx k.align k.ok).trans (congrArg (r τ) k.eqn)

theorem Offset.edge {a : Vtx (idx s)} (h : r.Offset a)
    {y : Vtx σ.ax} (hx : σ.OK s x.face.val) (hy : σ.OK s y.face.val)
    {b : FLbl M σ.ax} (hb : Edge x b y) : Edge (r σ x) b (r σ y) := by
  rw [h σ x hx, h σ y hy]
  refine ⟨DFace.merge_mono (hx.away.apart _) (hy.away.apart _) hb.1 le_rfl, ?_⟩
  rw [FVtx.merge_width, FVtx.merge_width, add_right_comm, hb.2]

theorem Offset.ok {b : Vtx (idx t)} (h : r.Offset b) (l : s ≤ t)
    (hb : b.face.val.Away (subaxes l)) (hx : σ.OK t x.face.val) :
    σ.OK s (r σ x).face.val := by
  rw [h σ x hx]
  exact ⟨hx.on.mono l, by rw [hx.on.inc_mono l]; exact hx.away.merge hb⟩

theorem Offset.valid {b : Vtx (idx t)} (h : r.Offset b) (l : s ≤ t)
    (hb : b.face.val.Away (subaxes l)) {w : World} (hw : w.Valid t) : (r.world w).Valid s :=
  h.ok l hb hw

theorem Offset.runs {b : Vtx (idx t)} (h : r.Offset b) (l : s ≤ t)
    (hb : b.face.val.Away (subaxes l)) (k : Runs t σ τ J x z) :
    Runs s σ τ J (r σ x) (r τ z) :=
  ⟨h.ok l hb k.ok, k.align.mono l, h.eqn k⟩

theorem Offset.comp {a : Vtx (idx s)} (h : r.Offset a)
    {b : Vtx (idx t)} (h' : r'.Offset b) (l : s ≤ t) (hb : b.face.val.Away (subaxes l)) :
    (r.comp r').Offset (b.merge (a.carry (subaxes l))) := by
  intro σ x hx
  change r σ (r' σ x) = _
  rw [h σ _ (h'.ok l hb hx)]
  have ei : (h'.ok l hb hx).on.inc = (subaxes l).trans hx.on.inc := hx.on.inc_mono l
  rw [ei, h' σ x hx, FVtx.merge_carry_assoc hx.away hb]

end Warp

@[simp] theorem shiftWidth_face (d : DWidth (idx s)) (σ : Site) (x : Vtx σ.ax) :
    (shiftWidth d σ x).face = x.face := rfl

@[simp] theorem shiftWidth_width (d : DWidth (idx s)) (σ : Site) (x : Vtx σ.ax) :
    (shiftWidth d σ x).width = x.width + σ.width d := rfl

theorem offset_shiftWidth (d : DWidth (idx s)) : (shiftWidth d).Offset (vx ⊥ d) := by
  intro σ x hx
  rw [FVtx.carry_vx, DFace.carry_bot, FVtx.merge_vx_bot]
  exact FVtx.ext rfl (congrArg (x.width + ·) (hx.on.width d))

theorem offset_id : Warp.id.Offset (s := s) (vx ⊥ 0) := by
  intro σ x hx
  rw [FVtx.carry_vx, DFace.carry_bot, DWidth.carry_zero, FVtx.merge_vx_bot, add_zero]

variable {a : Vtx (idx t)} {U : X.Cut} {f : X.Map Y}

theorem Bundle.Good.mono (hx : X.Good s) (l : s ≤ t) : X.Good t := by
  induction hx with
  | atom K h => exact .atom K (h.mono l)
  | prod _ _ ih ik => exact .prod ih ik
  | pi _ ih => exact .pi ih

theorem Arrow.mono (hf : Arrow s f) (l : s ≤ t) : Arrow t f where
  src := hf.src.mono l
  tgt := hf.tgt.mono l
  act σ _ _ hx hy _ h := hf.act σ (hx.mono l) (hy.mono l) h
  join h := hf.join (h.mono l)

theorem PP.mono (hu : PP s U) (l : s ≤ t) : PP t U := by
  obtain ⟨Y,Z,f,g,hf,hg,e⟩ := hu
  exact ⟨Y,Z,f,g,hf.mono l,hg.mono l, fun w hw => e w (hw.mono l)⟩

theorem Bundle.Good.pull (hx : X.Good s)
    (l : s ≤ t) (h : r.Offset a) (ha : a.face.val.Away (subaxes l)) :
    (X.pull r).Good t := by
  induction hx with
  | atom K k => exact atom K (k.comp h l ha)
  | prod _ _ ih ik => exact prod ih ik
  | pi _ ih => exact pi ih

theorem Arrow.pull (hf : Arrow s f)
    (l : s ≤ t) (h : r.Offset a) (ha : a.face.val.Away (subaxes l)) :
    Arrow t (f.pull r) where
  src := hf.src.pull l h ha
  tgt := hf.tgt.pull l h ha
  act σ _ _ hx hy _ hb :=
    hf.act σ (h.ok l ha hx) (h.ok l ha hy) (h.edge hx hy hb)
  join k := hf.join (h.runs l ha k)

theorem PP.pull (hu : PP s U)
    (l : s ≤ t) (h : r.Offset a) (ha : a.face.val.Away (subaxes l)) :
    PP t (U.pull r) := by
  obtain ⟨Y,Z,f,g,hf,hg,e⟩ := hu
  exact ⟨_,_,_,_,hf.pull l h ha,hg.pull l h ha, fun w hw => e _ (h.valid l ha hw)⟩

theorem Bundle.Good.pullWidth (hx : X.Good s) (d : DWidth (idx s)) :
    (X.pull (shiftWidth d)).Good s :=
  hx.pull le_rfl (offset_shiftWidth d) (DFace.away_bot _)

theorem Arrow.pullWidth (hf : Arrow s f) (d : DWidth (idx s)) :
    Arrow s (f.pull (shiftWidth d)) :=
  hf.pull le_rfl (offset_shiftWidth d) (DFace.away_bot _)

theorem PP.pullWidth (hu : PP s U) (d : DWidth (idx s)) :
    PP s (U.pull (shiftWidth d)) :=
  hu.pull le_rfl (offset_shiftWidth d) (DFace.away_bot _)

end Term
end OAI.NumberTheory.BSD.C05

/-! ## Comparing term offsets with block and join operations -/

namespace OAI.NumberTheory.BSD.C05

variable {ι κ ν : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]

theorem DFace.carry_eq_lift (x : DFace ι) (d : DInc ι κ) :
    x.carry d = x.lift d.toEmb := rfl

theorem DFace.carry_eq_pad (x : DFace ι) (d : DInc ι κ) :
    x.carry d = x.pad d := x.lift_pad d

omit [∀ b, Finite (κ b)] in
theorem DWidth.carry_eq_lift (x : DWidth ι) (d : DInc ι κ) :
    x.carry d = x.lift d.toEmb := rfl

omit [∀ b, Finite (κ b)] in
theorem DWidth.carry_eq_pad (x : DWidth ι) (d : DInc ι κ) :
    x.carry d = x.pad d := x.lift_pad d

theorem DWallPos.carry_eq_lift (x : DWallPos ι) (d : DInc ι κ) :
    x.carry d = x.lift d.toEmb := rfl

theorem DWallPos.carry_eq_pad (x : DWallPos ι) (d : DInc ι κ) :
    x.carry d = x.pad d := x.lift_pad d

theorem DInc.toEmb_left_eq (u : DInc (DSum ι κ) ν) :
    u.toEmb.left = u.left.toEmb :=
  (DInc.trans_toEmb DInc.inl u).symm

theorem DEquiv.toIso_left_eq (e : DEquiv (DSum ι κ) ν) :
    e.toIso.left = e.toInc.left.toEmb :=
  e.toInc.toEmb_left_eq

theorem DInc.toEmb_right_eq (u : DInc (DSum ι κ) ν) :
    u.toEmb.right = u.right.toEmb :=
  (DInc.trans_toEmb DInc.inr u).symm

theorem DEquiv.toIso_right_eq (e : DEquiv (DSum ι κ) ν) :
    e.toIso.right = e.toInc.right.toEmb :=
  e.toInc.toEmb_right_eq

theorem DEquiv.joinWidth_eq_carry (e : DEquiv (DSum ι κ) ν)
    (A : DWidth ι) (B : DWidth κ) :
    e.toIso.joinWidth A B = A.carry e.toInc.left + B.carry e.toInc.right := by
  rw [DIso.joinWidth, e.toIso_left_eq, e.toIso_right_eq]
  rfl

theorem DWidth.block_eq_carry (A : DWidth ι) (B : DWidth κ) :
    A.block B = A.carry (κ := DSum ι κ) DInc.inl + B.carry DInc.inr := by
  rw [← DIso.id_joinWidth]
  exact DEquiv.joinWidth_eq_carry (DEquiv.refl _) A B

variable [∀ b, Finite (ν b)]

theorem DIso.apart_lift (e : DIso (DSum ι κ) ν) (f : DFace ι) (g : DFace κ) :
    (f.lift e.left).Apart (g.lift e.right) :=
  fun b => (e.toEmb b).disjoint_span (f b) (g b)

theorem DIso.joinFace_eq_merge (e : DIso (DSum ι κ) ν) (f : DFace ι) (g : DFace κ) :
    e.joinFace f g = (f.lift e.left).merge (g.lift e.right) :=
  funext fun b => ((e.apart_lift f g).merge_apply b).symm

theorem DEquiv.joinFace_eq_carry (e : DEquiv (DSum ι κ) ν) (f : DFace ι) (g : DFace κ) :
    e.toIso.joinFace f g = (f.carry e.toInc.left).merge (g.carry e.toInc.right) := by
  rw [DIso.joinFace_eq_merge, e.toIso_left_eq, e.toIso_right_eq]
  rfl

theorem DFace.block_eq_carry (f : DFace ι) (g : DFace κ) :
    f.block g = (f.carry (κ := DSum ι κ) DInc.inl).merge (g.carry DInc.inr) :=
  DEquiv.joinFace_eq_carry (DEquiv.refl _) f g

theorem DEquiv.joinPos_eq_carry (e : DEquiv (DSum ι κ) ν)
    (p : DWallPos ι) (q : DWallPos κ) :
    e.toIso.joinPos p q = p.carry e.toInc.left + q.carry e.toInc.right := by
  rw [DIso.joinPos, e.toIso_left_eq, e.toIso_right_eq]
  rfl

namespace Term

/-- Extension by joining with a vertex. -/
@[implicit_reducible]
def Extension.split (u : DInc (DSum ι κ) ν) (y : Vtx κ) : Extension ι ν where
  inc := u.left
  extra := y.carry u.right
  away := DFace.away_right u y.face.val

theorem Extension.split_vtx (e : DEquiv (DSum ι κ) ν) (x : Vtx ι) (y : Vtx κ) :
    (split e.toInc y).vtx x = vx (e.toIso.joinFace x.face.val y.face.val)
      (e.toIso.joinWidth x.width y.width) := by
  rw [e.joinFace_eq_carry, e.joinWidth_eq_carry]
  rfl

end Term
end OAI.NumberTheory.BSD.C05
