module
public import OAI.NumberTheory.BSD.C05.Var.Basic
public import OAI.NumberTheory.BSD.C05.Var.Scope
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Term actions

* Action makes a good bundle a diagram on every valid face subshape.
* Lift compatible squares from ground joins to bundle joins.
* Changes of offsets by pure wall labels and face restriction
  (`Lane.map`, `Bundle.slide`) are arrows.
* The join is iso, identifies PP exactly.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C05.Term

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
variable {s t : Scope}
variable {X Y : Bundle W}
variable {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {σ τ : Site}

theorem Edge.one (x : Vtx ι) : Edge x (1 : FLbl M ι) x :=
  (FShape M ι _).has_one x

theorem Edge.mul {x y z : Vtx ι} {a b : FLbl M ι} (ha : Edge x a y) (hb : Edge y b z) :
    Edge x (a*b) z :=
  (FShape M ι _).has_mul ha hb

section
omit [C.Tensor]

theorem groundAct_one (W : Ground M C) (x : Vtx ι) :
    groundAct W x x 1 = ((W ι).obj x).id :=
  (groundAct_of_edge W (Edge.one x)).trans ((W ι).map_one x)

theorem groundAct_mul (W : Ground M C) {x y z : Vtx ι} {a b : FLbl M ι}
    (ha : Edge x a y) (hb : Edge y b z) :
    groundAct W x z (a*b) = groundAct W y z b ∘ₒ groundAct W x y a := by
  rw [groundAct_of_edge W (ha.mul hb), groundAct_of_edge W ha, groundAct_of_edge W hb]
  exact (W ι).map_mul ha hb

end

namespace Bundle.Good

theorem act_one (hX : X.Good s) (σ : Site) (x : Vtx σ.ax) :
    X.act σ x x 1 = (X.obj ⟨σ,x⟩).id := by
  induction hX with
  | atom K _ =>
    rw [Bundle.atom_act, groundAct_one]
    exact Tensor.map_id ..
  | prod _ _ ih ik =>
    rw [Bundle.prod_act, ih, ik]
    exact Hom.prodMap_id ..
  | pi _ ih =>
    simp only [Bundle.pi_act, ih]
    exact Hom.piMap_id ..

theorem act_mul (hX : X.Good s) (σ : Site)
    {x y z : Vtx σ.ax} {a b : FLbl M σ.ax}
    (hz : σ.OK s z.face.val) (ha : Edge x a y) (hb : Edge y b z) :
    X.act σ x z (a*b) = X.act σ y z b ∘ₒ X.act σ x y a := by
  induction hX with
  | atom K h =>
    have hy := hz.of_le hb.1
    have hx := hy.of_le ha.1
    rw [Bundle.atom_act, Bundle.atom_act, Bundle.atom_act,
      Hom.tens_comp_tens, Hom.id_comp, groundAct_mul W (h.edge hx hy ha) (h.edge hy hz hb)]
  | prod _ _ ih ik =>
    rw [Bundle.prod_act, Bundle.prod_act, Bundle.prod_act, ih, ik]
    rfl
  | pi _ ih =>
    simp only [Bundle.pi_act, ih]
    rfl

theorem act_comm (hX : X.Good s) (σ : Site)
    {x y y' z : Vtx σ.ax} {a b : FLbl M σ.ax}
    (hz : σ.OK s z.face.val) (ha : Edge x a y) (hb : Edge y b z)
    (hb' : Edge x b y') (ha' : Edge y' a z) :
    X.act σ y z b ∘ₒ X.act σ x y a = X.act σ y' z a ∘ₒ X.act σ x y' b := by
  rw [← hX.act_mul σ hz ha hb, ← hX.act_mul σ hz hb' ha', mul_comm]

end Bundle.Good

/-- Diagram of a bundle at a site, on allowed faces. -/
@[implicit_reducible]
def Bundle.Good.diag (hX : X.Good s) (σ : Site) : Diagram M σ.ax (σ.OK s) C where
  obj i := X.obj ⟨σ, vx i.face.val i.width⟩
  map {i j} a _ := X.act σ (vx i.face.val i.width) (vx j.face.val j.width) a
  map_one _ := hX.act_one σ _
  map_mul {_ _ k _ _} ha hb := hX.act_mul σ k.face.property ha hb

theorem Bundle.Good.diag_obj (hX : X.Good s) (σ : Site) (i) :
    (hX.diag σ).obj i = X.obj ⟨σ, vx i.face.val i.width⟩ := rfl

theorem Bundle.Good.diag_map (hX : X.Good s) (σ : Site) {i j} (a) (h) :
    (hX.diag σ).map (i := i) (j := j) a h =
    X.act σ (vx i.face.val i.width) (vx j.face.val j.width) a := rfl

def Arrow.diag {f : X.Map Y} (hf : Arrow s f) (σ : Site) :
    hf.src.diag σ ⟶ᵣ hf.tgt.diag σ where
  app i := f ⟨σ, vx i.face.val i.width⟩
  naturality {i j} _ h := hf.act σ i.face.property j.face.property h

@[implicit_reducible]
def PP.diag {U : X.Cut} (h : PP s U) (σ : Site) : (h.good.diag σ).Cut where
  app i := U ⟨σ, vx i.face.val i.width⟩
  closed {i j} _ k := h.act σ i.face.property j.face.property k

theorem Arrow.diag_app {f : X.Map Y} (hf : Arrow s f) (σ : Site) (i) :
    (hf.diag σ).app i = f ⟨σ, vx i.face.val i.width⟩ := rfl

theorem PP.diag_app {U : X.Cut} (h : PP s U) (σ : Site) (i) :
    (h.diag σ).app i = U ⟨σ, vx i.face.val i.width⟩ := rfl

/-! ## Join compatibilities -/

section Square

variable {J J' : Join W σ.ax τ.ax}
variable {x x' : Vtx σ.ax} {z z' : Vtx τ.ax}
variable {a : FLbl M σ.ax} {b : FLbl M τ.ax}
variable {d : J.right ⟶ₒ J'.right}

/-- A compatible square for two joins. On the right we can have
an edge of its own, as when adding a changing split factor. -/
def Join.Compatible {ι κ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]
    (J J' : Join W ι κ) (d : J.right ⟶ₒ J'.right) (a : FLbl M ι) (b : FLbl M κ) : Prop :=
  ∀ {x x' z z'}, J.vtx x = z → J'.vtx x' = z' → Edge x a x' → Edge z b z' →
    J'.push x' z' ∘ₒ groundAct W x x' a ⊗ₕ d =
      groundAct W z z' b ∘ₒ J.push x z


private theorem proj_square {f : X.Map Y} (hf : Arrow s f)
    (h : Runs s σ τ J x z) (h' : Runs s σ τ J' x' z')
    (ha : Edge x a x') (hb : Edge z b z')
    (sq : Y.join σ τ J' x' z' ∘ₒ Y.act σ x x' a ⊗ₕ d =
      Y.act τ z z' b ∘ₒ Y.join σ τ J x z) :
    f ⟨τ,z'⟩ ∘ₒ X.join σ τ J' x' z' ∘ₒ X.act σ x x' a ⊗ₕ d =
    f ⟨τ,z'⟩ ∘ₒ X.act τ z z' b ∘ₒ X.join σ τ J x z := by
  calc
    _ = Y.join σ τ J' x' z' ∘ₒ (Y.act σ x x' a ∘ₒ f ⟨σ,x⟩) ⊗ₕ d := by
      rw [← Hom.assoc, hf.join h', Hom.assoc, Hom.tens_comp_tens, Hom.id_comp,
        hf.act σ h.ok h'.ok ha]
    _ = (Y.join σ τ J' x' z' ∘ₒ Y.act σ x x' a ⊗ₕ d) ∘ₒ f ⟨σ,x⟩ ⊗ₕ J.right.id := by
      rw [Hom.assoc, Hom.tens_comp_tens, Hom.comp_id]
    _ = _ := by
      rw [sq, Hom.assoc, ← hf.join h, ← Hom.assoc, ← hf.act τ h.ok' h'.ok' hb, Hom.assoc]

private theorem coeff_square {A B A' B' R R' K K' : C.Obj}
    {j : A ⊗ₒ R ⟶ₒ B} {j' : A' ⊗ₒ R' ⟶ₒ B'}
    (f : K ⟶ₒ K') {p : A ⟶ₒ A'} {q : B ⟶ₒ B'} {r : R ⟶ₒ R'}
    (sq : j' ∘ₒ p ⊗ₕ r = q ∘ₒ j) :
    (K'.id ⊗ₕ j' ∘ₒ (Obj.assoc ..).hom) ∘ₒ (f ⊗ₕ p) ⊗ₕ r =
        f ⊗ₕ q ∘ₒ K.id ⊗ₕ j ∘ₒ (Obj.assoc ..).hom := by
  rw [Hom.assoc, Obj.assoc_nat, Hom.tens_comp_tens_assoc, Hom.id_comp, sq,
    Hom.tens_comp_tens_assoc, Hom.comp_id]

theorem Bundle.Good.compat (hX : X.Good s)
    (c : J.Compatible J' d a b)
    (h : Runs s σ τ J x z) (h' : Runs s σ τ J' x' z')
    (ha : Edge x a x') (hb : Edge z b z') :
    X.join σ τ J' x' z' ∘ₒ X.act σ x x' a ⊗ₕ d =
    X.act τ z z' b ∘ₒ X.join σ τ J x z := by
  induction hX with
  | atom K hr =>
    exact coeff_square K.id (c (hr.eqn h) (hr.eqn h')
      (hr.edge h.ok h'.ok ha) (hr.edge h.ok' h'.ok' hb))
  | prod u v ih ik =>
    exact Hom.prod_ext (proj_square (Arrow.fst u v) h h' ha hb ih)
      (proj_square (Arrow.snd u v) h h' ha hb ik)
  | pi u ih =>
    exact Hom.pi_ext fun i => proj_square (Arrow.eval u i) h h' ha hb (ih i)

end Square

theorem Join.compatible_walls {κ : Bool → Type} [∀ b, Finite (κ b)]
    (J : Join W ι κ) (p : DWallPos ι) :
    J.Compatible J J.right.id (.ofWalls p) (.ofWalls (p.carry J.inc)) := by
  intro x x' z z' h h' ha hb
  rw [groundAct_of_edge W ha, groundAct_of_edge W hb]
  exact J.nat h h' p ha hb

theorem Align.compatible_walls {J : Join W σ.ax τ.ax} (h : Align s σ τ J.inc)
    (p : DWallPos (idx s)) :
    J.Compatible J J.right.id (.ofWalls (σ.walls p)) (.ofWalls (τ.walls p)) := by
  rw [← h.walls]
  exact J.compatible_walls _

/-! ## Changing offsets -/

theorem Warp.Offset.walls {a a' : Vtx (idx t)} {r r' : Warp}
    (h : r.Offset a) (h' : r'.Offset a') {p : DWallPos (idx t)}
    (hf : a.face ≤ a'.face) (he : a.width + p.weight = a'.width)
    {x : Vtx σ.ax} (hx : σ.OK t x.face.val) :
    Edge (r σ x) (FLbl.ofWalls (M := M) (σ.walls p)) (r' σ x) := by
  rw [h σ x hx, h' σ x hx]
  refine ⟨DFace.merge_mono (hx.away.apart _) (hx.away.apart _) le_rfl
    (DFace.carry_mono hf _), ?_⟩
  rw [FVtx.merge_width, FVtx.merge_width, FVtx.carry_width, FVtx.carry_width,
    FLbl.deg_ofWalls, hx.on.walls, DWallPos.weight_carry, add_assoc,
    ← DWidth.carry_add, he]

theorem Arrow.slide (hX : X.Good s) (l : s ≤ t)
    {a a' : Vtx (idx t)} {r r' : Warp} (h : r.Offset a) (h' : r'.Offset a')
    (ha' : a'.face.val.Away (subaxes l))
    {p : DWallPos (idx t)} (hf : a.face ≤ a'.face) (he : a.width + p.weight = a'.width) :
    Arrow t (X.slide r r' p) where
  src := hX.pull l h (ha'.of_le hf)
  tgt := hX.pull l h' ha'
  act σ _ _ hx hy _ hb :=
    hX.act_comm σ (h'.ok l ha' hy)
      (h.edge hx hy hb) (h.walls h' hf he hy)
      (h.walls h' hf he hx) (h'.edge hx hy hb)
  join k := (hX.compat (k.align.compatible_walls p)
    (h.runs l (ha'.of_le hf) k) (h'.runs l ha' k)
    (h.walls h' hf he k.ok) (h.walls h' hf he k.ok')).symm

theorem Arrow.slide_width (hX : X.Good s) {r r' : Warp} {D E : DWidth (idx s)}
    (h : r.Offset (vx ⊥ D)) (h' : r'.Offset (vx ⊥ E))
    {p : DWallPos (idx s)} (he : D + p.weight = E) :
    Arrow s (X.slide r r' p) :=
  slide hX le_rfl h h' (DFace.away_bot _) le_rfl he

namespace Lane

/-- Lane map: a coefficient map and a wall map (label with
restriction) between offsets. -/
theorem arrow_map {L L' : Lane C s} (W : Ground M C)
    (f : L.coeff ⟶ₒ L'.coeff) {p : DWallPos (idx s)}
    (hf : L.offset.face ≤ L'.offset.face)
    (he : L.offset.width + p.weight = L'.offset.width) :
    Arrow s (L.map L' W f p) where
  src := L.good W
  tgt := L'.good W
  act σ _ _ hx hy _ hb := by
    let h := offset_shift L.offset
    let h' := offset_shift L'.offset
    unfold Lane.map
    simp only [bundle, Bundle.atom_act]
    rw [Hom.tens_comp_tens, Hom.tens_comp_tens, Hom.id_comp, Hom.comp_id,
      ← groundAct_mul W (h.edge hx hy hb) (h.walls h' hf he hy),
      ← groundAct_mul W (h.walls h' hf he hx) (h'.edge hx hy hb), mul_comm]
  join k :=
    let h := offset_shift L.offset
    let h' := offset_shift L'.offset
    (coeff_square f (k.align.compatible_walls p (h.eqn k) (h'.eqn k)
      (h.walls h' hf he k.ok) (h.walls h' hf he k.ok'))).symm

/-- Identity iso evaluating lane bundle on a chosen vertex expression. -/
def view (L : Lane C s) (W : Ground M C) (w : World) {y}
    (h : shift L.offset w.site w.v = y) :
    (L.bundle W).obj w ≅ₒ (L.coeff ⊗ₒ (W w.site.ax).obj y) :=
  h ▸ (Iso.refl ((L.bundle W).obj w) :
    (L.bundle W).obj w ≅ₒ (L.coeff ⊗ₒ (W w.site.ax).obj (shift L.offset w.site w.v)))

theorem view_map (L L' : Lane C s) (W : Ground M C)
    (f : L.coeff ⟶ₒ L'.coeff) (p : DWallPos (idx s)) (w : World)
    {y y'} (h : shift L.offset w.site w.v = y) (h' : shift L'.offset w.site w.v = y')
    {a : FLbl M w.site.ax} (ha : .ofWalls (w.site.walls p) = a) (e : Edge y a y') :
    (L'.view W w h').hom ∘ₒ L.map L' W f p w =
      f ⊗ₕ (W w.site.ax).map a e ∘ₒ (L.view W w h).hom := by
  subst y y' a
  unfold Lane.map
  rw [groundAct_of_edge W e]
  rfl

omit [C.Tensor] in
theorem shift_base (L : Lane C s) (D : DWidth (idx s)) :
    shift L.offset (Site.own s) (vx ⊥ D) =
      vx L.offset.face.val (D + L.offset.width) := by
  rw [Site.shift_own]
  exact FVtx.ext (Subtype.ext (DFace.bot_merge _)) rfl

end Lane

/-! ## Exact transport under joins -/

variable {J : Join W σ.ax τ.ax} {x : Vtx σ.ax} {z : Vtx τ.ax}

namespace Bundle.Good

theorem join_bijective (hX : X.Good s) (h : Runs s σ τ J x z) :
    Function.Bijective (X.join σ τ J x z) := by
  induction hX with
  | atom K hr =>
    exact ((Obj.assoc ..).trans (K.tensLeft.mapIso ⟨_, J.bij (hr.eqn h)⟩)).bijective
  | @prod X Y _ _ ih ik =>
    exact ((J.right.tensRight.prodIso (X.obj ⟨σ,x⟩) (Y.obj ⟨σ,x⟩)).trans
      (Iso.prod ⟨_,ih⟩ ⟨_,ik⟩)).bijective
  | @pi I _ A _ ih =>
    exact ((J.right.tensRight.piIso fun i => (A i).obj ⟨σ,x⟩).trans
      (Iso.pi fun i => ⟨_,ih i⟩)).bijective

/-- The join is an isomorphism. -/
def joinIso (hX : X.Good s) (h : Runs s σ τ J x z) :
    (X.obj ⟨σ,x⟩ ⊗ₒ J.right) ≅ₒ X.obj ⟨τ,z⟩ :=
  ⟨_, hX.join_bijective h⟩

def link (hX : X.Good s) (h : Runs s σ τ J x z) :
    J.right.tensRight.Link (X.obj ⟨σ,x⟩) (X.obj ⟨τ,z⟩) :=
  ⟨hX.joinIso h⟩

end Bundle.Good

theorem Arrow.relHom {f : X.Map Y} (hf : Arrow s f) (h : Runs s σ τ J x z) :
    (hf.src.link h).relHom (hf.tgt.link h) (f ⟨σ,x⟩) (f ⟨τ,z⟩) :=
  (AddFun.Link.relHom_iff _ _).mpr (hf.join h).symm

variable [C.TensorFlat] {U : X.Cut}

theorem PP.relCut (hu : PP s U) (h : Runs s σ τ J x z) :
    (hu.good.link h).relCut (U ⟨σ,x⟩) (U ⟨τ,z⟩) := by
  obtain ⟨Y,Z,f,g,hf,hg,e⟩ := hu
  rw [e ⟨σ,x⟩ h.ok, e ⟨τ,z⟩ h.ok']
  exact (hf.relHom h).comap (hg.relHom h).range

theorem PP.join (hu : PP s U) (h : Runs s σ τ J x z) :
    (X.join σ τ J x z).map (J.right.tensRight.cut (U ⟨σ,x⟩)) = U ⟨τ,z⟩ :=
  hu.relCut h

open HeckeWeil.AR in
theorem PP.len_join [C.TensorVol] (hu : PP s U) (h : Runs s σ τ J x z) :
    len (U ⟨τ,z⟩) = len (U ⟨σ,x⟩) * J.right.vol := by
  rw [← Cut.vol_sub, ← Cut.vol_sub, ← TensorVol.vol_tens]
  exact (AddFun.Link.sub _ (hu.relCut h)).iso.vol_eq.symm

end OAI.NumberTheory.BSD.C05.Term
