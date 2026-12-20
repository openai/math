module

public import OAI.NumberTheory.BSD.C15.Mixed.Core
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C06.Lex.WidthChange
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C07.Horiz.Action
import OAI.NumberTheory.BSD.C15.Mixed.Detection

noncomputable section

-- Avoid expensive synthesis of Kalg scalar actions.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Mixed.Bank

open ShaFiniteness ShaFiniteness.Stage AC

variable {X : Case} {S : ArithSys} (F : Bank X S)

structure Move where
  z : Scope
  u : Scope
  A : Width
  fr : Frame z u
  unimod : IntegralUnimod z z A

namespace Move

variable (g : Move)
variable {w w' m m' n n' d : Width}

/-- Block substitution (identity on auxiliaries). -/
abbrev T : Width := g.A + projW g.u
abbrev s (w : Width) : Shape := ⟨g.z, g.u, w⟩
abbrev t (w : Width) : Shape := ⟨g.z, g.u, pullW g.T w⟩
abbrev grid : Set Width := {w | ∃ m n, (g.s w).Pure m n}

lemma unimodT : IntegralUnimod (g.z ∪ g.u) (g.z ∪ g.u) g.T :=
  g.fr.total g.unimod

lemma goodT : GoodSubst g.T := g.unimodT.goodSubst g.fr.unif.2

lemma round : RoundSubst g.T :=
  g.goodT.roundSubst g.fr.unif.2 g.unimodT.rows

lemma good : GoodSubst g.A := g.unimod.goodSubst g.fr.unif_z.2

lemma changed (hm : GoodWidthIn g.z m) :
    Horiz.Changed g.z g.z m (pullW g.A m) g.A :=
  Horiz.Valid.changed ⟨⟨.E, g.fr.unif_z⟩, hm⟩ g.unimod g.fr.unif_z.2

lemma isGrid : IsGrid (g.z ∪ g.u) g.grid :=
  Shape.pure_grid g.fr

lemma rot (h : (g.s w).Valid) : (g.s w).Rotates (g.t w) g.A :=
  ⟨h, ⟨rfl, rfl⟩, g.unimod, rfl⟩

lemma pure (h : (g.s w).Pure m n) : (g.t w).Pure (pullW g.A m) n :=
  (g.rot h.valid).pure h

lemma diff (h : (g.s w).Diff (g.s w') d) :
    (g.t w).Diff (g.t w') (pullW g.T d) :=
  ⟨(g.rot h.left).right, (g.rot h.right).right, ⟨rfl, rfl⟩,
    by rw [← h.diff, pullW_sub]⟩

lemma step (h : (g.s w).Step (g.s w') d) :
    (g.t w).Step (g.t w') (pullW g.A d) :=
  ⟨(g.fr.total_z g.A h.marker) ▸ g.diff h.toDiff, (g.changed h.mark).tgt.good.2⟩

lemma sections [MarkAPI] {x y : MarkVal}
    (hm : GoodWidthIn g.z m) (hn : GoodWidthIn g.u n)
    (hx : x ∈ marks X.E m) (hy : y ∈ marks X.E n) :
    pullM g.T (x * y) = pullM g.A x * y := by
  have hx' := in_of_mem_sections hx hm.2
  have hy' := in_of_mem_sections hy hn.2
  rw [map_mul,
    hx'.pullM_congr g.goodT.toRatBlock g.good.toRatBlock (g.fr.total_apply_z g.A),
    hy'.pullM_congr g.goodT.toRatBlock .proj (g.fr.total_apply_u g.unimod),
    hy'.pullM_proj]

/-! ## Comparison on the pure grid -/

lemma pureAct [PureAPI] {z u : Scope}
    (h : Shape.Pure ⟨z, u, w⟩ m n) (h' : Shape.Pure ⟨z, u, w'⟩ m' n')
    {x y : MarkVal} (hx : x ∈ marks X.E (m' - m)) (hy : y ∈ marks X.E (n' - n)) :
    Sq (F.pureIso h).fiber.hom (F.pureIso h').fiber.hom
      (F.act ⟨z, u, w⟩ ⟨z, u, w'⟩ (x * y)).fiber
      (((Horiz.plain S.coord X.E z).act m m' x).fiber ⊗ₕ ((F.aux u).act n n' y).fiber) :=
  ⟨congrArg Bundle.Hom.fiber (F.pureLaw.act h h' hx hy)⟩

variable [Horiz.PlainAPI]

lemma changedAct [MarkAPI] [Horiz.OKAPI]
    (hm : GoodWidthIn g.z m) (hm' : GoodWidthIn g.z m')
    {x : MarkVal} (hx : x ∈ marks X.E (m' - m)) :
    Sq (Horiz.changeIso S.coord X.E (g.changed hm)).fiber.hom
      (Horiz.changeIso S.coord X.E (g.changed hm')).fiber.hom
      ((Horiz.plain S.coord X.E g.z).act m m' x).fiber
      ((Horiz.plain S.coord X.E g.z).act (pullW g.A m) (pullW g.A m') (pullM g.A x)).fiber :=
  ⟨congrArg Bundle.Hom.fiber
    (Horiz.change_act S.coord (g.changed hm) (g.changed hm') hx)⟩

variable [PureAPI]

def base (h : (g.s w).Pure m n) :
    F.obj (g.s w) ≅ᵦ F.obj (g.t w) :=
  ((F.pureIso h).trans
    ((Horiz.changeIso S.coord X.E (g.changed h.mz)).tens (.refl _))).trans
    (F.pureIso (g.pure h)).symm

lemma base_nat_prod [MarkAPI] [Horiz.OKAPI]
    (h : (g.s w).Pure m n) (h' : (g.s w').Pure m' n')
    {x y : MarkVal} (hx : x ∈ marks X.E (m' - m)) (hy : y ∈ marks X.E (n' - n)) :
    (g.base F h').hom ∘ᵦ F.act (g.s w) (g.s w') (x * y) =
      F.act (g.t w) (g.t w') (pullM g.T (x * y)) ∘ᵦ (g.base F h).hom := by
  rw [g.sections (h'.mz.sub h.mz) (h'.nu.sub h.nu) hx hy]
  have hx' : pullM g.A x ∈ marks X.E (pullW g.A m' - pullW g.A m) := by
    rw [← pullW_sub]
    exact pullM_mem_marks g.good (h'.mz.sub h.mz).1 hx
  have top := pureAct F h h' hx hy
  have mid := (g.changedAct h.mz h'.mz hx).tens (.vid (((F.aux g.u).act n n' y).fiber))
  have bot := pureAct F (g.pure h) (g.pure h') hx' hy
  exact Bundle.Hom.ext_fiber ((top.vert mid).vert bot.vinv).w

def point (h : w ∈ g.grid) : F.obj (g.s w) ≅ᵦ F.obj (g.t w) :=
  g.base F h.choose_spec.choose_spec

lemma point_eq (h : (g.s w).Pure m n) :
    g.point F (w := w) ⟨_, _, h⟩ = g.base F h := by
  have hw : w ∈ g.grid := ⟨_, _, h⟩
  obtain ⟨hm, hn⟩ := h.uniq hw.choose_spec.choose_spec
  subst m n
  rfl

lemma point_nat [MarkAPI] [Horiz.OKAPI] (hw : w ∈ g.grid) (hw' : w' ∈ g.grid)
    {x : MarkVal} (hx : x ∈ marks X.E (w' - w)) :
    (g.point F hw').hom ∘ᵦ F.act (g.s w) (g.s w') x =
      F.act (g.t w) (g.t w') (pullM g.T x) ∘ᵦ (g.point F hw).hom := by
  obtain ⟨m, n, h⟩ := hw
  obtain ⟨m', n', h'⟩ := hw'
  rw [g.point_eq F h, g.point_eq F h']
  refine h.section_induction h' (P := fun x =>
    (g.base F h').hom ∘ᵦ F.act (g.s w) (g.s w') x =
      F.act (g.t w) (g.t w') (pullM g.T x) ∘ᵦ (g.base F h).hom) hx
    (fun _ hx _ hy => g.base_nat_prod F h h' hx hy) ?_
  intro y z hy hz
  rw [map_add, F.act_add, F.act_add,
    Bundle.Hom.comp_add, Bundle.Hom.add_comp, hy, hz]

variable {f : ℕ+ → MarkVal} {b : Lit.Budget ⊤}

omit [Horiz.PlainAPI] in
lemma pureMul [MulAPI] {z u : Scope}
    (h : Shape.Pure ⟨z, u, w⟩ m n) (h' : Shape.Pure ⟨z, u, w'⟩ m' n)
    (hf : Horiz.OK X.E (m' - m) f b) :
    Sq (F.pureIso h).fiber.hom (F.pureIso h').fiber.hom
      (F.mul ⟨z, u, w⟩ ⟨z, u, w'⟩ f)
      (Horiz.mul S.coord X.E z m m' f ⊗ₕ ((F.aux u).eval n).fiber.id) :=
  ⟨F.mulLaw.pure h h' hf⟩

lemma base_mul [Horiz.OKAPI] [MulAPI]
    (h : (g.s w).Pure m n) (h' : (g.s w').Pure m' n)
    (hf : Horiz.OK X.E (m' - m) f b) :
    Sq (g.base F h).fiber.hom (g.base F h').fiber.hom
      (F.mul (g.s w) (g.s w') f)
      (F.mul (g.t w) (g.t w') (fun D => pullM g.A (f D))) := by
  have top := pureMul F h h' hf
  have mid := Sq.mk ((Horiz.plainLaws S.coord X.E).change_mul
    (g.changed h.mz) (g.changed h'.mz) hf)
  have hg := hf.pull g.unimod.sub
  rw [pullW_sub] at hg
  have bot := pureMul F (g.pure h) (g.pure h') hg
  exact (top.vert (mid.tens (.vid _))).vert bot.vinv

/-! ## Extension

Apply grid extension on the integral level; lift the resulting
isomorphisms (automatically) to bundles. -/

variable [AG.stage.GradeAPI] [AG.EncodeAPI] [AG.stage.SetupAPI] [LexCogenAPI]

omit [PureAPI] [Horiz.PlainAPI] in
lemma detect {x y : (F.obj (g.t w)).fiber} (hw : (g.s w).Valid)
    (test : ∀ v ∈ g.grid, ∀ a ∈ marks X.E (v - w),
      (F.act (g.t w) (g.t v) (pullM g.T a)).fiber x =
        (F.act (g.t w) (g.t v) (pullM g.T a)).fiber y) :
    x = y := by
  apply ((F.moduleOn g.z g.u).gen.subst g.round g.unimodT.on).grid_ext g.isGrid hw.valid
  intro v hv a ha
  rw [LexMod.subst_act _ _ _ (show GoodWidthIn (g.z ∪ g.u) w from hw.valid) (g.isGrid.valid hv) ha]
  have h := test v hv a ha
  rw [F.act_mk] at h
  exact h

variable [MarkAPI] [Horiz.OKAPI]

def change :
    (F.moduleOn g.z g.u).over.Iso ((F.moduleOn g.z g.u).over.subst g.round g.unimodT.on) :=
  .ofGrid g.isGrid (fun _ hw => (g.point F hw).obj) (by
    intro v hv w hw x hx
    rw [LexMod.subst_act _ _ _ (g.isGrid.valid hv) (g.isGrid.valid hw) hx]
    have h := g.point_nat F hv hw hx
    rw [F.act_mk, F.act_mk] at h
    exact congrArg Bundle.Hom.obj h)

def turn (w : Width) : F.obj (g.s w) ≅ᵦ F.obj (g.t w) :=
  Bundle.ofIso _ _ ((g.change F).eval w)

lemma turn_base (h : (g.s w).Pure m n) :
    g.turn F w = g.base F h := by
  rw [← g.point_eq F h]
  apply Bundle.Iso.ext
  rw [turn, Bundle.ofIso_obj, change,
      LexMod.Iso.ofGrid_eval _ _ _ (show w ∈ g.grid from ⟨_, _, h⟩)]

lemma turn_nat (h : (g.s w).Diff (g.s w') d) {x} (hx : x ∈ marks X.E d) :
    Sq (g.turn F w).fiber.hom (g.turn F w').fiber.hom
      (F.act (g.s w) (g.s w') x).fiber (F.act (g.t w) (g.t w') (pullM g.T x)).fiber := by
  rw [← h.diff] at hx
  have hw : GoodWidthIn (g.z ∪ g.u) w := h.left.valid
  have hw' : GoodWidthIn (g.z ∪ g.u) w' := h.right.valid
  have hnat := (g.change F).naturality_act w w' x
  rw [LexMod.subst_act _ _ _ hw hw' hx] at hnat
  have e : (g.turn F w').hom ∘ᵦ F.act (g.s w) (g.s w') x =
      F.act (g.t w) (g.t w') (pullM g.T x) ∘ᵦ (g.turn F w).hom := by
    rw [F.act_mk, F.act_mk]
    exact Bundle.Hom.ext hnat
  exact ⟨congrArg Bundle.Hom.fiber e⟩

/-! ## Multiplication compatibility -/

variable [MulAPI]

lemma turn_mul_pure (h : (g.s w).Pure m n) (h' : (g.s w').Pure m' n)
    (hf : Horiz.OK X.E (m' - m) f b) :
    Sq (g.turn F w).fiber.hom (g.turn F w').fiber.hom
      (F.mul (g.s w) (g.s w') f)
      (F.mul (g.t w) (g.t w') (fun D => pullM g.A (f D))) := by
  rw [g.turn_base F h, g.turn_base F h']
  exact g.base_mul F h h' hf

lemma turn_mul (h : (g.s w).Step (g.s w') d) (hf : Horiz.OK X.E d f b) :
    Sq (g.turn F w).fiber.hom (g.turn F w').fiber.hom
      (F.mul (g.s w) (g.s w') f)
      (F.mul (g.t w) (g.t w') (fun D => pullM g.A (f D))) := by
  refine .of_apply fun x => g.detect F h.right ?_
  rintro v ⟨m, n, hv⟩ a ha
  -- Test into the pure pair v - d, v.
  have hup : (g.s (v - d)).Pure (m - d) n := hv.dec_z h.mark
  have hu : (g.s (v - d)).Step (g.s v) d := .dec hv.valid h.mark
  have rr : (g.s w').Diff (g.s v) (v - w') :=
    .make g.fr h.right.valid hv.valid.valid
  have ll : (g.s w).Diff (g.s (v - d)) (v - w') := by
    rw [← h.dec_eq]
    exact rr.unshift h.width'

  -- Slide actions through both sides; the two paths agree by turn_mul_pure.
  have sqL := Sq.mk (F.mulLaw.act h hu ll hf ha)
  have sqR := Sq.mk (F.mulLaw.act (g.step h) (g.step hu) (g.diff ll)
    (hf.pull g.unimod.sub) (pullM_mem_marks g.goodT rr.width.1 ha))
  have mid := g.turn_mul_pure F hup hv (f := f) (b := b) (by rwa [sub_sub_cancel])
  rw [← (g.turn_nat F rr ha).w_apply, sqL.w_apply, mid.w_apply, sqR.w_apply,
    (g.turn_nat F ll ha).w_apply]

end Move

/-! ## One choice for all shapes -/

variable {s t : Shape} {A : Width}

lemma t_eq (h : s.Rotates t A) :
    t = ⟨s.z, s.u, pullW (A + projW s.u) s.w⟩ :=
  Shape.ext h.same.1.symm h.same.2.symm h.width

variable [AG.stage.GradeAPI] [AG.EncodeAPI] [AG.stage.SetupAPI] [LexCogenAPI]
  [MarkAPI] [Horiz.PlainAPI] [Horiz.OKAPI] [PureAPI]

open Classical in
def arrow (s t : Shape) (A : Width) : F.obj s ⟶ᵦ F.obj t :=
  if h : s.Rotates t A then
    (t_eq h).symm ▸ (Move.turn F ⟨s.z, s.u, A, h.left.toFrame, h.unimod⟩ s.w).hom
  else 0

lemma arrow_eq (g : Move) {w : Width} (hw : (g.s w).Valid) :
    arrow F (g.s w) (g.t w) g.A = (g.turn F w).hom := by
  rw [arrow, dite_eq_left (g.rot hw)]

theorem arrow_law [MulAPI] : F.RotateLaw (arrow F) where
  bij {s t A} h := by
    obtain rfl := t_eq h
    let g : Move := ⟨s.z, s.u, A, h.left.toFrame, h.unimod⟩
    change Function.Bijective (arrow F (g.s s.w) (g.t s.w) g.A).obj
    rw [arrow_eq F g h.left]
    exact (g.turn F s.w).obj.bijective
  mul {s t s' t' A d f b} h h' hs hf := by
    obtain ⟨w', rfl⟩ := hs.same.build
    obtain rfl := t_eq h
    obtain rfl := t_eq h'
    let g : Move := ⟨s.z, s.u, A, h.left.toFrame, h.unimod⟩
    change (arrow F (g.s w') (g.t w') g.A).fiber ∘ₒ _ =
      _ ∘ₒ (arrow F (g.s s.w) (g.t s.w) g.A).fiber
    rw [arrow_eq F g h.left, arrow_eq F g h'.left]
    exact (g.turn_mul F hs hf).w

public theorem rotateAPI [MulAPI] : RotateAPI where
  rotateLaw F := F.rotate_spec ⟨_, arrow_law F⟩

end OAI.NumberTheory.BSD.Mixed.Bank
