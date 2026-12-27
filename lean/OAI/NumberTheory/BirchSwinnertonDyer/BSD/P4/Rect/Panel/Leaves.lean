module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Panel.Roll


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rect.Panel

open SharedCat
universe v
variable {C : Type*} [Category.{v} C] [Abelian C]
variable (P : Panel C) {a b : ℝ} {I : Slab}

abbrev ip := P.post IP.const
abbrev pip := P.post PIP.const
abbrev inner := P.post Pro.const

abbrev E : P.ip.Roll := P.ip.finite
abbrev hat : P.inner.Roll := P.inner.full
abbrev chk : P.pip.Roll := P.pip.full

def hatLim (a) : IsLimit (P.hat.cone a) := P.inner.fullLimit _
def chkLim (a) : IsLimit (P.chk.cone a) := P.pip.fullLimit _
def eColim (a) : IsColimit (P.E.cocone a) := P.ip.finiteColimit _

/-- Prefix limit of hat taken in IP as well. -/
@[instance_reducible]
def crown (a) : P.ip.Packet a (Ind.yoneda.obj (P.hat.obj a)) :=
  (P.hat.packet a).post Ind.yoneda

def crownLimit (a) : IsLimit (P.crown a).cone :=
  isLimitOfPreserves Ind.yoneda (P.hatLim a)

lemma crown_ext {Z} {f g : Z ⟶ Ind.yoneda.obj (P.hat.obj a)}
    (w : ∀ {J : Slab} (h : a ≤ J.lo),
      f ≫ Ind.yoneda.map (P.hat.get h) = g ≫ Ind.yoneda.map (P.hat.get h)) : f = g :=
  (P.crownLimit a).hom_ext (fun _ => w le_rfl)

def toHat (a) : P.E.obj a ⟶ Ind.yoneda.obj (P.hat.obj a) :=
  (P.crown a).lift (P.crownLimit a) (P.E.packet a)

@[reassoc] lemma toHat_get (h : a ≤ I.lo) :
    P.toHat a ≫ Ind.yoneda.map (P.hat.get h) = P.E.get h :=
  (P.crown a).lift_row _ _ _

instance (a) : Mono (P.toHat a) where
  right_cancellation f g w := P.E.ext (by
    intro J h
    erw [← P.toHat_get, ← assoc, w, assoc])

lemma move_post {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive] (i j) :
    (P.post F).move i j = F.map (P.move i j) :=
  (F.map_comp ..).symm

@[reassoc] lemma put_toHat (a i) :
    P.E.put a i ≫ P.toHat a = Ind.yoneda.map (P.hat.put a i) :=
  P.crown_ext (by
    intro J h
    erw [assoc, toHat_get, P.E.put_get, ← Ind.yoneda.map_comp, P.hat.put_get]
    exact P.inner.move_post Ind.yoneda _ _)

/-- Jump formula at an arbitrary slab. -/
@[reassoc] lemma Roll.jump_eval (R : P.Roll) (a) (h : b ≤ I.lo) :
    R.jump a b ≫ R.get h =
      R.get (I := I.right a) (le_max_right ..) ≫ P.pad (I.le_right _) :=
  R.read_jump ..

@[reassoc] lemma jump_toHat (a b) :
    P.E.jump a b ≫ P.toHat b = P.toHat a ≫ Ind.yoneda.map (P.hat.jump a b) :=
  P.crown_ext (by
    intro J h
    erw [assoc, toHat_get, assoc, ← Ind.yoneda.map_comp, Roll.jump_eval,
      Roll.jump_eval, Ind.yoneda.map_comp, P.toHat_get_assoc]
    rfl)

def hatChk (a) : PIP.ofPro.obj (P.hat.obj a) ⟶ P.chk.obj a :=
  (P.chk.packet a).lift (P.chkLim a) ((P.hat.packet a).post PIP.ofPro)

@[reassoc] lemma hatChk_get (h : a ≤ I.lo) :
    P.hatChk a ≫ P.chk.get h = PIP.ofPro.map (P.hat.get h) :=
  (P.chk.packet a).lift_row _ _ _

section
variable {D : Type*} [Category D] [Abelian D] (F : C ⥤ D) [F.Additive]
  (R : P.Roll) (S : (P.post F).Roll)
  (u : ∀ a, F.obj (R.obj a) ⟶ S.obj a)
  (get : ∀ {a} {I : Slab} (h : a ≤ I.lo), u a ≫ S.get h = F.map (R.get h))
include get

lemma post_put (a i) :
    F.map (R.put a i) ≫ u a = S.put a i :=
  S.ext (by
    intro J h
    rw [assoc, get, ← F.map_comp, R.put_get, S.put_get, move_post])

lemma post_jump (a b) :
    F.map (R.jump a b) ≫ u b = u a ≫ S.jump a b :=
  S.ext (by
    intro J h
    rw [assoc, get, ← F.map_comp, R.jump_eval P, F.map_comp,
      assoc, S.jump_eval (P.post F), reassoc_of% get (le_max_right ..)]
    rfl)

end

@[reassoc] lemma put_hatChk (a i) :
    PIP.ofPro.map (P.hat.put a i) ≫ P.hatChk a = P.chk.put a i :=
  P.inner.post_put PIP.ofPro P.hat P.chk P.hatChk P.hatChk_get a i

@[reassoc] lemma jump_hatChk (a b) :
    PIP.ofPro.map (P.hat.jump a b) ≫ P.hatChk b = P.hatChk a ≫ P.chk.jump a b :=
  P.inner.post_jump PIP.ofPro P.hat P.chk P.hatChk P.hatChk_get a b

abbrev V (a) := Pro.const.obj (P.E.obj a)

abbrev vGet (h : a ≤ I.lo) : P.V a ⟶ PIP.const.obj (P.K I) := Pro.const.map (P.E.get h)
abbrev vJump (a b) : P.V a ⟶ P.V b := Pro.const.map (P.E.jump a b)
abbrev vPut (a i) : PIP.const.obj (P.K i) ⟶ P.V a := Pro.const.map (P.E.put a i)

def reduce (a) : P.V a ⟶ P.chk.obj a := Pro.const.map (P.toHat a) ≫ P.hatChk a

@[reassoc] lemma reduce_get (h : a ≤ I.lo) :
    P.reduce a ≫ P.chk.get h = P.vGet h := by
  refine (assoc (Pro.const.map (P.toHat a)) (P.hatChk a) (P.chk.get h)).trans ?_
  refine (congrArg (fun x => Pro.const.map (P.toHat a) ≫ x) (P.hatChk_get h)).trans ?_
  exact (Pro.const.map_comp ..).symm.trans (congrArg Pro.const.map (P.toHat_get h))

@[reassoc] lemma put_reduce (a i) :
    P.vPut a i ≫ P.reduce a = P.chk.put a i :=
  P.ip.post_put Pro.const P.E P.chk P.reduce P.reduce_get a i

@[reassoc] lemma jump_reduce (a b) :
    P.vJump a b ≫ P.reduce b = P.reduce a ≫ P.chk.jump a b :=
  P.ip.post_jump Pro.const P.E P.chk P.reduce P.reduce_get a b

lemma epi_to_limit
    {J : Type*} [Category J] [EssentiallySmall.{v} J] [IsCofiltered J]
    {D : J ⥤ Pro C} {c : Cone D} (hc : IsLimit c)
    {X} (f : X ⟶ c.pt) (h : ∀ j, Epi (f ≫ c.π.app j)) : Epi f := by
  refine epi_of_cancel_zero _ (fun {Z} g eq => (Pro.presentationIsLimit Z).hom_ext (fun i => ?_))
  let u := Pro.presentationπ Z i
  obtain ⟨j,m,w⟩ := Pro.stage hc (g ≫ u)
  have mz : m = 0 := by
    erw [← cancel_epi (f ≫ c.π.app j),assoc,w,← assoc,eq,zero_comp,comp_zero]
  erw [zero_comp]
  exact w.symm.trans (by erw [mz,comp_zero])

instance (a) : Epi (P.reduce a) := by
  refine epi_to_limit (P.chkLim a) _ (fun i => ?_)
  change Epi (P.reduce a ≫ P.chk.tip a i.unop)
  exact epi_of_epi_fac ((P.put_reduce_assoc a ⟨a,i.unop⟩ (P.chk.tip a i.unop)).trans
    (P.chk.put_get_id _))

instance (a) : Epi (P.hatChk a) :=
  epi_of_epi_fac (show Pro.const.map (P.toHat a) ≫ P.hatChk a = P.reduce a from rfl)

/-- A germ can be transported by jump. -/
@[reassoc] lemma jump_null {Z} (z : Z ⟶ P.V a) (w : z ≫ P.reduce a = 0) (b) :
    (z ≫ P.vJump a b) ≫ P.reduce b = 0 := by
  rw [assoc, jump_reduce, ← assoc, w, zero_comp]

@[reassoc] lemma get_null {Z} (z : Z ⟶ P.V a) (w : z ≫ P.reduce a = 0) (h : a ≤ I.lo) :
    z ≫ P.vGet h = 0 := by
  rw [← P.reduce_get, ← assoc, w, zero_comp]

/-- Uniqueness of germ at earlier stage from a later one. -/
lemma eq_of_jump {Z} (z y : Z ⟶ P.V a)
    (r : z ≫ P.reduce a = y ≫ P.reduce a)
    {b} (ab : a ≤ b)
    (j : z ≫ P.vJump a b = y ≫ P.vJump a b) :
    z = y := by
  let s := (P.E.split ab).image Pro.const
  refine s.hom_ext ?_ j
  change z ≫ P.vGet (I := ⟨a,b⟩) le_rfl = y ≫ P.vGet le_rfl
  rw [← P.reduce_get, ← assoc, r, assoc]

@[reassoc] lemma vJump_self (a) : P.vJump a a = 𝟙 _ := by
  simp [vJump,P.E.jump_self]

@[reassoc] lemma vJump_toss (a) {b c} (bc : b ≤ c) :
    P.vJump a b ≫ P.vJump b c = P.vJump a c :=
  (Pro.const.map_comp ..).symm.trans (congrArg Pro.const.map (P.E.jump_toss a bc))

@[reassoc] lemma null_chain {Z} (z : Z ⟶ P.V a) (w : z ≫ P.reduce a = 0) (b c) :
    (z ≫ P.vJump a b) ≫ P.vJump b c = z ≫ P.vJump a c := by
  refine P.eq_of_jump _ _ ((P.jump_null _ (P.jump_null _ w b) c).trans (P.jump_null _ w c).symm)
    (le_max_right b c) ?_
  rw [assoc,P.vJump_toss _ (le_max_right b c), assoc,P.vJump_toss _ (le_max_left b c),
    assoc,P.vJump_toss _ (le_max_right b c)]

@[instance_reducible]
def Germ : PIP C := kernel (P.reduce 0)

def inc (a) : P.Germ ⟶ P.V a := kernel.ι _ ≫ P.vJump 0 a

@[reassoc] lemma inc_jump (a b) :
    P.inc a ≫ P.vJump a b = P.inc b :=
  P.null_chain _ (kernel.condition _) _ _

@[reassoc] lemma inc_reduce (a) :
    P.inc a ≫ P.reduce a = 0 :=
  P.jump_null _ (kernel.condition _) _

@[reassoc] lemma inc_get (h : a ≤ I.lo) : P.inc a ≫ P.vGet h = 0 :=
  P.get_null _ (P.inc_reduce a) h

instance (a) : Mono (P.inc a) := by
  have e : P.inc 0 = kernel.ι _ := by
    erw [inc,P.vJump_self,comp_id]
  exact mono_of_mono_fac ((P.inc_jump a 0).trans e)

def lift {Z} (z : Z ⟶ P.V a) (w : z ≫ P.reduce a = 0) : Z ⟶ P.Germ :=
  kernel.lift _ _ (P.jump_null z w 0)

@[reassoc] lemma lift_inc {Z} (z : Z ⟶ P.V a) (w : z ≫ P.reduce a = 0) :
    P.lift z w ≫ P.inc a = z := by
  rw [lift,inc,kernel.lift_ι_assoc,P.null_chain z w,P.vJump_self,comp_id]

def incIsKernel (a) : IsLimit (KernelFork.ofι (P.inc a) (P.inc_reduce a)) :=
  KernelFork.IsLimit.ofι _ _ P.lift P.lift_inc (by
    intro _ g e m h; rw [← cancel_mono (P.inc a),h,P.lift_inc])

@[instance_reducible]
def germShort (a : ℝ) : ShortComplex (PIP C) :=
  ShortComplex.mk _ _ (P.inc_reduce a)

lemma germSES (a) : (P.germShort a).ShortExact where
  exact := (P.germShort a).exact_of_f_is_kernel (P.incIsKernel a)
  mono_f := inferInstanceAs (Mono (P.inc a))
  epi_g := inferInstanceAs (Epi (P.reduce a))

/-- Recognition of germs. -/
lemma reduce_zero_iff {Z} (z : Z ⟶ P.V a) :
    z ≫ P.reduce a = 0 ↔ ∀ {I : Slab} (h : a ≤ I.lo), z ≫ P.vGet h = 0 := by
  refine ⟨fun h => P.get_null z h, fun e => P.chk.ext ?_⟩
  intro J h
  rw [assoc,P.reduce_get,e,zero_comp]

end BSD.P4.Rect.Panel

end OAI.NumberTheory.BirchSwinnertonDyer
