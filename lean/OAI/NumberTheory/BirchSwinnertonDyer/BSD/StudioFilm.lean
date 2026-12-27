module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap.Aligned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Title
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.LegScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered

/-!
# Cabin window to studio

Film giving the chart comparison on scalar integral boxes,
base-changed to actual coefficients. The corridor is:
coefficient window ← family-frame → single frame → studio.
Built from comparisons on section matrices. Used for decoding
actual slots, with all maps read in the same cabin.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Cabin
open SharedCat P2 P4 Log

variable {C : Context} (b : Cabin C) (M : ModuleCat.{0} ℤ)

abbrev WXMat := b.W.XG (.clear _) (fun _ => 1)

def inject : TMap b.T b.W.T :=
  (Twist.constMap b.W.b.u).trans (LegTwist.slice 0)

abbrev rays := (atlas Pole).rays b.I Seam

lemma aligned : b.inject.Aligned b.rays b.W.rays := by
  refine ⟨Ctrl.constOrderHom b.W.b.u, fun x => ⟨x (), fun i => ?_⟩, ?_⟩
  · cases i; exact le_rfl
  · exact fun i e w => congrArg LegTwist.plain
      (Twist.const_unary b.W.b.u i ((atlas Pole).ray e w))

abbrev PProj := RawOver (C.R.palette b.phys.s)

abbrev testVP : b.W.vp ⥤ b.PProj := VP.evalOver ()
local instance : b.testVP.Additive := inferInstanceAs
  (VP.evalOver (L := C.R.W.plotA) (b := b.W.b)
    (S := fun _ => C.R.palette b.phys.s) ()).Additive

abbrev test := Obj.change b.testVP

/-- Evaluation from window coefficients. -/
abbrev audition : Obj b.W.vp ⥤ C.R.sat.RAb :=
  b.test ⋙ C.R.sample M b.phys.s

lemma rawFilm_sheaf :
    b.rays.IsSheaf ((Sh.push (b.audition M)).obj (b.inject.functor ⋙ b.WXMat)) :=
  (b.aligned.sheaf (b.W.isPMatG _ (ModelPlan.Valid.one b.W.b b.W.allows)).toIsSheaf).push
    (b.audition M)

abbrev plainT (d : b.T) := Twist.constMap b.W.b.u d
abbrev ScalarPage : b.T ⥤ Obj b.W.vp :=
  (Twist.constMap b.W.b.u).functor ⋙ Γ b.W.scalarMat
abbrev WindowPage := b.inject.functor ⋙ Γ b.WXMat
abbrev StudioPage := Γ (C.R.frame.mat b.phys)

/-- From scalar sections to the window. -/
def scalarIso : b.ScalarPage ≅ b.WindowPage :=
  NatIso.ofComponents (fun d => b.W.scalar.app (b.plainT d))
    (fun f => b.W.scalar.naturality ((Twist.constMap _).monotone f.le))

abbrev evalTxn :
    Txn b.test (Twist.evalMap b.W.b.u ()) b.W.scalarMat (C.R.frame.mat b.phys) :=
  C.R.frame.eval b.W.b (fun _ => b.phys) ()

/-- From family to single block. -/
def inBlock : b.ScalarPage ⋙ b.test ≅ b.StudioPage :=
  NatIso.ofComponents (fun d => b.evalTxn.app (b.plainT d))
    (fun f => b.evalTxn.naturality ((Twist.constMap _).monotone f.le))

def passage : b.WindowPage ⋙ b.test ≅ b.StudioPage :=
  Functor.isoWhiskerRight b.scalarIso.symm b.test ≪≫ b.inBlock

def develop : b.WindowPage ⋙ b.audition M ≅ Γ (b.studio M) :=
  (Functor.isoWhiskerRight b.passage (C.R.sample M b.phys.s)).trans
    (C.R.studioTxn M b.phys).iso

def film : Film b.inject (b.audition M) b.WXMat (b.studio M) :=
  Film.develop (b.rawFilm_sheaf M) (C.R.studio_isSheaf M b.phys) (b.develop M)

section
variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
variable {R : A ⥤ B} {S T : B ⥤ D} {X : A} {Y : B} {U V : D}

private lemma passage_aux (p : R.obj X ≅ Y) (η : S ⟶ T) (i : S.obj Y ⟶ U) (j : T.obj Y ⟶ V)
    (k : U ⟶ V) (h : η.app Y ≫ j = i ≫ k) :
    η.app (R.obj X) ≫ T.map p.hom ≫ j = (S.map p.hom ≫ i) ≫ k := by
  rw [← NatTrans.naturality_assoc,h,Category.assoc]

end

lemma film_plain : (b.film M).plain = b.develop M :=
  Film.plain_develop ..

lemma plain_app (d : b.T) :
    (b.film M).plain.hom.app d =
    (C.R.sample M b.phys.s).map (b.passage.hom.app d) ≫
      ((C.R.studioTxn M b.phys).app d).hom := by
  rw [film_plain]
  rfl

variable {M} {N : ModuleCat.{0} ℤ}

abbrev auditionMap (f : M ⟶ N) : b.audition M ⟶ b.audition N :=
  Functor.whiskerLeft b.test (C.R.sampleMap b.phys.s f)

lemma film_comm (f : M ⟶ N) : (b.film M).Comm (b.film N) (b.auditionMap f) (C.R.studioMap b.phys f) := by
  apply Film.comm_of_plain _ _ (C.R.studio_isSheaf M b.phys) (C.R.studio_isSheaf N b.phys)
  intro d
  rw [plain_app,plain_app]
  exact passage_aux (b.passage.app d) _ _ _ _ (C.R.studioMap_txn ..)

/-! ### Captions -/

variable (M)

abbrev frameOf (x : Folio b.T) : b.W.Box :=
  ⟨⟨fun _ => 1,(x.image b.inject).ps⟩, (x.image b.inject).d⟩

lemma addr_frameOf (x : Folio b.T) :
    (b.frameOf x).addr () = b.title x := by
  apply TCell.ext
  · rfl
  · change (↑((x.ps.map b.inject.cut).map (b.W.stamp ()).cut) : Multiset (Cut (TT ℝ))) = _
    rw [List.map_map]
    rfl
  · rfl

lemma refines_frameOf {x y : Folio b.T} :
    (b.frameOf x).Refines (b.frameOf y) ↔ x ≤ y := by
  rw [← b.title_refines,← b.addr_frameOf,← b.addr_frameOf]
  exact ⟨fun h => h.addr (),.of_addr (inferInstanceAs (Subsingleton Unit))⟩

variable {b} {x y : Folio b.T} {D E : Dress C}

lemma Caption.sees (c : b.Caption x D) : (b.frameOf x).Sees () D :=
  c.valid.sees _ ⟨inferInstanceAs (Subsingleton Unit),c.support⟩ ((b.addr_frameOf x).trans c.title)

section
universe u
variable {P : Probe.{u}} {A : Type*} [Category.{u} A] [Preadditive A]
variable {F G : A ⥤ P.RAb} [F.Additive] [G.Additive]
  {X Y : Obj A} {x₀ y₀ : A} (p : RepBy X x₀) (q : RepBy Y y₀)

def replay (F : A ⥤ P.RAb) [F.Additive] (p : RepBy X x₀) :
    (P.apply F).obj X ≅ F.obj x₀ :=
  (P.apply F).mapIso p.iso ≪≫ (P.applyReps F).app x₀

lemma replay_rel (f : X ⟶ Y) (a : x₀ ⟶ y₀) (h : p.Rel q f a) :
    (P.apply F).map f ≫ (replay F q).hom =
      (replay F p).hom ≫ F.map a := by
  simp only [replay, Iso.trans_hom,Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc,h.hom,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg _ ((P.applyReps F).hom.naturality a)

lemma replay_nat (a : F ⟶ G) :
    (P.applyMap a).app X ≫ (replay G p).hom =
      (replay F p).hom ≫ a.app x₀ := by
  simp only [replay, Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom]
  rw [← NatTrans.naturality_assoc,P.applyMap_reps,Category.assoc]

variable {I J : Type*} [Category.{u} I] [Preadditive I]
  [Category.{u} J] [Preadditive J]
variable (S : I ⥤ J) (T : J ⥤ A) [S.Additive] [T.Additive]
variable (F) {i j : Obj I} (r : RepBy ((Obj.change (S ⋙ T)).obj i) x₀)
  (s : RepBy ((Obj.change (S ⋙ T)).obj j) y₀)

def echo : (Obj.change S ⋙ P.apply (T ⋙ F)).obj i ≅ F.obj x₀ :=
  replay F r

lemma echo_rel (f : i ⟶ j) (a : x₀ ⟶ y₀) (h : r.Rel s ((Obj.change _).map f) a) :
    (Obj.change S ⋙ P.apply (T ⋙ F)).map f ≫ (echo F S T s).hom =
      (echo F S T r).hom ≫ F.map a :=
  replay_rel (F := F) _ _ _ _ h

variable {F}

lemma echo_nat (a : F ⟶ G) :
    (Functor.whiskerLeft (Obj.change S) (P.applyMap (Functor.whiskerLeft T a))).app i ≫
      (echo G S T r).hom = (echo F S T r).hom ≫ a.app x₀ :=
  replay_nat _ _

end

namespace Caption
variable (c : b.Caption x D) (e : b.Caption y E)

def voice : (b.audition M).obj (b.frameOf x).sec ≅ (C.R.eval.obj M).obj D.raw :=
  echo (C.R.eval.obj M) b.testVP (RawOver.forget _) c.sees.see

lemma voice_rel (f : (b.frameOf x).sec ⟶ (b.frameOf y).sec)
    (a : D.raw ⟶ E.raw) (h : c.sees.send e.sees f = a) :
    (b.audition M).map f ≫ (e.voice M).hom = (c.voice M).hom ≫ (C.R.eval.obj M).map a :=
  echo_rel (C.R.eval.obj M) b.testVP (RawOver.forget _) _ _ _ _ ((c.sees.send_eq _).mp h)

lemma voice_nat (a : M ⟶ N) :
    (b.auditionMap a).app (b.frameOf x).sec ≫ (c.voice N).hom =
    (c.voice M).hom ≫ (C.R.eval.map a).app D.raw :=
  echo_nat b.testVP (RawOver.forget _) c.sees.see (C.R.eval.map a)

/-- Actual readout. -/
def printIso : x.val (b.studio M) ≅ (C.R.eval.obj M).obj D.raw :=
  ((b.film M).val x).symm ≪≫ c.voice M

private lemma across {A : Type*} [Category* A] {B B' C C' H H' : A}
    {f : B ⟶ B'} {g : C ⟶ C'} {h : H ⟶ H'}
    (r : H ≅ B) (r' : H' ≅ B') (s : H ≅ C) (s' : H' ≅ C')
    (p : h ≫ r'.hom = r.hom ≫ f) (q : h ≫ s'.hom = s.hom ≫ g) :
    f ≫ (r'.symm ≪≫ s').hom = (r.symm ≪≫ s).hom ≫ g := by
  rw [← cancel_epi r.hom, ← Category.assoc, ← p]
  simp [q]

lemma print_nat (a : M ⟶ N) :
    x.map (C.R.studioMap b.phys a) ≫ (c.printIso N).hom =
    (c.printIso M).hom ≫ (C.R.eval.map a).app D.raw :=
  across _ _ _ _ ((b.film_comm a).val x) (c.voice_nat M a)

end Caption

end BSD.P3.Raw.Cabin

/-! ### Restrictions: also handle clearing denominators in the target -/

namespace BSD.P2
open SharedCat

variable {I T U C D : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [Category* C] [Abelian C] [Category* D] [Abelian D]

namespace Folio
variable {X : Sh I T C} {x y : Folio T}
  (h : QSlot.Step X x.d x.ps y.d y.ps)

lemma fac_step :
    x.drop X ≫ h.hom = X.map (homOfLE h.le) ≫ y.drop X :=
  h.π_hom.trans ((QSlot.π X y.ps).naturality _).symm

include h in
lemma sends_step : Sends X x y := ⟨_,_, fac_step h⟩

lemma res_step [Finite I] (k : Sends X x y) :
    k.res = (sections ..).map h.hom := k.res_eq _ (fac_step h)

end Folio

namespace Film
open Folio

variable {τ : TMap T U} {F : C ⥤ D} [PreservesFiniteColimits F]
  {X : Sh I U C} {Y : Sh I T D} (P : Film τ F X Y)

include P

lemma killed {ps : List (Cut T)} {p : Cut T}
    (h : QSlot.Killed (QSlot X (ps.map τ.cut)) (τ.cut p)) :
    QSlot.Killed (QSlot Y ps) p :=
  ((h.reindex τ).map (slide I F)).of_iso (P.slotIso ps)

variable [PreservesFiniteLimits F] [Finite I]
variable {x y z : Folio T}

/-- Transport an arbitrary window map. -/
def lift (f : (x.image τ).val X ⟶ (y.image τ).val X) : x.val Y ⟶ y.val Y :=
  (P.val x).inv ≫ F.map f ≫ (P.val y).hom

lemma lift_comp (f : (x.image τ).val X ⟶ (y.image τ).val X)
    (g : (y.image τ).val X ⟶ (z.image τ).val X) :
    P.lift f ≫ P.lift g = P.lift (f ≫ g) := by
  simp [lift]

lemma lift_res (h : Sends X (x.image τ) (y.image τ)) (k : Sends Y x y) :
    P.lift h.res = k.res := by
  rw [lift,P.res h k,Iso.inv_hom_id_assoc]

end Film
end BSD.P2

namespace BSD.P3.Raw.Cabin
open SharedCat P2 P4

variable {C : Context} {b : Cabin C} (M : ModuleCat.{0} ℤ)
variable {x y z : Folio b.T} {D E : Dress C}

lemma inject_le (b : Cabin C) (d e) : b.inject d ≤ b.inject e ↔ d ≤ e :=
  ⟨fun h => (Twist.evalMap b.W.b.u ()).monotone h.1,fun e => b.inject.monotone e⟩

abbrev folioSends (h : (b.frameOf x).Sends (b.frameOf y)) :
    Folio.Sends b.WXMat (x.image b.inject) (y.image b.inject) :=
  Folio.sends_step h.step

lemma folio_res (h : (b.frameOf x).Sends (b.frameOf y)) :
    (folioSends h).res = h.hom :=
  Folio.res_step h.step _

lemma sends (h : (b.frameOf x).Sends (b.frameOf y)) :
    Folio.Sends (b.studio M) x y :=
  (b.film M).sends (folioSends h) ((b.inject_le ..).mp h.d)

variable (b) in
abbrev play (f : (b.frameOf x).sec ⟶ (b.frameOf y).sec) :
    x.val (b.studio M) ⟶ y.val (b.studio M) :=
  (b.film M).lift f

lemma play_comp (f : (b.frameOf x).sec ⟶ (b.frameOf y).sec)
    (g : (b.frameOf y).sec ⟶ (b.frameOf z).sec) :
    b.play M f ≫ b.play M g = b.play M (f ≫ g) :=
  (b.film M).lift_comp ..

lemma play_res (h : (b.frameOf x).Sends (b.frameOf y)) :
    b.play M h.hom = (sends M h).res :=
  (congrArg _ (folio_res h).symm).trans ((b.film M).lift_res ..)

namespace Caption

variable (c : b.Caption x D) (e : b.Caption y E)

private lemma conj {A : Type*} [Category* A] {B B' C C' H H' : A}
    {g : C ⟶ C'} {h : H ⟶ H'}
    (r : H ≅ B) (r' : H' ≅ B') (s : H ≅ C) (s' : H' ≅ C')
    (q : h ≫ s'.hom = s.hom ≫ g) :
    (r.inv ≫ h ≫ r'.hom) ≫ (r'.symm ≪≫ s').hom = (r.symm ≪≫ s).hom ≫ g := by
  simp [q]

lemma print_play (f : (b.frameOf x).sec ⟶ (b.frameOf y).sec) (a : D.raw ⟶ E.raw)
    (ha : c.sees.send e.sees f = a) :
    b.play M f ≫ (e.printIso M).hom = (c.printIso M).hom ≫ (C.R.eval.obj M).map a :=
  conj _ _ _ _ (c.voice_rel M e _ _ ha)

/-- Transport a comparison triangle with denominators cleared. -/
lemma print_triangle (f : (b.frameOf x).sec ⟶ (b.frameOf y).sec) (a : D.raw ⟶ E.raw)
    (ha : c.sees.send e.sees f = a)
    (h : (b.frameOf x).Sends (b.frameOf z)) (k : (b.frameOf y).Sends (b.frameOf z))
    (hk : f ≫ k.hom = h.hom) :
    (c.printIso M).hom ≫ (C.R.eval.obj M).map a ≫
      (e.printIso M).inv ≫ (sends M k).res = (sends M h).res := by
  rw [← Category.assoc, ← c.print_play M e f a ha,Category.assoc, Iso.hom_inv_id_assoc,
    ← play_res M k,play_comp,hk,play_res]

lemma print_sends (h : (b.frameOf x).Sends (b.frameOf y)) (a : D.raw ⟶ E.raw)
    (ha : c.sees.send e.sees h.hom = a) :
    (sends M h).res ≫ (e.printIso M).hom = (c.printIso M).hom ≫ (C.R.eval.obj M).map a := by
  rw [← play_res M h]
  exact c.print_play _ _ _ _ ha

lemma print_res (h : x ≤ y) :
    Folio.restrict (b.studio M) h ≫ (e.printIso M).hom =
      (c.printIso M).hom ≫ (C.R.eval.obj M).map (D.res E) :=
  let r := b.refines_frameOf.mpr h
  c.print_sends _ _ r.sends _ (c.sees.send_res e.sees r)

end Caption

/-- Inscription by film. -/
def printing (b : Cabin C) : b.Inscriber where
  iso c M := c.printIso M
  res c e h M := c.print_res M e h
  coeff c := fun f => c.print_nat _ f

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
