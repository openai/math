module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailCoherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TxnNil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TransRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.OpWeft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Folio

/-! ## Duet -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Score

lemma plays (A : Score h) {x y} (a : Gate (h.wx u).b ↥s)
    {ps} (e : ps = a.cuts (h.wx u).dial) (hp : h.CutsOK ps)
    (sx : Still x) (sy : Still y) {f : ∀ i, WOp (x i) (y i)}
    (hf : (h.wx u).station.Works a 0 f)
    (mf : FixedMat f) :
    Theta.Plays (h.tm u) (A.theta u x ps) (A.theta u y ps)
      0 ((h.wx u).station.eval ps 0 f) :=
  ⟨by simp, A.theta_eval a hf.wf e hp sx sy (e ▸ hf.has) hf.single mf _⟩

end Score

structure Extra (h : C.Covers G s) {I : Type} (u : I → ℝ)
    (w : I × Cab k → Wrd ↥s) (n : NT u s) where
  tok : h.Token u w [] n
  obj : (h.wx u).vp
  rep : RepAt ((h.wx u).station.X w) (h.tm u n) obj

abbrev Token.extra {w n} (x : h.Token u w [] n) : h.Extra u w n :=
  ⟨x,x.obj,x.rep⟩

variable {hz : C.Covers G z} {d : SplitZone s t z}

structure Duet (hz : C.Covers G z) (d : SplitZone s t z) where
  S : Score hz

variable (hz d)

abbrev fuseWord (u : I → ℝ) := (hz.limbL d u).joinWord (hz.limbR d u)

abbrev fuseCuts (ps : List (Cut ((hz.left d).wx u).T)) :=
  ps.map (hz.limbL d u).step.tm.cut

abbrev productD (u : I → ℝ) := hz.zone.zoneTensor d (mag u k)

open WX.Limb

abbrev FuseTray (a : ((hz.left d).wx u).Tray) (b : ((hz.right d).wx u).Tray) (c : (hz.wx u).Tray) :=
  QWeft (hz.limbL d u) (hz.limbR d u) (.clear _) a b c

variable {a b ps n m} (x : (hz.left d).Token u a ps n) (y : (hz.right d).Extra u b m)

abbrev cloth (x : (hz.left d).Token u a ps n) (y : (hz.right d).Extra u b m) :
    hz.FuseTray d ⟨a,ps⟩ ⟨b,[]⟩ ⟨hz.fuseWord d u a b,hz.fuseCuts d ps⟩ :=
  let p := Weft.pure (hz.apart d u) x.valid y.tok.valid
  ⟨p,x.blank,y.tok.blank,((hz.wx u).loose_ord _).blankG p.final (x.forest.step _),by simp [fuseCuts]⟩

abbrev clothRep {c} (p : hz.FuseTray d ⟨a,ps⟩ ⟨b,[]⟩ c) :=
  x.rep.viaStack p.stack y.rep

abbrev cling {a' qs l} {x : (hz.left d).Token u a ps n} {x' : (hz.left d).Token u a' qs l}
    (y : (hz.right d).Extra u b m) (f : x.obj ⟶ x'.obj) :=
  (hz.productD d u).map f (𝟙 y.obj)

variable {hz d}

namespace Duet

variable (D : Duet hz d)

def scan {c} (p : hz.FuseTray d ⟨a,ps⟩ ⟨b,[]⟩ c) :=
  (D.S.theta u c.w c.ps).actAt (hz.join_tm d n m).symm (hz.clothRep d x y p)

end Duet

end BSD.P4.Context.Covers
end

/-! ## Backdrop -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD

open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat

universe h

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {I' : Type*} [Finite I'] [LinearOrder I']
  {T' : Type*} [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
variable {J' : Type*} [Finite J'] [LinearOrder J']
  {U' : Type*} [AddCommGroup U'] [Preorder U'] [IsOrderedAddMonoid U']
variable {K' : Type*} [Finite K'] [LinearOrder K']
  {V' : Type*} [AddCommGroup V'] [Preorder V'] [IsOrderedAddMonoid V']

variable {τ : TMap₂ T U V} {σ : TMap₂ T' U' V'}
variable {α : TMap T T'} {β : TMap U U'} {γ : TMap V V'}
variable {x : T} {y : U} {z : V} {x' : T'} {y' : U'} {z' : V'}
variable {P Q R : Type*} [Category.{h} P] [Preadditive P]
  [Category.{h} Q] [Preadditive Q]
  [Category.{h} R] [Preadditive R]
variable {P' Q' R' : Type*} [Category.{h} P'] [Preadditive P']
  [Category.{h} Q'] [Preadditive Q']
  [Category.{h} R'] [Preadditive R']

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'} [i.Additive] [j.Additive] [k.Additive]
variable {sq : μ.Compare ν i j k}
variable {X : Sh I T (Obj P)}
variable {Y : Sh J U (Obj Q)}
variable {Z : Sh K V (Obj R)}
variable {X' : Sh I' T' (Obj P')}
variable {Y' : Sh J' U' (Obj Q')}
variable {Z' : Sh K' V' (Obj R')}

variable {S : Stack μ.day τ X Y Z} {S' : Stack ν.day σ X' Y' Z'}
variable {p : Txn (Obj.change i) α X X'} {q : Txn (Obj.change j) β Y Y'}
  {w : Txn (Obj.change k) γ Z Z'}

namespace P2.Stack
private lemma TransAt.change (h : S.TransAt S' p q w sq.day x y)
    {p' q' w'} (ep : p = p') (eq : q = q') (ew : w = w') :
    S.TransAt S' p' q' w' sq.day x y :=
  ep ▸ eq ▸ ew ▸ h

private lemma TransAt.rep_via
    (h : S.TransAt S' p q w sq.day x y)
    {a b a' b'} (r : RepAt X x a) (s : RepAt Y y b)
    (r' : RepAt X' x' a') (s' : RepAt Y' y' b')
    (hx : α x = x') (hy : β y = y') (hz : γ (τ x y) = σ x' y') :
    ν.map (p.repIsoTo hx r r').hom (q.repIsoTo hy s s').hom =
      (sq.app _ _).hom ≫ (w.repIsoTo hz (r.viaStack S s) (r'.viaStack S' s')).hom := by
  have e := h.repMap r s (r.viaStack S s) r' s' (r'.viaStack S' s') hx.le hy.le hz.le le_rfl le_rfl
  simp only [repMap_self,RepBy.repIso_viaStack,Iso.refl_hom,Category.comp_id,
    CategoryTheory.Functor.map_id,Category.id_comp] at e
  exact e

end P2.Stack

namespace P2.Txn
lemma repIsoTo_via_move (ex : α x = x') {a} (r : RepAt X x a) :
    (p.repIsoTo ex r (ex ▸ r.viaTxn p)).hom = 𝟙 _ := by
  subst x'
  rw [repIsoTo_rfl,repIso_viaTxn]
  rfl

end P2.Txn
end BSD

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

abbrev Extra.pull {b m} (y : h.Extra u b m) (r : J → I) (hr : Lin v (u ∘ r)) :
    h.Extra v (b ∘ row r) (reindexNT _ r hr m) where
  tok := y.tok.pull r hr
  obj := ((h.step r hr).pullG (.clear _)).obj y.obj
  rep := h.step_tm r hr m ▸ y.rep.viaTxn
    ((h.step r hr).txnToG (.clear _) y.tok.valid (h.step_word r hr b))

namespace Duet

variable {hz : C.Covers G z} {d : SplitZone s t z} (D : Duet hz d)
variable {a b n m}

variable (x : (hz.left d).Token u a [] n)
variable (y : (hz.right d).Extra u b m)
variable (r : J → I) (hr : Lin v (u ∘ r))

abbrev glint :=
  (hz.productD d v).map (x.cmp r hr).hom (𝟙 (y.pull r hr).obj)

private lemma curtain : StepStitch (hz := hz.zone) (rowLin k r hr)
    (hz.cloth d x y) (hz.cloth d (x.pull r hr) (y.pull r hr)) where
  left := ⟨(hz.left d).step_word r hr _, List.Perm.refl _⟩
  right := ⟨(hz.right d).step_word r hr _, List.Perm.refl _⟩
  total := ⟨hz.step_word r hr _, List.Perm.refl _⟩
  pair _ _ _ _ _ ea eb := heq_of_eq (congrArg₂ Prod.mk (eq_of_heq ea) (eq_of_heq eb))

lemma scan_glint :
    (hz.pulse v D.S.d).Equivar (glint (hz := hz) (d := d) x y r hr)
      ((stitch D.S.d hz r hr).edge (D.scan x y (hz.cloth d x y)))
      (D.scan (x.pull r hr) (y.pull r hr) (hz.cloth d (x.pull r hr) (y.pull r hr))) := by
  have w := curtain (hz := hz) (d := d) x y r hr
  have e := ((w.integral _ _).change (WX.Step.slotTxn_nil ..) (WX.Step.slotTxn_nil ..)
      (WX.Step.slotTxn_nil ..)).rep_via x.rep y.rep (x.pull r hr).rep (y.pull r hr).rep
    ((hz.left d).step_tm r hr _) ((hz.right d).step_tm r hr _)
    ((d.step_tm hz.zone (rowLin k r hr) _ _).trans (congrArg₂ (hz.join d v)
      ((hz.left d).step_tm r hr _) ((hz.right d).step_tm r hr _)))
  have e := (congrArg₂ (hz.productD d v).map (Eq.refl (x.cmp r hr).hom)
    (Txn.repIsoTo_via_move _ _).symm).trans (e.trans (Category.id_comp _))
  -- avoid rewrite
  refine (congrArg (fun f => (hz.pulse v D.S.d).Equivar f _ _) e).mpr ?_
  exact (D.S.theta_step_model r hr (hz.cloth d x y).final
    (hz.still_join d x.still y.tok.still) w.total.w).actAt
    (hz.join_tm d n m).symm (hz.join_tm d _ _).symm
    (d.glue_reindex ..) _ _ _

end Duet

end BSD.P4.Context.Covers
end

/-! ## Cling -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Duet

variable {hz : C.Covers G z} {d : SplitZone s t z} (D : Duet hz d)
variable {a b ps n m}

open WX.Limb

lemma cuts_gate (hz : C.Covers G z) (d : SplitZone s t z)
    (k' : Gate ((hz.left d).wx u).b ↥s) :
    hz.fuseCuts d (k'.cuts ((hz.left d).wx u).dial) =
      (k'.reaxis (hz.limbL d u).e).cuts (hz.wx u).dial := by
  cases k' with
  | glob => rfl
  | arch i c =>
    exact congrArg (fun p => [p]) ((hz.limbL d u).step.tm_pinCut i _)
  | edge i j e =>
    exact congrArg (fun p => [p]) ((hz.limbL d u).step.tm_edgeCut i j e)

variable {a' qs l}
variable (x : (hz.left d).Token u a ps n)
variable (x' : (hz.left d).Token u a' qs l)
variable (y : (hz.right d).Extra u b m)

lemma cling_eq {f' g}
    (w : (hz.productD d u).day.map f' (𝟙 _) ≫
        (((hz.cloth d x' y).stack).app _ ((hz.right d).tm u m)).hom =
        (((hz.cloth d x y).stack).app _ _).hom ≫ g) :
    hz.cling d y (x.rep.send x'.rep f') =
      (hz.clothRep d x y (hz.cloth d x y)).send
        (hz.clothRep d x' y (hz.cloth d x' y)) g := by
  have e := Stack.repIso_sq _ x.rep y.rep (hz.clothRep d x y (hz.cloth d x y))
    _ x'.rep y.rep (hz.clothRep d x' y (hz.cloth d x' y)) w
  erw [RepBy.repIso_viaStack,RepBy.repIso_viaStack,Iso.refl_hom,Iso.refl_hom] at e
  exact (congrArg₂ (hz.productD d u).map rfl (y.rep.send_id.symm)).trans
    ((Category.comp_id _).symm.trans (e.trans (Category.id_comp _)))

abbrev Clings (f : x.obj ⟶ x'.obj) :=
  (hz.pulse u D.S.d).Equivar (hz.cling d y f)
    (D.scan x y (hz.cloth d x y)) (D.scan x' y (hz.cloth d x' y))

lemma inc (x' : (hz.left d).Token u a ps l) (r : n ≤ l) : D.Clings x x' y (x.inc x' r) := by
  have w := ((hz.cloth d x y).stack).naturality
    (((hz.left d).tm u).monotone r) (le_refl ((hz.right d).tm u m))
  erw [CategoryTheory.Functor.map_id] at w
  erw [Clings,Token.inc,cling_eq x x' y w]
  exact Theta.actAt_le _ _ _ _ _ ((d.stackNT u).monotone r le_rfl) _

include x in
lemma cuts : hz.CutsOK (hz.fuseCuts d ps) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact hz.cutOK_left d (x.cuts _ hq)

lemma proj (x₀ : (hz.left d).Token u a [] n) :
    D.Clings x₀ x y (x₀.proj x) := by
  have w := (hz.cloth d x y).natRel_π
    ((hz.left d).tm u n) ((hz.right d).tm u m)
  erw [Γmap_id,NatTrans.id_app] at w
  erw [← Weft.nil_stack] at w
  erw [Clings,Token.proj,cling_eq x₀ x y w]
  exact (D.S.theta_π _ (cuts x)).actAt ..

set_option maxHeartbeats 70000 in
lemma arrow (x' : (hz.left d).Token u a' ps n)
    {k' f} (p : Portable ps k' f) :
    D.Clings x x' y (x.arrow x' f) := by
  have cut : hz.fuseCuts d ps = (k'.reaxis (hz.limbL d u).e).cuts (hz.wx u).dial :=
    p.cuts ▸ cuts_gate hz d k'
  let l := hz.limbL d u
  let M := hz.limbR d u
  let g i : WOp ((hz.fuseWord d u a b) i) ((hz.fuseWord d u a' b) i) :=
    ((f i).reaxis l.e).right ((b i).reaxis M.e)
  have wg : (hz.wx u).station.Works (k'.reaxis l.e) 0 g :=
    (p.enlarge hz d.sub_left).right (M.step.valid y.tok.valid)
  have hg := wg.has
  rw [← cut] at hg
  have z0 := Weft.Matches.of_works (hz.cloth d x y).toWeft
    (hz.cloth d x' y).toWeft p.works wg (fun i => (Gate.key_reaxis ..).symm)
    (by intro i p a _; unfold g; rw [WOp.mat_right,WOp.mat_reaxis]; rfl)
  erw [← cut,← p.cuts] at z0
  have rel := (hz.cloth d x y).rel (hz.cloth d x' y) z0
    (p.cuts ▸ p.works.has) hg (M.wx.station.slotNil y.tok.valid) (by simp)
  have w := rel.comm _ _ _ _ (add_zero ((hz.left d).tm u n)).le
    (add_zero ((hz.right d).tm u m)).le
  erw [Sat.Γ_id,Sat.id_app,CategoryTheory.Functor.map_id] at w
  erw [Clings,Token.arrow,cling_eq x x' y w]
  have fixed : FixedMat g := by
    have he := (p.fixed.reaxis l.e).tensor (.id (y.tok.still.reaxis M.e))
      (x.still.reaxis l.e) (x'.still.reaxis l.e) (y.tok.still.reaxis M.e) (y.tok.still.reaxis M.e)
    intro i d e n k
    unfold g
    simp only [WOp.mat_right]
    simpa only [WOp.mat_tensor,WOp.mat_id] using he i d e n k
  exact (D.S.plays _ cut (cuts x)
    (hz.still_join d x.still y.tok.still) (hz.still_join d x'.still y.tok.still)
    wg fixed).actAt (hz.join_tm d n m).symm (hz.join_tm d n m).symm
      (hz.clothRep d x y (hz.cloth d x y)) (hz.clothRep d x' y (hz.cloth d x' y))
      (add_zero _).le (add_zero _).le

lemma clings_arc {x : (hz.left d).Token u a ps n} {x' : (hz.left d).Token u a' qs l}
    {f} (p : Arc x x' f) : D.Clings x x' y f := by
  induction p with
  | inc => exact inc ..
  | proj => exact proj ..
  | arrow _ _ pf => exact arrow _ _ _ _ pf

end Duet

end BSD.P4.Context.Covers
end

/-! ## Encore -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

variable (hz : C.Covers G z) (d : SplitZone s t z)

abbrev platenPair (u : I → ℝ) (i : I × Cab k) :
    BiAdd ((hz.left d).plate u i) ((hz.right d).plate u i) (hz.plate u i) :=
  ((hz.apart d u).cross (.clear _) i).kron.biAdd

abbrev padRight (Y : ((hz.right d).wx u).vp) : Lectern (hz.left d) u :=
  ⟨fun i => (hz.platenPair d u i).right (((hz.right d).platenPane u i).obj Y) ⋙ RawOver.forget _,
    fun _ => inferInstance⟩

abbrev padLeft (X : ((hz.left d).wx u).vp) : Lectern (hz.right d) u :=
  ⟨fun i => (hz.platenPair d u i).left (((hz.left d).platenPane u i).obj X) ⋙ RawOver.forget _,
    fun _ => inferInstance⟩

variable {hz d}
namespace Duet
variable (D : Duet hz d)
variable {a b ps n m}

abbrev loom (x : (hz.left d).Token u a ps n) (y : (hz.right d).Extra u b m) :=
  D.scan x y (hz.cloth d x y)

private abbrev reader (y : (hz.right d).Extra u b m) :
    Recital D.S.d (hz.padRight d y.obj) where
  cast x := D.loom x y
  along := D.clings_arc y

private def play : Season (hz.left d) D.S.d where
  has {I u P} R := ∃ b m, ∃ (y : (hz.right d).Extra u b m),
    (⟨P,R⟩ : Σ P : Lectern _ u, Recital _ P) = ⟨_,D.reader y⟩
  guest := by
    intro I u P R e J r
    obtain ⟨b,m,y,e⟩ := e
    cases e
    let y' := y.pull r (.refl _)
    exact ⟨D.reader y',⟨_,_,y',rfl⟩,fun x => D.scan_glint x y r (.refl _)⟩

lemma left (x : (hz.left d).Token u a [] n) (y : (hz.right d).Extra u b m) :
    D.loom x y =
      x.folio.run (hz.padRight d y.obj) (D.loom ((hz.left d).heart u) y) :=
  D.play.read (D.reader y) ⟨_,_,y,rfl⟩ x

abbrev look (x : (hz.left d).Token u a [] n) (y : (hz.right d).Token u b [] m) :=
  D.loom x y.extra

end Duet

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
