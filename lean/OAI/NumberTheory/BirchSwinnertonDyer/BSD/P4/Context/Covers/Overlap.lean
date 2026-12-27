module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Duet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.OpWeft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Emboss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WeftCoherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CarrierFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftStep

/-! ## Reweave -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Duet

variable {hz : C.Covers G z} {d : SplitZone s t z} (D : Duet hz d)
variable {a b c n m}

open WX.Limb

variable (x : (hz.left d).Token u a [] n)
variable (y : (hz.right d).Extra u b m)
variable (p : Weft (hz.limbL d u) (hz.limbR d u) a b c)

private lemma gemini {c' : (hz.wx u).Tray}
    (q : hz.FuseTray d ⟨a,[]⟩ ⟨b,[]⟩ c') {g}
    (e : (((hz.cloth d x y).stack).app
      ((hz.left d).tm u n) ((hz.right d).tm u m)).hom ≫ g =
      ((q.stack).app _ _).hom) :
    (hz.clothRep d x y (hz.cloth d x y)).send (hz.clothRep d x y q) g = 𝟙 _ := by
  have j := (x.rep.rel_viaStack ((hz.cloth d x y).stack) y.rep).comp
    ((hz.clothRep d x y (hz.cloth d x y)).rel_send (hz.clothRep d x y q) g)
  erw [e, Category.id_comp] at j
  exact j.unique (x.rep.rel_viaStack (q.stack) y.rep)

private lemma perm {a b a' b' : BSD.Shape} {p : a ≃ b} {q : a' ≃ b'}
    (i : a = a') (j : b = b') (h : HEq p q) (l : Nat.Primes) :
    HEq ((MIso.perm ℤ p.symm).val.castInt ℤ_[l])
      ((MIso.perm ℤ q.symm).val.castInt ℤ_[l]) := by
  subst a'; subst b'; rw [eq_of_heq h]

open scoped Kronecker in
set_option maxHeartbeats 200000 in
lemma reweave (hf : hz.FixedPair d p) (sc : Still c) :
    D.scan x y (hz.cloth d x y) = D.scan x y (p.nil _) := by
  let q := hz.cloth d x y
  let g i := WOp.weave (p.w i)
  have wg := (hz.wx u).station.weave q.final p.final p.w
  have wi := ((hz.left d).wx u).station.id Gate.wf_glob x.valid
  have still := hz.still_join d (u := u) x.still y.tok.still
  have fixed : FixedMat g := fun i d e l _ =>
    perm (still.shape i d e) (sc.shape i d e) (hf i d e) l
  have z := Weft.Matches.of_glob q.toWeft p wi.single wg.single (by
    intro i p' l
    rw [WOp.mat_weave,WOp.mat_id, Matrix.one_kronecker_one]
    ext m n
    change ((p.w i).mat.castInt _) ((p.w i).e m) n = _
    simp [WW.Weave.mat_apply, Matrix.one_apply]
    exact if_congr ((p.w i).e.injective.eq_iff) rfl rfl)
  have r := q.rel (p.nil _) z wi.has wg.has
    (((hz.right d).wx u).station.slotNil y.tok.valid) (by simp)
  erw [wi.has.src.eval_id] at r
  have w := (r.comm _ _ _ _ (add_zero ((hz.left d).tm u n)).le
    (add_zero ((hz.right d).tm u m)).le).symm
  erw [Sat.Γ_id,Sat.id_app,CategoryTheory.Functor.map_id,
    Sat.Γ_id,Sat.id_app,CategoryTheory.Functor.map_id,BiAdd.map_id,Category.id_comp] at w

  suffices (hz.pulse u D.S.d).Equivar (𝟙 _) (D.scan x y q) (D.scan x y (p.nil _)) by
    simpa [Bimod.Equivar,Bimod.Square] using this
  rw [← gemini x y (p.nil _) w]
  exact (D.S.plays .glob rfl hz.cutsOK_nil still sc wg fixed).actAt
    (hz.join_tm d n m).symm (hz.join_tm d n m).symm
    (hz.clothRep d x y q) (hz.clothRep d x y (p.nil _))
    (add_zero _).le (add_zero _).le

end Duet

end BSD.P4.Context.Covers
end

/-! ## Reverse -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

variable {hz : C.Covers G z} {d : SplitZone s t z}

abbrev turnback (hz : C.Covers G z) (d : SplitZone s t z) {u : I → ℝ}
    (X : ((hz.left d).wx u).vp) (Y : ((hz.right d).wx u).vp) :
    (hz.productD d.symm u).obj Y X ≅ (hz.productD d u).obj X Y :=
  VP.braid _ _ _ _

namespace Duet

variable (D : Duet hz d)
variable {a b n m}

abbrev swap : Duet hz d.symm := ⟨D.S⟩

variable (x : (hz.left d).Token u a [] n) (y : (hz.right d).Extra u b m)

lemma via {c} (p : hz.FuseTray d ⟨a,[]⟩ ⟨b,[]⟩ c) {l v Z}
    (r : RepAt (c.slot) v Z)
    (e : d.stackNT u n m = l) (e' : hz.tm u l = v)
    (w : hz.join d u ((hz.left d).tm u n) ((hz.right d).tm u m) = v) :
    (hz.pulse u D.S.d).Equivar
      ((p.stack).repIsoTo w x.rep y.rep r).hom
      (D.scan x y p) ((D.S.theta u c.w c.ps).actAt e' r) := by
  cases e; cases w
  let S := p.stack
  have eq : (S.repIso x.rep y.rep r).hom = ((hz.clothRep d x y p).cmp r).hom := by
    have h := (x.rep.rel_viaStack S y.rep).comp ((hz.clothRep d x y p).rel_cmp r)
    erw [Category.comp_id, Category.id_comp] at h
    exact (S.rel_repIso ..).unique h
  rw [Stack.repIsoTo_rfl, eq]
  exact Theta.actAt_cmp ..

variable (y : (hz.right d).Token u b [] m)

/- Proof follows the VP analogue of
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior.Match.iso_symm`. -/
set_option maxHeartbeats 60000 in
private lemma sees
    (e : hz.join d.symm u ((hz.right d).tm u m) ((hz.left d).tm u n) =
      hz.join d u ((hz.left d).tm u n) ((hz.right d).tm u m)) :
    ((hz.cloth d x y.extra).swap.stack.repIsoTo e y.rep x.rep
      (hz.clothRep d x y.extra (hz.cloth d x y.extra))).hom =
        (hz.turnback d x.obj y.obj).hom := by
  apply ((Vec.span_univ _).prod (Vec.span_univ _) (hz.productD d.symm u)).ext (Vec.span_univ _)
  rintro _ ⟨b,-,a,-,rfl⟩
  let p := hz.cloth d x y.extra
  let r := hz.clothRep d x y.extra p
  refine Eq.trans ?_ (VP.vec_braid _ _ b a).symm
  apply r.asPt_injective
  refine (y.rep.asPt_repIsoStack x.rep r p.swap.stack e b a).trans ((p.pt_swap ..).trans ?_)
  have eq := x.rep.asPt_repIsoStack y.rep r p.stack rfl a b
  erw [Stack.repIsoTo_rfl, RepBy.repIso_viaStack, Iso.refl_hom, Vec.ap_id] at eq
  exact eq.symm

lemma reverse :
    (hz.pulse u D.S.d).Equivar (hz.turnback d x.obj y.obj).hom
      (D.swap.look y x) (D.look x y) := by
  let p := hz.cloth d x y.extra
  have fixed : hz.FixedPair d.symm p.swap.toWeft := by
    intro i u v
    change HEq (Equiv.prodComm (b (i,u)).ι (a (i,u)).ι)
      (Equiv.prodComm (b (i,v)).ι (a (i,v)).ι)
    rw [x.still.shape i u v,y.still.shape i u v]
  have t := D.swap.reweave y x.extra p.swap.toWeft fixed
    (hz.still_join d x.still y.still)
  rw [look,loom,t,← sees x y (by unfold join; rw [← d.tm_flip]; rfl)]
  exact D.swap.via y x.extra p.swap (hz.clothRep d x y.extra p)
    (show d.symm.stackNT u m n = d.stackNT u n m from by rw [← d.stackNT_flip]; rfl)
    (hz.join_tm d n m).symm _

end Duet

end BSD.P4.Context.Covers
end

/-! ## Align -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Leaflet
variable {X Y X' Y' : (h.wx u).vp} {δ : Drum C.R (Cab k)}

lemma same {m hm c b c' b'} (ec : c = c') (eb : b = b') :
    (⟨m,hm,c,b⟩ : h.Leaflet X Y) = ⟨m,hm,c',b'⟩ := by
  cases ec; cases eb; rfl

abbrev read (A : h.Leaflet X Y) (a : (h.pulse u δ).Hom Y Y) :
    (h.pulse u δ).Hom X X := A.run (Lectern.solo _ _) a

lemma tail_read (A : h.Leaflet X Y) (f : Y ⟶ Y') (g : Y' ⟶ Y)
    (a : (h.pulse u δ).Hom Y' Y') :
    (A.tail f g).read a = A.read ((h.pulse u δ).pre f ((h.pulse u δ).post a g)) :=
  A.tail_run ..

lemma bridge (A : h.Leaflet X Y) (B : h.Leaflet X' Y')
    (i : X ≅ X') (j : Y ≅ Y')
    (w : A.tail j.hom j.inv = B.head i.hom i.inv)
    {a a'} (e : (h.pulse u δ).Equivar j.hom a a') :
    (h.pulse u δ).Equivar i.hom (A.read a) (B.read a') := by
  let M := h.pulse u δ
  have z : A.read (M.pre j.hom (M.post a' j.inv)) = M.pre i.hom (M.post (B.read a') i.inv) := by
    erw [← tail_read,w]
    exact B.head_run ..
  erw [← Bimod.pre_post, ← e, Bimod.post_post, j.hom_inv_id,Bimod.post_id] at z
  erw [Bimod.Equivar,Bimod.Square,z,Bimod.pre_post,Bimod.post_post,i.inv_hom_id,Bimod.post_id]

end Leaflet

variable (hz : C.Covers G z) (d : SplitZone s t z)
variable {X X' : ((hz.left d).wx u).vp} {Y Y' : ((hz.right d).wx u).vp}

abbrev prismPair (u : I → ℝ) (m : I → Log.Shape) :=
  hz.productD d (u ∘ Sigma.fst (β := fun i => m i))

abbrev attachRight (A : (hz.left d).Leaflet X X') (Y : ((hz.right d).wx u).vp) :
    hz.Leaflet ((hz.productD d u).obj X Y) ((hz.productD d u).obj X' Y) :=
  let y := ((hz.right d).prism u A.m).obj Y
  let T := hz.prismPair d u A.m
  ⟨A.m,A.size,T.map A.c (𝟙 y),T.map A.b (𝟙 y)⟩

abbrev attachLeft (X : ((hz.left d).wx u).vp) (B : (hz.right d).Leaflet Y Y') :
    hz.Leaflet ((hz.productD d u).obj X Y) ((hz.productD d u).obj X Y') :=
  let x := ((hz.left d).prism u B.m).obj X
  let T := hz.prismPair d u B.m
  ⟨B.m,B.size,T.map (𝟙 x) B.c,T.map (𝟙 x) B.b⟩

private lemma flips {P : Type*} [Category* P] {A A' B B' : P}
    {i : A ≅ A'} {j : B ≅ B'} {f : A ⟶ B} {g : A' ⟶ B'} (e : f ≫ j.hom = i.hom ≫ g) :
    i.inv ≫ f = g ≫ j.inv := by
  rw [Iso.inv_comp_eq,← Category.assoc,Iso.eq_comp_inv]
  exact e

lemma attach_rotate (X : ((hz.left d).wx u).vp) (B : (hz.right d).Leaflet Y Y') :
    (hz.attachRight d.symm B X).tail (hz.turnback d X Y').hom (hz.turnback d X Y').inv =
    (hz.attachLeft d X B).head (hz.turnback d X Y).hom (hz.turnback d X Y).inv := by
  let x := ((hz.left d).prism u B.m).obj X
  let v := u ∘ Sigma.fst (β := fun i => B.m i)
  let k := (hz.apart d.symm v).cross (.clear _)
  let k' := (hz.apart d v).cross (.clear _)
  apply Leaflet.same
  · exact VP.braid_naturality k k' B.c (𝟙 x)
  · have t := flips (VP.braid_naturality k k' B.b (𝟙 x))
    exact t

variable {hz d}

namespace Duet
variable (D : Duet hz d) {a b n m}
variable (x : (hz.left d).Token u a [] n) (y : (hz.right d).Token u b [] m)

lemma look_left :
    D.look x y = (hz.attachRight d x.folio y.obj).read (D.look ((hz.left d).heart u) y) :=
  D.left x y.extra

lemma look_right :
    D.look x y = (hz.attachLeft d x.obj y.folio).read (D.look x ((hz.right d).heart u)) := by
  apply (Bimod.cancel_pre _ (hz.turnback d x.obj y.obj).hom).mp
  rw [← D.reverse x y, D.swap.look_left]
  exact Leaflet.bridge _ _ _ _ (hz.attach_rotate d x.obj y.folio) (D.reverse ..)

end Duet

end BSD.P4.Context.Covers
end

/-! ## TwinCarrier -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

abbrev touch {v X}
    (r : RepAt (h.wx u).unitTray.slot v X)
    (l : v ≤ .base (h.wx u).ref) :=
  r.send ((h.wx u).unitRep _) ((Γ (h.wx u).unitTray.slot).map (homOfLE l))

private lemma touch_rel {v X}
    (r : RepAt (h.wx u).unitTray.slot v X)
    (l : v ≤ .base (h.wx u).ref) :
    r.Rel ((h.wx u).unitRep _) ((Γ (h.wx u).unitTray.slot).map (homOfLE l))
      (touch r l) := r.rel_send _ _

lemma Score.touch_eq (A : Score h) {n v} (e : n = reference C.R u s)
    (w : h.tm u n = v) {X}
    (r : RepAt (h.wx u).unitTray.slot v X)
    (l : v ≤ .base (h.wx u).ref) :
    (h.pulse u A.d).Equivar (touch r l)
      ((A.theta u _ []).actAt w r) (A.d.beat u A.p) := by
  cases e; cases w
  let x := h.heart u
  have eq : touch r l = (r.cmp x.rep).hom ≫ h.entry u := by
    have j := (r.rel_cmp x.rep).comp (touch_rel x.rep l)
    erw [Category.id_comp] at j
    exact j.send
  rw [eq]
  exact (Theta.actAt_cmp _ _ r x.rep).comp (A.entry u)

namespace Duet
variable {hz : C.Covers G z} {d : SplitZone s t z} (D : Duet hz d)

set_option maxHeartbeats 70000 in
lemma twin (u : I → ℝ) :
    (hz.pulse u D.S.d).Equivar
      ((hz.productD d u).map ((hz.left d).entry u) ((hz.right d).entry u) ≫
        (Vec.prodIso (hz.productD d u)).inv)
      (D.look ((hz.left d).heart u) ((hz.right d).heart u))
      (D.S.d.beat u D.S.p) := by
  let x := (hz.left d).heart u
  let y := (hz.right d).heart u
  let p := hz.zone.scalarWeft d (mag u k)
  let r := hz.clothRep d x y.extra p
  let S := p.stack
  let n := reference C.R u s
  let m := reference C.R u t
  have a := (hz.left d).heart_le u
  have b := (hz.right d).heart_le u
  have t0 := hz.zone.tm_base d (mag u k)
  have l := ((hz.join d u).monotone a b).trans t0.le
  have j := (hz.join_tm d n m).symm
  have e : d.stackNT u n m = reference C.R u z := d.glue_reference ..
  let A := (hz.left d).wx u
  let B := (hz.right d).wx u
  let Z := hz.wx u
  have one : S.pt (A.unitPt _) (B.unitPt _) = Z.unitPt _ := by
    erw [show S = p.toWeft.stack _ from p.toWeft.nil_stack _]
    exact p.toWeft.pt_units _
  have T := S.rel_repIsoTo t0 (A.unitRep _) (B.unitRep _) (Z.unitRep _)
  erw [S.repIsoTo_unit t0 (A.unitPt_rel _) (B.unitPt_rel _) (Z.unitPt_rel _) one] at T
  have t := ((touch_rel x.rep a).day _ (touch_rel y.rep b)).comp T
  erw [S.naturalityTo rfl t0 a b l,Stack.appTo_rfl] at t
  have w := t.unique ((x.rep.rel_viaStack S y.rep).comp (touch_rel r l))

  erw [look,loom, D.reweave x y.extra p.toWeft (fun _ _ _ => .rfl) Still.one]
  refine (congrArg (fun f => (hz.pulse u D.S.d).Equivar f _ _) (w.trans (Category.id_comp _))).mpr ?_
  exact D.S.touch_eq e j r l

end Duet

end BSD.P4.Context.Covers
end

/-! ## Overlap -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

abbrev scaleDouble (m n : I → Log.Shape) (i : I) : Log.Shape := m i * n i

abbrev scaleLeft (m n : I → Log.Shape) (a : Σ i, scaleDouble m n i) : Σ i, m i :=
  ⟨a.1,a.2.1⟩

abbrev scaleRight (m n : I → Log.Shape) (a : Σ i, scaleDouble m n i) : Σ i, n i :=
  ⟨a.1,a.2.2⟩

lemma size_double {m n : I → Log.Shape}
    (h : ExpLin u (fun i => Fintype.card (m i))) (g : ExpLin u (fun i => Fintype.card (n i))) :
    ExpLin u (fun i => Fintype.card (scaleDouble m n i)) := by
  change ExpLin u (fun i => Fintype.card ((m i) × (n i)))
  simpa only [Fintype.card_prod, Nat.cast_mul] using h.mul g

abbrev paneLeft (m n : I → Log.Shape) {X Y : (h.wx u).vp}
    (f : (h.prism u m).obj X ⟶ (h.prism u m).obj Y) :
    (h.prism u (scaleDouble m n)).obj X ⟶ (h.prism u (scaleDouble m n)).obj Y :=
  (VP.reindex (row (scaleLeft m n))).map f

abbrev paneRight (m n : I → Log.Shape) {X Y : (h.wx u).vp}
    (f : (h.prism u n).obj X ⟶ (h.prism u n).obj Y) :
    (h.prism u (scaleDouble m n)).obj X ⟶ (h.prism u (scaleDouble m n)).obj Y :=
  (VP.reindex (row (scaleRight m n))).map f

namespace Leaflet
variable {X Y Z : (h.wx u).vp} {δ : Drum C.R (Cab k)}

abbrev over (A : h.Leaflet X Y) (B : h.Leaflet Y Z) : h.Leaflet X Z where
  m := scaleDouble A.m B.m
  size := size_double A.size B.size
  c := paneLeft _ _ A.c ≫ paneRight _ _ B.c
  b := paneRight _ _ B.b ≫ paneLeft _ _ A.b

lemma over_read (A : h.Leaflet X Y) (B : h.Leaflet Y Z) (a : (h.pulse u δ).Hom Z Z) :
    (A.over B).read a = A.read (B.read a) := by
  obtain ⟨a,rfl⟩ := δ.mark_surj u a
  unfold read
  erw [run_mark, B.run_mark, run_mark]
  apply congrArg
  funext i j e
  let P := Lectern.solo h u
  unfold raw
  erw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  erw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (δ.φ e).map (A.cb P i r _ ≫ B.cb P i s _) ≫ _ ≫
    (δ.φ e).map (B.bc P i s _ ≫ A.bc P i r _) = _
  erw [Functor.map_comp, Functor.map_comp]
  rfl

end Leaflet

variable (hz : C.Covers G z) (d : SplitZone s t z)
variable {X X' X'' : ((hz.left d).wx u).vp} {Y Y' Y'' : ((hz.right d).wx u).vp}

abbrev overlap (A : (hz.left d).Leaflet X X') (B : (hz.right d).Leaflet Y Y') :
    hz.Leaflet ((hz.productD d u).obj X Y) ((hz.productD d u).obj X' Y') where
  m := scaleDouble A.m B.m
  size := size_double A.size B.size
  c := (hz.prismPair d u _).map (paneLeft _ _ A.c) (paneRight _ _ B.c)
  b := (hz.prismPair d u _).map (paneLeft _ _ A.b) (paneRight _ _ B.b)

lemma overlap_tail (A : (hz.left d).Leaflet X X') (B : (hz.right d).Leaflet Y Y')
    (f : X' ⟶ X'') (g : X'' ⟶ X') (r : Y' ⟶ Y'') (s : Y'' ⟶ Y') :
    hz.overlap d (A.tail f g) (B.tail r s) =
    (hz.overlap d A B).tail ((hz.productD d u).map f r) ((hz.productD d u).map g s) := by
  let m := scaleDouble A.m B.m
  let T := hz.prismPair d u m
  let L := (hz.left d).prism u m
  let R := (hz.right d).prism u m
  exact Leaflet.same
    (T.map_comp (paneLeft _ _ A.c) (L.map f) (paneRight _ _ B.c) (R.map r))
    (T.map_comp (L.map g) (paneLeft _ _ A.b) (R.map s) (paneRight _ _ B.b))

lemma overlap_two (A : (hz.left d).Leaflet X X') (B : (hz.right d).Leaflet Y Y') :
    hz.overlap d A B = (hz.attachRight d A Y).over (hz.attachLeft d X' B) := by
  let T := hz.prismPair d u (scaleDouble A.m B.m)
  apply Leaflet.same
  · have j := T.map_comp (paneLeft _ _ A.c) (𝟙 _) (𝟙 _) (paneRight _ _ B.c)
    rw [Category.comp_id, Category.id_comp] at j
    exact j
  · have j := T.map_comp (𝟙 _) (paneLeft _ _ A.b) (paneRight _ _ B.b) (𝟙 _)
    rw [Category.comp_id, Category.id_comp] at j
    exact j

/-- Joint list formula incl. the integral scalar identification. -/
abbrev accord (A : (hz.left d).LineRow X) (B : (hz.right d).LineRow Y) :
    hz.LineRow ((hz.productD d u).obj X Y) :=
  let i := Vec.prodIso (hz.productD d u)
  (hz.overlap d A B).tail i.inv i.hom

namespace Duet
variable {hz d} (D : Duet hz d)

lemma accord_eq {a b n m} (x : (hz.left d).Token u a [] n) (y : (hz.right d).Token u b [] m) :
    D.look x y = D.S.edge (hz.accord d x.stave y.stave) := by
  rw [D.look_left,D.look_right, ← Leaflet.over_read, ← overlap_two]
  symm
  unfold accord Token.stave
  rw [overlap_tail]
  change Leaflet.read _ _ = _
  rw [Leaflet.tail_read, Leaflet.tail_read]
  apply congrArg
  erw [← Bimod.pre_post, ← Bimod.comp_pre, ← Bimod.pre_post, ← D.twin,
    Bimod.post_post, Bimod.post_post, Category.assoc, Iso.inv_hom_id_assoc, ← BiAdd.map_comp,
    returns, returns, BiAdd.map_id, Bimod.post_id]

end Duet

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
