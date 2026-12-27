module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Blow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Codim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericSmooth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

namespace Deformation
open BSD.Common AlgebraicGeometry CategoryTheory QP

variable {k S : Type} [Field k] [CommRing S] {a : k →+* S}
    {X Y D Z W : QP k} {i : Y ⟶ X} {I : Idl X.space}

def coord (k : Type) [Field k] : Cut (ga k).space :=
  ⟨1,⟨fun x => x, by intros; assumption⟩⟩

def time (k : Type) [Field k] : Idl (ga k).space :=
  sign (coord k).s

lemma time_val (x : (ga k).space.pt a) : (time k).val x = Ideal.span {(x : S)} :=
  coeff_one x

lemma time_def : Defines (time k) (gaZero k).hom :=
  ⟨inferInstance, fun {S} _ _ x => by
    rw [time_val,Ideal.span_singleton_eq_bot]
    exact ⟨fun ⟨_,e⟩ => e.symm, fun e => ⟨(),e.symm⟩⟩⟩

lemma time_reg : (coord k).Regular :=
  (codim_one_iff (defines_one.mp time_def)).mp (.of_dim (trivial_dim k) (ga_dim k) rfl)

lemma time_cart (s : X ⟶ ga k) [Smooth s.hom.scheme.left] :
    ((time k).pull s.hom).Cartier :=
  regular_cartier (time_reg.pull s.hom)

private lemma expands {W : QP k} [CharZero k] {J : Idl W.space} (neat : J.Neat)
    {T : Idl W.space} (le : T ≤ J) :
    ∃ (D : QP k) (d : D.space ⟶ W.space), J.pull d = T.pull d ∧ (T.pull d).Cartier ∧
      ∀ {Z : Sch k} (v : Z ⟶ W.space),
        J.pull v = T.pull v → (T.pull v).Cartier → ∃! s, s ≫ d = v := by
  obtain ⟨B,p,h,qp,_,_⟩ := blow_smooth W.qp neat
  let K := (T.pull p).quotient (J.pull p)
  have r : K * J.pull p = T.pull p := h.exc.lp.div qp (Idl.pull_mono le p)
  obtain ⟨U,u,_,range⟩ := exists_op K.closed.isOpen_compl
  have unit := (K.unit u).mpr (fun q => range.subset (Set.mem_range_self q))
  have e : J.pull (u ≫ p) = T.pull (u ≫ p) := by
    rw [Idl.pull_comp,Idl.pull_comp,← r,Idl.pull_mul,unit, ← Idl.one_eq,one_mul]
  have qp' := qp.of_immersion u
  refine ⟨⟨U,by rw [← Over.w u.scheme]; infer_instance,qp_qc qp',qp'⟩,
    u ≫ p,e, by rw [← e]; exact h.exc.pull_open u, fun v m c => ?_⟩
  have j : (J.pull v).Cartier := by rw [m]; exact c
  obtain ⟨w,rfl⟩ := h.lift v j
  have top : K.pull w = ⊤ := by
    rw [← Idl.one_eq,← j.cancel_eq,one_mul, Idl.pull_comp, ← Idl.pull_mul,r]
    exact m.symm
  obtain ⟨s,g⟩ := lift_op u (fun q => range.symm.subset ((K.unit w).mp top q))
  refine ⟨s, by dsimp; rw [← Category.assoc,g], ?_⟩
  intro a f
  have : Mono u := (Sch.mono_scheme_iff _).mp inferInstance
  rw [← cancel_mono u,g]
  exact (h.unique (by rw [Category.assoc]; exact f.symm) j).symm

structure Family (I : Idl X.space) (p : D ⟶ X) (t : D ⟶ ga k) : Prop where
  le : I.pull p.hom ≤ (time k).pull t.hom
  cart : ((time k).pull t.hom).Cartier
  factor {Z : Sch k} (v : Z ⟶ X.space) (s : Z ⟶ (ga k).space)
    (h : I.pull v ≤ (time k).pull s)
    (c : ((time k).pull s).Cartier) :
    ∃! f, f ≫ p.hom = v ∧ f ≫ t.hom = s

lemma exists_family [CharZero k] (h : Defines I i.hom) :
    ∃ (D : QP k) (p : D ⟶ X) (t : D ⟶ ga k), Family I p t := by
  let a := (prodFst X (ga k)).hom
  let b := (prodSnd X (ga k)).hom
  let J := I.pull a ⊔ (time k).pull b
  have := h.closed
  have center : Defines J (i.hom ≫ X.atZero.hom) := by
    refine ⟨by rw [Sch.scheme_comp, Over.comp_left]; infer_instance, ?_⟩
    rintro S _ _ ⟨x,t⟩
    change _ ↔ I.val x ⊔ (time k).val t = ⊥
    rw [sup_eq_bot_iff, ← h.range, time_val, Ideal.span_singleton_eq_bot]
    exact ⟨fun ⟨y,e⟩ => ⟨⟨y,congrArg Prod.fst e⟩,congrArg Prod.snd e.symm⟩,
      fun ⟨⟨y,e⟩,z⟩ => ⟨y,Prod.ext e z.symm⟩⟩

  obtain ⟨D,d,e,c,factor⟩ := expands (center.smooth.mp Y.smooth) (T:=(time k).pull b) le_sup_right
  dsimp only [J] at e factor
  simp only [Idl.pull_sup,← Idl.pull_comp,sup_eq_right] at e c factor
  refine ⟨D,⟨d ≫ a⟩,⟨d ≫ b⟩,e,c, fun v s g r => ?_⟩
  have m₁ : Sch.prodLift v s ≫ a = v := rfl
  have m₂ : Sch.prodLift v s ≫ b = s := rfl
  obtain ⟨w,m,u⟩ := factor (Sch.prodLift v s) (by rwa [m₁,m₂]) (by rwa [m₂])
  change w ≫ d = _ at m
  exact ⟨w,⟨congr($(m) ≫ a),congr($(m) ≫ b)⟩,fun z l =>
    u z (Sch.hom_ext fun f x => Prod.ext (congr($(l.1).app f x)) (congr($(l.2).app f x)))⟩

namespace Family
variable {p : D ⟶ X} {t : D ⟶ ga k}

lemma lift (h : Family I p t) (v : Z ⟶ X) (s : Z ⟶ ga k)
    (g : I.pull v.hom ≤ (time k).pull s.hom)
    (c : ((time k).pull s.hom).Cartier) :
    ∃ f, f ≫ p = v ∧ f ≫ t = s :=
  let ⟨f,⟨e,m⟩,_⟩ := h.factor _ _ g c
  ⟨⟨f⟩,QP.hom_ext e,QP.hom_ext m⟩

lemma le_comp (h : Family I p t) (f : Z ⟶ D) :
    I.pull (f ≫ p).hom ≤ (time k).pull (f ≫ t).hom :=
  Idl.pull_mono h.le f.hom

lemma unique (h : Family I p t) {f g : Z ⟶ D}
    (a : f ≫ p = g ≫ p) (b : f ≫ t = g ≫ t)
    (c : ((time k).pull (f ≫ t).hom).Cartier) : f = g :=
  QP.hom_ext ((h.factor _ _ (h.le_comp f) c).unique ⟨rfl,rfl⟩
    ⟨congr($(a.symm).hom),congr($(b.symm).hom)⟩)

lemma point (h : Family I p t) (x : X.space.pt a) (s : S)
    (g : I.val x ≤ Ideal.span {s}) (c : IsRegular s) :
    ∃! y, p.hom.app _ y = x ∧ t.hom.app _ y = s := by
  let v := X.space.ofPt x
  let u := (ga k).space.ofPt (a:=a) s
  rw [← time_val (a:=a)] at g
  have e : I.pull v ≤ (time k).pull u := by
    intro z
    rw [Idl.st, Idl.st, Idl.val_pull, Idl.val_pull, Sch.ofPt_app, Sch.ofPt_app, ← I.nat,
      ← Idl.nat]
    exact Ideal.map_mono g
  obtain ⟨f,⟨q,r⟩,m⟩ := h.factor v u e (cart_probe ⟨s,time_val _,c⟩)
  refine ⟨f.app a (Sch.specId a),⟨(congr($(q).app a (Sch.specId a))).trans (Sch.ofPt_app_id _ _),
    (congr($(r).app a (Sch.specId a))).trans (Sch.ofPt_app_id _ _)⟩,fun z b => ?_⟩
  rw [← m (D.space.ofPt z) ⟨by rw [Sch.ofPt_comp,b.1],by rw [Sch.ofPt_comp,b.2]⟩,
    Sch.ofPt_app_id]

private lemma velocity (h : Family I p t) (neat : I.Neat)
    (q : D.space.scheme.left) (b : D.space.stalk q) :
    ∃ v : D.space.Tangent (D.space.localPt q),
      t.hom.app _ v.val = (⟨t.hom.app _ (D.space.localPt q),b⟩ : DualNumber (D.space.stalk q)) := by
  let y := D.space.localPt q
  let e : D.space.stalk q := t.hom.app _ y
  have eq : ((time k).pull t.hom).st q = Ideal.span {e} := time_val _
  have r := (h.cart q).reg eq.le
  have le := (h.le q).trans_eq eq
  let s : DualNumber (D.space.stalk q) := ⟨e,b⟩
  let z := im p.hom q
  obtain ⟨u,w,g⟩ := (neat z).lift (p:=sm p.hom rfl) (forget k (D.space.stalk q))
    (fun x => ⟨⟨x,0⟩,rfl⟩)
    (by
      rw [sq]
      exact bot_unique (Ideal.mul_le.mpr (fun _ hx _ hy => SplitSq.sq_proj hx hy)))
    (Ideal.span {s}) (by rw [← I.st_pull, Ideal.map_span,Set.image_singleton]; exact le)
  obtain ⟨v,⟨d,m⟩,_⟩ := h.point (X.space.mapPts u (X.space.localPt z)) s
    ((I.nat _ _ u.comp_algebraMap).ge.trans g) (LocalBlow.dual_regular s r)
  refine ⟨⟨v,show D.space.mapPts (forget k _) v = y from
    (h.point (p.hom.app _ y) e le r).unique ⟨?_,?_⟩ ⟨rfl,rfl⟩⟩,m⟩
  · change p.hom.onPts _ v = _ at d
    change p.hom.onPts _ _ = p.hom.onPts _ (D.space.localPt _)
    rw [p.hom.onPts_mapPts,d,Sch.mapPts_mapPts,w,sm_pt]
  · change t.hom.onPts _ v = _ at m
    change t.hom.onPts _ _ = _
    rw [t.hom.onPts_mapPts,m]; rfl

open IsLocalRing in
lemma smooth (h : Family I p t) (neat : I.Neat) : Smooth t.hom.scheme.left := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
  intro q _
  let r := residue (D.space.stalk q)
  let y := D.space.localPt q
  have eq : D.space.support (D.space.map r rfl y) = q :=
    (Sch.support_map ..).trans (D.space.support_localPt q)
  suffices s : D.space.support (D.space.map r rfl y) ∈ t.hom.scheme.left.smoothLocus from
    eq ▸ s
  apply t.hom.mem_smoothLocus
  intro w
  obtain ⟨b,g⟩ := residue_surjective (TrivSqZeroExt.snd w.val)
  obtain ⟨v,e⟩ := h.velocity neat q b
  refine ⟨D.space.tangentMap r rfl rfl v,Sch.Split.ext (TrivSqZeroExt.ext ?_ ?_)⟩
  · exact (t.hom.tangent _ _).reduce.trans w.reduce.symm
  · rw [Sch.NatHom.tangent_val, Sch.tangentMap_val, t.hom.naturality, e]
    exact g

lemma axis (h : Family I p t) (d : Defines I i.hom) :
    ∃ j : Y.cyl ⟶ D, IsClosedImmersion j.hom.scheme.left ∧
      j ≫ p = prodFst _ _ ≫ i ∧ j ≫ t = prodSnd _ _ := by
  have g : I.pull (prodFst Y (ga k) ≫ i).hom = ⊥ := by
    rw [comp_hom, Idl.pull_comp,d.zero,Idl.pull_bot]
  obtain ⟨j,u,v⟩ := h.lift _ _ (g.le.trans bot_le) (time_cart (prodSnd _ _))
  let m := prodLift p t
  have r : j ≫ m = i.prod (𝟙 _) := prod_ext u v
  have : IsClosedImmersion (j.hom.scheme.left ≫ m.hom.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, ← comp_hom,r]
    exact i.prop_prod _ _ d.closed inferInstance
  exact ⟨j, IsClosedImmersion.of_comp _ m.hom.scheme.left,u,v⟩

lemma app_inj (h : Family I p t) {x y : D.space.pt a}
    (u : p.hom.app _ x = p.hom.app _ y)
    (v : t.hom.app _ x = t.hom.app _ y)
    (e : IsUnit (t.hom.app _ y : S)) :
    x = y :=
  (h.point _ _ (by rw [Ideal.span_singleton_eq_top.mpr e]; exact le_top)
    e.isRegular).unique ⟨u,v⟩ ⟨rfl,rfl⟩

variable {j : Y.cyl ⟶ D}

private lemma pb_inner {V : QP k} {f : W ⟶ D} {b : W ⟶ Z} {s : Z ⟶ ga k}
    (jt : j ≫ t = prodSnd _ _) (pb : PB f b t s)
    {l : V ⟶ W} {m : V ⟶ Y.cyl} (eq : l ≫ f = m ≫ j)
    (outer : PB m (l ≫ b) (prodSnd _ _) s) :
    PB l m f j := by
  rw [← jt] at outer
  exact Sch.PtPullback.of (.of_right outer.pb.flip (congrArg Hom.hom eq) pb.pb.flip)

private lemma away (h : Family I p t)
    (jp : j ≫ p = prodFst _ _ ≫ i) (jt : j ≫ t = prodSnd _ _)
    {V : QP k} {a : W ⟶ X} {b : W ⟶ Z} (s : Z ⟶ ga k)
    (unit : ∀ {S : Type} [CommRing S] {e : k →+* S} (z : Z.space.pt e),
      IsUnit (s.hom.app _ z : S))
    (prod : PB a b X.toTrivial Z.toTrivial)
    {l : V ⟶ W} {m : V ⟶ Y.cyl} (eq : l ≫ a = m ≫ prodFst _ _ ≫ i)
    (outer : PB m (l ≫ b) (prodSnd _ _) s) :
    ∃ f, f ≫ p = a ∧ PB f b t s ∧ PB l m f j := by
  have g : (time k).pull (b ≫ s).hom = ⊤ :=
    Idl.ext_val fun x => by
      rw [Idl.val_pull,time_val]; exact Ideal.span_singleton_eq_top.mpr (unit _)

  obtain ⟨f,fp,ft⟩ := h.lift a (b ≫ s) (le_top.trans_eq g.symm)
    (by rw [g]; exact fun _ => Cart.top)
  have pb : PB f b t s := by
    subst a
    refine ⟨congrArg Hom.hom ft,fun u v => prod.ext (congrArg (p.hom.app _) u) v, ?_⟩
    intro S _ e y z w
    obtain ⟨x,d,rfl⟩ := prod.lift (p.hom.app _ y) z rfl
    refine ⟨x,h.app_inj d ((congr($(ft).hom.app _ x)).trans w.symm)
      (w.symm ▸ unit _),rfl⟩
  refine ⟨f,fp,pb,pb_inner jt pb (h.unique ?_ ?_ ?_) outer⟩
  · rw [Category.assoc,Category.assoc,jp,fp,eq]
  · rw [Category.assoc,ft,Category.assoc,jt,outer.comm, Category.assoc]
  · rw [Category.assoc,ft,comp_hom, Idl.pull_comp,g]
    exact fun _ => Cart.top

lemma one (h : Family I p t)
    (jp : j ≫ p = prodFst _ _ ≫ i) (jt : j ≫ t = prodSnd _ _) :
    ∃ f : X ⟶ D, f ≫ p = 𝟙 _ ∧ PB f X.toTrivial t (gaOne k) ∧ PB i Y.atOne f j :=
  h.away jp jt (a:=𝟙 X) (b:=X.toTrivial) (l:=i) (m:=Y.atOne) (gaOne k) (fun _ => isUnit_one)
    ⟨rfl,fun e _ => e,fun x _ _ => ⟨x,rfl,rfl⟩⟩ rfl (pb_atParam Y _).flip

lemma torus (h : Family I p t)
    (jp : j ≫ p = prodFst _ _ ≫ i) (jt : j ≫ t = prodSnd _ _) :
    ∃ f : X.prod (gm k) ⟶ D, f ≫ p = prodFst _ _ ∧ PB f (prodSnd _ _) t (gmIncl k) ∧
      PB (i.prod (𝟙 _)) (Hom.prod (𝟙 Y) (gmIncl k)) f j := by
  refine h.away jp jt (a:=prodFst X _) _ ?_ ?_ rfl ?_
  · exact fun z => (range_gmIncl _ _).mp ⟨z,rfl⟩
  · exact ⟨rfl,fun a b => Prod.ext a b,fun x y _ => ⟨(x,y),rfl,rfl⟩⟩
  · exact ⟨rfl, fun a b => Prod.ext (by have := congrArg Prod.fst a; exact this) b,
      fun y z e => ⟨(y.1,z),Prod.ext rfl e.symm,rfl⟩⟩

open Polynomial in
private lemma rank_one {K : Type} [Field K] {e : k →+* K}
    (j : Y.cyl ⟶ D) (y : Y.space.pt e) (b : K) :
    D.rank (j.hom.app e (y,b)) = D.rank (j.hom.app e (Y.atOne.hom.app _ y)) := by
  let z := j.hom.app (C.comp e) (Y.space.map C rfl y,Polynomial.X)
  have g (c : K) : ∃ p, D.space.probe z p = D.space.support (j.hom.app e (y,c)) := by
    let r := evalRingHom c
    have m : r.comp C = .id _ := by ext; simp [r]
    have a : r.comp (C.comp e) = e := by rw [← RingHom.comp_assoc,m,RingHom.id_comp]
    have eq : D.space.map r a z = _ := (j.hom.naturality r a _).symm
    replace eq : D.space.map r a z = j.hom.app _ (y,c) := eq.trans (congrArg _
      (Prod.ext (show Y.space.map r a (Y.space.map C rfl y) = y by
        rw [Sch.map_map, Y.space.map_congr m, Sch.map_id]; rfl)
        (show r Polynomial.X = c by simp [r])))
    rw [← eq, Sch.support, Sch.probe_map]
    exact ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := g b
  obtain ⟨q,hq⟩ := g 1
  change D.rank _ = D.rank (j.hom.app e (y,(1:K)))
  rw [← D.dimAt_support, ← D.dimAt_support, ← hp, ← hq]
  exact (D.dimAt_lc.comp_continuous (D.space.probe z).continuous).apply_eq_of_preconnectedSpace p q

lemma codim_slice {s : QP.trivial k ⟶ ga k} [Smooth t.hom.scheme.left]
    [IsClosedImmersion j.hom.scheme.left] {f : W ⟶ D} {l : Y ⟶ W}
    (pb : PB f W.toTrivial t s) (cut : PB l (Y.atParam s) f j) (d : ℕ) :
    ClosedCodim j d ↔ ClosedCodim l d := by
  have cod : ClosedCodim f 1 := pb.flip.codim (.of_dim (trivial_dim k) (ga_dim k) rfl)
  have closed := cut.flip.prop @IsClosedImmersion (show IsClosedImmersion j.hom.scheme.left from ‹_›)
  have g {K : Type} [Field K] {e : k →+* K} (y : Y.space.pt e) (b : K) :
      D.rank (j.hom.app e (y,b)) = Y.cyl.rank (a:=e) (y,b) + d ↔
      W.rank (l.hom.app _ y) = Y.rank y + d := by
    have r : D.rank (j.hom.app e (y,b)) = D.rank (j.hom.app e ((Y.atParam s).hom.app _ y)) :=
      (rank_one _ _ _).trans (rank_one _ _ (s.hom.app e ())).symm
    rw [r,← cut.square y, cod.rank, QP.rank_prod,(ga_dim k).rank]
    omega
  exact ⟨fun h => ⟨closed,fun y => (g y 0).mp (h.rank _)⟩,
    fun h => ⟨‹_›,fun ⟨y,b⟩ => (g y b).mpr (h.rank _)⟩⟩

private lemma scale (h : Family I p t) [Smooth t.hom.scheme.left]
    (sm : FiberSmooth t (gaMul k)) :
    ∃ g : fiberProd t (gaMul k) sm ⟶ D, g ≫ p = fiberFst sm ≫ p ∧
      g ≫ t = fiberSnd sm ≫ prodSnd _ _ := by
  let s := fiberSnd sm ≫ prodSnd _ _
  have := (fiberSquare sm).prop @Smooth inferInstance
  have : Smooth s.hom.scheme.left := by
    unfold s; rw [comp_hom,Sch.scheme_comp,Over.comp_left]; infer_instance
  refine h.lift _ s ((h.le_comp (fiberFst sm)).trans ?_) (time_cart s)
  have le : (time k).pull (gaMul k).hom ≤ (time k).pull (prodSnd (ga k) (ga k)).hom := by
    intro q
    simp only [Idl.st, Idl.val_pull, time_val, Ideal.span_singleton_le_span_singleton]
    let z := ((ga k).prod (ga k)).space.localPt q
    exact dvd_mul_left (α:=((ga k).prod (ga k)).space.stalk q) z.2 z.1
  unfold s
  rw [(fiberSquare sm).comm,comp_hom,comp_hom,Idl.pull_comp,Idl.pull_comp]
  exact Idl.pull_mono le _

private abbrev zero (W : QP k) : W ⟶ ga k := W.toTrivial ≫ gaZero k

private lemma homotopy (h : Family I p t) [Smooth t.hom.scheme.left]
    (jp : j ≫ p = prodFst _ _ ≫ i) (jt : j ≫ t = prodSnd _ _)
    {f : Z ⟶ D} (e : f ≫ t = zero Z) {r : Z ⟶ Y}
    (rj : r ≫ i = f ≫ p) :
    ∃ v : Z.cyl ⟶ D, v ≫ t = zero _ ∧ Z.atOne ≫ v = f ∧
      Z.atZero ≫ v = r ≫ Y.atZero ≫ j := by

  have sm := fiberSmooth t (gaMul k) inferInstance
  obtain ⟨g,gp,gt⟩ := h.scale sm
  let a := prodFst Z (ga k)
  let b := prodSnd Z (ga k)
  let m := fiberLift sm (a ≫ f) (prodLift b (zero _)) (by
    rw [Category.assoc,e]
    exact QP.hom_ext (Sch.hom_ext fun {S} _ _ z => (mul_zero (z.2 : S)).symm))
  let n := fiberLift sm (a ≫ f) (prodLift (zero _) b) (by
    rw [Category.assoc,e]
    exact QP.hom_ext (Sch.hom_ext fun {S} _ _ z => (zero_mul (z.2 : S)).symm))
  let l := fiberLift sm (𝟙 D) (prodLift (D.toTrivial ≫ gaOne k) t)
    (QP.hom_ext (Sch.hom_ext fun {S} _ _ z => (one_mul (t.hom.app _ z : S)).symm))
  have t0 : (n ≫ g) ≫ t = b := by rw [Category.assoc,gt]; rfl
  have k0 : n ≫ g = prodLift (a ≫ r) b ≫ j := by
    refine h.unique ?_ (by rw [t0,Category.assoc,jt]; rfl)
      (by rw [t0]; exact time_cart (prodSnd _ _))
    rw [Category.assoc,Category.assoc,gp,jp]
    change (a ≫ f) ≫ p = (a ≫ r) ≫ i
    rw [Category.assoc,Category.assoc,rj]
  have k1 : 𝟙 D = l ≫ g :=
    h.unique (by rw [Category.assoc,gp]; rfl) (by rw [Category.assoc,gt]; rfl) h.cart

  refine ⟨m ≫ g,by rw [Category.assoc,gt]; rfl,?_,?_⟩
  · have id : Z.atOne ≫ m = f ≫ l := (fiberSquare sm).isPullback.hom_ext rfl
      (prod_ext rfl e.symm)
    rw [← Category.assoc,id, Category.assoc,← k1,Category.comp_id]
  · rw [← Category.assoc, show Z.atZero ≫ m = Z.atZero ≫ n from rfl,Category.assoc,k0]
    rfl

lemma special (h : Family I p t) [Smooth t.hom.scheme.left]
    (d : Defines I i.hom)
    (jp : j ≫ p = prodFst _ _ ≫ i) (jt : j ≫ t = prodSnd _ _) :
    ∃ (Z : QP k) (f : Z ⟶ D) (l : Y ⟶ Z),
      PB f Z.toTrivial t (gaZero k) ∧ PB l Y.atZero f j ∧
      ∃ (r : Z ⟶ Y) (u : Z.cyl ⟶ Z),
        l ≫ r = 𝟙 Y ∧ Z.atZero ≫ u = r ≫ l ∧ Z.atOne ≫ u = 𝟙 Z := by
  obtain ⟨Z,f,pb⟩ : ∃ (Z : QP k) (f : Z ⟶ D), PB f Z.toTrivial t (gaZero k) :=
    ⟨_,_,fiberSquare (fiberSmooth t _ inferInstance)⟩
  obtain ⟨l,eq,_⟩ := pb.isPullback.exists_lift (Y.atZero ≫ j) Y.toTrivial
    (by rw [Category.assoc,jt]; rfl)
  have g := h.le_comp f
  rw [pb.comm, comp_hom Z.toTrivial, Idl.pull_comp,time_def.zero, Idl.pull_bot] at g
  obtain ⟨s,e⟩ := (d.factor _).mpr (bot_unique g)
  let r : Z ⟶ Y := ⟨s⟩
  have rj : r ≫ i = f ≫ p := QP.hom_ext e
  obtain ⟨v,vt,a,b⟩ := h.homotopy jp jt pb.comm rj
  obtain ⟨u,c,_⟩ := pb.isPullback.exists_lift _ _ vt

  refine ⟨Z,f,l,pb,pb_inner jt pb eq (pb_atParam Y _).flip,r,u,?_,?_,?_⟩
  · have w : (l ≫ r) ≫ i = (𝟙 Y) ≫ i := by
      rw [Category.assoc,rj, ← Category.assoc,eq,Category.assoc,jp]; rfl
    have := d.mono
    exact QP.hom_ext ((cancel_mono i.hom).mp (congrArg Hom.hom w))
  · exact pb.isPullback.hom_ext (by rw [Category.assoc,c,b,Category.assoc,eq]) rfl
  · exact pb.isPullback.hom_ext (by rw [Category.assoc,c,a,Category.id_comp]) rfl

end Family

variable [CharZero k]

theorem exists_dnc_full (i : Y ⟶ X) [IsClosedImmersion i.hom.scheme.left] :
    ∃ (D : QP k) (t : D ⟶ ga k) (j : Y.cyl ⟶ D),
      Smooth t.hom.scheme.left ∧ IsClosedImmersion j.hom.scheme.left ∧
      (∀ d, ClosedCodim i d → ClosedCodim j d) ∧ j ≫ t = prodSnd _ _ ∧
      (∃ f : X.prod (gm k) ⟶ D, PB f (prodSnd _ _) t (gmIncl k) ∧
        PB (i.prod (𝟙 _)) (Hom.prod (𝟙 Y) (gmIncl k)) f j) ∧
      (∃ f : X ⟶ D, PB f X.toTrivial t (gaOne k) ∧ PB i Y.atOne f j) ∧
      ∃ (Z : QP k) (g : Z ⟶ D) (h : Y ⟶ Z),
        PB g Z.toTrivial t (gaZero k) ∧ PB h Y.atZero g j ∧
        (∀ d, ClosedCodim i d → ClosedCodim h d) ∧
        ∃ (r : Z ⟶ Y) (u : Z.cyl ⟶ Z),
          h ≫ r = 𝟙 Y ∧ Z.atZero ≫ u = r ≫ h ∧ Z.atOne ≫ u = 𝟙 Z := by
  obtain ⟨I,d⟩ := exists_defines i.hom
  obtain ⟨D,p,t,h⟩ := exists_family d
  have := h.smooth (d.smooth.mp Y.smooth)
  obtain ⟨j,_,jp,jt⟩ := h.axis d
  obtain ⟨f,_,pb,cut⟩ := h.one jp jt
  obtain ⟨f',_,torus⟩ := h.torus jp jt
  have cod n := (Family.codim_slice pb cut n).mpr
  obtain ⟨Z,g,l,m,w,r⟩ := h.special d jp jt
  exact ⟨D,t,j,‹_›,‹_›,cod,jt,⟨f',torus⟩,⟨f,pb,cut⟩,Z,g,l,m,w,
    fun n e => (Family.codim_slice m w n).mp (cod n e),r⟩

end Deformation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
