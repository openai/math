module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.LocalBlow

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

/-! Blowups via the Cartier lifting property. Existence for qp over a
noetherian ring uses an embedding from generators in one line bundle.
Inside X × projective space, cut down by proportionality and saturate.
-/

open BSD.Common AlgebraicGeometry CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S] {X Y Z W : Sch R}

lemma qp_qc [IsNoetherianRing R] (h : QProj X) : QuasiCompact X.scheme.hom := by
  obtain ⟨ι,_,u,_⟩ := h
  have := QuasiCompact.compactSpace_of_compactSpace (PS R ι).scheme.hom
  have := LocallyOfFiniteType.isLocallyNoetherian (PS R ι).scheme.hom
  have : AlgebraicGeometry.IsNoetherian (PS R ι).scheme.left := ⟨⟩
  have := u.scheme.left.isEmbedding.noetherianSpace
  exact ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

namespace Idl
variable {I J K : Idl X}

lemma iSup_mul {ι : Sort*} (f : ι → Idl X) (I : Idl X) :
    (⨆ i, f i) * I = ⨆ i, f i * I :=
  ext fun p => by simp [Ideal.iSup_mul]

lemma mul_iSup {ι : Sort*} (f : ι → Idl X) (I : Idl X) :
    I * (⨆ i, f i) = ⨆ i, I * f i := by simp_rw [mul_comm I, iSup_mul]

@[simp] lemma bot_mul (I : Idl X) : ⊥ * I = ⊥ := ext fun p => by simp
@[simp] lemma mul_bot (I : Idl X) : I * ⊥ = ⊥ := ext fun p => by simp

lemma Cartier.cancel (h : I.Cartier) : J * I ≤ K * I ↔ J ≤ K :=
  forall_congr' fun p => (h p).cancel

lemma Cartier.cancel_eq (h : I.Cartier) : J * I = K * I ↔ J = K := by
  rw [le_antisymm_iff,h.cancel,h.cancel,le_antisymm_iff]

lemma Cartier.zero (h : I.Cartier) (e : J * I = ⊥) : J = ⊥ :=
  h.cancel_eq.mp (e.trans (bot_mul _).symm)

def quotient (I J : Idl X) : Idl X :=
  ⨆ K : {K // K * J ≤ I}, K.val

lemma quotient_mul_le (I J : Idl X) : I.quotient J * J ≤ I := by
  rw [quotient,iSup_mul]
  exact iSup_le fun K => K.2

lemma le_quotient : K ≤ I.quotient J ↔ K * J ≤ I :=
  ⟨fun e => (mul_le_mul_left e _).trans (quotient_mul_le _ _),
    fun e => le_iSup (fun K : {K // K * J ≤ I} => K.val) ⟨_,e⟩⟩

lemma st_quotient [IsNoetherianRing R] (h : QProj X) (I J : Idl X) (p) :
    (I.quotient J).st p = col (I.st p) (J.st p) := by
  refine (le_col.mpr (quotient_mul_le I J p)).antisymm ?_
  have := h.lft
  have := qp_qc h
  obtain ⟨K,e⟩ := Patch.realized (s:=fun q => col (I.st q) (J.st q)) (fun q => by
    obtain ⟨c,m⟩ := X.exists_affChart q
    have := chart_noeth c
    exact ⟨c,m,col (I.val c.pt) (J.val c.pt), fun r n => by
      rw [germ_col _ _ _ _ (IsNoetherian.noetherian _), I.germ,J.germ]⟩) h
  have g : K ≤ I.quotient J := le_quotient.mpr fun q => le_col.mp (e q).le
  exact (e p).ge.trans (g p)

end Idl

private lemma cart_saturated (f : R →+* S) (sur : Function.Surjective f) (I : Ideal R)
    (p : Principal (I.map f)) (h : col (RingHom.ker f) I ≤ RingHom.ker f) :
    Cart (I.map f) := by
  obtain ⟨x,e⟩ := p
  refine ⟨x,e,?_⟩
  rw [Commute.isRegular_iff (fun _ => mul_comm ..)]
  intro a b w
  dsimp only at w
  obtain ⟨r,eq⟩ := sur (a-b)
  rw [← sub_eq_zero,← eq]
  refine h (mem_col.mpr fun y hy => ?_)
  obtain ⟨_,z⟩ := Ideal.mem_span_singleton.mp (e.le (Ideal.mem_map_of_mem f hy))
  rw [RingHom.mem_ker,map_mul,z,← mul_assoc,mul_comm (f r),eq,mul_sub,w,sub_self,zero_mul]

private lemma cut_saturated [IsNoetherianRing R] (h : QProj X) (C I : Idl X)
    (lp : ∀ {Y : Sch R} (u : Y ⟶ X), C.pull u = ⊥ → (I.pull u).LP) :
    ∃ (Y : Sch R) (u : Y ⟶ X), IsClosedImmersion u.scheme.left ∧
      C.pull u = ⊥ ∧ (I.pull u).Cartier ∧
      ∀ {Z : Sch R} (v : Z ⟶ X), C.pull v = ⊥ → (I.pull v).Cartier →
        ∃ t : Z ⟶ Y, t ≫ u = v := by
  let P (J : Idl X) := ∀ {Z : Sch R} (v : Z ⟶ X), C.pull v = ⊥ → (I.pull v).Cartier →
    J.pull v = ⊥

  let K := ⨆ J : {J // P J}, J.val
  have le {J} (p : P J) : J ≤ K := le_iSup_of_le ⟨J,p⟩ le_rfl
  have good : P K := by
    intro Z v a b
    dsimp only [K]
    rw [Idl.pull_iSup]
    exact bot_unique (iSup_le fun J => (J.2 v a b).le)
  have sat : K.quotient I ≤ K := le (fun v a b =>
    b.zero (bot_unique ((Idl.pull_mono (K.quotient_mul_le I) v).trans_eq (good v a b))))
  have := qp_qc h
  obtain ⟨Y,u,m⟩ := K.zero h
  have e : C.pull u = ⊥ := (m.le C).mp (le (fun _ a _ => a))
  refine ⟨Y,u,m.closed,e,fun q => ?_,fun v a b => (m.factor v).mpr (good v a b)⟩
  have l := lp u e q
  rw [Idl.st_pull I u rfl] at l ⊢
  apply cart_saturated _ (m.surj rfl) _ l
  erw [m.ker rfl, ← Idl.st_quotient h]
  exact sat _

section ratio
open LineBundle LineMod

variable {ι : Type} {M : LineBundle X}

private def minors (s : ι → M.Section) (u : X ⟶ PS R ι) : Idl X :=
  ⨆ i, ⨆ j, sign ((s i).mul ((PS.coord R j).pull u) - (s j).mul ((PS.coord R i).pull u))

private lemma minors_pull (s : ι → M.Section) (u : X ⟶ PS R ι) (v : Y ⟶ X) :
    (minors s u).pull v = minors (fun i => (s i).pull v) (v ≫ u) := by
  simp only [minors,Idl.pull_iSup]; rfl

variable {f : R →+* S}

private lemma minors_at (s : ι → M.Section) (u : X ⟶ PS R ι) (x : X.pt f)
    (d : (M.fiber x).Frame) {v}
    (g : PS.Point.Coords (u.app _ x) v) :
    (minors s u).val x = ⊥ ↔
      ∀ i j, d.coord ((s i).app x) * v j = d.coord ((s j).app x) * v i := by
  simp only [minors,Idl.val_iSup,iSup_eq_bot,sign_zero,Section.sub_app,sub_eq_zero]
  refine forall_congr' (fun i => forall_congr' (fun j => ?_))

  change tmul ((s i).app x) (PS.Point.coord (u.app _ x) j) =
    tmul ((s j).app x) (PS.Point.coord (u.app _ x) i) ↔ _
  rw [← (d.mul g.frame).coord.injective.eq_iff]
  simp

private lemma pivot [IsLocalRing S] {s : ι → M.Section} {u : X ⟶ PS R ι}
    (h : minors s u = ⊥) (x : X.pt f) (d : (M.fiber x).Frame) :
    ∃ (j : ι) (e : S) (v : ι → S), PS.Point.Coords (u.app _ x) v ∧ v j = 1 ∧
      (∀ i, d.coord ((s i).app x) = e * v i) ∧
      (⨆ i, sign (s i)).val x = Ideal.span {e} := by
  obtain ⟨j,g⟩ := PS.Point.exists_inChart (u.app _ x)
  have z := (minors_at s u x d g.coords).mp (by rw [h]; rfl)
  have a (i) := z i j
  simp only [g.self,mul_one] at a
  refine ⟨j,_,_,g.coords,g.self,a,?_⟩
  rw [Idl.val_iSup]
  refine (iSup_le fun i => ?_).antisymm (le_iSup_of_le j (sign_coord _ d).ge)
  rw [sign_coord _ d]
  exact Ideal.span_singleton_le_span_singleton.mpr ⟨_,a i⟩

private lemma minors_lp {s : ι → M.Section} {u : X ⟶ PS R ι} (h : minors s u = ⊥) :
    (⨆ i, sign (s i)).LP := by
  intro p
  obtain ⟨_,_,_,_,_,_,e⟩ := pivot h (X.localPt p) Classical.ofNonempty
  exact ⟨_,e⟩

private lemma minors_unique {s : ι → M.Section} {u u' : X ⟶ PS R ι}
    (cart : (⨆ i, sign (s i)).Cartier) (h : minors s u = ⊥) (h' : minors s u' = ⊥) :
    u = u' := by
  refine germ_ext fun p => ?_
  let d : (M.fiber (X.localPt p)).Frame := Classical.ofNonempty
  obtain ⟨j,e,v,g,b,a,z⟩ := pivot h _ d
  have key {w} (gw : PS.Point.Coords (u'.app _ (X.localPt p)) w) (i) :
      w i = v i * w j := by
    apply ((cart p).reg z.le).left
    simpa only [a,b,mul_one,mul_assoc] using
      (minors_at s u' _ d gw).mp (by rw [h']; rfl) j i
  obtain ⟨l,r⟩ := PS.Point.exists_inChart (u'.app _ (X.localPt p))
  have unit := (r.coords.inChart_iff j).mpr (isUnit_of_mul_isUnit_right
    (show IsUnit (v l * _) by rw [← key r.coords l,r.self]; exact isUnit_one))
  exact g.unique ((unit.coords_iff v b).mpr (funext fun i => by
    simpa using key unit.coords i))

private lemma minors_exists {s : ι → M.Section} (c : Cut X)
    (e : (⨆ i, sign (s i)) = sign c.s) (cart : (sign c.s).Cartier) :
    ∃ u, minors s u = ⊥ := by
  choose t w using fun i => section_div cart (t:=s i) (by rw [← e]; exact le_iSup (fun i => sign (s i)) i)
  have g : Generated t := by
    simp only [← w,sign_iso,sign_mul,← Idl.mul_iSup] at e
    rw [generated_iff_top, ← Idl.one_eq, ← cart.cancel_eq,mul_comm,one_mul]
    exact e
  refine ⟨g.toPS,Idl.ext fun p => ?_⟩
  let x := X.localPt p
  let a : (c.L.fiber x).Frame := Classical.ofNonempty
  let b : ((c.L⁻¹ * M).fiber x).Frame := Classical.ofNonempty
  apply (minors_at s _ x ((a.mul b).map ((strip _ M).app x)) (g.coords_toPS ⟨x,b⟩)).mpr
  intro i j
  have key (k : ι) :
      ((a.mul b).map ((strip _ M).app x)).coord ((s k).app x) =
        a.coord (c.s.app x) * b.coord ((t k).app x) := by
    rw [← w, Iso.sections_app]
    exact (Frame.coord_map (a.mul b) ((strip _ M).app x)
      ((c.s.mul (t k)).app x)).trans (Frame.coord_mul a b _ _)
  rw [key i, key j]
  exact mul_right_comm (a.coord (c.s.app x)) (b.coord ((t i).app x)) (b.coord ((t j).app x))

end ratio

structure IsBlow (I : Idl X) (u : Y ⟶ X) : Prop where
  exc : (I.pull u).Cartier
  lift {Z : Sch R} (v : Z ⟶ X) (h : (I.pull v).Cartier) :
    ∃ t : Z ⟶ Y, t ≫ u = v
  unique {Z : Sch R} {a b : Z ⟶ Y} (e : a ≫ u = b ≫ u)
    (h : (I.pull (a ≫ u)).Cartier) : a = b

lemma exists_blow [IsNoetherianRing R] (h : QProj X) (I : Idl X) :
    ∃ (Y : Sch R) (ι : Type) (_ : Finite ι) (i : Y ⟶ X.prod (PS R ι)),
      IsClosedImmersion i.scheme.left ∧ IsBlow I (i ≫ X.prodFst _) := by
  have := h.lft
  have := qp_qc h
  obtain ⟨M,ι,_,s,w⟩ := I.generated h
  let P := PS R ι
  let a := X.prodFst P
  let b := X.prodSnd P
  let C := minors (fun j => (s j).pull a) b
  have pull {W} (v : W ⟶ X) :
      (⨆ j, sign ((s j).pull v)) = I.pull v := by rw [← w,Idl.pull_iSup]; rfl
  have eq {W} (v : W ⟶ X.prod P) :
      C.pull v = minors (fun j => (s j).pull (v ≫ a)) (v ≫ b) :=
    minors_pull _ _ v

  obtain ⟨Y,i,_,zero,cart,lift⟩ := cut_saturated (h.prod (.ps _ ι)) C (I.pull a)
    (fun v e => by rw [← Idl.pull_comp, ← pull]; exact minors_lp ((eq v).symm.trans e))
  refine ⟨Y,ι,‹_›,i,‹_›,cart,fun v c => ?_,?_⟩
  · obtain ⟨d,e⟩ := Idl.pull_cut c
    obtain ⟨g,m⟩ := minors_exists d ((pull v).trans e.symm) (by rw [e]; exact c)
    obtain ⟨t,f⟩ := lift (Sch.prodLift v g) ((eq _).trans m) c
    exact ⟨t,by rw [← Category.assoc,f]; rfl⟩
  · intro Z r t e c
    have rel (z : Z ⟶ Y) : minors (fun j => (s j).pull (z ≫ i ≫ a)) (z ≫ i ≫ b) = ⊥ := by
      rw [← Category.assoc,← Category.assoc,← eq,Idl.pull_comp,zero,Idl.pull_bot]
    have e' := minors_unique (by rw [pull]; exact c) (rel r)
      (u':=t ≫ i ≫ b) (by rw [e]; exact rel t)
    have : Mono i := (Sch.mono_scheme_iff _).mp inferInstance
    exact (cancel_mono i).mp (Sch.hom_ext fun f x =>
      Prod.ext (congr($(e).app f x)) (congr($(e').app f x)))

open Sch

variable {I : Idl X} {u : Y ⟶ X} {f : R →+* S}

lemma cart_probe {x : X.pt f} (h : Cart (I.val x)) :
    (I.pull (X.ofPt x)).Cartier := by
  let c : (spec f).AffChart := ⟨S,f,specId f,inferInstance⟩
  refine Idl.cartier_of_chart (fun p => ⟨c,(c.mem_opens p).mpr
    (((spec f).probe (specId f)).surjective p), ?_⟩)
  change Cart (I.val ((X.ofPt x).app _ (specId f)))
  rwa [X.ofPt_app_id]

namespace IsBlow

lemma point (h : IsBlow I u) (x : X.pt f) (c : Cart (I.val x)) :
    ∃! y, u.app _ y = x := by
  obtain ⟨v,e⟩ := h.lift _ (cart_probe c)
  refine ⟨v.app _ (specId f), (congr($(e).app _ (specId f))).trans (X.ofPt_app_id x),fun y g => ?_⟩
  have w : v = Y.ofPt y := h.unique (by rw [ofPt_comp,e,g]) (by rw [e]; exact cart_probe c)
  rw [w,Y.ofPt_app_id]

variable {k : Type} [Field k] {X Y : Sch k} {I : Idl X} {u : Y ⟶ X}

lemma stalk (h : IsBlow I u) {p q} (a : im u q = p) {e}
    (b : (I.pull u).st q = Ideal.span {e}) :
    LocalBlow (I.st p) (sm u a) e := by
  refine ⟨(Idl.st_pull I u a).symm.trans b,(h.exc q).reg b.le, ?_⟩
  intro T _ _ _ r sur v w c
  obtain ⟨y,d,_⟩ := h.point (X.mapPts v (X.localPt p))
    (by change Cart (I.val (X.map _ _ _)); rw [← I.nat]; exact c)
  change u.onPts _ y = _ at d
  have m : Y.mapPts r y = Y.localPt q :=
    (h.point _ (h.exc q)).unique (show u.onPts _ _ = u.onPts _ _ from by
      rw [NatHom.onPts_mapPts,d,mapPts_mapPts,w,sm_pt]) rfl
  have := IsLocalHom.of_surjective r.toRingHom sur
  have z : Y.support y = q :=
    (support_map r.toRingHom _ y).symm.trans ((congrArg Y.support m).trans (Y.support_localPt q))
  obtain ⟨s,rfl⟩ := exists_mapPts_localPt (x:=y) (p:=q) (by rw [z])
  refine ⟨s,Y.localPt_inj' q (by rw [mapPts_id,← mapPts_mapPts,m]),
    X.localPt_inj' p (by rw [← mapPts_mapPts,sm_pt,← NatHom.onPts_mapPts,d])⟩

end IsBlow

lemma blow_smooth {k : Type} [Field k] [CharZero k]
    {X : Sch k} [Smooth X.scheme.hom] (h : QProj X) {I : Idl X} (c : I.Neat) :
    ∃ (Y : Sch k) (u : Y ⟶ X), IsBlow I u ∧ QProj Y ∧ Smooth Y.scheme.hom ∧
      IsProper u.scheme.left := by
  obtain ⟨Y,ι,_,i,_,g⟩ := exists_blow h I
  have qp := (h.prod (.ps _ ι)).of_immersion i
  have : Smooth (X.prod (PS k ι)).scheme.hom :=
    GeoOps.prop_prod @Smooth ‹_› inferInstance
  have : IsProper (X.prodFst (PS k ι)).scheme.left := prodFst_prop @IsProper inferInstance
  have := qp.lft
  refine ⟨Y,_,g,qp,smooth_iff.mpr (fun p => ?_),?_⟩
  · obtain ⟨_,b,_⟩ := g.exc p
    obtain ⟨_,d⟩ := exists_defines i
    exact (g.stalk rfl b).smooth (c _) _ (d.surj rfl)
  · rw [Sch.scheme_comp, Over.comp_left]
    infer_instance

namespace IsBlow

lemma iso (h : IsBlow I u) {v : Z ⟶ X} (g : IsBlow I v) :
    ∃ e : Y ≅ Z, e.hom ≫ v = u := by
  obtain ⟨a,e⟩ := g.lift u h.exc
  obtain ⟨b,f⟩ := h.lift v g.exc
  refine ⟨⟨a,b,Eq.symm (h.unique ?_ h.exc),Eq.symm (g.unique ?_ g.exc)⟩,e⟩
  · rw [Category.assoc, f,e,Category.id_comp]
  · rw [Category.assoc, e,f,Category.id_comp]

lemma pull_open (h : IsBlow I u) {p : W ⟶ Y} {q : W ⟶ Z} {v : Z ⟶ X}
    [IsOpenImmersion v.scheme.left] (s : PtPullback p q u v) :
    IsBlow (I.pull v) q where
  exc := by
    have := MorphismProperty.of_isPullback (P:=@IsOpenImmersion) s.scheme.flip ‹_›
    rw [← Idl.pull_comp, ← s.w,Idl.pull_comp]
    exact h.exc.pull_open p
  lift b c := by
    obtain ⟨a,e⟩ := h.lift (b ≫ v) c
    exact (s.pb.exists_lift _ _ e).imp fun _ => And.right
  unique e c := by
    apply s.pb.hom_ext (h.unique ?_ ?_) e
    · simp only [Category.assoc,s.w]; rw [← Category.assoc,e,Category.assoc]
    · rw [Category.assoc,s.w]; exact c

lemma square (h : IsBlow I u) {q : W ⟶ Z} {v : Z ⟶ X}
    [IsOpenImmersion v.scheme.left] (g : IsBlow (I.pull v) q) :
    ∃ p, PtPullback p q u v := by
  obtain ⟨e,m⟩ := (h.pull_open (fiberSquare u v)).iso g
  exact ⟨e.inv ≫ fiberFst u v, .of ((fiberSquare u v).pb.of_iso e
    (.refl _) (.refl _) (.refl _) (by simp) m.symm rfl rfl)⟩

lemma id (h : I.Cartier) : IsBlow I (𝟙 X) :=
  ⟨h,fun v _ => ⟨v,rfl⟩,fun e _ => e⟩

lemma away (h : IsBlow I u) {v : Z ⟶ X} (unit : I.pull v = ⊤) :
    ∃ t, PtPullback t (𝟙 Z) u v := by
  obtain ⟨t,w⟩ := h.lift v (by rw [unit]; exact fun _ => Cart.top)
  refine ⟨t,w,fun _ e => e,fun y z m => ⟨z,?_,rfl⟩⟩
  have c : Cart ((I.pull v).val z) := by rw [unit]; exact Cart.top
  exact (h.point _ c).unique (congr($(w).app _ z)) m

end IsBlow

abbrev Op (u : Y ⟶ X) := IsOpenImmersion u.scheme.left

lemma op_id : Op (𝟙 X) := by
  rw [Op,scheme_id,Over.id_left]; infer_instance

lemma op_comp (v : Z ⟶ Y) (u : Y ⟶ X) [Op v] [Op u] : Op (v ≫ u) := by
  rw [Op,scheme_comp,Over.comp_left]
  infer_instance

lemma op_pb {p : W ⟶ Y} {q : W ⟶ Z} {v : Z ⟶ X} [Op v] (h : PtPullback p q u v) :
    Op p :=
  MorphismProperty.of_isPullback (P:=@IsOpenImmersion) h.scheme.flip ‹_›

lemma mem_pb {p : W ⟶ Y} {q : W ⟶ Z} {v : Z ⟶ X} (h : PtPullback p q u v)
    (y : Y.scheme.left) :
    y ∈ Set.range (im p) ↔ im u y ∈ Set.range (im v) := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [← im_comp,h.w,im_comp]
    exact Set.mem_range_self _
  · rintro ⟨z,e⟩
    obtain ⟨x,g,_⟩ := Scheme.exists_preimage_of_isPullback h.scheme y z e.symm
    exact ⟨x,g⟩

lemma lift_op (u : Y ⟶ X) [Op u] {v : Z ⟶ X}
    (range : ∀ p, im v p ∈ Set.range (im u)) :
    ∃ a : Z ⟶ Y, a ≫ u = v := by
  let P := OpenSub.ofHom u
  let a := P.lift v (fun x => (P.contains_app_iff v x).mpr fun p _ => by
    unfold P; rw [OpenSub.opens_ofHom]; exact range p)
  refine ⟨a ≫ (OpenSub.isoOfHom u).inv,?_⟩

  let e : Y ≅ P.obj := OpenSub.isoOfHom u
  change ((a ≫ e.inv) ≫ (e.hom ≫ P.ι)) = v
  rw [Category.assoc,Iso.inv_hom_id_assoc]; rfl

lemma exists_op {s : Set X.scheme.left} (h : IsOpen s) :
    ∃ (U : Sch R) (u : U ⟶ X), Op u ∧ Set.range (im u) = s := by
  obtain ⟨U,u,g,e⟩ := exists_open_range (X:=X) ⟨s,h⟩
  exact ⟨U,u,g,e⟩

lemma Idl.unit (I : Idl X) (u : Y ⟶ X) :
    I.pull u = ⊤ ↔ ∀ p, im u p ∉ I.V := by
  rw [← top_le_iff]
  exact forall_congr' fun p => by rw [← I.mem_pull,Idl.not_mem,← top_le_iff]; rfl

lemma col_mul_of {A B : Ideal R} (h : Principal B) (le : A ≤ B) :
    col A B * B = A := by
  obtain ⟨x,rfl⟩ := h
  apply le_antisymm (le_col.mp le_rfl)
  intro y m
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp (le m)
  rw [mul_comm x z] at m ⊢
  exact Ideal.mem_mul_span_singleton.mpr ⟨z,col_span.mpr m,rfl⟩

lemma Idl.LP.div [IsNoetherianRing R] {I J : Idl X} (p : J.LP) (h : QProj X) (le : I ≤ J) :
    (I.quotient J) * J = I := by
  refine Idl.ext fun z => ?_
  rw [Idl.st_mul,Idl.st_quotient h]
  exact col_mul_of (p z) (le z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
