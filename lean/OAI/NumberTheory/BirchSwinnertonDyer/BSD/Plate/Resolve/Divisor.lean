module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Closed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.ZCocycle

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory
open Sch LineBundle LineMod

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {X Y : Sch R} {f : R →+* S} {L M : LineBundle X}

lemma germ_ext {u v : X ⟶ Y}
    (h : ∀ p, u.app _ (X.localPt p) = v.app _ (X.localPt p)) :
    u = v := by
  apply hom_ext_local
  intro S _ _ f x
  obtain ⟨i,e,z,_⟩ := exists_map_localPt_of_eq (x:=x) rfl
  rw [← z,u.naturality,v.naturality,h]

lemma germ_glue (z : ∀ p, Y.pts (X.stalk p))
    (h : ∀ p, ∃ c : X.AffChart, p ∈ c.opens ∧ ∃ y : Y.pt c.a,
      ∀ q (m : q ∈ c.opens), Y.map _ (c.germ_a m) y = z q) :
    ∃ u : X ⟶ Y, ∀ p, u.app _ (X.localPt p) = z p := by
  choose c mem y eq using h
  have cover : IsCover (fun p => (c p).hom) :=
    ⟨fun _ => inferInstance,fun p => ⟨p,by rw [AffChart.range_hom]; exact mem p⟩⟩
  have loc {S : Type} [CommRing S] {f : R →+* S} (p q) (i : X.stalk q →+* S)
      (e : i.comp (algebraMap R _) = f) (m : q ∈ (c p).opens)
      (j : (spec (c p).a).pt f) (hj : (c p).hom.app _ j = X.map i e (X.localPt q)) :
      (Y.ofPt (y p)).app _ j = Y.map i e (z q) := by
    rw [← eq p q m]
    let a := (spec (c p).a).map i e ⟨_,(c p).germ_a m⟩
    have w : j = a := (c p).hom.app_injective_of_mono _ (by
      rw [hj]; dsimp only [a]; rw [NatHom.naturality]
      exact congrArg _ ((c p).map_germ m).symm)
    rw [w]; dsimp only [a]; rw [NatHom.naturality]; rfl
  refine (cover.exists_glue (fun p => Y.ofPt (y p)) ?_).imp (fun u hu p => ?_)
  · intro p r S _ f j k e
    refine pt_ext_local fun l => ?_
    rw [← NatHom.naturality, ← NatHom.naturality]
    replace e := congrArg (X.map l rfl) e
    rw [← NatHom.naturality, ← NatHom.naturality] at e
    generalize (spec (c p).a).map l _ j = j' at *
    generalize (spec (c r).a).map l _ k = k' at *
    let x := (c p).hom.app _ j'
    obtain ⟨i,a,w,_⟩ := exists_map_localPt_of_eq (x:=x) rfl
    refine (loc p _ i a ?_ j' w.symm).trans (loc r _ i a ?_ k' (w.trans e).symm).symm
    · exact ((c p).contains_iff x).mp (((c p).contains_iff_range x).mpr ⟨_,rfl⟩)
    · exact ((c r).contains_iff x).mp (((c r).contains_iff_range x).mpr ⟨_,e.symm⟩)

  · rw [← (c p).map_germ (mem p), ← eq p p (mem p)]
    exact congr($(hu p).app _ ⟨_,(c p).germ_a (mem p)⟩)

lemma section_ext {s t : L.Section}
    (h : ∀ p, s.app (X.localPt p) = t.app (X.localPt p)) : s = t :=
  Section.hom_injective (germ_ext (fun p => by rw [Section.hom_app,Section.hom_app,h]))

lemma section_glue
    (P : ∀ p, L.fiber (X.localPt p) → Prop)
    (loc : ∀ p, ∃ c : X.AffChart, p ∈ c.opens ∧ ∃ y : L.fiber c.pt,
      ∀ q (m : q ∈ c.opens), P q (L.map _ _ (c.map_germ m) y))
    (uniq : ∀ p x y, P p x → P p y → x = y) :
    ∃ s : L.Section, ∀ p, P p (s.app (X.localPt p)) := by
  choose z h using show ∀ p, ∃ x, P p x from fun p => by
    obtain ⟨_,m,_,r⟩ := loc p
    exact ⟨_,r p m⟩
  obtain ⟨u,hu⟩ := germ_glue (Y:=L.vectors) (fun p => ⟨_,z p⟩) (fun p => by
    obtain ⟨c,m,y,r⟩ := loc p
    exact ⟨c,m,⟨_,y⟩,fun q n => (L.mapVec_mk _ _ (c.map_germ n) y).trans
      (by rw [uniq _ _ _ (r q n) (h q)])⟩)
  have a : u ≫ L.vectorProj = 𝟙 _ := germ_ext fun p => by
    rw [Sch.comp_app,hu]; rfl
  obtain ⟨s,rfl⟩ := L.exists_vectorLift a
  change L.Section at s
  exact ⟨s, fun p => (eq_of_heq (VecRaw.mk.inj (hu p)).2).symm ▸ h p⟩

def Cart (I : Ideal S) : Prop :=
  ∃ x, I = Ideal.span {x} ∧ IsRegular x

namespace Cart

variable {I J K : Ideal S}

lemma principal (h : Cart I) : Principal I :=
  h.imp (fun _ => And.left)

lemma reg (h : Cart I) {x : S} (e : I ≤ Ideal.span {x}) : IsRegular x := by
  obtain ⟨y,rfl,g⟩ := h
  obtain ⟨_,rfl⟩ := Ideal.span_singleton_le_span_singleton.mp e
  exact g.of_mul_left

lemma mono (h : Cart I) (e : I ≤ J) (p : Principal J) : Cart J := by
  obtain ⟨x,rfl⟩ := p
  exact ⟨_,rfl,h.reg e⟩

lemma one : Cart (1 : Ideal S) := ⟨1,by simp,isUnit_one.isRegular⟩

lemma top : Cart (⊤ : Ideal S) := by rw [← Ideal.one_eq_top]; exact one

lemma mul (h : Cart I) (g : Cart J) : Cart (I * J) := by
  obtain ⟨x,rfl,r⟩ := h
  obtain ⟨y,rfl,s⟩ := g
  exact ⟨_,Ideal.span_singleton_mul_span_singleton _ _,r.mul s⟩

lemma pow (h : Cart I) (n : ℕ) : Cart (I ^ n) := by
  induction n with
  | zero => simpa using (one (S:=S))
  | succ n ih => rw [_root_.pow_succ]; exact ih.mul h

lemma col_mul (h : Cart I) (J : Ideal S) : col (J * I) I = J := by
  obtain ⟨x,rfl,r⟩ := h
  ext y
  simp [col_span,Ideal.mem_mul_span_singleton,r.right.eq_iff]

lemma cancel (h : Cart I) : J * I ≤ K * I ↔ J ≤ K := by
  rw [← le_col,h.col_mul]

lemma cancel_eq (h : Cart I) : J * I = K * I ↔ J = K := by
  simp only [le_antisymm_iff,h.cancel]

lemma map (h : Cart I) {F : Type*} [FunLike F S T] [RingHomClass F S T]
    (f : F) (b : Function.Bijective f) : Cart (I.map f) := by
  obtain ⟨x,rfl,r⟩ := h
  refine ⟨f x, by rw [Ideal.map_span, Set.image_singleton], ?_⟩
  rw [Commute.isRegular_iff (fun _ => mul_comm ..)]
  rintro y z e
  obtain ⟨y,rfl⟩ := b.2 y
  obtain ⟨z,rfl⟩ := b.2 z
  simp only [← map_mul,b.1.eq_iff,r.left.eq_iff] at e
  rw [e]

end Cart

def Idl.LP (I : Idl X) : Prop :=
  ∀ p, Principal (I.st p)

/-- Stalk condition. For ideals locally finitely generated,
equivalent to effective Cartier divisor. -/
def Idl.Cartier (I : Idl X) : Prop :=
  ∀ p, Cart (I.st p)

lemma sign_lp (s : L.Section) : (sign s).LP :=
  sign_principal s

lemma Idl.Cartier.lp {I : Idl X} (h : I.Cartier) : I.LP :=
  fun p => (h p).principal

lemma Idl.Cartier.pull_open {I : Idl X} (h : I.Cartier)
    (u : Y ⟶ X) [IsOpenImmersion u.scheme.left] : (I.pull u).Cartier := by
  intro q
  rw [I.st_pull u rfl]
  exact (h _).map _ (sm_open _ _)

private lemma germ_cancel {s : L.Section} (h : (sign s).Cartier)
    (p : X.scheme.left) (a b : M.fiber (X.localPt p))
    (e : tmul (s.app (X.localPt p)) a = tmul (s.app (X.localPt p)) b) :
    a = b := by
  let d : (L.fiber (X.localPt p)).Frame := Classical.ofNonempty
  let g : (M.fiber (X.localPt p)).Frame := Classical.ofNonempty
  exact g.coord.injective (((h p).reg (sign_coord s d).le).left
    (by dsimp only; rw [← Frame.coord_mul,e,Frame.coord_mul]))

lemma section_cancel {s : L.Section} (h : (sign s).Cartier)
    {a b : M.Section} (e : s.mul a = s.mul b) : a = b :=
  section_ext fun p => germ_cancel h p _ _ (congr($(e).app (X.localPt p)))

lemma section_dvd {s : L.Section} (h : (sign s).Cartier)
    {t : (L * M).Section} (le : sign t ≤ sign s) :
    ∃ a : M.Section, s.mul a = t := by
  refine (section_glue
    (fun p y => tmul (s.app (X.localPt p)) y = t.app (X.localPt p)) (fun p => ?_)
    (fun p x y ex ey => germ_cancel h p x y (ex.trans ey.symm))).imp
    (fun _ z => section_ext z)
  obtain ⟨d,m,_,⟨D⟩⟩ := L.exists_frame_chart_le (p:=p) (V:=⊤) trivial
  obtain ⟨c,n,sub,⟨g⟩⟩ := M.exists_frame_chart_le m
  let f := (L.map _ _ (AffChart.map_res (show c ≤ d from sub))).frame D

  obtain ⟨a,z⟩ := Ideal.span_singleton_le_span_singleton.mp
    ((sign_coord t (f.mul g)).ge.trans ((Idl.val_mono le _).trans (sign_coord s f).le))
  obtain ⟨y,rfl⟩ := g.coord.surjective a
  have e : tmul (s.app c.pt) y = t.app c.pt :=
    (f.mul g).coord.injective (by rwa [Frame.coord_mul,eq_comm])
  refine ⟨c,n,y,fun q r => ?_⟩
  rw [← t.naturality _ _ (c.map_germ r),← e, ← s.naturality _ _ (c.map_germ r)]
  exact (Trans.tensor_tmul ..).symm

def strip (L M : LineBundle X) : (L*(L⁻¹*M)).Iso M :=
  (Iso.assoc ..).symm.trans (((Iso.mulInv L).tensor (.refl M)).trans (.lid M))

lemma section_div {s : L.Section} (h : (sign s).Cartier)
    {t : M.Section} (le : sign t ≤ sign s) :
    ∃ a, (strip L M).sections (s.mul a) = t :=
  (section_dvd h ((sign_iso (strip L M).symm t).le.trans le)).imp
    (fun _ e => (strip L M).sections.eq_symm_apply.mp e)

lemma cut_div {c d : Cut X} (h : (sign c.s).Cartier)
    (le : sign d.s ≤ sign c.s) :
    ∃ a : Cut X, Nonempty ((c*a).Iso d) := by
  obtain ⟨y,e⟩ := section_div h le
  exact ⟨⟨_,y⟩,⟨⟨_,e⟩⟩⟩

lemma cut_sign {c d : Cut X} (e : c.Iso d) : sign c.s = sign d.s :=
  (sign_iso e.e c.s).symm.trans (congrArg sign e.respects)

lemma sign_frame {s : L.Section} (e : sign s = ⊤) : s.IsFrame :=
  (s.isFrame_iff).mpr fun x => (sign_unit s x).mp (by rw [e]; rfl)

lemma cut_unit {c : Cut X} (h : sign c.s = ⊤) : Nonempty (c.Iso 1) :=
  ⟨⟨(sign_frame h).trivialize,Section.ext (fun _ => (sign_frame h).trivialize_val _)⟩⟩

lemma cut_iso {c d : Cut X} (h : (sign c.s).Cartier)
    (e : sign c.s = sign d.s) : Nonempty (c.Iso d) := by
  obtain ⟨a,⟨i⟩⟩ := cut_div h e.ge
  have r : sign a.s * sign c.s = 1 * sign c.s :=
    (mul_comm ..).trans ((sign_mul ..).symm.trans
      ((cut_sign i).trans (by rw [e,one_mul])))
  have z := sign_frame ((Idl.ext (fun p => (h p).cancel_eq.mp
    (congrArg (fun I => I.st p) r))).trans Idl.one_eq)
  let j := ((Iso.refl c.L).tensor z.trivialize).trans (.rid _)
  have eq : j.sections (c.s.mul a.s) = c.s := Section.ext fun x => by
    change LineMod.rid _ (LineMod.tcongr _ _ (tmul _ _)) = _
    rw [tcongr_tmul, rid_tmul]
    change z.trivialize.app x (a.s.app x) • c.s.app x = c.s.app x
    rw [z.trivialize_val x, one_smul]
  let l : (c*a).Iso c := ⟨j,eq⟩
  exact ⟨l.symm.trans i⟩

private abbrev Scalars (X : Sch R) := (1 : LineBundle X).Section

private abbrev av (s : Scalars X) (x : X.pt f) : S := s.app x

private lemma scalar_div (s t : Scalars X) (h : (sign s).Cartier) (e : sign t ≤ sign s) :
    ∃ a : Scalars X, ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f),
      av s x * av a x = av t x := by
  obtain ⟨a,w⟩ := section_dvd h ((sign_iso (Iso.lid _).symm t).le.trans e)
  replace w := (Iso.lid _).sections.eq_symm_apply.mp w
  refine ⟨a,fun x => ?_⟩
  rw [← w]
  exact (lid_tmul (L:=1) (av s x) (av a x)).symm

section Ratio

structure Fabric (I : Idl X) where
  cart : I.Cartier
  c (p : X.scheme.left) : X.AffChart
  mem (p) : p ∈ (c p).opens
  a (p) : (c p).S
  gen (p) : I.val (c p).pt = Ideal.span {a p}

namespace Fabric

variable {I : Idl X} (F : Fabric I)

private def P (i : X.scheme.left) : X.OpenSub := OpenSub.ofOpens (F.c i).opens

variable {i j k : X.scheme.left} {x : X.pt f}

private def num (s : (F.c i).contains x) : S :=
  (F.c i).lift s (F.a i)

private lemma num_eq (s : (F.c i).contains x) :
    I.val x = Ideal.span {F.num s} := by
  nth_rw 1 [← (F.c i).map_lift s]
  rw [ ← I.nat, F.gen, Ideal.map_span, Set.image_singleton]
  rfl

private lemma num_map (s : (F.c i).contains x) {g : R →+* T}
    (r : S →+* T) (e : r.comp f = g) {y} (w : X.map r e x = y) (t : (F.c i).contains y) :
    r (F.num s) = F.num t := by
  subst y
  exact congr($( (F.c i).lift_map s r e ) (F.a i)).symm

private def numS {U : X.OpenSub} (h : U ≤ F.P i) : Scalars U.obj where
  app z := F.num (OpenSub.contains_mono h z.property)
  naturality r e w := F.num_map _ r e (congrArg Subtype.val w) _

private lemma num_sign {U : X.OpenSub} (h : U ≤ F.P i) :
    sign (F.numS h) = I.pull U.ι :=
  Idl.ext_val fun _ => (coeff_one _).trans (F.num_eq _).symm

private lemma pair (i j : X.scheme.left) :
    ∃ r : Scalars (F.P i ⊓ F.P j).obj,
    ∀ {S : Type} [CommRing S] {f : R →+* S} {x : X.pt f} (s : (F.c i).contains x) (t : (F.c j).contains x),
      F.num s * av r ⟨_,(OpenSub.contains_inf ..).mpr ⟨s,t⟩⟩ = F.num t := by
  obtain ⟨r,h⟩ := scalar_div
    (F.numS (show F.P i ⊓ F.P j ≤ F.P i from inf_le_left))
    (F.numS inf_le_right) (by rw [F.num_sign]; exact F.cart.pull_open _)
    (by rw [F.num_sign,F.num_sign])
  exact ⟨r, fun s t => h ⟨_,(OpenSub.contains_inf ..).mpr ⟨s,t⟩⟩⟩

private def ratio (s : (F.c i).contains x) (t : (F.c j).contains x) : S :=
  av (F.pair i j).choose ⟨_,(OpenSub.contains_inf ..).mpr ⟨s,t⟩⟩

private lemma equation (s : (F.c i).contains x) (t : (F.c j).contains x) :
    F.num s * F.ratio s t = F.num t :=
  (F.pair i j).choose_spec s t

private lemma nat (s : (F.c i).contains x) (t : (F.c j).contains x)
    {g : R →+* T} (r : S →+* T) (e : r.comp f = g)
    {y} (w : X.map r e x = y) (a : (F.c i).contains y) (b : (F.c j).contains y) :
    r (F.ratio s t) = F.ratio a b :=
  (F.pair i j).choose.naturality _ _ (Subtype.ext w)

private lemma law_local [IsLocalRing S]
    (s : (F.c i).contains x) (t : (F.c j).contains x) (u : (F.c k).contains x) :
    F.ratio s s = 1 ∧ F.ratio s t * F.ratio t u = F.ratio s u := by
  obtain ⟨r,e,w,_⟩ := exists_map_localPt_of_eq (x:=x) rfl
  have lift (i) (s : (F.c i).contains x) :=
    (F.c i).contains_localPt.mpr (((F.c i).contains_iff _).mp s)
  simp only [← F.nat (lift i s) (lift i s) r e w s s,
    ← F.nat (lift i s) (lift j t) r e w s t,
    ← F.nat (lift j t) (lift k u) r e w t u,
    ← F.nat (lift i s) (lift k u) r e w s u]
  have inj := ((F.cart _).reg (F.num_eq (lift i s)).le).left
  rw [← map_one r, ← map_mul]
  exact ⟨congrArg r (inj (by dsimp; rw [F.equation,mul_one])),
    congrArg r (inj (by dsimp; rw [← mul_assoc,F.equation,F.equation,F.equation]))⟩

private lemma ext_scalar {x y : S}
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (r : S →+* T), r x = r y) : x = y :=
  Module.eq_of_localization_maximal (fun P _ => Localization.AtPrime P)
    (fun _ _ => Algebra.linearMap S _) x y (fun _ _ => h (algebraMap _ _))

private lemma diag (s : (F.c i).contains x) : F.ratio s s = 1 :=
  ext_scalar fun r => by
    have a := (F.c i).contains_map s r rfl
    rw [map_one,F.nat s s _ _ rfl a a]
    exact (F.law_local a a a).1

private lemma law (s : (F.c i).contains x) (t : (F.c j).contains x)
    (u : (F.c k).contains x) :
    F.ratio s t * F.ratio t u = F.ratio s u :=
  ext_scalar fun r => by
    have a := (F.c i).contains_map s r rfl
    have b := (F.c j).contains_map t r rfl
    have d := (F.c k).contains_map u r rfl
    rw [map_mul,F.nat s t _ _ rfl a b,F.nat t u _ _ rfl b d,F.nat s u _ _ rfl a d]
    exact (F.law_local a b d).2

private def cocycle : ZCocycle F.P where
  g s t := ⟨F.ratio s t,F.ratio t s,
    (F.law s t s).trans (F.diag s),(F.law t s t).trans (F.diag t)⟩
  naturality r _ _ s t := Units.ext (F.nat s t _ _ r.comm (has_map F.P r s) (has_map F.P r t)).symm
  cocycle s t u := Units.ext (F.law s t u)

include F in
lemma cut : ∃ c : Cut X, sign c.s = I := by
  obtain ⟨L,⟨b⟩⟩ := F.cocycle.effective fun p =>
    ⟨p, by simpa [P] using F.mem p⟩

  have a (p) := (F.c p).contains_localPt.mpr (F.mem p)
  let fr (p) := b.frame (p:=Arg.of (X.localPt p)) (i:=p) (a p)
  obtain ⟨z,h⟩ := section_glue
    (fun p y => y = F.num (a p) • (fr p).val) (fun p => by
      have s := (F.c p).contains_pt
      refine ⟨_,F.mem p,F.num s • (b.frame (p:=Arg.of (F.c p).pt) (i:=p) s).val,
        fun q m => ?_⟩
      have t := (F.c p).contains_localPt.mpr m
      rw [Trans.map_smul,F.num_map s _ _ ((F.c p).map_germ m) t]
      let d := b.frame (p:=Arg.of (X.localPt q)) (i:=p) t
      have e : F.ratio t (a q) • (fr q).val = d.val := by
        have h := d.ratio_smul (fr q)
        rw [show d.ratio (fr q) = _ from b.ratio _ _] at h
        exact congrArg Frame.val h
      calc
        _ = F.num t • d.val := congrArg _ (congrArg Frame.val
            (b.naturality (Arg.hom _ _ ((F.c p).map_germ m)) (i:=p) s))
        _ = _ := by rw [← e, ← mul_smul,F.equation])
    (fun _ _ _ e g => e.trans g.symm)
  refine ⟨⟨L,z⟩, Idl.ext (fun p => (sign_coord z (fr p)).trans ?_)⟩
  rw [h,map_smul,Frame.coord_val,smul_eq_mul,mul_one]
  exact (F.num_eq (a p)).symm

end Fabric
end Ratio

lemma Cart.localized [Algebra S T] (M : Submonoid S) [IsLocalization M T]
    {I : Ideal S} (h : Cart I) : Cart (I.map (algebraMap S T)) := by
  obtain ⟨x,rfl,g⟩ := h
  rw [Ideal.map_span,Set.image_singleton]
  refine ⟨_,rfl,?_⟩
  rw [Commute.isRegular_iff (fun _ => mul_comm ..)]
  intro a b e
  dsimp at e
  obtain ⟨y,z,d,ay,bz⟩ := IsLocalization.surj₂ M T a b
  obtain ⟨c,w⟩ := IsLocalization.exists_of_eq (M:=M) (show (algebraMap S T) (x*y) =
    (algebraMap S T) (x*z) by rw [map_mul,map_mul,← ay,← bz,← mul_assoc,e,mul_assoc])
  rw [mul_left_comm _ x,mul_left_comm _ x] at w
  exact (IsLocalization.map_units T d).isRegular.right (by
    dsimp; rw [ay,bz]
    exact (IsLocalization.map_units T c).isRegular.left
      (by dsimp; rw [← map_mul, ← map_mul,g.left w]))

namespace Idl

variable {I : Idl X}

lemma cartier_of_chart (loc : ∀ p, ∃ c : X.AffChart,
    p ∈ c.opens ∧ Cart (I.val c.pt)) : I.Cartier := by
  intro p
  obtain ⟨c,m,h⟩ := loc p
  let := (c.germ m).toAlgebra
  have := c.stalk_isLocalization m
  rw [← I.germ c m]
  exact h.localized (c.prime m).asIdeal.primeCompl

lemma cut_of_chart (h : I.Cartier)
    (loc : ∀ p, ∃ c : X.AffChart, p ∈ c.opens ∧ Principal (I.val c.pt)) :
    ∃ c : Cut X, sign c.s = I := by
  unfold Principal at loc
  choose c m a e using loc
  exact Fabric.cut ⟨h,c,m,a,e⟩

lemma shrink_principal (c : X.AffChart) {p} (m : p ∈ c.opens)
    (fg : (I.val c.pt).FG) (h : Principal (I.st p)) :
    ∃ d ≤ c, p ∈ d.opens ∧ Principal (I.val d.pt) := by
  let := (c.germ m).toAlgebra
  have := c.stalk_isLocalization m
  obtain ⟨x,hx⟩ := h
  rw [← I.germ c m] at hx
  obtain ⟨⟨y,s⟩,e⟩ := (IsLocalization.mem_map_algebraMap_iff
    (c.prime m).asIdeal.primeCompl _).mp (hx.ge (Ideal.mem_span_singleton_self x))
  obtain ⟨r,hr,ne⟩ := SetLike.not_le_iff_exists.mp
    ((germ_le c m _ (Ideal.span {y.val}) fg).mp (by
      rw [hx,Ideal.span_le,Set.singleton_subset_iff]
      refine ((Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ s))).mp ?_
      rw [mul_comm,e]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)))

  refine ⟨_,c.away_le r,(c.away r).contains_localPt.mp
    ((c.contains_away_iff r (c.contains_localPt.mpr m)).mpr ((c.unit_germ m r).mpr ne)),?_⟩
  let d := c.away r
  let j := AffChart.res (c.away_le r)
  have eq : (I.val c.pt).map j = I.val d.pt :=
    (I.nat _ _ (AffChart.res_a (c.away_le r))).trans (congrArg _ (AffChart.map_res _))
  have unit : IsUnit (j r) := by
    dsimp only [j]; rw [c.res_away]
    exact IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away r) _
  refine ⟨j y, eq.symm.trans (le_antisymm
    (Ideal.map_le_iff_le_comap.mpr (fun z hz => ?_))
    ((Ideal.span_le.trans Set.singleton_subset_iff).mpr (Ideal.mem_map_of_mem j y.property)))⟩
  refine Ideal.mem_comap.mpr ((Ideal.unit_mul_mem_iff_mem _ unit).mp ?_)
  have n := Ideal.mem_map_of_mem j (mem_col.mp hr z hz)
  rwa [Ideal.map_span,Set.image_singleton,map_mul] at n

lemma Cartier.cut (h : I.Cartier)
    (fg : ∀ p, ∃ c : X.AffChart, p ∈ c.opens ∧ (I.val c.pt).FG) :
    ∃ c : Cut X, sign c.s = I :=
  cut_of_chart h (fun p => by
    obtain ⟨c,m,u⟩ := fg p
    exact (shrink_principal c m u (h.lp p)).imp (fun _ => And.right))

variable [IsNoetherianRing R] [LocallyOfFiniteType X.scheme.hom]

lemma pull_cut {u : Y ⟶ X} (h : (I.pull u).Cartier) :
    ∃ c : Cut Y, sign c.s = I.pull u := by
  refine h.cut (fun q => ?_)
  obtain ⟨d,hd⟩ := X.exists_affChart_contains (u.app _ (Y.localPt q))
  obtain ⟨c,m,b⟩ := AffChart.exists_mapsTo hd
  refine ⟨c,c.contains_localPt.mp m,?_⟩
  have := chart_noeth d
  rw [val_pull, ← b.app_pt, ← I.nat]
  exact Ideal.FG.map (IsNoetherian.noetherian _) _

lemma Cartier.exists_cut (h : I.Cartier) : ∃ c : Cut X, sign c.s = I :=
  pull_cut (I:=I) (u:=𝟙 _) h

end Idl

lemma Defines.cut {I : Idl X} {u : Y ⟶ X} (h : Defines I u)
    (loc : ∀ p, ∃ c : X.AffChart, p ∈ c.opens ∧ Cart (I.val c.pt)) :
    ∃ c : Cut X, Cut.CutBy c.single u := by
  obtain ⟨c,rfl⟩ := Idl.cut_of_chart (Idl.cartier_of_chart loc)
    (fun p => (loc p).imp fun _ a => ⟨a.1,a.2.principal⟩)
  exact ⟨c,defines_one.mp h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
