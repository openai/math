module
public import Mathlib.CategoryTheory.Sites.EpiMono
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale.Values
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CharacterClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion

/-!
# Why [m] splits every class: the line bundle calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale

open CategoryTheory AlgebraicGeometry Common
open BSDSpec.Abelian.Etale

variable {Ω : Type} [Field Ω] {m : ℕ}

abbrev pulse (A : AV Ω) (m : ℕ) := (m • 𝟙 A.toGS).space

section
open GS GS.Var

variable [NeZero m] [CharZero Ω] (A : AV Ω)

lemma bi_zero (w : (A.space.prod A.space).Pics) (h : A.BiPrimitive A.toGS w)
    (hw : m • w = 0) : w = 0 := by
  have l : (A.originConst.left A.space).pullCls w = 0 := h.1.leftZero
  refine (A.seeSaw.trivial_iff l).mpr ?_
  intro R _ i y
  obtain ⟨J,e⟩ := A.seeSaw.closed l y
  obtain ⟨S,_,f,hf,z,hz⟩ := (A.nsmul_finiteIsogeny (n := m) (NeZero.ne _)).exact.fpqcEpi y
  let g := f.comp i
  change A.pt g at z
  have s : A.space.sliceCls (Y := A.space) (m • z) w = 0 := by
    change (h.bc g).eval (m • z) = 0
    rw [map_nsmul]
    change m • A.space.sliceCls (Y := A.space) z w = 0
    rw [← map_nsmul, hw,map_zero]
  have sub := (e f).mp (hz ▸ s)
  have sub' : J ≤ RingHom.ker (RingHom.id R) := fun x hx => by
    change x = 0; apply hf.injective; rw [map_zero]; exact sub hx
  simpa using! (e _).mpr sub'

lemma pic_zero (w : A.space.Pics) (hw : m • w = 0) :
    (pulse A m).pullCls w = 0 := by
  have pr : A.Primitive w := by
    intro X a b
    have e := pair_cross w a b
    rw [bi_zero A _ (A.cubical w).biPrimitive (m := m) (by rw [← map_nsmul,hw,map_zero]),
      map_zero,zero_pullCls_local,add_zero, sub_sub] at e
    exact sub_eq_zero.mp e.symm
  change pr.eval _ (m • gen _) = 0
  rw [map_nsmul]
  change m • (gen _).pullCls _ = _
  rw [gen_pullCls,hw]
end

section
open Ctx

def Tuned {X : Sch Ω} (m : ℕ) {C : Ctx X} (w : C.Code) : Prop :=
  ∃ v : ∀ (p : X.Arg), C p → pˣ,
    (∀ p s, v p s ^ m = 1) ∧
    (∀ p s t, w.app s t * v p t = v p s) ∧
    (∀ {p q : X.Arg} (i : p ⟶ q) s, Units.map i.φ.toMonoidHom (v p s) = v q (C.map i s))

variable [NeZero m] [IsAlgClosed Ω]

lemma global_root {X : Sch Ω} (h : X.OnlyScalars) (a : X.Funcˣ) :
    ∃ b, b ^ m = a := by
  obtain ⟨c,hc⟩ := h a.val
  obtain ⟨d,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (NeZero.pos m)
  rw [map_pow] at hc
  have hd : IsUnit (algebraMap Ω X.Func d) :=
    (isUnit_pow_iff (NeZero.ne m)).mp (hc.symm ▸ a.isUnit)
  exact ⟨hd.unit,Units.ext hc⟩

lemma tune {X : Sch Ω} (h : X.OnlyScalars) {C : Ctx X} (w : C.Code)
    (hw : w^m = 1) (hc : w.cl = 0) : Tuned m w := by
  obtain ⟨u,e⟩ := w.exists_recipe (L := 1) (by simpa using hc)
  let k := Recipe.one C
  let v (p : X.Arg) (s : C p) := (u.app s).ratio (k.app s)
  have sc (p s t) : w.app s t * v p t = v p s := by
    unfold v; rw [← e,LineMod.Frame.eq_ratio_iff,mul_smul]
    rw [show k.app s = k.app t from rfl,LineMod.Frame.ratio_smul,u.weight_smul]
  -- Frame naturality as in Recipe.ratio_exists
  have nat {p q : X.Arg} (i : p ⟶ q) (s) :
      Units.map i.φ.toMonoidHom (v p s) = v q (C.map i s) := by
    unfold v
    rw [LineMod.Frame.eq_ratio_iff, ← k.naturality, ← u.naturality,
      ← LineMod.Trans.frame_smul, LineMod.Frame.ratio_smul]
  obtain ⟨a,ha⟩ := C.unit_desc (fun p s => v p s ^ m)
    (fun i s => by rw [map_pow,nat]) (fun p s t => by
      rw [← sc p s t,mul_pow,← Code.pow_app,hw,Code.one_app,one_mul])
  obtain ⟨b,rfl⟩ := global_root (m := m) h a
  refine ⟨fun p s => v p s / p.evalUnit b,
    fun p s => by rw [div_pow,← map_pow,ha p s,div_self'],
    fun p s t => by rw [← mul_div_assoc,sc],
    fun {p q} i s => ?_⟩
  have d : q.evalUnit b = Units.map i.φ.toMonoidHom (p.evalUnit b) :=
    Units.ext (Sch.Arg.eval_map i b.val)
  rw [map_div,nat,← d]

lemma tune_pulse [CharZero Ω] (A : AV Ω) {C : Ctx A.space}
    (w : C.Code) (hw : w^m = 1) :
    Tuned m (Code.pull (pulse A m) w) := by
  refine tune A.seeSaw.scalars _ (by rw [← map_pow,hw,map_one]) ?_
  have k (n : ℕ) : (w^n).cl = n • w.cl := by induction n <;> simp_all [pow_succ,succ_nsmul]
  rw [Code.cl_pull]
  exact pic_zero _ _ (by rw [← k,hw,Code.cl_one])
end

/-! ### Local availability of lifts -/
open Limits
variable {T : Scheme.{0}}

lemma lift_affine [CompactSpace T] (z : Sec (Q m) T) :
    ∃ (S : CommRingCat) (f : Spec S ⟶ T), Etale f ∧ Surjective f ∧ ∃ s, π s = res f z := by
  have : Presheaf.IsLocallySurjective J (proj m).hom :=
    (Sheaf.isLocallySurjective_iff_epi' _ (proj m)).mpr inferInstance
  have h (x : T) : ∃ (U : Scheme.{0}) (u : U ⟶ T), ∃ s,
      π s = res u z ∧ Etale u ∧ x ∈ Set.range u := by
    obtain ⟨U,u,⟨s,e⟩,a,b⟩ := (cover_iff _).mp
      (Presheaf.imageSieve_mem J (proj m).hom z) x
    exact ⟨_,u,s,e,a,b⟩
  choose U u s hs hu cu using h
  let j := Sigma.ι U
  have cover (x : (∐ U : Scheme.{0})) : ∃ i, x ∈ Set.range (Sigma.ι U i) :=
    (sigmaOpenCover U).exists_eq x
  have hj (i) : Etale (Sigma.ι U i) :=
    inferInstanceAs (Etale ((sigmaOpenCover U).f i))
  obtain ⟨t,ht⟩ := assemble (fun {V} (v : V ⟶ ∐ U) a =>
    ∃ i g, g ≫ j i = v ∧ res g (s i) = a)
    (by
      rintro _ _ _ _ ⟨i,g,rfl,rfl⟩ f
      exact ⟨i,f ≫ g,Category.assoc ..,res_comp ..⟩)
    (by
      rintro _ _ _ _ ⟨i,f,rfl,rfl⟩ ⟨k,g,e,rfl⟩
      by_cases eq : k = i
      · subst k
        rw [(cancel_mono (Sigma.ι U i)).mp e]
      · have := isEmpty_of_commSq_sigmaι_of_ne ⟨e⟩ eq
        exact local_ext fun x => isEmptyElim x)
    (fun x =>
      let ⟨i,hi⟩ := cover x
      ⟨_,Sigma.ι U i,⟨s i,i,𝟙 _,Category.id_comp _,res_id _⟩,hj i,hi⟩)
  have et : π t = res (Sigma.desc u) z := by
    refine local_ext fun x => ?_
    obtain ⟨i,hi⟩ := cover x
    refine ⟨_,Sigma.ι U i,?_,hj i,hi⟩
    rw [← π_res,ht _ (s i) ⟨i,𝟙 _,Category.id_comp _,res_id _⟩,
      hs,← res_comp,_root_.CategoryTheory.Limits.Sigma.ι_comp_desc]
  have : Etale (Sigma.desc u) := IsZariskiLocalAtSource.sigmaDesc hu
  have : Surjective (Sigma.desc u) := ⟨fun x =>
    let ⟨y,d⟩ := cu x
    ⟨Sigma.ι U x y,by rw [← Scheme.Hom.comp_apply,_root_.CategoryTheory.Limits.Sigma.ι_comp_desc,d]⟩⟩
  obtain ⟨S,p,a,b⟩ := LocalLift.refine_affine (@Etale) (Sigma.desc u) inferInstance
    (.inr (Scheme.Hom.isOpenMap _))
  exact ⟨_,_,a,b,res p t,by rw [π_res,et,res_comp]⟩

/-! ### Context of all lifts -/

abbrev Lift (z : Sec (Q m) T) := {s // π s = z}

variable {z : Sec (Q m) T}

lemma gap_exists (s t : Lift z) : ∃ c, ι c = s.val - t.val :=
  (π_zero _).mp (by rw [map_sub,s.property,t.property,sub_self])

def gap (s t : Lift z) : Sec (coeff m) T := (gap_exists s t).choose

lemma gap_eq (s t : Lift z) : ι (gap s t) = s.val - t.val :=
  (gap_exists s t).choose_spec

instance : Small.{0} (Lift z) := by
  cases isEmpty_or_nonempty (Lift z)
  · exact inferInstance
  let s := Classical.ofNonempty (α := Lift z)
  refine small_of_injective (f := fun t x => value x (gap t s)) (fun t u h => Subtype.ext ?_)
  have := congrArg ι (value_ext (congrFun h))
  rwa [gap_eq,gap_eq,sub_left_inj] at this

open Signal

variable {X : Sch Ω}
abbrev arrow (p : X.Arg) : Base p ⟶ X.scheme.left := X.probe p.x

lemma arrow_map {p q : X.Arg} (i : p ⟶ q) : spMap i.φ ≫ arrow p = arrow q :=
  (Sch.probe_map i.φ i.base.w p.x).symm.trans (congrArg X.probe i.comm)

namespace Studio
variable (w : Sec (Q m) X.scheme.left) {p q : X.Arg}

abbrev Picks (p : X.Arg) := Shrink.{0} (Lift (res (arrow p) w))

abbrev get : Picks w p ≃ Lift (res (arrow p) w) := (equivShrink _).symm

def move (i : p ⟶ q) (s : Picks w p) : Picks w q :=
  (get w).symm ⟨res (spMap i.φ) (get w s).val,
    by rw [π_res,(get w s).property,← res_comp,arrow_map]⟩

lemma move_val (i : p ⟶ q) (s : Picks w p) :
    (get w (move w i s)).val = res (spMap i.φ) (get w s).val := by
  rw [move,Equiv.apply_symm_apply]

@[instance_reducible]
def room : Ctx X where
  obj := Picks w
  map := move w
  map_id s := (get w).injective (Subtype.ext (by rw [move_val,Sch.Arg.id_φ,spMap_id,res_id]))
  map_map _ _ _ := (get w).injective (Subtype.ext (by
    rw [move_val,move_val,move_val,Sch.Arg.comp_φ,spMap_comp,res_comp]))
  cover p := by
    obtain ⟨S,f,ef,cf,s,e⟩ := lift_affine (res (arrow p) w)
    obtain ⟨g,rfl⟩ : ∃ g : p →+* S, spMap g = f := ⟨_,spMap_spPreimage _⟩
    let i := p.to (.of g)
    exact ⟨_,i,(fpqc_spMap_iff g).mp ⟨⟨cf,inferInstance⟩,inferInstance⟩,
      ⟨(get w).symm ⟨s,e.trans ((res_comp ..).symm.trans (by rw [← arrow_map i]; rfl))⟩⟩⟩

variable [NeZero m] [IsAlgClosed Ω] [CharZero Ω]

def toneCode : (room w).Code where
  app {p} s t := flash p.ι (gap (get w s) (get w t))
  cocycle _ _ _ := by
    rw [← flash_add]; congr 1; apply ι_inj
    rw [map_add,gap_eq,gap_eq,gap_eq,sub_add_sub_cancel]
  naturality {p q} i s t := by
    rw [← flash_map _ _ _ i.base.w]
    congr 1; apply ι_inj
    rw [gap_eq,ι_res,gap_eq,map_sub]
    exact congrArg₂ _ (move_val w i s) (move_val w i t)

lemma toneCode_pow : toneCode w ^ m = 1 :=
  Ctx.Code.ext (fun _ _ _ => (Ctx.Code.pow_app ..).trans (flash_pow ..))
end Studio

lemma arrow_full {p q : X.Arg} (g : Base q ⟶ Base p) (h : g ≫ arrow p = arrow q) :
    ∃ i : p ⟶ q, spMap i.φ = g := by
  obtain ⟨a,rfl⟩ : ∃ a : p →+* q, spMap a = g := ⟨_,spMap_spPreimage _⟩
  unfold arrow at h
  have e : a.comp p.ι = q.ι := spMap_injective (by
    rw [spMap_comp, ← Sch.probe_over p.x, ← Category.assoc,h,Sch.probe_over])
  have c : X.map a e p.x = q.x := X.probe_injective (by rw [Sch.probe_map,h])
  exact ⟨⟨⟨a,e⟩,c⟩,rfl⟩

lemma sec_ext {A : Sh} {s t : Sec A T}
    (h : ∀ (R : CommRingCat) (f : Spec R ⟶ T), res f s = res f t) : s = t := by
  refine local_ext fun x => ?_
  obtain ⟨i,y,rfl⟩ := T.affineCover.exists_eq x
  exact ⟨_,T.affineCover.f i,h _ _,inferInstance,y,rfl⟩

lemma split_with (C : Ctx X) (w : Sec (Q m) X.scheme.left)
    (b : ∀ p, C p → Sec (I m) (Base p))
    (hb : ∀ p s, π (b p s) = res (arrow p) w)
    (indep : ∀ p s t, b p s = b p t)
    (nat : ∀ {p q : X.Arg} (i : p ⟶ q) s, b q (C.map i s) = res (spMap i.φ) (b p s))
    (cover : ∃ p : X.Arg, Etale (arrow p) ∧ Surjective (arrow p) ∧ Nonempty (C p)) :
    δ w = 0 := by
  obtain ⟨p,_,_,s⟩ := cover
  obtain ⟨s⟩ := s
  obtain ⟨t,ht⟩ := descend (arrow p) (b p s) (by
    intro T g k e
    refine sec_ext fun R f => ?_
    rw [← res_comp,← res_comp]
    obtain ⟨_,y,hy⟩ := Sch.exists_probe (X := X) (R := Ω) (S := R) ((f ≫ g) ≫ arrow p)
    let q : X.Arg := .of y
    obtain ⟨i,hi⟩ := arrow_full (q := q) (f ≫ g) hy.symm
    obtain ⟨j,hj⟩ := arrow_full (q := q) (f ≫ k) (by
      rw [Category.assoc,← e,← Category.assoc]
      exact hy.symm)
    rw [← hi,← hj,← nat,← nat]
    exact indep ..)
  exact (δ_zero w).mpr ⟨t,res_inj (arrow p) (by rw [← π_res,ht,hb])⟩

open Studio

lemma arrow_push (u : X ⟶ X) (w : Sec (Q m) X.scheme.left) (p : X.Arg) :
    res (arrow (p.push u)) w = res (arrow p) (res u.scheme.left w) := by
  rw [← res_comp]
  exact congrArg (fun f => res f w) (Sch.probe_app u p.x)

variable [NeZero m] [IsAlgClosed Ω] [CharZero Ω]

lemma split_tuned [CompactSpace X.scheme.left] (u : X ⟶ X) (w : Sec (Q m) X.scheme.left)
    (h : Tuned m (Ctx.Code.pull u (toneCode w))) :
    δ (res u.scheme.left w) = 0 := by
  let C := (room w).pull u
  obtain ⟨v,hv,sc,nat⟩ := h
  choose d hd using fun p s => flash_surj p.ι _ (hv p s)
  refine split_with C _ (fun p s => (get w (p := p.push u) s).val - ι (d p s)) ?_ ?_ ?_ ?_
  · intro p s
    rw [map_sub,(get w s).property,(π_zero _).mpr ⟨_,rfl⟩, sub_zero,arrow_push]
  · intro p s t
    have e : gap (get w (p := p.push u) s) (get w t) + d p t = d p s := flash_inj p.ι (by
      rw [flash_add,hd,hd]; exact sc p s t)
    rw [← e,map_add,gap_eq]
    abel
  · intro p q i s
    have e : d q (C.map i s) = res (spMap i.φ) (d p s) := flash_inj q.ι (by
      rw [hd,← nat,← hd]; exact (flash_map _ _ _ i.base.w _).symm)
    rw [e,map_sub,ι_res]
    exact congrArg (· - _) (move_val w (i.push u) s)
  · obtain ⟨S,f,ef,cf,s,e⟩ := lift_affine (res u.scheme.left w)
    obtain ⟨_,x,rfl⟩ := Sch.exists_probe (X := X) (S := S) f
    let p : X.Arg := .of x
    exact ⟨p,ef,cf,⟨(get w (p := p.push u)).symm ⟨s,e.trans (arrow_push u w p).symm⟩⟩⟩

lemma silent (A : AV Ω) (c : FinH A.scheme.left m) :
    pre m (pulse A m).scheme.left c = 0 := by
  have : CompactSpace A.scheme.left := QuasiCompact.compactSpace_of_compactSpace A.scheme.hom
  obtain ⟨w,rfl⟩ := δ_surj c
  rw [← δ_res]
  exact split_tuned _ w (tune_pulse A _ (toneCode_pow w))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale
