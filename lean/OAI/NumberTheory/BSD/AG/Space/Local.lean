module
public import OAI.NumberTheory.BSD.AG.Space.Glue
public import OAI.NumberTheory.BSD.AG.Space.AffineMap
public import OAI.NumberTheory.BSD.AG.Space.Prime

/-!
# Affineness is local

The core is the affine criterion: basic affine opens defined by
functions spanning the unit ideal imply affine. We also prove
localization of global functions under an atlas hypothesis.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

open Filter

variable {ι : Type*} {T X Y Z : Space} {A : Type} [CommRing A]

namespace Atlas
-- A finite covering by affines
variable [Finite ι] {U : ι → Open X}
  (cover : ∀ p : Point X, ∃ i, p ∈ U i)
  (aff : ∀ i, Affine (U i).space)
include cover aff

theorem small : Small.{0} (O X) :=
  haveI := aff
  small_of_injective (f := fun s i => (U i).incl.reg s)
    (fun _ _ e => O.ext_of_cover cover (congrFun e))


omit cover aff in
private theorem kill_aff [Affine Y] (s a b : O Y)
    (e : ∀ {R : LR} (x : Y R), IsUnit (s.val x) → a.val x = b.val x) :
    ∀ᶠ n : ℕ in atTop, s^n * a = s^n * b := by
  have h : algebraMap _ (O (basicOpen s).space) a =
      algebraMap _ (O (basicOpen s).space) b :=
    O.ext (Val.ext _ _ fun x => e _ x.property)
  obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq s h
  refine (eventually_ge_atTop m).mono fun n hn => ?_
  rw [← Nat.sub_add_cancel hn,pow_add,mul_assoc,mul_assoc,hm]

private theorem kill (s a b : O X)
    (e : algebraMap _ (O (basicOpen s).space) a = algebraMap _ (O (basicOpen s).space) b) :
    ∃ n : ℕ, s^n * a = s^n * b := by
  have := aff
  have h : ∀ᶠ n : ℕ in atTop, ∀ i,
      (U i).incl.reg (s^n * a) = (U i).incl.reg (s^n * b) := by
    apply eventually_all.mpr
    intro i
    simp_rw [map_mul,map_pow]
    exact kill_aff _ _ _ (fun {R} x hx =>
      congrArg (fun t => t.val.app (R := R) ⟨x.val,hx⟩) e)
  obtain ⟨n,hn⟩ := h.exists
  exact ⟨n,O.ext_of_cover cover hn⟩


omit cover aff in
private theorem denom_aff [Affine Y] (f : Hom Y X) (s : O X) (t : O (basicOpen s).space) :
    ∀ᶠ n : ℕ in atTop, ∃ a : O Y, ∀ {R : LR} (x : Y R) (h : IsUnit (s.val (f x))),
      a.val x = (s.val (f x))^n * t.val ⟨f x,h⟩ := by
  let u := f.reg s
  let z : O (basicOpen u).space := (f.restrict (basicOpen s)).reg t
  obtain ⟨m,b,e⟩ := IsLocalization.Away.surj u z
  refine (eventually_ge_atTop m).mono fun n hn => ⟨u^(n-m) * b,?_⟩
  intro R x h
  have r : b.val x = t.val ⟨f x,h⟩ * (s.val (f x))^m :=
    congrArg (fun a => a.val.app (R := R) ⟨x,h⟩) e.symm
  change (s.val (f x))^(n-m) * b.val x = _
  rw [r,mul_comm (t.val _),← mul_assoc,← pow_add,Nat.sub_add_cancel hn]


theorem localization (inter : ∀ i j, Affine (U i ⊓ U j).space) (s : O X) :
    IsLocalization.Away s (O (basicOpen s).space) := by
  have := aff
  refine IsLocalization.Away.mk _ (unit_basicOpen s) ?_ (kill cover aff s)
  intro t
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun i => denom_aff (U i).incl s t)).exists
  choose a ha using hn
  let b (m : ℕ) i := ((U i).incl.reg s)^m * a i
  have h : ∀ᶠ m in atTop, ∀ i j,
      (Open.infLeft _ _).reg (b m i) = (Open.infRight _ _).reg (b m j) := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    simp only [b,map_mul,map_pow]
    have := inter i j
    refine kill_aff (Y := (U i ⊓ U j).space) ((U i ⊓ U j).incl.reg s)
      ((Open.infLeft _ _).reg (a i)) ((Open.infRight _ _).reg (a j)) ?_
    exact fun x hx => (ha i (Open.infLeft _ _ x) hx).trans (ha j (Open.infRight _ _ x) hx).symm
  obtain ⟨m,hm⟩ := h.exists
  obtain ⟨z,hz⟩ := O.exists_glue cover (b m) hm
  refine ⟨m+n,z,O.ext (Val.ext _ _ ?_)⟩

  intro R x
  change t.val x * (s.val x.val)^(m+n) = z.val x.val
  obtain ⟨i,hi⟩ := cover ⟨R,x.val⟩
  let y : (U i).space R := ⟨x.val,hi⟩
  have e : z.val x.val = (s.val x.val)^m * (a i).val y :=
    congrArg (fun u => u.val y) (hz i)
  rw [e,ha i y x.property,mul_comm (t.val _),pow_add,mul_assoc]
  rfl

end Atlas

private theorem iso_basicOpen [Affine Y] (f : Hom X Y) (h : Function.Bijective f.reg)
    (s : O Y) [Affine (basicOpen (f.reg s)).space]
    [IsLocalization.Away (f.reg s) (O (basicOpen (f.reg s)).space)] :
    (f.restrict (basicOpen s)).IsIso := by
  let U := basicOpen s
  let V := basicOpen (f.reg s)
  let g : Hom V.space U.space := f.restrict U
  apply (Hom.isIso_iff_reg g).mpr
  let e := RingEquiv.ofBijective f.reg h
  have H : (Submonoid.powers s).map e.toMonoidHom = Submonoid.powers (f.reg s) :=
    Submonoid.map_powers _ _
  let k := IsLocalization.ringEquivOfRingEquiv (O U.space) (O V.space) e H
  have he : k.toRingHom = g.reg :=
    IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun t =>
      IsLocalization.ringEquivOfRingEquiv_eq H t)
  rw [← he]
  exact k.bijective


theorem affine_of_basicOpen (S : Set (O X)) (h : Ideal.span S = ⊤)
    (ha : ∀ s ∈ S, Affine (basicOpen s).space) : Affine X := by
  obtain ⟨s,hs,h⟩ := (Ideal.span_eq_top_iff_finite S).mp h
  let U (i : s) := basicOpen i.val
  have aff (i) : Affine (U i).space := ha _ (hs i.property)
  have cover (p : Point X) : ∃ i, p ∈ U i := by
    obtain ⟨r,hr,e⟩ := basicOpen_cover h p
    exact ⟨⟨r,hr⟩,e⟩
  have inter (i j) : Affine (U i ⊓ U j).space :=
    (Open.cart_inf (U i) (U j)).affine (isAff_basicOpen j.val)
  have := Atlas.small cover aff
  let w := Shrink.ringEquiv.{0} (O X)
  let Y := Spec (Shrink.{0} (O X))
  let f : Hom X Y := toSpec w.toRingHom
  have hf : Function.Bijective f.reg :=
    (Function.Bijective.of_comp_iff f.reg Spec.scalar_bijective).mp w.bijective
  have hi : f.IsIso := by
    apply Hom.isIso_local
    intro p
    let e := RingEquiv.ofBijective f.reg hf
    have h' : Ideal.span (e.symm '' (s : Set (O X))) = ⊤ := by
      rw [← Ideal.map_span,h,Ideal.map_top]

    obtain ⟨t,ht,k⟩ := basicOpen_cover h' p
    have := Atlas.localization cover aff inter (f.reg t)
    have hts : f.reg t ∈ s := by
      obtain ⟨r,hr,rfl⟩ := ht
      simpa only [show f.reg (e.symm r) = r from e.apply_symm_apply r] using! hr
    have := ha _ (hs hts)
    exact ⟨basicOpen t,k,iso_basicOpen f hf t⟩
  exact hi.affine_iff.mpr inferInstance


namespace Hom

theorem isAff_local {f : Hom X Y}
    (h : ∀ p : Point Y, ∃ U : Open Y, p ∈ U ∧ (f.restrict U).IsAff) : f.IsAff := by
  intro A _ g
  let k := FP.fst g f
  let S : Set (O (Spec A)) := {s | Affine (k.pre (basicOpen s)).space}
  have hs : Ideal.span S = ⊤ := by
    apply Affine.span_top
    intro p
    obtain ⟨U,hU,hf⟩ := h (g.point p)
    obtain ⟨s,hs,e⟩ := Affine.exists_basicOpen (show p ∈ g.pre U from hU)
    refine ⟨s,?_,hs⟩
    let V := basicOpen s
    let a := (FP.snd g f).comp (k.pre V).incl
    let b := U.lift (g.comp V.incl) (fun p => e p.x.property)
    have c : Cart a (k.restrict V) f (U.incl.comp b) :=
      (k.cart_restrict V).paste (FP.cart g f).flip
    obtain ⟨w,_,d⟩ := c.factor (f.cart_restrict U)
    exact d.flip.affine hf
  apply affine_of_basicOpen (k.reg '' S)
  · rw [← Ideal.map_span,hs,Ideal.map_top]
  · rintro _ ⟨s,hs,rfl⟩
    exact hs

theorem IsAff.restrict {f : Hom X Y} (hf : f.IsAff) (U : Open Y) :
    (f.restrict U).IsAff :=
  (f.cart_restrict U).flip.isAff hf


theorem IsAff.affine_pre {f : Hom X Y} (hf : f.IsAff) (U : Open Y) [Affine U.space] :
    Affine (f.pre U).space :=
  (f.cart_restrict U).flip.affine hf

theorem isAff_of_affine_pre {f : Hom X Y}
    (h : ∀ p : Point Y, ∃ U : Open Y, p ∈ U ∧ Affine U.space ∧ Affine (f.pre U).space) :
    f.IsAff :=
  isAff_local (fun p => by
    obtain ⟨U,hU,_,_⟩ := h p
    exact ⟨U,hU,isAff_of_affine _⟩)

end Hom
end OAI.NumberTheory.BSD.AG
