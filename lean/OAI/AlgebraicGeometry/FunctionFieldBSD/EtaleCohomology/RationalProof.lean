module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Rational
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity

import all OAI.NumberTheory.Transcendence.Deep.CD.Local
import all OAI.NumberTheory.Transcendence.Deep.CD.Supports
import all OAI.NumberTheory.Transcendence.Deep.CD.Point

/-!
# Rational cohomological dimension

The argument below including Lean code closely adapts
`OAI.NumberTheory.Transcendence.Deep.CD.{Point,Supports}`, sharpening the amplitude by
one for rational coefficients and tracking heights on support;
also adapting portions of `CD.Local` for rationalizing coefficients.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.CD.Sharp
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry EtSite

universe u
variable {X : Scheme.{0}} {K : Type} [Field K]

lemma field {A : AbSh (EtSite (Sp K))} (h : Good 0 A)
    {i : ℤ} (hi : 0 < i) : Subsingleton (A.H i) :=
  Trace.rational A (fun x => (h x).2 rfl) i hi

lemma discrete (f : X ⟶ Sp K) [Etale f]
    {A : AbSh (EtSite X)} (h : Good 0 A) {i : ℤ} (hi : 0 < i) :
    Subsingleton (A.H i) := by
  apply Cx.exact_iff.mpr
  intro z hz
  let P := (A.single 0).rgShape
  have piece (x : X) : ∃ v : (A.single 0).Rsections.E (i-1),
      ∀ w, (∀ q : X.GeomPt, q.center = x → P.ev q _ w = P.ev q _ v) →
        ∀ q : X.GeomPt, q.center = x →
          P.ev q _ ((A.single 0).Rsections.d (sub_add_cancel i _) w) = P.ev q _ z := by
    obtain ⟨L,_,_,_,_,j,_,⟨y,rfl⟩,e⟩ := chart f x
    have : Etale (j ≫ f) := by rw [e]; exact sp_etale
    have := Etale.of_comp j f
    let u := sing (map j) A
    have hm (q) := CxSh.Arrow.match_rg (t := u) q ((pull_sing _ _).dataMap_etale j rfl q)
    obtain ⟨v',e'⟩ := (Cx.bdry_iff (sub_add_cancel i 1) _).mp
      (Cx.exact_iff.mp (field (h.pull (map j)) hi) _ (hz.map u.rg))
    obtain ⟨v,rfl⟩ := Cx.ProductShape.surjective hm (injective_map j) _ v'
    refine ⟨v, fun w hw q hq => ?_⟩
    obtain ⟨q,rfl⟩ : q ∈ Set.range u.base := by
      obtain ⟨t⟩ := (q.nonempty_lift_iff j).mpr ⟨y,hq.symm⟩
      exact ⟨t.up,t.push_up⟩
    have ew : u.rg.f _ w = u.rg.f _ v :=
      (((map j).pullAb A).single 0).rgShape.ext_ev fun r =>
        ((hm r).eq_iff ..).mpr (hw _ (congrArg j (Subsingleton.elim r.center y)))
    exact ((hm q).eq_iff ..).mp (congrArg _ (by rw [← Cx.Hom.comm, ew, e']))
  choose v hv using piece
  obtain ⟨w,ew⟩ := P.exists_ev (fun q : X.GeomPt => P.ev q _ (v q.center))
  refine (Cx.bdry_iff (sub_add_cancel i 1) _).mpr ⟨w,P.ext_ev fun q => hv q.center w ?_ q rfl⟩
  intro r e
  rw [← e]
  exact ew r

lemma amplitude (f : Sp K ⟶ X)
    {A : AbSh (EtSite (Sp K))} (h : Good 0 A) {i : ℤ} (hi : 0 < i)
    (q) : Subsingleton ((((map f).Rpush (A.single 0)).stalk q).H i) := by
  refine (CxSh.Hom.id ((map f).Rpush _)).test_H_of_chart (.id _) .trivial i ?_ q
  intro U
  change Subsingleton ((((map f).Rpush (A.single 0)).chartCx U).H i)
  let j := pullback.fst f U.hom
  let g := pullback.snd f U.hom
  let sq : IsPullback j g f U.hom := .of_hasPullback ..
  let v := (sing (map j) A).god.push (map f) (map g) (map U.hom) (cart sq)
  have hv : v.IsPull := (push_bc_etale sq _).arrow _ rfl ((pull_sing _ _).god_etale j rfl)
  have r := v.bijective_onSection_of_slice (isSlice_tautPiece U.hom)
  let B := (((map j).pullAb A).single 0).god
  have : Subsingleton (B.globalCx.H i) := discrete j (h.pull (map j)) hi
  exact ((Cx.Hom.qiso_of_bijective _ ((map g).pushGlobalCx_bijective B) i).1.comp
    (Cx.Hom.qiso_of_bijective _ (fun d => r d (fun t _ => hv t d)) i).1).subsingleton

open CxSh

def Zero (Z : Set X) (i : ℤ) : Prop :=
  ∀ A : AbSh.{1,max 1 u} (EtSite X), Good 0 A → Supported A Z → Subsingleton (A.H i)

theorem point_step [EtLocalBC.{max 1 u}] [EtIntegralBC.{max 1 u}]
    {Z : Set X} (hZ : IsClosed Z) {x : X} (hx : x ∈ Z) {i : ℤ} (hi : 0 < i)
    (h : ∀ k ≥ i - 1, Zero.{u} (Z \ {x}) k) : Zero.{u} Z i := by
  intro A hA hAZ
  let f := map (eta x)
  let B := f.pullAb A
  have hB : Good 0 B := hA.pull f
  let R := f.Rpush (B.single 0)
  have base_eq : (sing f A).base = f := rfl
  let t := f.Radjoint (sing f A) base_eq
  let D := fiber t
  have lb := AbSh.single.isGE B 0

  have edge : D.IsHGE 0 := by
    have d : D.IsGE 0 := (AbSh.single.isGE A 0).fiber (lb.Rpush f)
    intro q j hj
    have := d q j hj
    infer_instance
  have edge' : D.IsHLE 1 := by
    intro q j hj
    have : Subsingleton (((A.single 0).stalk q).E j) := Cx.single.subsingleton (by omega)
    exact (Cx.inj_of_exact_zero ((Cx.fiber.les (t.app q)).left (sub_add_cancel j 1))
      (amplitude _ hB (by omega) q)).subsingleton

  have good (j) : Good 0 (D.H j) := by
    have m (k) : Good 0 (R.term k) :=
      good_Rpush f (fun a q => (hB q).single _ _) k
    exact fun q => Coeff.homology (A := D.stalk q)
      (fun k => ((hA q).single _ _).prod (m (k-1) q)) j

  have supp (j) : Supported (D.H j) (Z \ {x}) := by
    intro q hq
    by_cases e : q.center = x
    · obtain ⟨r,rfl⟩ := in_range q e
      have he : ((f.Rcounit (B.single 0)).comp t.arrow).Qiso := by
        dsimp only [t, B]
        rw [f.Rcounit_Radjoint (sing f A) base_eq]
        intro r
        exact ((B.single 0).augment_qiso ⟨_,lb⟩ r).comp
          (Cx.Hom.qiso_of_bijective _ (pull_sing f A r))
      exact Cx.fiber.acyclic_iff.mpr ((Cx.Hom.qiso_of_bijective
        ((f.Rcounit (B.single 0)).app r) (counit x _ r)).cancel_left (he r)) j
    · have hz : q.center ∉ Z := fun hz => hq ⟨hz,e⟩
      have := hAZ q hz
      have : Subsingleton ((R.stalk q).E (j-1)) := outside (eta x) _ hZ
        (fun y => by rw [eta, X.fromSpecResidueField_apply]; exact hx) hz (j-1)
      have : Subsingleton ((D.stalk q).E j) :=
        ⟨fun _ _ => Cx.fiber.ext (Cx.single.ext (Subsingleton.elim ..))
          (Subsingleton.elim (α := (R.stalk q).E _) ..)⟩
      exact inferInstanceAs (Subsingleton ((D.stalk q).H j))

  have hd : Subsingleton (D.Rsections.H i) :=
    diagonal edge edge' fun j _ hj => h _ (by omega) _ (good j) (supp j)
  have : Subsingleton ((B.single 0).Rsections.H i) := field hB hi
  have : Subsingleton (R.Rsections.H i) := (f.leray_qiso ⟨_,lb⟩ i).2.subsingleton
  have : Subsingleton ((R.shift (-1)).Rsections.H (i+1)) :=
    ((Cx.shift.HEquiv R.Rsections (show (i+1) + -1 = i by omega)).injective.comp
      (Cx.Hom.qiso_of_bijective _ (R.rgShift_bijective (-1)) _).1).subsingleton
  exact (Cx.inj_of_exact_zero ((fiber.shortExact t).rg.exact_right rfl) hd).subsingleton

def Low (A : AbSh (EtSite X)) (i : ℤ) : Prop :=
  ∀ q : X.GeomPt, i.toNat ≤ Order.height q.center → Subsingleton (A.stalk q)

lemma low_cut {A : AbSh (EtSite X)} {Z : Set X} {i : ℤ} (h : Low A i) :
    Low (cut A Z) i := fun q hq =>
  have := h q hq
  Subtype.val_injective.subsingleton

def Vanishes (Z : Set X) (i : ℤ) : Prop :=
  ∀ A : AbSh.{1,max 1 u} (EtSite X),
    Good 0 A → Low A i → Supported A Z → Subsingleton (A.H i)

lemma union {Z W : Set X} (hW : IsClosed W) {i : ℤ}
    (h : Vanishes.{u} Z i) (k : Vanishes.{u} W i) : Vanishes.{u} (Z ∪ W) i := by
  intro A hA hl hZ
  have s : AbSh.ShortExact (A.subtype _ (open_part A Z)) (A.mkQ _ (open_part A Z)) :=
    ⟨fun _ => Subtype.val_injective,A.mkQ_exact _ _,A.mkQ_surjective _ _⟩
  have := k _ (good_quot A Z hA)
    (fun q hq => by have := hl q hq; exact (A.mkQ_surjective _ _ q).subsingleton)
    (supported_quot A hW hZ)
  exact (Cx.inj_of_exact_zero (s.les.mid i)
    (h _ (good_cut A Z hA) (low_cut hl) (supported_cut A Z))).subsingleton

open TopologicalSpace

section
variable [NoetherianSpace X] [SiteTower.Continuity.{1,1,0,max 1 u,max 1 u}]

lemma limit {Z : Set X} {x : X} (hx : IsGenericPoint x Z) {i : ℤ}
    (ih : ∀ W : Set X, IsClosed W → W ⊂ Z → Vanishes.{u} W i) :
    Vanishes.{u} (Z \ {x}) i := by
  let I := {W : Set X // IsClosed W ∧ W ⊆ Z \ {x}}
  have : Nonempty I := ⟨∅,isClosed_empty,Set.empty_subset _⟩
  have : IsDirectedOrder I := ⟨fun W V =>
    ⟨⟨W.val ∪ V.val,W.property.1.union V.property.1,
      Set.union_subset W.property.2 V.property.2⟩,
      Set.subset_union_left,Set.subset_union_right⟩⟩
  intro A hA hl h
  have t := continuous (EtSite.cohCompactSite X) (A := fun W : I => cut A W.val)
    (fun _ _ e => incl A e) (fun _ => A.subtype _ (open_part ..)) (fun q => by
      refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
      · intro a
        obtain ⟨W,cw,le,mem⟩ := shrink hx h q a
        exact ⟨⟨W,cw,le⟩,⟨a,mem⟩,rfl⟩
      · intro W x y e
        exact ⟨W,le_rfl,Subtype.ext e⟩) i
  apply (subsingleton_iff_forall_eq 0).mpr
  intro y
  obtain ⟨W,a,rfl⟩ := t.surj y
  have w := W.property
  have := ih W.val w.1 ⟨w.2.trans Set.sdiff_subset,
    fun e => (w.2 (e hx.mem)).2 rfl⟩ _ (good_cut A _ hA) (low_cut hl) (supported_cut _ _)
  rw [Subsingleton.elim a 0, map_zero]

variable [EtLocalBC.{max 1 u}] [EtIntegralBC.{max 1 u}]

omit [NoetherianSpace X] [SiteTower.Continuity] in
lemma generic {Z : Set X} {x : X} (hx : IsGenericPoint x Z)
    (ih : ∀ i, Vanishes.{u} (Z \ {x}) i) (i : ℤ) :
    Vanishes.{u} Z i := by
  intro A ha hl hz
  by_cases h : i.toNat ≤ Order.height x
  · refine ih i A ha hl fun q hq => ?_
    by_cases e : q.center = x
    · exact hl q (by rw [e]; exact h)
    · exact hz q (fun m => hq ⟨m,e⟩)
  · have hi : 0 < i := by
      by_contra! e
      exact h (by simp [show i.toNat = 0 by omega])
    refine point_step hx.isClosed hx.mem hi ?_ A ha hz
    intro k hk B g b
    refine ih k B g (fun q hq => b q ?_) b
    rintro ⟨m,ne⟩
    apply h
    have lt : q.center < x :=
      lt_of_le_not_ge (hx.specializes m) (fun e => ne (((hx.specializes m).antisymm e).eq.symm))
    exact le_trans (show (i.toNat : ℕ∞) ≤ k.toNat + 1 by exact_mod_cast show i.toNat ≤ k.toNat + 1 by omega)
      ((by gcongr : (k.toNat : ℕ∞) + 1 ≤ Order.height q.center + 1).trans (Order.height_add_one_le lt))

lemma induction_aux (Z : Closeds X) (i : ℤ) :
    Vanishes.{u} (Z : Set X) i := by
  induction Z using (wellFounded_lt (α := Closeds X)).induction generalizing i with
  | h Z ih =>
    by_cases he : (Z : Set X).Nonempty
    · by_cases hir : IsPreirreducible (Z : Set X)
      · let V : IrreducibleCloseds X := ⟨Z,⟨he,hir⟩,Z.isClosed⟩
        have hx := V.isIrreducible.isGenericPoint_genericPoint V.isClosed
        exact generic hx (fun i => Sharp.limit hx (fun W hw w => ih ⟨W,hw⟩ w i)) i
      · rw [isPreirreducible_iff_isClosed_union_isClosed] at hir
        push Not at hir
        obtain ⟨T,U,ht,hu,h,nt,nu⟩ := hir
        have cut (S : Set X) (hs : IsClosed S) (hn : ¬ (Z : Set X) ⊆ S) :
            Vanishes.{u} ((Z : Set X) ∩ S) i :=
          ih (Z ⊓ ⟨S,hs⟩) (inf_lt_left.mpr hn) i
        rw [← Set.inter_eq_self_of_subset_left h, Set.inter_union_distrib_left]
        exact union (Z.isClosed.inter hu) (cut T ht nt) (cut U hu nu)
    · intro A _ _ h
      refine CxSh.cochains_H_zero (A.single 0) _ i (fun q _ k _ => ?_)
      have := h q fun m => he ⟨_,m⟩
      have : Subsingleton (((A.single 0).stalk q).E k) :=
        ⟨fun _ _ => Cx.single.ext (Subsingleton.elim ..)⟩
      infer_instance

end

def ratio (i j : ℕ) := (i+1).ascFactorial (j-i)

lemma ratio_mul {i j k : ℕ} (h : i ≤ j) (e : j ≤ k) :
    ratio i k = ratio j k * ratio i j := by
  unfold ratio
  rw [show k - i = (j - i) + (k - j) by omega, ← Nat.ascFactorial_mul_ascFactorial,
    show i+1+(j-i) = j+1 by omega, Nat.mul_comm]

lemma ratio_dvd (i : ℕ) {n : ℕ} (hn : n ≠ 0) : n ∣ ratio i (i+n) := by
  rw [ratio, Nat.add_sub_cancel_left]
  exact (Nat.dvd_factorial (Nat.pos_of_ne_zero hn) le_rfl).trans (Nat.factorial_dvd_ascFactorial _ _)

lemma rationalize {S : Site.{1}} (hc : CohCompactSite.{1,0,u} S)
    (A : AbSh.{1,u} S) (P : S.pt → Prop) (h : ∀ q, P q → IsAddTorsion (A.stalk q))
    (i : ℤ) (b : ∀ B : AbSh.{1,u} S, Good 0 B → (∀ q, P q → Subsingleton (B.stalk q)) →
      Subsingleton (B.H i)) :
    IsAddTorsion (A.H i) := by
  let s {k l : ℕ} (_ : k ≤ l) := times A (ratio k l)
  obtain ⟨B,g,t⟩ := colim_exists (A := fun _ : ℕ => A) @s
    (fun m q x => by simp [s, times_app, ratio]) (fun e d q x => by
      unfold s
      rw [times_app, times_app, times_app, ratio_mul e d, mul_smul])
  have kill (q) (k) (x : A.stalk q) (n : ℕ) (hn : n ≠ 0) (hx : n • x = 0) :
      (g k).app q x = 0 := by
    obtain ⟨m,e⟩ := ratio_dvd k hn
    rw [← (t q).comm (Nat.le_add_right k n) x]
    dsimp only [s]
    rw [times_app, e, mul_comm, mul_smul, hx, smul_zero, map_zero]
  have hb : Good 0 B := by
    intro q
    refine ⟨zero_smul _, fun _ n hn => ⟨?_,?_⟩⟩
    · intro x y e
      obtain ⟨k,u,r⟩ := (t q).surj (x-y)
      rw [← sub_eq_zero, ← r]
      obtain ⟨l,hkl,w⟩ := (t q).eq_zero (i := k) (x := n • u)
        (by rw [map_nsmul, r, smul_sub]; exact sub_eq_zero.mpr e)
      rw [← (t q).comm hkl u]
      exact kill _ _ _ _ hn ((map_nsmul _ _ _).symm.trans w)
    · intro x
      obtain ⟨k,x,rfl⟩ := (t q).surj x
      obtain ⟨m,e⟩ := ratio_dvd k hn
      rw [← (t q).comm (Nat.le_add_right k n) x]
      dsimp only [s]
      rw [times_app, e, mul_smul, map_nsmul]
      exact ⟨_,rfl⟩
  have := b B hb (by
    intro q hq
    apply (subsingleton_iff_forall_eq 0).mpr
    intro x
    obtain ⟨k,x,rfl⟩ := (t q).surj x
    obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h q hq x)
    exact kill _ _ _ _ hn.ne' e)
  intro x
  obtain ⟨k,_,e⟩ := (CD.continuous hc (A := fun _ => A) @s g t i).eq_zero
    (i := 0) (x := x) (Subsingleton.elim ..)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨ratio 0 k, Nat.ascFactorial_pos _ _, ?_⟩
  change AbSh.Hom.HAdd i (ratio 0 k • AbSh.Hom.id A) x = _ at e
  rw [map_nsmul, AddMonoidHom.smul_apply,
    show AbSh.Hom.HAdd i (AbSh.Hom.id A) = _ from AbSh.Hom.id_H ..] at e
  exact e

variable [SiteTower.Continuity.{1,1,0,max 1 u,max 1 u}]

lemma via [CompactSpace X] [QuasiSeparatedSpace X] (A : AbSh.{1,u} (EtSite X))
    (P : X.GeomPt → Prop) (h : ∀ q, P q → IsAddTorsion (A.stalk q)) (i : ℤ)
    (b : ∀ B : AbSh.{1,max 1 u} (EtSite X), Good 0 B →
      (∀ q, P q → Subsingleton (B.stalk q)) → Subsingleton (B.H i)) :
    IsAddTorsion (A.H i) := by
  let f := A.coact.toRange
  have hf (q) : Function.Bijective (f.app q) :=
    ⟨fun _ _ e => A.sheets.coact_injective q (congrArg Subtype.val e),
      A.coact.toRange_surjective q⟩
  intro x
  refine (f.bijective_H hf i).1.isOfFinAddOrder_iff.mp ?_
  exact rationalize (EtSite.cohCompactSite X) _ P (by
    intro q hq y
    obtain ⟨y,rfl⟩ := (hf q).2 y
    exact (hf q).1.isOfFinAddOrder_iff.mpr (h q hq y)) i b _

public instance assembly [EtLocalBC.{max 1 u}] [EtIntegralBC.{max 1 u}] :
    OAI.AlgebraicGeometry.FunctionFieldBSD.RationalEt.{u} where
  bound {X} _ A d h i hi := via A _ h i fun B g hb =>
    induction_aux ⊤ i B g (fun q hq => hb q (lt_of_lt_of_le
      (by exact_mod_cast show d < i.toNat by omega) hq)) (fun _ h => (h trivial).elim)
  torsion A h i := via A (fun _ => True) (fun q _ => h q) i fun B _ hb =>
    CxSh.cochains_H_zero (B.single 0) _ i (fun q _ k _ =>
      have : Subsingleton (((B.single 0).stalk q).E k) :=
        ⟨fun _ _ => Cx.single.ext ((hb q trivial).elim ..)⟩
      inferInstance)

end OAI.NumberTheory.Transcendence.Deep.CD.Sharp
