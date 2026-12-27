module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.VineCuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Stave

/-!
# The W divisor

On the cubic family, pulling back divisors from the projective line.
The fiber of infinity is twice the origin; for P marked and 2P ≠ 0
the fiber of the abscissa at P is P + (-P). We identify the ideals
on affine probes and deduce isomorphisms of cuts. This exhibits W
as a ratio of sections with precise divisors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden

open CategoryTheory BSD.Common BSD.Plate Edge Polar
open scoped BSD.Common.Analytic

variable {D : ℕ} [Tall D]

open BSD.Plate.Resolve Y

variable {R : Type} [CommRing R] {a : ℚ →+* R}
  {P : Tile D} {x : (vine D 1).space.pt a}

abbrev wt (P : Tile D) := sign (twig P).s

section

variable {i : Bool} {t u e f : R}

private lemma wt_le (I : Ideal R) (x : (vine D 1).space.pt a) :
    (wt P).val x ≤ I ↔
      (vine D 1).space.map (Ideal.Quotient.mk I) rfl x =
      (vine D 1).space.map (Ideal.Quotient.mk I) rfl
        ((mark P).hom.app a ((pr D 0).hom.app a x)) := by
  have g := Ideal.map_eq_bot_iff_le_ker (I := (wt P).val x) (Ideal.Quotient.mk I)
  rw [Ideal.mk_ker] at g
  rw [← g,(wt P).nat _ _ rfl]
  unfold wt
  rw [Resolve.sign_zero,← Cut.Zero,twig_zero,eq_comm,(pr D 0).hom.naturality,(mark P).hom.naturality]

lemma wt_patch (h : (ribbon D 0).At x i t e)
    (k : (ribbon D 0).At ((mark P).hom.app a ((pr D 0).hom.app a x)) i u f) :
    (wt P).val x = Ideal.span {t-u,e-f} := by
  apply eq_of_forall_ge_iff
  intro I
  rw [wt_le, Ideal.span_le, Set.pair_subset_iff]
  change _ ↔ _ ∈ I ∧ _ ∈ I
  rw [← Ideal.Quotient.eq,← Ideal.Quotient.eq]
  have h' := h.map (Ideal.Quotient.mk I) rfl
  have k' := k.map (Ideal.Quotient.mk I) rfl
  constructor
  · intro a
    rw [a] at h'
    exact h'.unique k'
  · rintro ⟨a,b⟩
    rw [a,b] at h'
    exact h'.point k' (by rw [(pr D 0).hom.naturality,(pr D 0).hom.naturality,pr_mark])

private lemma wt_apart (h : (ribbon D 0).At x i t e)
    (k : (ribbon D 0).At ((mark P).hom.app a ((pr D 0).hom.app a x)) (!i) u f)
    (un : IsUnit (1-u*t)) : (wt P).val x = ⊤ := by
  let I := (wt P).val x
  let q := Ideal.Quotient.mk I
  have h' := h.map q rfl
  have k' := k.map q rfl
  rw [(wt_le I x).mp le_rfl] at h'
  have b : q u * q t = 1 := by
    cases i with
    | false => exact (Pew.At.meet k' h').1
    | true => rw [mul_comm]; exact (Pew.At.meet h' k').1
  apply I.eq_top_of_isUnit_mem _ un
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,map_one,b,sub_self]

end

section algebra

private lemma pair_le (t e f : R) (h : t ∣ e*f) :
    Ideal.span {t,e} * Ideal.span {t,f} ≤ Ideal.span {t} := by
  rw [Ideal.span_mul_span,Ideal.span_le]
  rintro _ ⟨_,ha,_,hb,rfl⟩
  rw [SetLike.mem_coe,Ideal.mem_span_singleton]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [h]

private lemma pair_ge {t u : R} {I : Ideal R} (un : IsUnit u) (h : t*u ∈ I) :
    Ideal.span {t} ≤ I := by
  rw [Ideal.span_singleton_le_iff_mem]
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp un
  simpa [mul_assoc,hv] using I.mul_mem_right v h

private lemma apart [IsLocalRing R] {t : R} (h : ¬ IsUnit t) (u) : IsUnit (1-u*t) :=
  (IsLocalRing.isUnit_or_isUnit_of_add_one (sub_add_cancel ..)).resolve_right
    (fun k => h (IsUnit.mul_iff.mp k).2)

private lemma at_zero [IsLocalRing R] (W : WeierstrassCurve R)
    (t e) (ht : ¬ IsUnit t) (h : e^2 = Pew.rhs W true t) :
    Ideal.span {t,e} * Ideal.span {t,e} = Ideal.span {t} := by
  change _ = t * Pew.hat W t at h
  rw [sq] at h
  have un : IsUnit (Pew.hat W t) := by
    rw [show Pew.hat W t = 1 - (-(W.a₄*t+W.a₆*t^2))*t by unfold Pew.hat; ring]
    exact apart ht _
  have he : e ∈ Ideal.span {t,e} := Ideal.subset_span (by simp)
  exact le_antisymm (pair_le _ _ _ ⟨_,h⟩) (pair_ge un (h ▸ Ideal.mul_mem_mul he he))

private lemma at_pair (a : ℚ →+* R) (W : WeierstrassCurve R)
    (t u e f) (h : e^2 = Pew.rhs W false t) (k : f^2 = Pew.rhs W false u) (un : IsUnit f) :
    Ideal.span {t-u,e-f} * Ideal.span {t-u,e - -f} = Ideal.span {t-u} := by
  have div : t-u ∣ (e-f)*(e - -f) := by
    change _ = t^3 + W.a₄*t + W.a₆ at h
    change _ = u^3 + W.a₄*u + W.a₆ at k
    exact ⟨t^2+t*u+u^2+W.a₄,by linear_combination h-k⟩
  have two : IsUnit (2 : R) := by
    simpa only [map_ofNat] using IsUnit.map a (show IsUnit (2 : ℚ) by norm_num)
  apply le_antisymm (pair_le _ _ _ div) (pair_ge (two.mul un) _)
  rw [show (t-u)*(2*f) = (t-u)*(e - -f) - (e-f)*(t-u) by ring]
  apply sub_mem <;> apply Ideal.mul_mem_mul <;> apply Ideal.subset_span <;> simp

end algebra

namespace Beam

abbrev L (D) [Tall D] : LineBundle (vine D 1).space :=
  (PS.hyperplane ℚ Bool).pull (line D 0).hom

abbrev v (D) [Tall D] (i : Bool) : (L D).Section :=
  (PS.coord ℚ i).pull (line D 0).hom

abbrev base (x : (vine D 1).space.pt a) :=
  (vine D 0).space.eval ((pr D 0).hom.app a x)

variable {s f : (vine D 0).space.Func}

abbrev top (D) [Tall D] : Cut (vine D 1).space := ⟨_,v D false⟩

abbrev through (s : (vine D 0).space.Func) : Cut (vine D 1).space :=
  ⟨L D, {
    app := fun x => (v D true).app x - base x s • (v D false).app x
    naturality := by
      intro _ _ _ _ _ _ _ _ i w e
      rw [map_sub,LineMod.Trans.map_smul,
        (v D true).naturality i w e,(v D false).naturality i w e]
      subst_vars
      unfold base
      rw [(pr D 0).hom.naturality,Sch.eval_map_apply] }⟩

section

variable [IsLocalRing R] {i : Bool} {t e : R} (h : (ribbon D 0).At x i t e)

abbrev frame : ((L D).fiber x).Frame := h.coords.frame

lemma coord (j : Bool) :
    (frame h).coord ((v D j).app x) = Pew.row i t j :=
  h.coords.frame_coord j

lemma through_coord (s : (vine D 0).space.Func) :
    (frame h).coord ((through s).s.app x) = Pew.row i t true - base x s * Pew.row i t false := by
  change (frame h).coord ((v D true).app x - base x s • (v D false).app x) = _
  rw [map_sub,map_smul,coord,coord,smul_eq_mul]

end

private lemma split [IsLocalRing R] (x : (vine D 1).space.pt a) :
    ∃ t e, (ribbon D 0).At x false t e ∨ ((ribbon D 0).At x true t e ∧ ¬ IsUnit t) := by
  obtain ⟨i,t,e,h⟩ := (ribbon D 0).cover x
  cases i with
  | false => exact ⟨_,_,.inl h⟩
  | true =>
    by_cases g : IsUnit t
    · obtain ⟨_,g⟩ := isUnit_iff_exists_inv.mp g
      exact ⟨_,_,.inl (h.change g)⟩
    exact ⟨_,_,.inr ⟨h,g⟩⟩

lemma top_sign [IsLocalRing R] (x : (vine D 1).space.pt a) :
    (wt 0).val x * (wt 0).val x = (sign (top D).s).val x := by
  have k := at_mark_zero ((pr D 0).hom.app a x)
  change _ = (sign (v D false)).val x
  obtain ⟨t,e,h|⟨h,g⟩⟩ := split x
  · rw [wt_apart h k (by simp),sign_coord _ (frame h),coord]
    simp
  · rw [wt_patch h k,sub_zero,sub_zero,sign_coord _ (frame h),coord]
    exact at_zero _ _ _ g h.square

lemma through_sign [IsLocalRing R] (hP : P+P ≠ 0) (c : Signs P s f)
    (x : (vine D 1).space.pt a) :
    (wt P).val x * (wt (-P)).val x = (sign (through s).s).val x := by
  have k := c.atMark ((pr D 0).hom.app a x)
  have j := c.neg.atMark ((pr D 0).hom.app a x)
  have k2 := k.square
  rw [pr_mark] at k2
  obtain ⟨t,e,h|⟨h,g⟩⟩ := split x
  · rw [wt_patch h k, wt_patch h j,map_neg,sign_coord _ (frame h),through_coord]
    change _ = Ideal.span {t - base x s * 1}
    rw [mul_one]
    exact at_pair a _ _ _ _ _ h.square k2 (c.unit hP _)
  · rw [wt_apart h k (apart g _),wt_apart h j (apart g _), sign_coord _ (frame h),through_coord]
    change _ = Ideal.span {1 - base x s * t}
    rw [Ideal.span_singleton_eq_top.mpr (apart g (base x s))]
    simp

private lemma iso_pair {Q : Tile D} {b : Cut (vine D 1).space}
    (h : wt P * wt Q = sign b.s) : Nonempty ((twig P * twig Q).Iso b) := by
  have e : sign (twig P * twig Q).s = wt P * wt Q := Resolve.sign_mul ..
  refine cut_iso ?_ (e.trans h)
  rw [e]
  intro p
  exact (QP.cartier_of_regular (twig_regular P) p).mul (QP.cartier_of_regular (twig_regular Q) p)

lemma iso_top (D) [Tall D] : Nonempty ((twig 0 * twig 0).Iso (top D)) :=
  iso_pair (Idl.ext fun _ => top_sign _)

lemma iso_through (hP : P+P ≠ 0) (c : Signs P s f) :
    Nonempty ((twig P * twig (-P)).Iso (through s)) :=
  iso_pair (Idl.ext fun _ => through_sign hP c _)

lemma eval (c : Signs P s f) (M) {z : ℂ} (hz : 0 < z.im) {w : Tor} (hw : w ≠ 0) :
    let x := ch here M z (fun _ => w)
    (through s).s.app x = W P M z w • (top D).s.app x := by
  have h := ribbon_affine (D := D) (t := 0) here M hz (fun _ => w) hw
  apply (frame h).coord.injective
  rw [through_coord,map_smul]
  change (voucher D 0).x M z w - base _ s * 1 =
    W P M z w * (frame h).coord ((v D false).app _)
  rw [coord, W_eq 0,base,pr₀_ch _ _ hz,(c.eval _ hz).1]
  simp

end Beam

lemma exists_W_iso (hP : P+P ≠ 0) :
    ∃ i : (twig P * twig (-P)).L.Iso (twig (D := D) 0 * twig 0).L,
      ∀ M (z : ℂ), 0 < z.im → ∀ w, w ≠ 0 →
        let x := ch here M z (fun _ => w)
        i.app x ((twig P * twig (-P)).s.app x) = W P M z w • (twig 0 * twig 0).s.app x := by
  obtain ⟨s,f,c⟩ := exists_signs (show P ≠ 0 from fun h => hP (by rw [h,zero_add]))
  obtain ⟨i⟩ := Beam.iso_through hP c
  obtain ⟨j⟩ := Beam.iso_top D
  refine ⟨i.e.trans j.symm.e, fun M z hz w hw => ?_⟩
  dsimp only
  rw [LineBundle.Iso.trans_app,LinearEquiv.trans_apply,i.app,Beam.eval c M hz hw,map_smul,j.symm.app]

lemma exists_incidence_iso {t} (v : Fin t → ℤ) (Q : Tile D) (hP : P+P ≠ 0) :
    let a := incidence v (Q-P) * incidence v (Q+P)
    let b := incidence v Q * incidence v Q
    ∃ i : a.L.Iso b.L, ∀ M (q : Plane t), 0 < q.1.im → tracePt v Q M q ≠ 0 →
      let x := (book D t here).ch M q
      i.app x (a.s.app x) = W P M q.1 (tracePt v Q M q) • b.s.app x := by
  have g := twig_translate v Q 0
  rw [sub_zero] at g
  rw [← twig_translate,← sub_neg_eq_add,← twig_translate,← g]
  obtain ⟨i,hi⟩ := exists_W_iso hP
  exact ⟨i.pull (rowOp v Q).hom,fun M q hq h => by
    have g := hi M q.1 hq _ h
    rw [← rowOp_book v Q here M hq] at g
    exact g⟩

lemma grooved_theorem (D t) [Tall D] : Nonempty ((family D t).Grooved) := by
  choose i hi using fun (v : Fin t → ℤ) (Q : Tile D) k =>
    exists_incidence_iso v Q (axis_double k)
  exact ⟨{
    cut := incidence
    zeros := fun v Q M x hx => incidence_zero v Q here M x hx
    regular := fun _ => incidence_regular
    iso := i
    iso_spec := fun v Q k M x hx h => hi v Q k M x hx (ord_eq_zero.mp h).1 }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden
