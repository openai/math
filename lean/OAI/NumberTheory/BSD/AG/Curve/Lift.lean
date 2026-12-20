module
public import OAI.NumberTheory.BSD.AG.Curve.Theta

/-!
# Morphisms to the curve via weighted coordinates

* `Curve.exists_lift`: define morphisms using a line and weighted coordinates.
* `Curve.exists_iso_of_hasRep`: if such coordinates represent a morphism,
  get an iso relating the line to pullback of θ.
* `Curve.lift_affine`: version using a triple over a ring.
* `Curve.exists_neg_iso`: behavior of θ under inversion, with scalar.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open scoped Ring

/-- If a product is regular and one factor is invertible, the other factor
is regular. -/
theorem Line.RegAt.of_mul {X : Space} {L M : Line X} {p : Point X} {s t : Val X}
    (h : (L+M).RegAt p (s*t)) (ht : M.RegAt p t) (hu : IsUnit (t p.x)) : L.RegAt p s := by
  have h' := h.mul (ht.inv hu)
  rw [add_neg_cancel_right] at h'
  apply h'.congr
  filter_upwards [ht.eventually_unit hu] with q hq
  change s q.x * t q.x * (t q.x)⁻¹ʳ = s q.x
  rw [mul_assoc, Ring.mul_inverse_cancel _ hq, mul_one]

namespace Curve
open RankCircuits.EC (Geo)

variable {E : Geo} {S T : Space} {L M : Line S} {R : LR}

/-- Three sections of weights 1, 2 and 3 on the same line. -/
structure Weighted (L : Line S) (z x y : Val S) : Prop where
  one : L.Section z
  two : ((2:ℕ) • L).Section x
  three : ((3:ℕ) • L).Section y

namespace Weighted
variable {z x y : Val S}

theorem pull (h : Weighted L z x y) (f : Hom T S) :
    Weighted (L.pull f) (f.val z) (f.val x) (f.val y) :=
  ⟨h.one.pull _, by rw [← Line.nsmul_pull]; exact h.two.pull _,
    by rw [← Line.nsmul_pull]; exact h.three.pull _⟩

theorem around (h : Weighted L z x y) {A : Type} [CommRing A] (p : Hom (Spec A) S) :
    Around A (fun f =>
      Framed (fun _ i => z (p (i.comp f))) (fun _ i => x (p (i.comp f))) (fun _ i => y (p (i.comp f)))) := by
  intro R i
  let q : Point (Spec A) := ⟨R,i⟩
  obtain ⟨U,hU,u⟩ := h.one (p.point q)
  obtain ⟨V,hV,v⟩ := h.two (p.point q)
  obtain ⟨W,hW,w⟩ := h.three (p.point q)
  rw [Line.nsmul_frame, ← inv_pow, Units.val_pow_eq_pow_val] at v w
  obtain ⟨s,hs,hs'⟩ := isOpen_point_iff.mp (U ⊓ V ⊓ W).2 p q ⟨⟨hU,hV⟩,hW⟩
  refine ⟨s,hs,fun {B} _ f hf => ?_⟩
  let g := p.comp (Spec.map f)
  have hg (r : Point (Spec B)) : g.point r ∈ U ⊓ V ⊓ W :=
    hs' ((Spec.map f).point r) (hf.map r.x)
  obtain ⟨a,ha⟩ := reg_iff.mp u (U.lift g (fun r => (hg r).1.1))
  obtain ⟨b,hb⟩ := reg_iff.mp v (V.lift g (fun r => (hg r).1.2))
  obtain ⟨c,hc⟩ := reg_iff.mp w (W.lift g (fun r => (hg r).2))
  exact ⟨a,b,c,fun R j => ⟨_, (L.frame (p.point q))⁻¹.isUnit.map (Val.eval (g j)),
    (ha R j).symm, (hb R j).symm, (hc R j).symm⟩⟩

/-- The factor of proportionality is a section. -/
theorem section_ratio (h : Weighted L z x y)
    (cover : ∀ q : Point S, IsUnit (z q.x) ∨ (IsUnit (x q.x) ∧ IsUnit (y q.x)))
    {r : Val S} (hu : ∀ q : Point S, IsUnit (r q.x))
    (hr : Weighted M (r*z) (r^2*x) (r^3*y)) :
    (M-L).Section r := by
  intro q
  rcases cover q with hz|⟨hx,hy⟩
  · refine Line.RegAt.of_mul ?_ (h.one q) hz
    rw [sub_add_cancel]
    exact hr.one q
  · have h2 : ((2:ℕ) • (M-L)).RegAt q (r^2) := by
      refine Line.RegAt.of_mul ?_ (h.two q) hx
      rw [smul_sub, sub_add_cancel]
      exact hr.two q
    refine Line.RegAt.of_mul ?_ h2 ((hu q).pow _)
    rw [← succ_nsmul', ← pow_succ']
    refine Line.RegAt.of_mul ?_ (h.three q) hy
    rw [smul_sub, sub_add_cancel]
    exact hr.three q

end Weighted

theorem ThetaSpec.weighted {z x y : Val S} (h : ThetaSpec L z x y) : Weighted L z x y :=
  ⟨h.section_z,h.section_x,h.section_y⟩

namespace CoordSpec

variable {z x y : Val T} {a b c : Val S}

theorem exists_lift (cs : CoordSpec E T z x y) (w : Weighted L a b c)
    (raw : ∀ ⦃R : LR⦄ (p : S R), IsRaw E (a p) (b p) (c p)) :
    ∃ f : Hom S T, ∀ ⦃R : LR⦄ (p : S R), Rescale (a p) (b p) (c p) (z (f p)) (x (f p)) (y (f p)) := by
  choose g hg using fun (R : LR) (p : S R) => cs.exists_rescale (raw p)
  refine ⟨⟨fun p => g _ p, ?_⟩,fun R => hg R⟩
  intro A _ p hp
  rw [cs.plot]
  intro R i
  obtain ⟨s,hs,h⟩ := w.around (ofPlot hp) R i
  refine ⟨s,hs,fun f hf => ?_⟩
  obtain ⟨a',b',c',h'⟩ := h f hf
  exact ⟨a',b',c',fun R j => Rescale.trans (h' R j) (hg R _)⟩

theorem exists_iso (cs : CoordSpec E T z x y)
    {N : Line T} (ts : ThetaSpec N z x y)
    (f : Hom S T) (w : Weighted L a b c)
    (rep : ∀ ⦃R : LR⦄ (p : S R), Rescale (a p) (b p) (c p) (z (f p)) (x (f p)) (y (f p))) :
    ∃ e : Line.Iso (N.pull f) L,
      a = e.val * f.val z ∧ b = e.val^2 * f.val x ∧ c = e.val^3 * f.val y := by
  unfold Rescale at rep
  choose u hu hz hx hy using rep
  let r : Val S := ⟨fun p => u p⟩
  have ez : a = r * f.val z := Val.ext _ _ @hz
  have ex : b = r^2 * f.val x := Val.ext _ _ @hx
  have ey : c = r^3 * f.val y := Val.ext _ _ @hy
  have h : (L - N.pull f).Section r := by
    refine (ts.weighted.pull f).section_ratio ?_ (fun q => hu q.x) ?_
    · intro q
      rw [or_iff_not_imp_left]
      intro hn
      exact ⟨((cs.coord (f q.x)).nonunit hn).1, (cs.coord (f q.x)).raw.isUnit_y hn⟩
    · rwa [← ez, ← ex, ← ey]
  exact ⟨.mk' r h (fun q => hu q.x), ez, ex, ey⟩

end CoordSpec

theorem weighted [ThetaAPI] (E : Geo) : Weighted (θ E) (Z E) (X E) (Y E) :=
  (ThetaAPI.spec E).weighted

variable [CoordAPI] {z x y : Val S}

theorem exists_lift (w : Weighted L z x y)
    (raw : ∀ ⦃R : LR⦄ (p : S R), IsRaw E (z p) (x p) (y p)) :
    ∃ f : Hom S (Curve E), ∀ ⦃R : LR⦄ (p : S R), HasRep (f p) (z p) (x p) (y p) :=
  (CoordAPI.spec E).exists_lift w raw

variable [ThetaAPI]

theorem exists_iso_of_hasRep (f : Hom S (Curve E)) (w : Weighted L z x y)
    (rep : ∀ ⦃R : LR⦄ (p : S R), HasRep (f p) (z p) (x p) (y p)) :
    ∃ e : Line.Iso ((θ E).pull f) L,
      z = e.val * f.val (Z E) ∧ x = e.val^2 * f.val (X E) ∧ y = e.val^3 * f.val (Y E) :=
  (CoordAPI.spec E).exists_iso (ThetaAPI.spec E) f w rep

theorem exists_lift_iso (w : Weighted L z x y)
    (raw : ∀ ⦃R : LR⦄ (p : S R), IsRaw E (z p) (x p) (y p)) :
    ∃ (f : Hom S (Curve E)) (e : Line.Iso ((θ E).pull f) L),
      z = e.val * f.val (Z E) ∧ x = e.val^2 * f.val (X E) ∧ y = e.val^3 * f.val (Y E) := by
  obtain ⟨f,hf⟩ := exists_lift w raw
  exact ⟨f, exists_iso_of_hasRep f w hf⟩

theorem lift_affine {A : Type} [CommRing A] [Smooth E A] {a b c : A}
    (eqn : c^2 = b^3 + E.a*b*a^4 + E.b*a^6) (cop : IsCoprime a b) :
    ∃ (f : Hom (Spec A) (Curve E)) (e : Line.Iso ((θ E).pull f) 0),
      ∀ ⦃R : LR⦄ (i : Spec A R), i a = e.val i * Z E (f i) ∧
        i b = e.val i^2 * X E (f i) ∧ i c = e.val i^3 * Y E (f i) := by
  let v := Spec.scalar A
  have w : Weighted 0 (v a).val (v b).val (v c).val :=
    ⟨Line.zero_section_iff.mpr (v a).reg, by rw [smul_zero]; exact Line.zero_section_iff.mpr (v b).reg,
      by rw [smul_zero]; exact Line.zero_section_iff.mpr (v c).reg⟩
  have raw (R : LR) (i : Spec A R) : IsRaw E (i a) (i b) (i c) := by
    refine ⟨by simpa using congrArg i eqn, ?_, fun h => (h (Smooth.map E i)).elim⟩
    obtain ⟨s,t,h⟩ := cop.map i
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
      (show IsUnit (s * i a + t * i b) from h.symm ▸ isUnit_one)).imp
      isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right
  obtain ⟨f,e,hz,hx,hy⟩ := exists_lift_iso w raw
  exact ⟨f,e,fun _ i => ⟨congrArg (Val.eval i) hz, congrArg (Val.eval i) hx,
    congrArg (Val.eval i) hy⟩⟩

variable [NegAPI]

/-- Normalized isomorphism for inversion (fixes the chosen fiber at the origin). -/
theorem exists_neg_iso (f : Hom S (Curve E)) :
    ∃ e : Line.Iso ((θ E).pull (-f)) ((θ E).pull f),
      e.val * (-f).val (Z E) = -f.val (Z E) ∧
      e.val^2 * (-f).val (X E) = f.val (X E) ∧
      e.val^3 * (-f).val (Y E) = f.val (Y E) ∧
      e.val^2 = 1 ∧
      ∀ ⦃R : LR⦄ (p : S R), (IsUnit (Z E (f p)) → e.val p = -1) ∧
        (¬IsUnit (Z E (f p)) → e.val p = 1) := by
  classical
  let r : Val S := ⟨fun p => if IsUnit (Z E (f p)) then -1 else 1⟩
  have sq : r^2 = 1 := by
    ext R p
    simp only [Val.pow_apply, r, Val.one_apply]
    split <;> simp
  have hu (q : Point S) : IsUnit (r q.x) := by
    simp only [r]
    split <;> simp
  have ez : r * (-f).val (Z E) = -f.val (Z E) := by
    ext R p
    simp only [Val.mul_apply, r, Hom.val_apply, Hom.neg_apply, Val.neg_apply]
    split
    · rename_i h; simp [(coords_neg_unit h).1]
    · rename_i h; simp [(coords_neg_nonunit h).1]
  have ex : r^2 * (-f).val (X E) = f.val (X E) := by
    rw [sq, one_mul]
    ext
    simp
  have ey : r^3 * (-f).val (Y E) = f.val (Y E) := by
    rw [pow_succ, sq, one_mul]
    ext R p
    simp only [Val.mul_apply, r, Hom.val_apply, Hom.neg_apply]
    split
    · rename_i h; simp [(coords_neg_unit h).2.2]
    · rename_i h; simp [(coords_neg_nonunit h).2.2]
  have hr : ((θ E).pull f - (θ E).pull (-f)).Section r := by
    refine ((weighted E).pull (-f)).section_ratio ?_ hu ?_
    · intro q
      rw [or_iff_not_imp_left]
      intro hn
      exact ⟨((coord (-f q.x)).nonunit hn).1, (coord (-f q.x)).raw.isUnit_y hn⟩
    · rw [ez, ex, ey]
      exact ⟨(section_pull_Z f).neg, section_pull_X f, section_pull_Y f⟩
  exact ⟨.mk' r hr hu, ez, ex, ey, sq, fun _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩

omit [ThetaAPI] [NegAPI] in
theorem coords_test_nonunit (p : Curve E R) {R' : LR} (i : Spec R R')
    (h : ¬IsUnit (i (Z E p))) :
    Z E (test p i) = i (Z E p) ∧ X E (test p i) = i (X E p) ∧ Y E (test p i) = i (Y E p) :=
  (hasRep_map p i).coords (((coord p).raw.map i).coord_of_nonunit h (by
    rw [((coord p).nonunit (fun hz => h (hz.map i))).2, map_neg]))

end Curve
end OAI.NumberTheory.BSD.AG
