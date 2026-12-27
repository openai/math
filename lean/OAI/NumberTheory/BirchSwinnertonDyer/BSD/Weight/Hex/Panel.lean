module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Bend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Normalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair

/-!
# Affine lower bound

Using the echo lemma in degree equal to dimension:
* Geometric construction of cut in Panel: linear perturbation
  applied to "cross", for a finite projection.
* Apply discrepancy estimate to that cut.
* Shrinking and choosing power as needed.

Then spread to other degrees by weak Lefschetz / affine vanishing.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Function
open BSD.Plate
open BSD.Common hiding Test
open scoped Analytic

namespace BSD.Weight.Hex

open Spread Sing

variable {A : Type} [CommRing A]
  {ℓ : ℕ} [Fact ℓ.Prime]

open QP

variable {X Y : QP A} {d r C : ℕ}

private def panelZero (X : QP A) : Panel X 0 ≅ trivial A :=
  QP.isoMk (GeoOps.piEmpty _)

private lemma panel_dim (hd : X.Dim d) : (Panel X r).Dim (d*r) := by
  induction r with
  | zero => rw [mul_zero]; exact (trivial_dim A).of_etale (panelZero X).hom
  | succ r ih =>
    rw [Nat.mul_succ, add_comm (d*r)]
    exact (hd.prod ih).of_etale (panelSucc X r).hom

private def panelMap (r : ℕ) (e : X ⟶ Y) : Panel X r ⟶ Panel Y r :=
  piMap (fun _ => e)

private lemma panel_closed (r : ℕ) (e : X ⟶ Y)
    (he : IsClosedImmersion e.hom.scheme.left) :
    IsClosedImmersion (panelMap r e).hom.scheme.left := by
  induction r with
  | zero =>
    rw [show panelMap 0 e = (panelZero X ≪≫ (panelZero Y).symm).hom from
      pi_ext (fun i => isEmptyElim i)]
    infer_instance
  | succ r ih =>
    have eq : panelMap (r+1) e ≫ (panelSucc Y r).hom =
        (panelSucc X r).hom ≫ e.prod (panelMap r e) := rfl
    rw [← Iso.eq_comp_inv] at eq
    rw [eq]
    have := e.prop_prod _ (@IsClosedImmersion) he ih
    simp only [comp_hom, Sch.scheme_comp, Over.comp_left]
    infer_instance

variable {I : Type} [Fintype I]

private def flat : Panel (affine A I) r ≅ affine A (Fin r × I) where
  hom := ⟨{ app := fun _ x p => x p.1 p.2
            naturality := by intros S T _ _ a b i h x; subst b; rfl }⟩
  inv := ⟨{ app := fun _ x j k => x (j,k)
            naturality := by intros S T _ _ a b i h x; subst b; rfl }⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

private def embed (r : ℕ) (e : X ⟶ affine A I) : Panel X r ⟶ affine A (Fin r × I) :=
  panelMap r e ≫ flat.hom

private lemma embedded (e : X ⟶ affine A I) (he : IsClosedImmersion e.hom.scheme.left) :
    IsClosedImmersion (embed r e).hom.scheme.left := by
  have := panel_closed r e he
  rw [embed, comp_hom, Sch.scheme_comp, Over.comp_left]
  infer_instance

private def braid (r : ℕ) (t : X ⟶ affine A (Fin d)) : Panel X r ⟶ ga A :=
  ⟨{ app := fun b x => cross 0 (t.hom.app b ∘ x)
     naturality := by
       intros S T _ _ a b i h x; subst b
       change _ = i (cross 0 _)
       rw [map_cross, show i ∘ (0 : Fin d → S) = 0 by ext; exact map_zero i]
       exact congrArg (cross 0) (funext fun j => t.hom.naturality i rfl (x j)) }⟩

section

variable (e : X ⟶ affine A I) (t : X ⟶ affine A (Fin d))
  (a : Option (Fin r × I) → A)

private abbrev cut := Cut.scalar (perturb (embed r e) (braid r t) a).hom

private lemma discrepancy (h : Bound t C) (reg : (cut e t a).Regular) (s : Test A) :
    ((s.count (Panel X r) : ℝ) - s.f.q * s.count ((Panel X r).zero _ reg))^2 ≤
      (C:ℝ)^(2*r) * (s.f.q : ℝ)^(d*(r+1)+2) := by
  let F := s.f.F
  let S := X.space.pt s.spec
  have : Finite S := X.finite_pt s.spec
  let b := s.spec (a none)
  let l (i) (x : S) := ∑ j, s.spec (a (some (i,j))) * e.hom.app s.spec x j
  let m : S → Fin d → F := t.hom.app s.spec
  have hh : s.count ((Panel X r).zero _ reg) = Nat.card
      {x : Fin r → S // b + (cross 0 (m ∘ x) + ∑ i, l i (x i)) = 0} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.refl _) (fun x => ?_)
    change (perturb (embed r e) (braid r t) a).hom.app s.spec x = (0 : F) ↔ _
    rw [perturb_app, Fintype.sum_prod_type, add_assoc, add_comm (∑ _, _)]
    rfl
  rw [hh, ← s.f.card_F]
  exact count_bound m C (h _ s.spec) l b

end

private lemma van (ha : IsAffine X.space.scheme.left) (hd : X.Dim d)
    {i : ℤ} (hi : d < i) (b : A →+* ℂ) (x : X.B b ℚ_[ℓ]) (dx : (X.B b ℚ_[ℓ]).Deg i x) : x = 0 :=
  affine_vanishing (X.bc b) (hd.bc b) (affine_bc b ha) (.id ℂ) ℚ_[ℓ] hi dx

private lemma aff (u : X ⟶ Y) (hu : IsClosedImmersion u.hom.scheme.left)
    (h : IsAffine Y.space.scheme.left) : IsAffine X.space.scheme.left :=
  isAffine_of_isAffineHom u.hom.scheme.left

private lemma dim_zero (hd : X.Dim d) {c : Cut X.space} (hc : c.Regular) :
    (X.zero c hc).Dim (d-1) :=
  hc.dim d

variable [Ground A] {ε : ℝ}

private lemma lower_cut (hd : X.Dim d) (pos : 0 < d)
    (hr : 0 < r) (he : d+2 ≤ ε*r)
    (e : X ⟶ affine A I) (cl : IsClosedImmersion e.hom.scheme.left)
    (t : X ⟶ affine A (Fin d)) (h : Bound t C)
    (a : Option (Fin r × I) → A)
    (taut : Taut ℓ (Panel X r) (d*r) (cut e t a)) :
    LowerAt ℓ X d ε := by
  have w : (Panel X r).Dim (d*r) := panel_dim hd
  have aw := aff (embed r e) (embedded e cl) inferInstance
  have dh := dim_zero w taut.reg
  let u := (Panel X r).zeroι _ taut.reg
  have ah := aff u (by unfold u; infer_instance) aw
  exact lower_echo pos hr he w dh u (van ah dh (by
    have := Nat.mul_pos pos hr
    rw [← Nat.cast_mul]; omega)) taut.single _ (discrepancy e t a h taut.reg)

private lemma lower_bend (ha : IsAffine X.space.scheme.left)
    (hd : X.Dim d) (pos : 0 < d)
    (hr : 0 < r) (he : d+2 ≤ ε*r)
    (t : X ⟶ affine A (Fin d)) (h : Bound t C) :
    LowerAt ℓ X d ε := by
  obtain ⟨k,e,cl⟩ := X.exists_affine_closed
  obtain ⟨x,hx,a,taut⟩ := bend ℓ (embed r e) (embedded e cl) (braid r t) (panel_dim hd)
  have := Ground.away hx
  let i := algebraMap A (Localization.Away x)
  exact Goal.away hx (lower_cut (hd.bc i) pos hr he
    (e.bc i) (Sch.prop_bc (@IsClosedImmersion) _ cl i)
    (t.bc i) (h.bc i) a taut)

private lemma lower_dim (ha : IsAffine X.space.scheme.left)
    (hd : X.Dim d) (he : 0 < ε) :
    LowerAt ℓ X d ε := by
  rcases d.eq_zero_or_pos with rfl | pos
  · simpa using lower_zero hd he (ℓ := ℓ)
  obtain ⟨r,hr⟩ := exists_nat_gt ((d+2)/ε)
  have h : 0 < (r:ℝ) := lt_trans (by positivity) hr
  obtain ⟨x,hx,t,C,c⟩ := exists_proj ha hd
  have := Ground.away hx
  exact Goal.away hx (lower_bend (affine_bc _ ha) (hd.bc _) pos
    (show 0 < r by exact_mod_cast h) ((div_lt_iff₀' he).mp hr).le t c)

omit [Ground A] in
private lemma lower_step (u : Y ⟶ X)
    (single : ∀ᶠ t in Test.generic A, (u.relB (cx.comp t.gen) ℚ_[ℓ]).Single d)
    (ih : Lower ℓ Y ε) (top : LowerAt ℓ X d ε) :
    Lower ℓ X ε := by
  filter_upwards [single, ih, top] with t q h ht
  intro _ j z hz
  by_cases e : j = d
  · exact ht j z hz e
  refine h j z (hz.pull u ?_)
  intro x dx hx
  obtain ⟨r,rfl⟩ := ((rel_les (u.cont _) ℚ_[ℓ]).middle x).mp hx
  have := (bRelOut _ _).deg₀ (q r)
  exact this.symm.trans (dx.eq_zero (Ne.symm e))

private lemma lower_affine_dim (ha : IsAffine X.space.scheme.left)
    (hd : X.Dim d) (he : 0 < ε) :
    Lower ℓ X ε := by
  induction d generalizing A with
  | zero =>
    filter_upwards [lower_dim (ℓ := ℓ) ha hd he] with t ht
    intro _ j z hz
    apply ht j z hz
    by_contra e
    have := hz.nonneg
    obtain ⟨x,dx,nx⟩ := hz.nonempty
    exact nx (van ha hd (by omega) (cx.comp t.gen) x dx)
  | succ d ih =>
    obtain ⟨k,e,cl⟩ := X.exists_affine_closed
    obtain ⟨x,hx,a,taut⟩ := bend ℓ e cl (X.toTrivial ≫ gaZero A) hd
    let i := algebraMap A (Localization.Away x)
    have := Ground.away hx
    have ha' := affine_bc i ha
    have hd' := hd.bc i
    let u := (X.bc i).zeroι _ taut.reg
    exact Goal.away hx (lower_step u taut.single
      (ih (aff u (by unfold u; infer_instance) ha') (dim_zero hd' taut.reg))
      (lower_dim ha' hd' he))

public theorem lower_affine (ha : IsAffine X.space.scheme.left) (he : 0 < ε) :
    Lower ℓ X ε :=
  goal_of_piece (fun n => lower_affine_dim (aff (X.pieceι n) inferInstance ha) (X.piece_dim n) he)

end BSD.Weight.Hex

end OAI.NumberTheory.BirchSwinnertonDyer
