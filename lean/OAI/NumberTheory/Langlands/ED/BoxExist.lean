module

public import OAI.NumberTheory.Langlands.ED.Splitting
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-!
# Constructing external products

We work only on split widths at first. Data extension lets us express the
split diagram in the usual total format. Maps are determined using Künneth;
pencils in the two sets of marks are treated separately. Finally, complete.
-/

namespace OAI.NumberTheory.Langlands.ED

open scoped Ac TensorProduct
open Division (Arrow)

universe u

variable [Division] [Division.Laws]
variable {d e : Type} [Fintype d] [Fintype e] {D : Set (Width d)} {E : Set (Width e)}
variable {W W' : Width d} {V V' : Width e}
variable {C C' : Ac} {F : Ac.{u}} {P : BiAF C C' F}
variable {T : Target C} {T' : Target C'} {R : Target F}
variable {A : Diagram d C} {B : Diagram e C'} {X : Diagram (d ⊕ e) F}
variable (ha : IsPencil T D A) (hb : IsPencil T' E B)
variable (hr : R.Effective) (hp : BiPreserves T T' R P)

section
include ha hb hr hp

private theorem arrow_lift (hw : W ∈ D) (hw' : W' ∈ D) (hv : V ∈ E) (hv' : V' ∈ E)
    {S S' : F} (i : S = P (A W) (B V)) (j : S' = P (A W') (B V')) :
    ∃ m : Arrow (W.sum V) (W'.sum V') →+ Mor S S',
      ∀ f g, Fits (.ofEq i) (.ofEq j) (m (Division.box f g)) (P.map (A.map f) (B.map g)) := by
  subst S S'
  let := hr.module (P (A W) (B V)) (P (A W') (B V'))
  let l := LinearMap.mk₂ K0 (fun (f : Arrow W W') (g : Arrow V V') =>
      P.map (A.map f) (B.map g))
    (fun f f' g => by rw [ha.add hw hw', P.add_map])
    (fun c f g => by
      change _ = R.scalar c _ ≫ₐ _
      have eq : P.map (T.scalar c (A W)) (aid (B V)) = R.scalar c _ :=
        (hp.right (B V)).linear c _
      rw [ha.smul hw hw', ← eq, ← P.map_seq, Mor.aid_seq])
    (fun f g g' => by rw [hb.add hv hv', P.map_add])
    (fun c f g => by
      change _ = R.scalar c _ ≫ₐ _
      have eq : P.map (aid (A W)) (T'.scalar c (B V)) = R.scalar c _ :=
        (hp.left (A W)).linear c _
      rw [hb.smul hv hv', ← eq, ← P.map_seq, Mor.aid_seq])
  obtain ⟨k,h⟩ := Division.Laws.kunneth W W' V V'
  refine ⟨((TensorProduct.lift l).comp k.symm.toLinearMap).toAddMonoidHom, fun f g => ?_⟩
  change Fits _ _ ((TensorProduct.lift l) (k.symm _)) _
  rw [← h, k.symm_apply_apply, TensorProduct.lift.tmul]
  exact Fits.refl _

private theorem split_exists :
    ∃ X, Nonempty (Splitting P D E A B X) ∧
      ∀ {U U'} (f g : Arrow U U'), X.map (f+g) = X.map f + X.map g := by
  obtain ⟨obj,i⟩ := extend_split (D := D) (E := E) (fun _ => F) (fun _ => 0)
    (fun W _ V _ => P (A W) (B V))
  let S U U' := Arrow U U' →+ Mor (obj U) (obj U')
  choose m₀ h₀ using fun W hw V hv W' hw' V' hv' =>
    arrow_lift ha hb hr hp hw hw' hv hv' (i W hw V hv) (i W' hw' V' hv')
  choose m₁ h₁ using fun W hw V hv =>
    extend_split (S _) (fun _ => (0 : _ →+ _)) (m₀ W hw V hv)
  obtain ⟨m,h⟩ := extend_split (fun U => ∀ U', S U U') (fun _ _ => (0 : _ →+ _)) m₁
  refine ⟨⟨obj,fun {U U'} f => (m U U' : _ →+ _) f⟩, ?_, fun {U U'} f g => (m U U' : _ →+ _).map_add f g⟩
  apply Splitting.build (fun W hw V hv => .ofEq (i W hw V hv))
  intro W W' V V' hw hw' hv hv' f g
  change Fits _ _ ((m _ _ : _ →+ _) (Division.box f g)) _
  rw [h W hw V hv, h₁ W hw V hv W' hw' V' hv']
  exact h₀ _ _ _ _ _ _ _ _ f g

end

private def ExactStep (X : Diagram d F) (R : Target F) (W : Width d) (i : d) : Prop :=
  R.short
    (bip.lift (X.map (Division.s W i)) (X.map (Division.t W i)))
    (bip.desc (-X.map (Division.t (W+axis i) i)) (X.map (Division.s (W+axis i) i)))

private def StepFits {Y : Diagram d F} {Z : Diagram e F} (i : d) (j : e)
    (u : IsoA (Y W) (Z V)) (v : IsoA (Y (W + axis i)) (Z (V + axis j))) : Prop :=
  Fits u v (Y.map (Division.s W i)) (Z.map (Division.s V j)) ∧
  Fits u v (Y.map (Division.t W i)) (Z.map (Division.t V j))

omit [Division.Laws] in
private theorem step_of {Y : Diagram d F} {Z : Diagram e F} {i : d} {j : e}
    (hr : R.Effective) (h : ExactStep Z R V j)
    {u : IsoA (Y W) (Z V)} {v w}
    (hv : StepFits i j u v) (hw : StepFits i j v w) :
    ExactStep Y R W i :=
  hr.iso_bip h u.symm v.symm w.symm hv.1.symm hv.2.symm hw.2.neg.symm hw.1.symm

open Division.Laws
variable (s : Splitting P D E A B X)

section
include ha hb hr hp s

private theorem step_left (hw : W ∈ D) (hv : V ∈ E) (i : d) :
    ExactStep X R (W.sum V) (Sum.inl i) := by
  classical
  have eq : axis (d := d ⊕ e) (Sum.inl i) = (axis i).sum 0 := by
    apply Width.ext
    rintro (_|_) (_|_) <;>
      simp [axis_eq_diag, Width.diag_val, Matrix.diagonal_apply, Pi.single_apply]
  have shift {W : Width d} {U} (h : U = W.sum V) :
      U + axis (Sum.inl i) = (W + axis i).sum V := by
    rw [h, eq, ← Width.sum_add, add_zero]
  have m : Matrix.of (fun _ : Unit => Pi.single (Sum.inl i : d ⊕ e) 1) =
      Matrix.of (fun _ : Unit => (Pi.single i 1 : d → GaussRat)) *
        Matrix.fromCols (1 : Matrix d d GaussRat) (0 : Matrix d e GaussRat) := by
    rw [Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
    apply Matrix.ext
    rintro _ (_|_) <;> simp [Pi.single_apply]
  have fits {W : Width d} (hw : W ∈ D) {U} (h : U = W.sum V) :
      StepFits (Y := X) (Z := A.post (P.right (B V))) (W := U) (V := W) (Sum.inl i) i
        (s.isoAt hw hv h)
        (s.isoAt (ha.domain.axis hw i) hv (shift h)) := by
    constructor
    · have k := s.fitsAt hw (ha.domain.axis hw i) hv hv h (shift h)
        (Division.s W i) (Division.id V) (x := Division.s U (Sum.inl i))
        (by rw [symbol_box, symbol_id, changeVars_one, mul_one, symbol_s U,
          symbol_s W, changeVars_changeVars, m])
      rw [hb.id V hv] at k
      exact k
    · have k := s.fitsAt hw (ha.domain.axis hw i) hv hv h (shift h)
        (Division.t W i) (Division.id V) (x := Division.t U (Sum.inl i))
        (by rw [symbol_box, symbol_id, changeVars_one, mul_one, symbol_t U,
          symbol_t W, changeVars_changeVars, m])
      rw [hb.id V hv] at k
      exact k
  exact step_of hr ((ha.post hr (hp.right (B V))).pencil W hw i)
    (fits hw rfl) (fits (ha.domain.axis hw i) (shift rfl))

private theorem step_right (hw : W ∈ D) (hv : V ∈ E) (j : e) :
    ExactStep X R (W.sum V) (Sum.inr j) := by
  classical
  have eq : axis (Sum.inr j) = (0 : Width d).sum (axis j) := by
    apply Width.ext
    rintro (_|_) (_|_) <;>
      simp [axis_eq_diag, Width.diag_val, Matrix.diagonal_apply, Pi.single_apply]
  have shift {V : Width e} {U} (h : U = W.sum V) :
      U + axis (Sum.inr j) = W.sum (V + axis j) := by
    rw [h, eq, ← Width.sum_add, add_zero]
  have m : Matrix.of (fun _ : Unit => Pi.single (Sum.inr j : d ⊕ e) 1) =
      Matrix.of (fun _ : Unit => (Pi.single j 1 : e → GaussRat)) *
        Matrix.fromCols (0 : Matrix e d GaussRat) (1 : Matrix e e GaussRat) := by
    rw [Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
    apply Matrix.ext
    rintro _ (_|_) <;> simp [Pi.single_apply]
  have fits {V : Width e} (hv : V ∈ E) {U} (h : U = W.sum V) :
      StepFits (Y := X) (Z := B.post (P.left (A W))) (W := U) (V := V) (Sum.inr j) j
        (s.isoAt hw hv h)
        (s.isoAt hw (hb.domain.axis hv j) (shift h)) := by
    constructor
    · have k := s.fitsAt hw hw hv (hb.domain.axis hv j) h (shift h)
        (Division.id W) (Division.s V j) (x := Division.s U (Sum.inr j))
        (by rw [symbol_box, symbol_id, changeVars_one, one_mul, symbol_s U,
          symbol_s V, changeVars_changeVars, m])
      rw [ha.id W hw] at k
      exact k
    · have k := s.fitsAt hw hw hv (hb.domain.axis hv j) h (shift h)
        (Division.id W) (Division.t V j) (x := Division.t U (Sum.inr j))
        (by rw [symbol_box, symbol_id, changeVars_one, one_mul, symbol_t U,
          symbol_t V, changeVars_changeVars, m])
      rw [ha.id W hw] at k
      exact k
  exact step_of hr ((hb.post hr (hp.left (A W))).pencil V hv j)
    (fits hv rfl) (fits (hb.domain.axis hv j) (shift rfl))

private theorem pencil_of_split
    (h : ∀ {U U'} (f g : Arrow U U'), X.map (f+g) = X.map f + X.map g) :
    IsPencil R (split D E) X where
  domain := ha.domain.split hb.domain
  id := by
    rintro _ ⟨W,hw,V,hv,rfl⟩
    have k := s.fits hw hw hv hv (Division.id W) (Division.id V)
    rw [Division.box_id, ha.id W hw, hb.id V hv, P.map_aid] at k
    exact k.eq_left (Fits.aid _)
  comp := by
    rintro _ _ _ ⟨W,hw,V,hv,rfl⟩ ⟨W',hw',V',hv',rfl⟩ ⟨W'',hw'',V'',hv'',rfl⟩ f g
    induction f using Division.box_induction with
    | add f f' e e' => rw [add_comp, h, e, e', h, Mor.add_seq]
    | box f g₀ =>
      induction g using Division.box_induction with
      | add f f' e e' => rw [comp_add, h, e, e', h, Mor.seq_add]
      | box f' g' =>
        have k := s.fits hw hw'' hv hv'' (Division.comp f f') (Division.comp g₀ g')
        rw [Division.box_comp, ha.comp hw hw' hw'', hb.comp hv hv' hv'', P.map_seq] at k
        exact k.eq_left ((s.fits hw hw' hv hv' f g₀).seq (s.fits hw' hw'' hv' hv'' f' g'))
  add _ _ _ _ := h
  scalar := by
    rintro _ ⟨W,hw,V,hv,rfl⟩ a
    have k := s.fits hw hw hv hv (a • Division.id W) (Division.id V)
    have eq : P.map (T.scalar a (A W)) (aid (B V)) = R.scalar a _ :=
      (hp.right (B V)).linear a _
    rw [Division.smul_box, Division.box_id, ha.scalar W hw, hb.id V hv, eq] at k
    exact k.eq_left (hr.natural _ _)
  pencil := by
    rintro _ ⟨W,hw,V,hv,rfl⟩ (i|j)
    · exact step_left ha hb hr hp s hw hv i
    · exact step_right ha hb hr hp s hw hv j

end

variable [PencilExtension.{u}]

/-- Product existence, for a pairing into an effective target. -/
public theorem isBox_box
    (ha : IsPencil T D A) (hb : IsPencil T' E B)
    (hr : R.Effective) (hp : BiPreserves T T' R P) :
    IsBox R P D E A B (box R P D E A B) := by
  obtain ⟨X,⟨s⟩,h⟩ := split_exists ha hb hr hp
  obtain ⟨Y,hy,e⟩ := PencilExtension.lift hr (pencil_of_split ha hb hr hp s h)
  have ex : ∃ Y, IsBox R P D E A B Y := ⟨Y,hy,s.transport e⟩
  rw [box, dite_eq_left ex]
  exact ex.choose_spec

end OAI.NumberTheory.Langlands.ED
