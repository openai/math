module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.GraphTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Gysin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrCycl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Winding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Curve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CompactFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Kunneth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGChange

/-!
# Scalar trace formula

Here we assemble the proof, in particular providing the H¹
compatibility for the testing cover and passing from mod ℓⁿ
congruences to the ℓ-adic formula.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common BSD.Plate BSD.Plate.Sing
open scoped Analytic

set_option backward.isDefEq.respectTransparency false

public noncomputable section

namespace BSD.Weight.Scalar


section Paths

open QP hiding B

variable {σ : K →+* K} {C D : QP K} {m : ℕ} [NeZero m]

lemma spin_bc (d : D ⟶ C) {x : PtsK D} {z} (h : d.hom.app (.id K) x = z) :
    (d.bc σ).hom.app (.id K) (spin σ x) = spin σ z := by
  subst z; exact spin_nat ..

lemma spin_cx (x : PtsK D) :
    D.space.map (cx.comp σ) rfl x =
      toCx (X := D.bc σ) (spin σ x) :=
  (D.space.map_map σ rfl cx rfl x).symm

lemma eval_move (d : D ⟶ C) (a : Hm C m) (h : pb d a = 0) {x y : PtsK D} {z}
    (hx : d.hom.app (.id K) x = z) (hy : d.hom.app (.id K) y = z) (p q) :
    evalProjected d a hx hy p =
      evalProjected (d.bc σ) (move (ZMod m) C σ a)
        (spin_bc d hx) (spin_bc d hy) q := by
  induction p using Quotient.inductionOn with
  | _ p =>
  induction q using Quotient.inductionOn with
  | _ q =>
  let p' := (p.map (d.cont cx)).cast (cx_map d hx).symm (cx_map d hy).symm
  let q' := (q.map ((d.bc σ).cont cx)).cast (cx_map _ (spin_bc d hx)).symm
    (cx_map _ (spin_bc d hy)).symm
  exact (gal_evalLoop d (.id K) cx (cx.comp σ) x y (hx.trans hy.symm) p' q'
    ⟨p,fun _ => rfl⟩
    ⟨q.cast (spin_cx x) (spin_cx y),fun _ => rfl⟩ a h).symm

lemma pb_act (s : Step C.space σ) (a : Hm C m) :
    pb (s.qiso C).hom (act (ZMod m) C s a) = move (ZMod m) C σ a := by
  change pb _ (pb (s.qiso C).inv (move _ _ _ a)) = _
  rw [← pb_comp,Iso.hom_inv_id,pb_id]

lemma stable_act (s : Step C.space σ) :
    Stable s (act (ZMod m) C s) where
  kill d a h := by
    change pb (d.bc σ ≫ (s.qiso C).hom) _ = _
    rw [pb_comp]
    refine (congrArg (pb (d.bc σ)) (pb_act s a)).trans ?_
    have t : move (ZMod m) _ σ (pb d a) = _ := move_B _ d a
    exact t.symm.trans (by rw [h,map_zero])
  agree d a _ h := by
    intro x y z hx hy p q
    rw [eval_move d a h hx hy p q, ← pb_act s]
    exact eval_along q (cx_map _ (spin_bc d hx)) (cx_map _ (spin_bc d hy))
      (s.qiso C).hom _ (cx_map _ (spin_run s z))

end Paths

section Curve

structure Coh (C : QP K) : Prop where
  free (R : Type) [CommRing R] : Module.Free R (B C R)
  fin (R : Type) [CommRing R] : Module.Finite R (B C R)
  bc {R S : Type} [CommRing R] [CommRing S] (u : R →+* S) :
    IsBC u (bCoeff (pts C) u.toAddMonoidHom)
  kun (R : Type) [CommRing R] : (outer (pts C) (pts C) R).Kunneth R

variable {C : QP K}

lemma curve_coh (proj : C.Proj) (dim : C.Dim 1) : Coh C := by
  have h : Sing.FiniteType (pts C) := (C.scene cx).toStage.finiteType
  have : Module.Free ℤ (Betti (pts C) ℤ) :=
    (C.scene cx).curve_free (fun x => dim.cdim x) (h.finite_self _)
  exact {
    free R := h.free_self R
    fin R := h.finite_self_of_free R
    bc u := (h.qbc_ring_of_free u).bc
    kun R := h.kunneth_free _ R }

lemma Coh.finite (h : Coh C) (m : ℕ) [NeZero m] :
    Finite (Hm C m) := by
  have := h.fin (ZMod m)
  exact Module.finite_of_finite (ZMod m)

lemma Coh.str {R S : Type} [CommRing R] [CommRing S] [GalTag R] [GalTag S]
    (h : Coh C) {σ : K →+* K} (s : Step C.space σ) (u : R →+* S) :
    u (str R (act R C s)) = str S (act S C s) := by
  let := u.toAlgebra
  have := h.free R
  have := h.fin R
  have hu : IsBC (algebraMap R S) (bCoeff (pts C) u.toAddMonoidHom) := h.bc u
  exact str_baseChange (act_linear _ C s) (act_linear _ C s) (bCoeff _ u.toAddMonoidHom)
    hu.tensorEquiv hu.tensorEquiv_one_tmul (bCoeff_act C s u)

end Curve

section

variable {f : Fr} {ℓ : ℕ} [Fact ℓ.Prime] (ne : ℓ ≠ f.p)
include ne

lemma act_mark {C : QP K} (dim : C.Dim 1) (s : Step C.space f.σ)
    (n : ℕ) (r : ZMod (ℓ^n)) (hr : (f.q : ZMod (ℓ^n)) * r = 1)
    (z : PtsK C) :
    act (ZMod (ℓ^n)) C s ((canonical _).cycle (mark_codim dim z)) =
      r • (canonical _).cycle (mark_codim dim (s.run z)) := by
  have h := act_gysin_point (ZMod (ℓ ^ n)) dim s z 1
  rw [pow_one] at h
  have e : ((cycl (ZMod (ℓ ^ n)) f.g)⁻¹).val = r :=
    left_inv_eq_right_inv (Units.inv_mul _) ((f.cycl_m ne n).symm ▸ hr)
  rw [← e]
  exact h

/-- The compact Scalar trace formula. -/
theorem compact {X : QP f.R} (proj : X.Proj) (dim : X.Dim 1)
    (conn : ConnectedSpace (pts (X.bc f.gen))) (s : Step X.space f.σR) :
    Scores (X := X) (χ ℓ) s := by
  let C := X.bc f.gen
  let t : Step C.space f.σ := gen s
  have p : C.Proj := proj.bc f.gen
  have d : C.Dim 1 := dim.bc f.gen
  have h := curve_coh p d
  change _ ∧ (f.q : ℚ_[ℓ]) * str ℚ_[ℓ] (act ℚ_[ℓ] C t) = _
  rw [← h.str t (algebraMap ℤ_[ℓ] ℚ_[ℓ])]
  refine congr_limit _ (fun n => (f.cycl_m ne n) ▸ Units.isUnit _) ?_
  intro n _ r hr a b ha hb
  rw [h.str t (PadicInt.toZModPow n)] at hb
  have := h.free (ZMod (ℓ^n))
  have := h.fin (ZMod (ℓ^n))
  have : Finite (Hm (X.bc f.gen) (ℓ^n)) := h.finite _
  obtain ⟨k⟩ := has_knot p d (h.kun (ZMod (ℓ^n)))
  exact total_test (canonical ℓ) ne n (canonical _) proj dim s (stable_act t)
    (k.balanced (act_bCnst _ _ _ 1) t r (act_mark ne d t n r hr) ha hb)

theorem rules : Rules (f := f) (χ ℓ) where
  compact s p d conn := compact ne p d ((conn_iff _).mpr conn) s
  gysin ht hr hi c := χ_complement ne c hi ht hr
  finite s fin := χ_finite _ _ s ((finite_cx_iff _).mp fin)
  iso e h := χ_iso _ e.hom h

end

theorem scalar_proof {f : Fr} {ℓ : ℕ} [Fact ℓ.Prime] (ne : ℓ ≠ f.p)
    {B X D : QP f.R} {s : Step B.space f.σR} {t : Step X.space f.σR}
    {i : B ⟶ X} [IsOpenImmersion i.hom.scheme.left]
    (over : s.Over t i.hom) (proj : X.Proj)
    {I : Type} [Fintype I] (b : I → B.space.pt (.id f.R))
    (fix : ∀ j, s.run (b j) = b j)
    (spec : ∀ x, (s.bc _ _ f.red_σR).run x = x → ∃! j, B.space.map f.red rfl (b j) = x)
    (d : D ⟶ B) [IsFinite d.hom.scheme.left] [Etale d.hom.scheme.left]
    (good : Compactifies f.gen f.red i.hom d.hom)
    (conn : ConnectedSpace ((D.bc f.gen).space.pt cx)) :
    ScalarTest ℓ f.q (s.bc _ _ f.gen_σR) (fun j => B.space.map f.gen rfl (b j)) (d.bc f.gen) := by
  intro E v coat w hw
  have model := (canonical ℓ).coat_model ne coat
  exact (rules ne).model over proj fix spec d good model
    ((conn_iff _).mp coat.connected) hw

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
