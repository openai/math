module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorption.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Complement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BundleIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CodimOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CodimLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Jouanolou
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Weak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeRelative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Absorb into cohomology of principal opens

Using residue shifts, Jouanolou replacement and WLT cutting.
The resulting [reduction to a principal open](../Absorb.lean)
expresses an eligible realization as a subquotient of a Tate twist of Hᵈ(U),
where U is a principal open in affine d-space and d can be arbitrarily
large among the even integers.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorption

open Plate CategoryTheory AlgebraicGeometry Function
open scoped Common.Analytic

open QP Sing

/-! ## Residue shift and Tate input -/

private theorem purity_piece {X Y U : QP Qbar}
    {i : Y ⟶ X} {j : U ⟶ X} {c : ℕ} (h : ClosedCodim i c)
    (t : Complement i j) (n z : ℤ) (eq : n + 2*c = z) :
    ((H Y n).twist (-c)).Piece (j.realizeRelN (.id _) z) := by
  refine (h.hom_purity_seat_slice t (.id _) n z eq).of_seat.piece_inj ?_
  let s := arch (RingHom.id Qbar)
  exact ((h.purity t s ℚ).injective_sliceMap (h.purity_bijective t s ℚ).injective _ _ eq :)

private theorem residue {m c : ℕ} {Y U : QP Qbar}
    {i : Y ⟶ affine Qbar (Fin m)} {j : U ⟶ affine Qbar (Fin m)}
    (h : ClosedCodim i c) (t : Complement i j) (k n : ℤ)
    (eq : n + 2*c = k+1) (pos : 0 < k) :
    (H Y n).Piece ((H U k).twist c) := by
  let s := arch (RingHom.id Qbar)
  have := contractible_affine s (Fin m)
  have b : (j.realizeRelN (.id _) (k+1)).Piece (H U k) := by
    apply (j.hom_in_seat_slice _ k _ rfl).of_seat.piece_surj
    refine DG.surjective_sliceMap_of_exact (rel_les (j.cont s) ℚ).left ?_ k rfl
    exact (Betti_single_contractible ((affine Qbar (Fin m)).space.pt s) ℚ).vanishes (by omega)
  simpa only [Rzn.twist_twist,neg_add_cancel,Rzn.twist_zero] using
    ((purity_piece h t _ _ eq).trans b).twist c

private theorem point :
    Rzn.unit.Piece (H (QP.trivial Qbar) 0) := by
  -- as GeometricProof
  let X := QP.trivial Qbar
  let b := RingHom.id Qbar
  let S := X.pt (arch b)
  refine Rzn.Hom.piece_inj
    ((X.hom_sliceProj b 0).comp (X.hom_unit_seat b).of_seat) ?_
  apply LeftInverse.injective (g := fun y => bAtPt (X := S) (() : S) y.val)
  intro q
  change bAtPt (X := S) _ ((Betti S ℚ).part 0 (q • bOne S ℚ)) = _
  rw [DG.part_smul, (deg_bOne ..).eq, map_rat_smul, bAtPt_bOne, smul_eq_mul, mul_one]

private theorem minus {n : ℕ} (npos : 0 < n) {X : QP Qbar}
    {i : QP.trivial Qbar ⟶ affine Qbar (Fin n)}
    {j : X ⟶ affine Qbar (Fin n)}
    (h : Complement i j) :
    Rzn.unit.Piece ((H X (2*n-1)).twist n) := by
  have := h.closed
  exact point.trans (residue
    (.of_dim (trivial_dim _) (affine_dim ..) (by simp)) h _ _ (by omega) (by omega))

public theorem puncture {n : ℕ} (npos : 0 < n) {X : QP Qbar}
    {i : QP.trivial Qbar ⟶ affine Qbar (Fin n)}
    {j : X ⟶ affine Qbar (Fin n)}
    (h : Complement i j) :
    (Rzn.tate (-n)).Piece (H X (2*n-1)) := by
  simpa only [Rzn.tate,Rzn.twist_twist,add_neg_cancel,Rzn.twist_zero] using (minus npos h).twist (-n)

private theorem step (n : ℕ) (hn : 0 < n) :
    Reach Rzn.unit (2*n-1) n := by
  have := (origin_codim Qbar (Fin n)).closed
  exact ⟨_,minus hn (origin Qbar (Fin n)).outside_spec⟩

/-! ## Second shift: hypersurface complement -/

private theorem principal {d : ℕ} {Y : QP Qbar}
    {f : Y ⟶ affine Qbar (Fin d)} (hf : ClosedCodim f 1) :
    ∃ σ, Complement f (U.ι σ) := by
  obtain ⟨p,hp⟩ := hf.affine_equation
  let σ := Poly.of p
  refine ⟨σ,hf.closed,inferInstance,?_⟩
  intro K _ a x
  rw [hp]
  have e : ((σ.bc a).eval x) = MvPolynomial.eval₂Hom a x p := by
    rw [Poly.eval_bc, show σ.val = p from Poly.val_of p]
    rfl
  rw [←e]
  exact ⟨by rintro ⟨y,rfl⟩; exact y.property.ne_zero,fun h => ⟨⟨x,isUnit_iff_ne_zero.mpr h⟩,rfl⟩⟩

private theorem flip {d : ℕ} {Y : QP Qbar}
    {f : Y ⟶ affine Qbar (Fin (1+d))} (hf : ClosedCodim f 1) :
    ∃ σ : Poly (Fin (1+d)) Qbar,
      (H Y d).Piece ((H (U σ) (↑(1+d : ℕ))).twist 1) := by
  obtain ⟨σ,hs⟩ := principal hf
  exact ⟨σ,residue hf hs _ _ (by omega) (by omega)⟩

/-- From pure hypersurface. -/
private theorem hyper {d : ℕ} {Y : QP Qbar} (hd : Y.Dim d) (k : ℕ)
    (hf : ∃ f : Y ⟶ affine Qbar (Fin (d+1)), IsClosedImmersion f.hom.scheme.left) :
    ∃ σ : Poly (Fin (1+k)) Qbar,
      (H Y k).Piece ((H (U σ) (↑(1+k : ℕ))).twist 1) := by
  let s := arch (RingHom.id Qbar)
  rw [add_comm d] at hf
  obtain ⟨f,hf⟩ := hf
  by_cases dk : k ≤ d
  · obtain ⟨Z,g,i,hz,_,_,inj⟩ := weak_iterate s f hd hf dk
    obtain ⟨σ,hσ⟩ := flip (f := i)
      (.of_dim hz (affine_dim ..) (by simp [add_comm]))
    exact ⟨σ, ((g.hom_seat_slice _ _).of_seat.piece_inj (inj _ _ le_rfl)).trans hσ⟩
  · have h := Y.affine_vanishing hd (isAffine_of_isAffineHom f.hom.scheme.left) s ℚ
      (show (d : ℤ) < k by omega)
    refine ⟨Poly.of 0,Rzn.Hom.zero.piece_inj ?_⟩
    rw [injective_iff_map_eq_zero]
    exact fun x _ => Subtype.ext (h x.property)

/-- From open in affine space. -/
private theorem second {m : ℕ} {X : QP Qbar}
    (j : X ⟶ affine Qbar (Fin m)) [IsOpenImmersion j.hom.scheme.left]
    (k l : ℕ) (hl : l = 1+k) :
    ∃ σ : Poly (Fin l) Qbar,
      (H X k).Piece ((H (U σ) l).twist 1) := by
  subst l
  obtain ⟨d,n,Y,u,f,hd,hf,lp⟩ := jouanolou_hypersurface j
  obtain ⟨σ,hσ⟩ := hyper hd k ⟨f,hf⟩
  exact ⟨σ, ((u.hom_seat_slice _ _).of_seat.piece_inj
    (fun _ _ e => Subtype.ext ((lp.bijective_affine _ _).1
      (congrArg Subtype.val e)))).trans hσ⟩

/-! ## First shift: from affine -/

/-- Pad closed embedding with zero coordinates as in `weak_lower`. -/
private theorem padded (Y : QP Qbar) (h : PureAffine Y) :
    ∃ (m c : ℕ) (i : Y ⟶ affine Qbar (Fin m)), 0 < c ∧ ClosedCodim i c := by
  obtain ⟨_,d,hd⟩ := h
  obtain ⟨n,e,he⟩ := Y.exists_affine_closed
  let coords (i : Fin n) : Y ⟶ ga Qbar := e ≫ affineπ Qbar i
  let z (_ : Fin (d+1)) : Y ⟶ ga Qbar := Y.toTrivial ≫ gaZero Qbar
  let i := affineLift (Fin.append coords z)
  let q := affineLift (fun j : Fin n => affineπ Qbar (Fin.castAdd (d+1) j))
  have eq : i ≫ q = e :=
    affine_ext (fun j => show Fin.append coords z (Fin.castAdd (d+1) j) = _ from Fin.append_left ..)
  rw [←eq,comp_hom,Common.Sch.scheme_comp,Over.comp_left] at he
  have : IsClosedImmersion i.hom.scheme.left := .of_comp _ q.hom.scheme.left
  exact ⟨_,n+1,i,by omega,.of_dim hd (affine_dim ..) (by rw [Nat.card_fin]; omega)⟩

private theorem first (Y : QP Qbar) (h : PureAffine Y) (r : ℕ) :
    ∃ n : ℕ, r ≤ n ∧ ∃ (σ : Poly (Fin (2*n)) Qbar) (t : ℤ),
      (H Y (2*r)).Piece ((H (U σ) (↑(2*n : ℕ))).twist t) := by
  obtain ⟨m,c,i,cp,hc⟩ := padded Y h
  have := hc.closed
  let n := r+c
  let k := 2*n-1
  have r₁ := residue hc i.outside_spec k (2*r) (by omega) (by omega)
  obtain ⟨σ,hσ⟩ := second i.outsideι k (2*n) (by omega)
  exact ⟨n,by omega,σ,1+c,by rw [←Rzn.twist_twist]; exact r₁.trans (hσ.twist _)⟩

/-! ## Assembly with padding -/

public theorem principal_of_tensor
    (tensor : ∀ X Y n m, ((H X n).tensor (H Y m)).Piece (H (X.prod Y) (n+m)))
    {V : Type} [AddCommGroup V] [Module ℚ V] {A : Rzn V} (h : A.Eligible) (b : ℕ) :
    ∃ n : ℕ, b ≤ n ∧ ∃ (σ : Poly (Fin (2*n)) Qbar) (t : ℤ),
      A.Piece ((H (U σ) (↑(2*n : ℕ))).twist t) := by
  have s : Fuel :=
    ⟨fun _ => capacity (by intros; trivial),tensor,step 1 (by decide),step 2 (by decide)⟩
  obtain ⟨r,v,Y,hr,hy,h⟩ := pure_even s h b
  obtain ⟨n,hn,σ,t,hσ⟩ := first Y hy r
  exact ⟨n,by omega,σ,t+v,by rw [←Rzn.twist_twist]; exact h.trans (hσ.twist _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorption
