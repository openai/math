module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Warp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Compass.Weight

/-!
# The crystalline price

Read the determinant of the calibrated model. We will use invertibility
also in the tray (maps respecting lattices up to bounded cost).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill

open _root_.CategoryTheory CategoryTheory Category Limits
open P5.Delta Annulus Weft Log


private def Hoist {P : Probe.{0}} {p : ℕ} {X : Tray P.RAb p}
    (f : X ⟶ X) : Prop :=
  IsIso (Tray.view.map f) → IsIso f

private lemma hoist {P : Probe.{0}} {p : ℕ} {X : Tray P.RAb p}
    (f : X ⟶ X) (g : X.space ⟶ X.space)
    (e : Tray.view.map f ≫ g = 𝟙 _)
    (h : Tray.Carry g) : Hoist f := by
  intro iso
  refine ⟨⟨g,h⟩,Subtype.ext e,Subtype.ext (?_ : g ≫ Tray.view.map f = 𝟙 _)⟩
  rw [← cancel_epi (Tray.view.map f), ← assoc, e, id_comp]
  exact (comp_id _).symm

section compass

open Lambda

variable {R : P2.Realization} {p : Nat.Primes} {X : Raw R.A}

private lemma held_finite (f : X.rational ⟶ X.rational)
    (g : X.finite p ⟶ X.finite p) (e : f.toFinite p ≫ g = 𝟙 _) :
    Hoist ((stock R.W p).map f) := by
  refine hoist _ (runF p g) ?_ ?_
  · have h : runQ f = (house R.W).map f :=
      (qFrame X).entry_ext (qFrame X) fun i j => (runQ_entry f i j).trans
        (P3.Vol.Lat.evalIncl_map_proj R.W.actAQ f i j).symm
    change ((house R.W).map f).adic p ≫ _ = _
    erw [← h, ← runF_toFinite, ← runF_comp, e, runF_id]
    rfl
  obtain ⟨k, hk⟩ := R.clear_finite p (fun i : X.shape × X.shape => g.matrix i.1 i.2)
  have h := runF_onChart p (p.val ^ k • g) (fun i j => by
    rw [Proj.Hom.entry_nsmul]
    exact hk (i, j))
  let a := AddMonoidHom.mk' (runF p (X := X) (Y := X)) (runF_add p)
  rw [show runF p _ = p.val ^ k • runF p g from map_nsmul a _ _] at h
  obtain ⟨t, ht⟩ := h
  rw [Preadditive.comp_nsmul] at ht
  exact ⟨k, t, ht.symm⟩

private lemma held_needle {Y : Wallet R.W} (f : Y ⟶ Y)
    {ι : Type} [Fintype ι] [DecidableEq ι] (n : Needle p Y ι)
    (a : Matrix ι ι ℚ_[p]) (hd : a.det ≠ 0) (e : n.Reads f a) :
    Hoist ((stock R.W p).map ((Wallet.bill _).map f)) := by
  let g := n.col * (a⁻¹).map (algebraMap ℚ_[p] (R.F p)) * n.row
  have h : (Y.back.finite p).proj = n.col * n.row := n.cr.symm
  refine held_finite (X := Y.back) _ (Raw.hom g ?right ?left) ?comp
  case right =>
    rw [h]
    simp only [g, Matrix.mul_assoc, ← Matrix.mul_assoc n.row n.col, n.rc, Matrix.one_mul]
  case left =>
    rw [h]
    simp only [g, Matrix.mul_assoc, ← Matrix.mul_assoc n.row n.col, n.rc, Matrix.one_mul]
  apply Proj.Hom.ext_matrix
  change g * Wallet.tower p f = (Y.back.finite p).proj
  rw [h, e]
  simp only [g, Matrix.mul_assoc, ← Matrix.mul_assoc n.row n.col, n.rc, Matrix.one_mul]
  rw [← Matrix.mul_assoc ((a⁻¹).map _), ← Matrix.map_mul,
    a.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

private lemma tower_sub {Y : Wallet R.W} (p : Nat.Primes) (f g : Y ⟶ Y) :
    Wallet.tower p (f-g) = Wallet.tower p f - Wallet.tower p g :=
  Matrix.ext fun _ _ => map_sub (R.af p) _ _

private lemma held_compass {s : Setting} {X : s.A} {phi : X ⟶ X} {op : s.J → (X ⟶ X)}
    (h : Compass s X phi op) (hdet : LinearMap.det (1 - s.φ) ≠ 0) :
    Hoist ((stock s.W s.p).map ((Wallet.bill _).map (𝟙 _ - phi))) := by
  let b := Module.finBasis ℚ_[s.p] s.V
  obtain ⟨n, -, e, -⟩ := h b
  rw [← LinearMap.det_toMatrix b] at hdet
  refine held_needle _ n _ hdet ?_
  rw [Needle.Reads, tower_sub, e, map_sub, LinearMap.toMatrix_one, Matrix.map_sub,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, n.cr]
  exact map_sub _

end compass

open P3.Vol

variable {s : Setting} {b : Soundings} {h : brisk s b}

variable (s) in
private lemma crys_ne (flow : s.Y.obj.Flow) : s.Y.obj.crys s.p ≠ 0 := by
  have i : Function.Injective (1 - s.φ : s.Endo) := by
    rw [injective_iff_map_eq_zero]
    exact fun x eq => flow.fixed s.p x (sub_eq_zero.mp eq).symm
  have u := (Module.End.isUnit_iff _).mpr ⟨i, LinearMap.injective_iff_surjective.mp i⟩
  exact (u.map LinearMap.det).ne_zero

public lemma price (flow : s.Y.obj.Flow) (A : Bundle s b h) :
    IsIso (𝟙 _ + (stock s.W s.p).map (-(Wallet.bill _).map A.φ)) ∧
    logDet (𝟙 _ + (space s.W s.p).map (-(Wallet.bill _).map A.φ)) =
      -((s.Y.obj.crys s.p).valuation * Real.log s.p) := by
  erw [← (stock s.W s.p).map_id, ← (space s.W s.p).map_id, ← Functor.map_add, ← Functor.map_add,
    ← sub_eq_add_neg, ← (Wallet.bill _).map_id A.J, ← Functor.map_sub]
  have hd := crys_ne s flow
  rw [← neg_mul, ← Int.cast_neg, ← Real.log_zpow, ← Padic.norm_eq_zpow_neg_valuation hd]
  obtain ⟨op,c⟩ := A.compass
  obtain ⟨iso,v⟩ := c.mu hd
  exact ⟨held_compass c hd iso,v⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill
