module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.GeoJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Change

/-!
# Relative Rose rotation

At every twist, we have two elementary lines Tate and Rose. They
are K-isomorphic, via Betti identity matrix. Its D action transports
the local frames up to a phase action, of order dividing
four, thus preserving log volumes at every place.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.SampleFrames.Rotation

open Common P4 Log SampleSeed _root_.CategoryTheory CategoryTheory
open scoped _root_.Matrix

variable (n : ℕ)

theorem one_K : (rose.obj n).IsKEquivariant (tate.obj n) 1 := by
  induction n with
  | zero => exact Coeff.tate.gaussKIso.isKEquivariant
  | succ n ih => exact ih.twist

def turn : (rose.obj n).GeoMap (tate.obj n) := (one_K n).geo

def unturn : (tate.obj n).GeoMap (rose.obj n) :=
  (Coeff.IsKEquivariant.inv (e := 1) (one_K n)).geo

theorem turn_conj (g : GalAbs ℚ) :
    (turn n).conj g = (gaussChar g).val • 1 := by
  by_cases h : g ∈ gaussSub
  · rw [(gaussChar_eq_one g).mpr h, Units.val_one, one_smul]
    exact (one_K n).geo_conj_mem h
  · have h' := (Int.units_eq_one_or (gaussChar g)).resolve_left (mt (gaussChar_eq_one g).mp h)
    have hr : (rose.obj n).conj = -(tate.obj n).conj := by
      change (Coeff.tate.gauss.shift n).conj = -(Coeff.tate.shift n).conj
      rw [Coeff.shift_conj, Coeff.shift_conj, Coeff.gauss_conj, smul_neg]
    rw [turn, (one_K n).geo_conj_notMem h, hr, Matrix.mul_one, Matrix.mul_neg,
      Coeff.conj_mul_conj, h']
    simp

theorem c_ratio :
    (rose.bc n).col () = (-Complex.I) • (tate.bc n).col () := by
  have hr := (frames.atSeed rose n).bc_norm
  have ht := (frames.atSeed tate n).bc_norm
  rw [Matrix.det_unique (n := Unit)] at hr ht
  funext (_ : Unit)
  apply mul_right_cancel₀ (pow_ne_zero (rose.w n) framePeriod_ne)
  refine hr.trans ?_
  change -Complex.I = (-Complex.I * _) * _
  rw [mul_assoc]
  exact ((congrArg (_ * ·) ht).trans (mul_one _)).symm

open Hodge

theorem p_ratio (p : Nat.Primes) :
    Periods.col p (rose.bp n p ()).val =
      rose.turnP p • Periods.col p (tate.bp n p ()).val := by
  have hr := (frames.atSeed rose n).bp_norm p
  have ht := (frames.atSeed tate n).bp_norm p
  rw [Matrix.det_unique (n := Unit)] at hr ht
  funext (_ : Unit)
  apply mul_right_cancel₀ (pow_ne_zero (rose.w n) (BDR.t_ne_zero p))
  refine hr.trans ?_
  change _ = (rose.turnP p * _) * _
  rw [mul_assoc]
  exact ((congrArg (_ * ·) ht).trans (mul_one _)).symm

theorem formula (p : Nat.Primes) :
    (turn n).DRFormula (rose.bp n p ()) (fun _ : Unit => -iQbar)
      (fun _ => tate.bp n p ()) := by
  intro g
  rw [turn_conj, Matrix.castInt_zsmul, Matrix.castInt_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, Fintype.sum_unique, p_ratio]
  rw [map_neg, gal_iQbar, ← smul_neg, map_zsmul, map_neg, map_zsmul, map_neg, smul_assoc]
  rfl

variable {C : Context} (P : Pool C)

theorem alpha_real :
    (P.alphaHom (-iQbar)).toReal = P.cMass (-Complex.I) := by
  rw [← P.thetaHom_eval]
  refine congrArg P.thetaHom ?_
  ext γ
  change γ.emb (-iQbar) = -Complex.I
  rw [map_neg, γ.emb_I]

variable [HighOn]

def arrow := P.dmap (rose.primary n) (tate.primary n) (turn n)

instance : IsIso (arrow n P) := by
  have h : (unturn n).comp (turn n) = .id _ := Coeff.GeoMap.ext (one_mul _)
  have k : (turn n).comp (unturn n) = .id _ := Coeff.GeoMap.ext (one_mul _)
  refine ⟨P.dmap (tate.primary n) (rose.primary n) (unturn n), ?_, ?_⟩
  · rw [arrow, ← P.dmap_comp, h]
    exact P.dmap_id _
  · rw [arrow, ← P.dmap_comp, k]
    exact P.dmap_id _

theorem arrow_arch :
    P.cCol (rose.primary n) ((rose.bc n).col ()) ≫ (arrow n P).real =
      (P.alphaHom (-iQbar)).toReal ≫ P.cCol (tate.primary n) ((tate.bc n).col ()) := by
  rw [alpha_real, arrow, Pool.cCol, P.pathCol_dmap]
  apply P.psi_ext
  intro i
  rw [P.pathCol_psi, Category.assoc, P.cCol_psi, P.cMass_mul]
  refine congrArg P.thetaHom ?_
  ext γ
  refine (congrFun (Pool.labelAct_apply (turn n)
    (fun j => .const _ ((rose.bc n).col () j)) γ) i).trans ?_
  rw [turn_conj, (gaussChar_eq_one _).mpr γ.property, Units.val_one, one_smul,
    Matrix.castInt_one, Matrix.one_mulVec, c_ratio]
  rfl

theorem arrow_fin (p : Nat.Primes) :
    (P.jetD (rose.primary n) p).col (rose.bp n p ()) ≫ (arrow n P).finite p =
      (P.alphaHom (-iQbar)).toFinite p ≫
      (P.jetD (tate.primary n) p).col (tate.bp n p ()) := by
  rw [arrow, P.jetD_dmap (rose.primary n) (tate.primary n) p (turn n)
    (rose.bp n p ()) _ _ (formula n p), Fintype.sum_unique]

end BSD.P6.SampleFrames.Rotation

namespace BSD.P4.Lambda.Frame

open _root_.CategoryTheory CategoryTheory Log Graph Proj.Hom P3.Vol

private lemma phase_zero {P : Probe} [P.Saturated] {X : QForm P} (w : Path X X)
    (h : ∀ v, (w v).hom ≫ (w v).hom ≫ (w v).hom ≫ (w v).hom = 𝟙 _) :
    w.shift = 0 := by
  have hw : w.trans (w.trans (w.trans w)) = .refl _ :=
    funext fun v => Iso.ext (h v)
  funext v
  have hv := congrFun (congrArg Path.shift hw) v
  simp only [Path.shift_trans, Pi.add_apply, Path.shift_refl, Pi.zero_apply] at *
  linarith

variable {R : P2.Realization} {X Y : Raw R.A}

private def single : Fixture Unit (tile R).toQ (tile R).toQ where
  col _ := 𝟙 _
  row _ := 𝟙 _
  col_row_self _ := Category.id_comp _
  col_row_ne h := (h rfl).elim
  total := by simp

private lemma via_single (f : Frame X Unit) (v) :
    (f.via single v).hom = run v (f.arch.col ()) (fun p => (f.fin p).col ()) := by
  have h := f.via_col single v ()
  change QForm.realizeMap v (𝟙 _) ≫ _ = _ at h
  rw [QForm.realizeMap_id, Category.id_comp] at h
  exact h

/-- The order-four phase preserves log volumes at every place, so
the arithmetic isomorphism itself witnesses equality of keys. -/
theorem key_rotate
    (f : Frame X Unit) (g : Frame Y Unit)
    (i : X ≅ Y)
    (b : (Raw.unit R.A).rational ⟶ (Raw.unit R.A).rational)
    (hb : b ≫ b ≫ b ≫ b = 𝟙 _)
    (h : f.arch.col () ≫ i.hom.real = b.toReal ≫ g.arch.col ())
    (h' : ∀ p, (f.fin p).col () ≫ i.hom.finite p =
      b.toFinite p ≫ (g.fin p).col ()) :
    f.key = g.key := by
  let e := (Lat.toQFunctor _).mapIso (R.W.evalA.mapIso i)
  let w := ((f.via single).trans (.ofIso e)).trans (g.via single).symm
  have wave (v) : (w v).hom = run v b.toReal b.toFinite := by
    rw [← cancel_mono (g.via single v).hom]
    unfold w
    rw [Path.trans_hom, Path.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Path.trans_hom, Path.ofIso_hom]
    change _ ≫ QForm.realizeMap v (R.W.evalA.map i.hom).toQ = _
    rw [via_single, ← run_integral, via_single, ← run_comp, ← run_comp]
    exact run_congr v h h'
  have hz : w.key = 0 := by
    rw [Path.key, phase_zero w, map_zero, sub_self, add_zero]
    intro v
    rw [wave, ← run_comp, ← run_comp, ← run_comp]
    simp only [← toReal_comp, ← toFinite_comp, hb, toReal_id, toFinite_id, run_id]
  unfold w at hz
  rwa [Path.key_trans, Path.key_trans, Path.key_ofIso, via_key, add_zero, Path.key_symm, via_key,
    ← sub_eq_add_neg, sub_eq_zero] at hz

end BSD.P4.Lambda.Frame

namespace BSD.P6.SampleFrames

open _root_.CategoryTheory CategoryTheory Rotation SampleSeed P4 Common Log
open Hodge

theorem rotate [HighOn] {C : Context} (P : Pool C) (n : ℕ) :
    (panel P rose n).frame.key = (panel P tate n).frame.key := by
  refine Lambda.Frame.key_rotate _ _ (asIso (arrow n P)) (P.alphaHom (-iQbar))
    ?_ (arrow_arch n P) (arrow_fin n P)
  rw [← Category.assoc, ← Pool.alphaHom_mul, ← pow_two, neg_sq, iQbar_sq,
    ← Pool.alphaHom_mul, neg_mul_neg, one_mul, Pool.alphaHom_one]

end BSD.P6.SampleFrames

end OAI.NumberTheory.BirchSwinnertonDyer
