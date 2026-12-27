module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reciprocity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.Perfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Dual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cross.Cross

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep.Pair
open Hodge

variable {p : Nat.Primes} (K : Base p)
    {V W : CRep ℚ_[p] (GalAbs K)} (P : Pair V W (tateQ K p 1))

def hPair : V.H1 →ₗ[ℚ_[p]] W.H1 →ₗ[ℚ_[p]] ℚ_[p] :=
  P.cup.compr₂ (tateQ.inv p K.orientation).toLinearMap

lemma hPair_def (x y) : P.hPair K x y = tateQ.inv p K.orientation (P.cup x y) := by rfl

lemma hPair_flip (x y) : P.flip.hPair K y x = -P.hPair K x y := by
  rw [hPair_def, hPair_def, cup_flip, map_neg]

end BSD.Common.CRep.Pair

namespace BSD.Common.CRep.Pair
open Hodge Module

variable {p : Nat.Primes}
    {V W : CRep ℚ_[p] (Gp p)}
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W]
    (P : Pair V W (tateQ ℚ_[p] p 1))

lemma hPair_exp (hw : IsDR (base p) W) (x : DR (base p) V) (y : W.H1) :
    P.hPair (base p) (bkExp _ _ (Tangent.mk _ _ x)) y =
      -P.dr (base p) x (bkDual _ _ y).val := by
  rw [hPair_def, reciprocity _ _ hw]
  exact congrArg Neg.neg (Algebra.trace_self_apply _)

lemma val_det_hPair {ι : Type} [Fintype ι] [DecidableEq ι]
    {d : Basis ι ℚ_[p] (DR (base p) V)} {e : Basis ι ℚ_[p] (DR (base p) W)}
    {w w' : ι → ℤ} {u : Basis ι ℚ_[p] V.H1} {v : Basis ι ℚ_[p] W.H1}
    (hd : IsDR (base p) V) (he : IsDR (base p) W)
    (hu : IsBK d w u) (hv : IsBK e w' v) (hp : Function.Surjective P.map)
    (hn : (Matrix.of fun i j => P.hPair (base p) (u i) (v j)).det ≠ 0) :
    (Matrix.of fun i j => P.hPair (base p) (u i) (v j)).det.valuation =
      Padic.valuation (Matrix.of (fun i j => P.dr (base p) (d i) (e j))).det := by
  apply mul_left_cancel₀ (show ((2 : ℕ) : ℤ) ≠ 0 by decide)
  rw [← Padic.valuation_pow, ← Padic.valuation_pow]
  congr 1
  refine Cross.det_sq (fun i => 0 < w i) (fun i => 0 < w' i) (-1) (by simp) _ _ hn ?_
    ?_ ?_ ?_ ?_
  · exact Cross.nonzero d e _ (P.eq_zero_of_dr (base p) hd hp)
  · intro i j hi hj
    rw [Matrix.of_apply, ← hu.pos i hi, ← hv.pos j hj, hPair_exp P he, bkDual_exp he]
    simp
  · intro i j hi hj
    rw [Matrix.of_apply, ← hu.nonpos i (not_lt.mp hi), ← hv.nonpos j (not_lt.mp hj)]
    exact P.dr_zero (base p) (Subtype.property _) (Subtype.property _)
  · intro i j hi hj
    rw [Matrix.of_apply, Matrix.of_apply, ← hu.pos i hi, hPair_exp P he,
      hv.nonpos j (not_lt.mp hj), neg_one_mul]
  · intro i j hi hj
    rw [Matrix.of_apply, Matrix.of_apply, neg_neg, one_mul, ← neg_inj, ← hPair_flip,
      ← hv.pos j hj, hPair_exp P.flip hd, hu.nonpos i (not_lt.mp hi), dr_flip]

end BSD.Common.CRep.Pair

namespace BSD.Common.CRep.Pair
open Hodge Function Module

variable {p : Nat.Primes} (K : Base p)
    {T S : CRep ℤ_[p] (GalAbs K)} (Q : Pair T S (tateZ K p 1))

def zPair : T.H1 →ₗ[ℤ_[p]] S.H1 →ₗ[ℤ_[p]] ℤ_[p] :=
  Q.cup.compr₂ (tateZ.inv p K.orientation).toLinearMap

lemma zPair_def (x y) : Q.zPair K x y = tateZ.inv p K.orientation (Q.cup x y) := by rfl

lemma zPair_left (h : Surjective Q.cup) : Surjective (Q.zPair K) := by
  intro l
  obtain ⟨x,hx⟩ := h ((tateZ.inv p K.orientation).symm.toLinearMap.comp l)
  refine ⟨x, LinearMap.ext fun y => ?_⟩
  rw [zPair_def, hx]
  exact LinearEquiv.apply_symm_apply ..

variable {V W : CRep ℚ_[p] (GalAbs K)}

lemma zPair_compat (P : Pair V W (tateQ K p 1))
    (f : SHom (algebraMap ℤ_[p] ℚ_[p]) T V) (g : SHom (algebraMap ℤ_[p] ℚ_[p]) S W)
    (h : ∀ x y, P.map (f x) (g y) = algebraMap ℤ_[p] ℚ_[p] (Q.map x y))
    (x : T.H1) (y : S.H1) :
    P.hPair K (f.H1 x) (g.H1 y) = algebraMap ℤ_[p] ℚ_[p] (Q.zPair K x y) := by
  rw [hPair_def, Q.cup_SHom f g (tateZ.inc K p 1) P h, tateQ.inv_inc, zPair_def]
  rfl

variable {P : Pair V W (tateQ K p 1)} {L : V.ZLattice p} {M : W.ZLattice p}

variable [IsModuleTopology ℚ_[p] V]

lemma PerfectOn.alog_second (hp : P.PerfectOn L M) (h : V.invariants = ⊥) :
    alog p (M.T.H 2) = ZWeight.tors p L.T.H1 := by
  obtain ⟨Q,hQ,-⟩ := hp
  have a := Q.localPT (tateZ.isCyclP K p) hQ
  have := M.T.fg_H_nonarch 2
  have rank : finrank ℤ_[p] (M.T.H 2) = 0 := by
    rw [a.rank_top, L.T.h0Equiv.finrank_eq,
      ← L.invertsP_invts.finrank, h, finrank_bot]
  rw [ZWeight.tors, ← a.tors_top]
  have ht := finrank_eq_zero_iff_isTorsion.mp rank
  exact alog_congr p ⟨fun x => ⟨x,(Submodule.mem_torsion_iff x).mpr
    (@ht x)⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩

variable [IsModuleTopology ℚ_[p] W]

lemma PerfectOn.tau_pair (hp : P.PerfectOn L M)
    (h : V.invariants = ⊥) (h' : W.invariants = ⊥)
    {ι : Type} [Fintype ι] [DecidableEq ι] (u : Basis ι ℚ_[p] V.H1) (v : Basis ι ℚ_[p] W.H1) :
    (Matrix.of fun i j => P.hPair K (u i) (v j)).det ≠ 0 ∧
    L.tau u + M.tau v = (Matrix.of fun i j => P.hPair K (u i) (v j)).det.valuation := by
  rw [ZLattice.tau, ZLattice.tau, hp.alog_second K h, hp.flip.alog_second K h']
  obtain ⟨Q,hQ,e⟩ := hp
  have a := Q.localPT (tateZ.isCyclP K p) hQ
  have sl := Q.zPair_left K a.surjective_left
  have compat := Q.zPair_compat K P L.inc M.inc e
  have := L.T.fg_H1_nonarch
  have := M.T.fg_H1_nonarch
  have li := L.invertsP_H1
  have mi := M.invertsP_H1
  have t : (Matrix.of fun i j => P.hPair K (u i) (v j)) = LinearMap.toMatrix₂ u v (P.hPair K) := by
    ext; simp
  obtain ⟨ne,eq⟩ := ZWeight.gram li mi _ _ compat sl u v
  rw [t, eq]
  exact ⟨ne, by ring⟩

end BSD.Common.CRep.Pair

namespace BSD.Common.CRep.Pair.PerfectOn
open Hodge Module

variable {p : Nat.Primes}
    {V W : CRep ℚ_[p] (Gp p)}
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W]
    {L : V.ZLattice p} {M : W.ZLattice p}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {d : Basis ι ℚ_[p] (DR (base p) V)} {e : Basis ι ℚ_[p] (DR (base p) W)}
    {w w' : ι → ℤ} {u : Basis ι ℚ_[p] V.H1} {v : Basis ι ℚ_[p] W.H1}

theorem tau_calibration {P : Pair V W (tateQ ℚ_[p] p 1)}
    (hp : P.PerfectOn L M)
    (hd : IsDR (base p) V) (he : IsDR (base p) W)
    (h : NoCrisFixed (base p) V) (h' : NoCrisFixed (base p) W)
    (hu : IsBK d w u) (hv : IsBK e w' v) :
    L.tau u + M.tau v =
      Padic.valuation (Matrix.of (fun i j => P.dr (base p) (d i) (e j))).det := by
  obtain ⟨hn,e⟩ := hp.tau_pair (base p) h.invariants h'.invariants u v
  exact e.trans (P.val_det_hPair hd he hu hv hp.bijective.2 hn)

end BSD.Common.CRep.Pair.PerfectOn

end OAI.NumberTheory.BirchSwinnertonDyer
