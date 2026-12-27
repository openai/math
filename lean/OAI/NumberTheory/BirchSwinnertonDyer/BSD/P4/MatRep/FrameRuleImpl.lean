module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Regularity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskDiagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsOps

/-!
# Proofs of the elementary frame rules

Frames are tested at every leg against a period lattice (below the cutoff)
or the standard lattice (at or above). The test descends assertions back
to the integral ring by the regularity criterion.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Hodge Disk
open scoped _root_.Matrix Topology

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : LocalRep p ι} {Y : LocalRep p κ}
  {B B' : MIso ι ι (Mer p)} {C : MIso κ κ (Mer p)}
  {i j : ℤ}

namespace IsPeriods

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {M : MIso ι α (BDR p)} {N : MIso κ β (BDR p)}

lemma tensor (h : X.IsPeriods M) (k : Y.IsPeriods N) :
    (X.tensor Y).IsPeriods (M.tensor N) := by
  intro g
  have e : (X.tensor Y).actIso g = (X.actIso g).tensor (Y.actIso g) := MIso.ext (tensor_act ..)
  rw [e, MIso.map_tensor, MIso.map_tensor, ← MIso.mul_tensor_mul, h, k]

lemma sum (h : X.IsPeriods M) (k : Y.IsPeriods N) :
    (X.sum Y).IsPeriods (M.sum N) := by
  intro g
  have e : (X.sum Y).actIso g = (X.actIso g).sum (Y.actIso g) := MIso.ext (sum_act ..)
  rw [e, MIso.map_sum, MIso.map_sum, ← MIso.mul_sum_mul, h, k]

lemma dual (h : X.IsPeriods M) : X.dual.IsPeriods M.dual := by
  intro g
  have e : X.dual.actIso g = (X.actIso g).dual := MIso.ext (dual_act ..)
  rw [e, MIso.map_dual, MIso.map_dual, ← MIso.dual_mul, h]

variable (p ι) in
lemma triv : (MatRep.triv ℤ_[p] (Gp p) ι).IsPeriods (1 : MIso ι ι (BDR p)) := by
  intro g
  rw [show (MatRep.triv ℤ_[p] _ ι).actIso g = 1 from MIso.ext (triv_act ..),
    MIso.map_one, MIso.map_one, MIso.one_mul]

private lemma fixed (g : Gp p) (a : ℤ_[p]) :
    galt g (algebraMap _ _ a) = algebraMap _ _ a := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p] (BDR p),
    IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) (BDR p)]
  exact (BDR.smul_algebraMap ..).trans (congrArg _ (g.commutes _))

lemma descends_of_eventually (h : X.IsPeriods M) (k : Y.IsPeriods N)
    {A : Matrix κ ι ℤ_[p]} (hA : ∀ᶠ g in 𝓝 1, Y.act g * A = A * X.act g) :
    (N.inv * A.map (algebraMap _ (BDR p)) * M.val).Descends
      (algebraMap (PadicAlgCl p) (BDR p)) := by
  refine .of_entry fun i j => BDR.invariant_eventually _ ?_
  filter_upwards [hA] with g hg
  have e : (A.map (algebraMap _ (BDR p))).map (galt g) = A.map (algebraMap _ (BDR p)) :=
    Matrix.ext fun _ _ => fixed g _
  exact congrArg (fun T => T i j) (k.conjugate h (g := g) (A.map (algebraMap _ _))
    (by rw [e, ← Matrix.map_mul, hg, Matrix.map_mul]))

end IsPeriods

namespace FrameRule

lemma sameLattice (h : X.IsFrame j B) (h' : X.IsFrame j B') :
    B.SameLattice (Mer.of p) B' := by
  rw [Mer.sameLattice_iff]
  intro i
  rcases lt_or_ge i j with lt | ge
  · obtain ⟨M,hM⟩ := h.tests.isDR.exists_isPeriods
    exact (h.low hM lt).trans (h'.low hM lt).symm
  exact .of_descends (h.high ge) (h'.high ge)

lemma of_sameLattice (h : X.IsFrame j B) (h' : B.SameLattice (Mer.of p) B') :
    X.IsFrame j B' := by
  rw [Mer.sameLattice_iff] at h'
  exact (isFrame_iff ..).mpr ⟨h.tests.isDR,
    fun pM hij => (h' _).symm.trans (h.low pM hij),
    fun hji => (h' _).descends_right (h.high hji)⟩

lemma tensor (h : X.IsFrame j B) (k : Y.IsFrame j C) :
    (X.tensor Y).IsFrame j (B.tensor C) := by
  obtain ⟨M,hM⟩ := h.tests.isDR.exists_isPeriods
  obtain ⟨N,hN⟩ := k.tests.isDR.exists_isPeriods
  rw [isFrame_iff]
  refine .of_one (h.tests.isDR.tensor k.tests.isDR) (hM.tensor hN) ?_ ?_ <;> intro i hi
  · rw [MIso.map_tensor]
    exact (h.low hM hi).tensor (k.low hN hi)
  · rw [MIso.map_tensor]
    exact (h.high hi).tensor (k.high hi)

lemma sum (h : X.IsFrame j B) (k : Y.IsFrame j C) :
    (X.sum Y).IsFrame j (B.sum C) := by
  obtain ⟨M,hM⟩ := h.tests.isDR.exists_isPeriods
  obtain ⟨N,hN⟩ := k.tests.isDR.exists_isPeriods
  rw [isFrame_iff]
  refine .of_one (h.tests.isDR.sum k.tests.isDR) (hM.sum hN) ?_ ?_ <;> intro i hi
  · rw [MIso.map_sum]
    exact (h.low hM hi).sum (k.low hN hi)
  · rw [MIso.map_sum]
    exact (h.high hi).sum (k.high hi)

lemma dual (h : X.IsFrame j B) :
    X.dual.IsFrame j B.dual := by
  obtain ⟨M,hM⟩ := h.tests.isDR.exists_isPeriods
  rw [isFrame_iff]
  refine .of_one h.tests.isDR.dual hM.dual ?_ ?_ <;> intro i hi
  · rw [MIso.map_dual]
    exact (h.low hM hi).dual
  · rw [MIso.map_dual]
    exact (h.high hi).dual

variable (p ι j) in
lemma triv : (MatRep.triv ℤ_[p] (Gp p) ι).IsFrame j 1 := by
  rw [isFrame_iff]
  refine .of_one (.triv ..) (.triv p ι) ?_ ?_ <;> intro i hi <;> rw [MIso.map_one]
  · exact .refl ..
  · exact .one _

lemma phi (h : X.IsFrame j B) (i : ℤ) :
    X.IsFrame (j+i) (B.map (Mer.phi p i)) := by
  rw [isFrame_iff]
  refine ⟨h.tests.isDR, fun hM hi => ?_, fun hi => ?_⟩ <;>
    rw [MIso.map_map, Mer.eval_comp_phi]
  · exact h.low hM (by omega)
  · exact h.high (by omega)

private lemma integer_map (i : ℤ) :
    (Mer.eval p i).comp (algebraMap ℤ_[p] _) = algebraMap _ _ :=
  RingHom.ext (Mer.eval_algebraMap p i)

lemma gal (h : X.IsFrame j B) (g : Gp p) :
    X.IsFrame j
      ((X.actIso g).map (algebraMap ℤ_[p] (Mer p)) * B.map (Mer.gal g)) := by
  have e (i : ℤ) :
      ((X.actIso g).map (algebraMap ℤ_[p] (Mer p)) * B.map (Mer.gal g)).map (Mer.eval p i) =
      (X.actIso g).map (algebraMap _ (BDR p)) * (B.map (Mer.eval p i)).map (galt g) := by
    rw [MIso.map_mul, MIso.map_map, integer_map, MIso.map_map, Mer.eval_comp_gal, MIso.map_map]
  let gplus : BDRPlus p →+* BDRPlus p := MulSemiringAction.toRingHom _ _ g
  have c : (galt g).comp (incPlus p) = (incPlus p).comp gplus :=
    RingHom.ext fun _ => (BDRPlus.algebraMap_smul g _).symm
  rw [isFrame_iff]
  refine ⟨h.tests.isDR, fun hM hi => ?_, fun hi => ?_⟩ <;> rw [e]
  · rw [← hM g]
    exact ((h.low hM hi).map_of_comm _ _ c).mul_left _
  · refine MIso.Descends.mul ?_ ((h.high hi).map_of_comm _ _ c)
    rw [IsScalarTower.algebraMap_eq ℤ_[p] (BDRPlus p) (BDR p), ← MIso.map_map]
    exact .of_map ..

/-! ## Functoriality and saturation -/

private lemma reference
    (h : X.IsFrame j B) (k : Y.IsFrame j C)
    {A : Matrix κ ι ℤ_[p]} (hA : ∀ᶠ g in 𝓝 1, Y.act g * A = A * X.act g) (i : ℤ) :
    ∃ (M : MIso ι ι (BDR p)) (N : MIso κ κ (BDR p)),
      (B.map (Mer.eval p i)).SameLattice (incPlus p) M ∧
      (C.map (Mer.eval p i)).SameLattice (incPlus p) N ∧
      (N.inv * A.map (algebraMap _ (BDR p)) * M.val).Descends
        (algebraMap (PadicAlgCl p) (BDR p)) := by
  rcases lt_or_ge i j with lt | ge
  · obtain ⟨M,hM⟩ := h.tests.isDR.exists_isPeriods
    obtain ⟨N,hN⟩ := k.tests.isDR.exists_isPeriods
    exact ⟨M,N,h.low hM lt,k.low hN lt,hM.descends_of_eventually hN hA⟩
  · refine ⟨1,1,.of_descends (h.high ge) (.one _),.of_descends (k.high ge) (.one _),?_⟩
    rw [MIso.inv_one, MIso.val_one, Matrix.one_mul, Matrix.mul_one,
      IsScalarTower.algebraMap_eq ℤ_[p] (PadicAlgCl p) (BDR p)]
    exact ⟨A.map (algebraMap _ (PadicAlgCl p)),rfl⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma extend {M : Matrix ι κ (BDR p)}
    (h : M.Descends (algebraMap (PadicAlgCl p) (BDR p))) : M.Descends (incPlus p) :=
  h.map_of_comm (algebraMap _ _) (RingHom.id _)
    (IsScalarTower.algebraMap_eq (PadicAlgCl p) (BDRPlus p) (BDR p))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma eval_int (A : Matrix κ ι ℤ_[p]) (i : ℤ) :
    (A.map (algebraMap ℤ_[p] (Mer p))).map (Mer.eval p i) =
      A.map (algebraMap _ (BDR p)) :=
  Matrix.ext fun _ _ => Mer.eval_algebraMap ..

lemma descends_of_eventually
    (h : X.IsFrame j B) (k : Y.IsFrame j C)
    {A : Matrix κ ι ℤ_[p]} (hA : ∀ᶠ g in 𝓝 1, Y.act g * A = A * X.act g) :
    (C.inv * A.map (algebraMap ℤ_[p] (Mer p)) * B.val).Descends (Mer.of p) := by
  rw [Mer.descends_iff]
  intro i
  obtain ⟨M,N,hM,hN,d⟩ := reference h k hA i
  rw [Matrix.map_mul, Matrix.map_mul, eval_int, ← MIso.val_map, ← MIso.inv_map]
  exact hN.replace hM (extend d)

omit [DecidableEq κ] [Fintype ι] in
private lemma split {K L : Type} [Field K] [Field L] [Algebra K L] {M : Matrix κ ι L}
    (h : M.Descends (algebraMap K L)) (N : Matrix ι κ L) (hN : N * M = 1) :
    ∃ R : Matrix ι κ L, R.Descends (algebraMap K L) ∧ R * M = 1 := by
  let f := algebraMap K L
  obtain ⟨p,hp⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.injective)
  have pf (x) : p (f x) = x := DFunLike.congr_fun hp x
  obtain ⟨M,rfl⟩ := h
  have g : N * M.map f = (1 : Matrix ι ι K).map f := hN.trans
    (Matrix.map_one f (map_zero _) (map_one _)).symm
  have left : N.map p * M = 1 := by
    ext i j
    rw [← pf ((1 : Matrix ι ι K) i j)]
    change _ = p (((1 : Matrix ι ι K).map f) i j)
    rw [← g]
    rw [Matrix.mul_apply, Matrix.mul_apply, _root_.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.map_apply, Matrix.map_apply, mul_comm (N i k),
      show f = algebraMap K L from rfl, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  refine ⟨(N.map p).map (algebraMap K L), .of_map .., ?_⟩
  rw [← Matrix.map_mul, left, Matrix.map_one _ (map_zero _) (map_one _)]

lemma saturation {ν : Type} {A : Matrix κ ι ℤ_[p]}
    (hi : X.IsEquivariant Y A)
    (h : X.IsFrame j B) (k : Y.IsFrame j C)
    {r : Matrix ι κ ℤ_[p]} (hr : r * A = 1)
    {D : Matrix ι ν (Mer p)}
    (hD : (C.inv * A.map (algebraMap ℤ_[p] (Mer p)) * D).Descends (Mer.of p)) :
    (B.inv * D).Descends (Mer.of p) := by
  rw [Mer.descends_iff] at hD ⊢
  intro i
  specialize hD i
  rw [Matrix.map_mul, Matrix.map_mul, eval_int, ← MIso.inv_map, Matrix.mul_assoc] at hD
  rw [Matrix.map_mul, ← MIso.inv_map]
  obtain ⟨M,N,hM,hN,d⟩ := reference h k (Filter.Eventually.of_forall hi) i
  let f := algebraMap ℤ_[p] (BDR p)
  have left : M.inv * r.map f * N.val * (N.inv * A.map f * M.val) = 1 := by
    rw [Matrix.mul_assoc N.inv, Matrix.mul_assoc, MIso.val_inv_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (r.map _), ← Matrix.map_mul, hr,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, MIso.inv_val]
  obtain ⟨R,hR,e⟩ := split d _ left
  apply hM.replace_left
  rw [← Matrix.one_mul (M.inv * _), ← e,
    Matrix.mul_assoc, Matrix.mul_assoc, MIso.val_inv_mul, Matrix.mul_assoc]
  exact (extend hR).mul (hN.symm.replace_left hD)

end FrameRule

/-! ## Pole and transition bounds -/

namespace EverywhereDiagonal

variable {u : (Mer p)ˣ} {w : ι → ℤ} {a : ℤ}

private lemma ev_pow (u : (Mer p)ˣ) (z i : ℤ) :
    Mer.eval p i (↑(u ^ z)) = ((Units.map (Mer.eval p i) u ^ z : (BDR p)ˣ)).val := by
  rw [← map_zpow]
  rfl

lemma lower (h : EverywhereDiagonal u w B) (ha : ∀ l, a ≤ w l) :
    ((↑(u^(-a)) : Mer p) • B.val).Descends (Mer.of p) := by
  rw [Mer.descends_iff]
  intro i
  rw [Matrix.map_smulₛₗ _ (Mer.eval p i) _ (fun _ => map_mul _ _ _),
     ev_pow, ← MIso.val_map]
  exact (h i).lower ha

lemma upper (h : EverywhereDiagonal u w B) (ha : ∀ l, w l ≤ a) :
    ((↑(u^a) : Mer p) • B.inv).Descends (Mer.of p) := by
  rw [Mer.descends_iff]
  intro i
  rw [Matrix.map_smulₛₗ _ (Mer.eval p i) _ (fun _ => map_mul _ _ _),
     ev_pow, ← MIso.inv_map]
  exact (h i).upper ha

lemma det (h : EverywhereDiagonal u w B) :
    ∃ v : (AInf p)ˣ, (↑(u ^ (∑ l, w l)) : Mer p) * B.inv.det = Mer.of p v := by
  apply Mer.unit_of_regular
  · exact (Units.isUnit _).mul ((Matrix.isUnit_iff_isUnit_det _).mp B.isUnit_inv)
  intro i
  rw [map_mul, ev_pow, RingHom.map_det]
  exact (h i).unit_det

end EverywhereDiagonal

namespace FrameRule

variable {lo hi : ℤ}

lemma lower (h : X.IsFrame j B) (hw : X.DRWeights lo hi) :
    ((↑(Mer.dUnit p j ^ (-lo)) : Mer p) • B.inv).Descends (Mer.of p) := by
  obtain ⟨b,w,hb⟩ := h.tests.isDR.exists_adapted
  exact (h.everywhere hb).lower
    (fun l => ((hb.weights_iff.mp hw.weights) l).1)

lemma upper (h : X.IsFrame j B) (hw : X.DRWeights lo hi) :
    ((↑(Mer.dUnit p j ^ hi) : Mer p) • B.val).Descends (Mer.of p) := by
  obtain ⟨b,w,hb⟩ := h.tests.isDR.exists_adapted
  exact (h.everywhere hb).upper
    (fun l => ((hb.weights_iff.mp hw.weights) l).2)

lemma forward (h : X.IsFrame i B) (h' : X.IsFrame j B')
    (hij : i ≤ j) (hw : X.DRWeights lo hi) :
    ((↑(Mer.xiProdUnit p i j ^ (-lo)) : Mer p) • (B'.inv * B.val)).Descends (Mer.of p) := by
  obtain ⟨b,w,hb⟩ := h.tests.isDR.exists_adapted
  exact (h'.everywhere_transition hb h hij).lower
    (fun l => ((hb.weights_iff.mp hw.weights) l).1)

lemma backward (h : X.IsFrame i B) (h' : X.IsFrame j B')
    (hij : i ≤ j) (hw : X.DRWeights lo hi) :
    ((↑(Mer.xiProdUnit p i j ^ hi) : Mer p) • (B.inv * B'.val)).Descends (Mer.of p) := by
  obtain ⟨b,w,hb⟩ := h.tests.isDR.exists_adapted
  exact (h'.everywhere_transition hb h hij).upper
    (fun l => ((hb.weights_iff.mp hw.weights) l).2)

lemma det (h : X.IsFrame j B) :
    ∃ u : (AInf p)ˣ, (↑(Mer.dUnit p j ^ X.totalWeight) : Mer p) * B.val.det = Mer.of p u := by
  obtain ⟨b,w,hb⟩ := h.tests.isDR.exists_adapted
  rw [totalWeight_eq, hb.totalWeight_eq]
  exact (h.everywhere hb).det

end FrameRule
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
