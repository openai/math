module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardTraceBoth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.LiftAndTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PuffDye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log
open scoped ObjLinear Kronecker

namespace Bight

open _root_.Matrix Matrix WW Weave

section
variable {I : Type} (V : Primary) (x : I) (c : ℝ)
local notation "u" => Wrd.ins (Letter.plus V) x c
local notation "v" => Wrd.ins (Letter.minus V) x c

def cap : (o : Option (Wrd I)) →
    Matrix (o.getD 1).ι (u * (v).onRight o).ι ℤ
  | none => evalMat ℤ V.obj.ι
  | some w =>
    (lUnit w).mat * (evalMat ℤ V.obj.ι ⊗ₖ (1 : Matrix w.ι w.ι ℤ)) *
      (Weave.assoc u v w).symm.mat

def cup : (o : Option (Wrd I)) →
    Matrix (u * (v).onRight o).ι (o.getD 1).ι ℤ
  | none => coevalMat ℤ V.obj.ι
  | some w =>
    (Weave.assoc u v w).mat *
      (coevalMat ℤ V.obj.ι ⊗ₖ (1 : Matrix w.ι w.ι ℤ)) * (lUnit w).symm.mat

variable {S : Type*} [Ring S]

section
variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
private lemma cupSum (f : a → S) (i : a) (j k : b) :
    ∑ t : a × a × b, (if (i,j) = t.2 then f t.1 else 0) *
      ((if t.1 = t.2.1 then 1 else 0) * (if t.2.2 = k then 1 else 0)) =
      if j = k then f i else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,_root_.ite_true]
  simp

private lemma capSum (f : a → S) (i : a) (j k : b) :
    ∑ t : a × a × b, ((if t.1 = t.2.1 then 1 else 0) * (if k = t.2.2 then 1 else 0)) *
      (if t.2 = (i,j) then f t.1 else 0) =
      if k = j then f i else 0 := by
  rw [Fintype.sum_prod_type]
  simp
end

lemma cap_put (o) (f : V.obj.ι → S) :
    (cap V x c o).castInt S * (u).putVec (some ((v).onRight o)) f = (v).takeVec o f := by
  cases o with
  | none =>
    erw [cap, cast_evalMat]
    ext a b
    change ∑ t : V.obj.ι × V.obj.ι, (if t.1 = t.2 then (1 : S) else 0) *
      (u).putVec (some v) f t b = _
    simp [Fintype.sum_prod_type]
  | some w =>
    erw [cap, castInt_mul, castInt_mul,castInt_kronecker,cast_evalMat,castInt_one,
      cast_mat_mul, mul_cast_mat (Weave.assoc u v w).symm]
    ext a ⟨b,d⟩
    change ∑ t : V.obj.ι × V.obj.ι × w.ι,
      ((if t.1 = t.2.1 then (1 : S) else 0) * (if a = t.2.2 then 1 else 0)) *
      (u).putVec (some (v*w)) f t (b,d) = _
    simp only [putVec_some_apply,takeVec_some_apply]
    exact capSum f b d a

lemma take_cup (o) (f : V.obj.ι → S) :
    (u).takeVec (some ((v).onRight o)) f * (cup V x c o).castInt S =
    (v).putVec o f := by
  cases o with
  | none =>
    erw [cup,cast_coevalMat]
    ext a b
    change V.obj.ι.Carrier at a
    change ∑ t : V.obj.ι × V.obj.ι, (u).takeVec (some v) f a t *
      (if t.1 = t.2 then (1 : S) else 0) = _
    simp [Fintype.sum_prod_type]
  | some w =>
    erw [cup, castInt_mul, castInt_mul,castInt_kronecker,cast_coevalMat,castInt_one,
      cast_mat_mul (Weave.assoc u v w), mul_cast_mat (lUnit w).symm]
    ext ⟨a,d⟩ b
    change ∑ t : V.obj.ι × V.obj.ι × w.ι, (u).takeVec (some (v*w)) f (a,d) t *
      ((if t.1 = t.2.1 then (1 : S) else 0) * (if t.2.2 = b then 1 else 0)) = _
    simp only [putVec_some_apply,takeVec_some_apply]
    exact cupSum f a d b

end

section eval
variable {n : Type*} [DecidableEq n]
variable {A B F : Type*} [Semiring A] [Semiring B] [FunLike F A B] [RingHomClass F A B]

private lemma map_ev (f : F) : (evalMat A n).map f = evalMat B n := by
  ext
  simp

private lemma map_coev (f : F) : (coevalMat A n).map f = coevalMat B n := by
  ext
  simp

variable {R : Realization} {p : Nat.Primes} {I : Type}
variable (S : Sense R p I) (x : I) (v : Wrd I)

open P3 Patch
private lemma dyed_ev : S.Dyed x (v.dual * v) 1 (evalMat ℤ v.ι) (evalMat _ v.ι) := by
  rw [Sense.Dyed, map_ev, map_ev, cast_evalMat, S.basis_one, S.basis_mul, Grid.val_tensor]
  rw [Pi.one_apply, Units.val_one, Matrix.one_mul, S.basis_dual]
  ext
  rw [evalMat_kron, transpose_transpose, Units.inv_mul, Matrix.one_apply, evalMat_apply]

private lemma dyed_coev : S.Dyed x 1 (v * v.dual) (coevalMat ℤ v.ι) (coevalMat _ v.ι) := by
  rw [Sense.Dyed, map_coev, map_coev, cast_coevalMat, S.basis_one, S.basis_mul, Grid.val_tensor]
  rw [Pi.one_apply, Units.val_one, Matrix.mul_one, S.basis_dual]
  ext
  rw [kron_coevalMat, transpose_transpose, Units.mul_inv, Matrix.one_apply, coevalMat_apply]

end eval

section
variable {R : Realization} {p : Nat.Primes} {I : Type}
variable (V : Primary) (x : I) (c : ℝ) (S : Sense R p I)
local notation "u" => Wrd.ins (Letter.plus V) x c
local notation "v" => Wrd.ins (Letter.minus V) x c

lemma dyedCap (o) :
    S.Dyed x (u * (v).onRight o) (o.getD 1) (cap V x c o) ((cap V x c o).castInt _) := by
  cases o with
  | none =>
    erw [cap,cast_evalMat]
    exact dyed_ev S x v
  | some w =>
    erw [cap,castInt_mul,castInt_mul,castInt_kronecker,cast_evalMat,castInt_one]
    exact ((S.dyed_uniform x (lUnit w).uniform).mul
      ((dyed_ev S x v).prod (S.dyed_one x w))).mul
      (S.dyed_uniform x (Weave.assoc u v w).symm.uniform)

lemma dyedCup (o : Option (Wrd I)) :
    S.Dyed x (o.getD 1) (u * (v).onRight o) (cup V x c o) ((cup V x c o).castInt _) := by
  cases o with
  | none =>
    erw [cup,cast_coevalMat]
    exact dyed_coev S x u
  | some w =>
    erw [cup,castInt_mul,castInt_mul,castInt_kronecker,cast_coevalMat,castInt_one]
    exact ((S.dyed_uniform x (Weave.assoc u v w).uniform).mul
      ((dyed_coev S x u).prod (S.dyed_one x w))).mul
      (S.dyed_uniform x (lUnit w).symm.uniform)
end
end Bight

variable {C : Context} {W : WX C} {ps : List (Cut W.T)} {x : W.I} {c : ℝ}

namespace Ward

variable (h : W.Ward ps x c) (r : W.Rear) (V : Primary)

abbrev partner : W.Rear :=
  .withBg _ (r.negVoice_ok V x c h.toHolster.light)

abbrev two := (h.partner r V).voice V x c

abbrev capOp (i) :=
  WAtom.coeff (h.two r V i) (r.word i) (Bight.cap V x c (r.bg i)) |>.op

abbrev cupOp (i) :=
  WAtom.coeff (r.word i) (h.two r V i) (Bight.cup V x c (r.bg i)) |>.op

private lemma perm {a b} (s : W.Valid a) (t : W.Valid b)
    (w : ∀ i, WW.Weave (a i) (b i)) :
    W.station.WorksCoeff a b (fun i => (w i).mat) :=
  W.station.weave s t w

open WW.Weave

private lemma works :
    W.station.Works .glob 0 (h.capOp r V) ∧ W.station.Works .glob 0 (h.cupOp r V) := by
  have u := W.voice_ok V x c h.toHolster.light
  have v := W.negVoice_ok V x c h.toHolster.light
  let src i := W.voice V x c i * W.negVoice V x c i
  have e : W.station.WorksCoeff src 1 (fun _ => Matrix.evalMat ℤ V.obj.ι) :=
    W.station.ev_ins (.minus V) x _ (Bound.Lin.const _ c) v u
  have f : W.station.WorksCoeff 1 src (fun _ => Matrix.coevalMat ℤ V.obj.ι) :=
    W.station.coev_ins (.plus V) x _ (Bound.Lin.const _ c) u v
  obtain ⟨_ | w,g⟩ := r
  · exact ⟨e,f⟩
  change W.Valid w at g
  have i : W.station.WorksCoeff w w 1 := .one g
  have l := ModelPlan.Valid.mul W.one_ok g
  have m := ModelPlan.Valid.mul (ModelPlan.Valid.mul u v) g
  have n := ModelPlan.Valid.mul u (ModelPlan.Valid.mul v g)
  exact ⟨((perm l g (fun _ => lUnit _)).mul (e.kron i)).mul
    (perm n m (fun _ => (WW.Weave.assoc ..).symm)),
    ((perm m n (fun _ => WW.Weave.assoc ..)).mul (f.kron i)).mul
      (perm g l (fun _ => (lUnit _).symm))⟩

variable (p : Nat.Primes)
open Module

section
variable {K P U : Type*} [Field K] [Category* P] [Preadditive P] [Linear K P]
    [AddCommGroup U] [Module K U] {X Y Z : P}
variable (d : Columns K U Y Z) (e : Columns K (Dual K U) X Y)

private lemma pass_cap (f : Z ⟶ X) (z : U) {n : ℕ} (nz : (n : K) ≠ 0)
    (g : d.col (n • z) ≫ f = e.row (Module.Dual.eval K _ (n • z))) :
    d.col z ≫ f = e.row (Module.Dual.eval K _ z) := by
  apply smul_right_injective _ nz
  dsimp only
  rw [← Linear.smul_comp,← d.col_smul,← e.row_smul,← map_smul,Nat.cast_smul_eq_nsmul,g]

private lemma pass_cup (f : X ⟶ Z) (z : Dual K U) {n : ℕ} (nz : (n : K) ≠ 0)
    (g : f ≫ d.row (n • z) = e.col (n • z)) :
    f ≫ d.row z = e.col z := by
  apply smul_right_injective _ nz
  dsimp only
  rw [← Linear.comp_smul,← d.row_smul,← e.col_smul,Nat.cast_smul_eq_nsmul,g]

end

lemma cap_pair (z : V.dR p) :
    (h.jetRear (h.partner r V) V p).col z ≫
      W.evalG0 (.towerPlus _ p) ps (h.capOp r V) =
    (h.jetNegRear r V p).row (Module.Dual.eval ℚ_[p] _ z) := by
  obtain ⟨a, τ, k⟩ := h.chamber
  obtain ⟨n,j,d⟩ := (Vapor.eventually_repCol V a c τ c z).exists
  have nz : ((p.val ^ n : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero)
  refine pass_cap (h.jetRear (h.partner r V) V p) (h.jetNegRear r V p) _ z nz ?_
  let u := Brume.ofMist p ∘ j
  have op := (works h r V).1
  have t := op.has.qslot (h.orderly op.src) (h.orderly op.tgt)
  refine ((k.trace_colRear (h.partner r V) V p u _ d).comp (tr_evalG0 t)).eq
    (k.traceNeg_rowRear V p u r _ d) (fun i m => ?_)
  let S := (probe% W p i m).sense
  exact (((S.tints_puff ..).comp
    ((Bight.dyedCap V x c S (r.bg i)).coeff _ ((op.avail i).ready S))).congr
      (Bight.cap_put V x c _ u)).unique (S.tints_waft ..) (k.moored _)

lemma cup_pair (z : Dual ℚ_[p] (V.dR p)) :
    W.evalG0 (.towerPlus _ p) ps (h.cupOp r V) ≫
      (h.jetRear (h.partner r V) V p).row z = (h.jetNegRear r V p).col z := by
  obtain ⟨a, τ, k⟩ := h.chamber
  obtain ⟨n,j,d⟩ := (Vapor.eventually_repRow V a c τ c z).exists
  have nz : ((p.val ^ n : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero)
  refine pass_cup (h.jetRear (h.partner r V) V p) (h.jetNegRear r V p) _ z nz ?_
  let u := Brume.ofMist p ∘ j
  have op := (works h r V).2
  have t := op.has.qslot (h.orderly op.src) (h.orderly op.tgt)
  refine ((tr_evalG0 t).comp (k.trace_rowRear (h.partner r V) V p u _ d)).eq
    (k.traceNeg_colRear V p u r _ d) (fun i m => ?_)
  let S := (probe% W p i m).sense
  exact ((((Bight.dyedCup V x c S (r.bg i)).coeff _ ((op.avail i).ready S)).comp
    (S.tints_waft ..)).congr (Bight.take_cup V x c _ u)).unique
      (S.tints_puff ..) (k.moored _)

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
