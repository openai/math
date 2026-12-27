module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Syntax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
public import OAI.NumberTheory.BirchSwinnertonDyer.FrameExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Disk P3
open scoped _root_.Matrix Topology

variable {p : Nat.Primes} {L M I : Type}

namespace Letter

lemma isFrame_diskBasis (a : Letter) (p : Nat.Primes) (j : ℤ) :
    (a.coeff.localRep p).IsFrame j (a.diskBasis p j) := by
  rcases a with ⟨A,b⟩
  have h := (A.height_spec.localRep p).isDR.isFrame j
  cases b
  · exact h
  · exact h.dual

end Letter

namespace WW

lemma isFrame_diskBasis (x : WW L) (p : Nat.Primes) (j : ℤ) :
    (x.coeff.localRep p).IsFrame j (x.diskBasis p (fun _ => j)) := by
  induction x with
  | base => exact MatRep.IsFrame.triv ..
  | atom a l => exact a.isFrame_diskBasis p j
  | mul _ _ hx hy => exact hx.tensor hy

lemma focused_axes_here (x : WW L) (i : I) (c : ℝ) : (x.focus i c).axes ⊆ {i} := by
  rw [axes_subset, all_focus]
  exact fun _ _ _ => rfl

lemma atlas_transition (x : WW L) (y : WW M)
    (c : L → ℝ) (d : M → ℝ) (F : Matrix y.ι x.ι ℤ) (q : Phase p) :
    (y.atlas q d).inv * F.castInt (Mer p) * (x.atlas q c).val =
    (y.diskBasis p (fun m => freq p (d m) q)).inv *
    (y.coeff.act p q.rep.g⁻¹ * F.castInt ℤ_[p] * x.coeff.act p q.rep.g).map
      (algebraMap ℤ_[p] (Mer p)) *
    (x.diskBasis p (fun l => freq p (c l) q)).val := by
  have : (F.castInt ℤ_[p]).map (algebraMap ℤ_[p] (Mer p)) = F.castInt _ :=
    Matrix.ext fun i j => map_intCast (algebraMap ℤ_[p] (Mer p)) (F i j)
  simp only [atlas_def, MIso.inv_mul, MIso.inv_map, MIso.val_mul, MIso.val_map,
    MatRep.val_actIso, MatRep.inv_actIso, Coeff.matRep_act, Matrix.map_mul, this,
    Matrix.mul_assoc]
  rfl

lemma atlas_step (x : WW L) (c d : L → ℝ) (q : Phase p) :
    (x.atlas q d).inv * (x.atlas q c).val =
    (x.diskBasis p (fun l => freq p (d l) q)).inv *
    (x.diskBasis p (fun l => freq p (c l) q)).val := by
  rw [atlas_def, atlas_def, MIso.val_mul, MIso.inv_mul, Matrix.mul_assoc,
    MIso.inv_val_mul]

end WW

namespace Coeff.GeoMap
variable {X Y : Coeff}

lemma local_eventually (f : Coeff.GeoMap X Y) (p : Nat.Primes) :
    ∀ᶠ g in 𝓝 1, (Y.localRep p).act g * f.matrix.castInt ℤ_[p] =
      f.matrix.castInt ℤ_[p] * (X.localRep p).act g := by
  let v := ratPlace p
  have hc : Filter.Tendsto v.loc (𝓝 (1 : GalAbs ℚ_[p])) (𝓝 1) := by
    simpa using v.loc.continuous.tendsto 1
  have he : ∀ᶠ g in 𝓝 1, f.conj g = f.matrix := by
    rw [← f.conj_one]
    exact f.isLocallyConstant.eventually_eq 1
  filter_upwards [hc.eventually he] with g hg
  have h := f.spec p (v.loc g)
  rw [hg] at h
  exact h

end Coeff.GeoMap

namespace Keeps

variable (p)

lemma uniform {x y : Wrd I} {F : Matrix y.ι x.ι ℤ} (h : WW.Uniform x y F) :
    Keeps p x y F 0 := by
  apply of_intertwines
  intro i q
  rw [WW.maple, WW.maple, WW.val_actIso, WW.val_actIso]
  exact (h.act _).symm

lemma geo (x : WW L) (y : WW M) (i : I) (c : ℝ)
    (f : Coeff.GeoMap x.coeff y.coeff) :
    Keeps p (x.focus i c) (y.focus i c) f.matrix 0 := by
  refine of_unary_zero i (x.focused_axes_here ..) (y.focused_axes_here ..) fun q => ?_
  have he := f.castInt_conj p q.rep.g⁻¹
  rw [inv_inv] at he
  rw [WW.maple_focus, WW.maple_focus, WW.atlas_transition, ← he]
  exact (x.isFrame_diskBasis ..).descends_of_eventually (y.isFrame_diskBasis ..)
    ((f.shift q.rep.g⁻¹).local_eventually p)

lemma weights (x : WW L) (y : WW M) (i : I) (c : ℝ)
    {r s t : ℤ} (hx : x.coeff.DRWeights r s) (hy : y.coeff.DRWeights s t)
    (F : Matrix y.ι x.ι ℤ) :
    Keeps p (x.focus i c) (y.focus i c) F 0 := by
  refine of_unary_zero i (x.focused_axes_here ..) (y.focused_axes_here ..) fun q => ?_
  rw [WW.maple_focus, WW.maple_focus, WW.atlas_transition]
  exact (x.isFrame_diskBasis ..).descends_of_weights (y.isFrame_diskBasis ..)
    (hx.localRep p) (hy.localRep p) _

lemma focus_inc (x : WW L) (i : I) {c d : ℝ}
    (h : c ≤ d) {t : ℤ} (hx : x.coeff.DRWeights 0 t) :
    Keeps p (x.focus i c) (x.focus i d) 1 0 := by
  refine of_unary_zero i (x.focused_axes_here ..) (x.focused_axes_here ..) fun q => ?_
  rw [WW.maple_focus, WW.maple_focus, Matrix.castInt_one, Matrix.mul_one, WW.atlas_step]
  exact (x.isFrame_diskBasis ..).inc (x.isFrame_diskBasis ..) (freq_mono q h) (hx.localRep p)

lemma focus_dec (x : WW L) (i : I) {c d : ℝ}
    (h : d ≤ c) {t : ℤ} (hx : x.coeff.DRWeights t 0) :
    Keeps p (x.focus i c) (x.focus i d) 1 0 := by
  refine of_unary_zero i (x.focused_axes_here ..) (x.focused_axes_here ..) fun q => ?_
  rw [WW.maple_focus, WW.maple_focus, Matrix.castInt_one, Matrix.mul_one, WW.atlas_step]
  simpa only [zpow_zero, Units.val_one, one_smul] using!
    (x.isFrame_diskBasis ..).backward (x.isFrame_diskBasis ..) (freq_mono q h) (hx.localRep p)

lemma cutoff {a : Letter} (i : I) {c d : ℝ} (h : a.Before c d) :
    Keeps p (.ins a i c) (.ins a i d) 1 0 := by
  rcases a with ⟨A,_|_⟩
  · exact focus_inc p (.atom (.plus A) ()) i h A.height_spec
  · exact focus_dec p (.atom (.minus A) ()) i h A.height_spec.dual

lemma reverse {a : Letter} (i : I) {c d : ℝ} (h : a.Before c d) :
    Keeps p (Wrd.ins a i d * a.ballast.focus i d)
      (Wrd.ins a i c * a.ballast.focus i c) 1 0 := by
  rcases a with ⟨A,_|_⟩
  · exact focus_dec p _ i h (Letter.ballastComp_plus A)
  · exact focus_inc p _ i h (Letter.ballastComp_minus A)

end Keeps

namespace Coeff

variable {X Y Z : Coeff}

/-- Action on matrices (left multiplication by inverse, right by direct). -/
private def swing (X Y : Coeff) (p : Nat.Primes) (g : GalAbs ℚ)
    (M : Matrix Y.ι X.ι ℤ_[p]) :=
  Y.act p g⁻¹ * M * X.act p g

variable (g : GalAbs ℚ)

private lemma swing_add (M N : Matrix Y.ι X.ι ℤ_[p]) :
    swing X Y p g (M+N) = swing X Y p g M + swing X Y p g N := by
  rw [swing, Matrix.mul_add, Matrix.add_mul]
  rfl

private lemma swing_mul (N : Matrix Z.ι Y.ι ℤ_[p]) (M : Matrix Y.ι X.ι ℤ_[p]) :
    swing X Z p g (N*M) = swing Y Z p g N * swing X Y p g M := by
  simp only [swing, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Y.act p g), ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul]

private lemma swing_one :
    swing X X p g 1 = 1 := by
  rw [swing, Matrix.mul_one, ← map_mul, inv_mul_cancel, map_one]

private lemma swing_fix (f : X ⟶ Y) :
    swing X Y p g (f.matrix.castInt _) = f.matrix.castInt _ := by
  rw [swing, f.act, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]

private def swung {f : X ⟶ Y} {h : Y ⟶ Z}
    (b : Matrix.Splitting (f.matrix.castInt ℤ_[p]) (h.matrix.castInt ℤ_[p])) :
    Matrix.Splitting (f.matrix.castInt ℤ_[p]) (h.matrix.castInt ℤ_[p]) where
  r := swing Y X p g b.r
  s := swing Z Y p g b.s
  zero := b.zero
  ri := by simpa only [swing_mul, swing_fix, swing_one] using congrArg (swing X X p g) b.ri
  ps := by simpa only [swing_mul, swing_fix, swing_one] using congrArg (swing Z Z p g) b.ps
  id := by
    simpa only [swing_mul, swing_fix, swing_one, swing_add] using congrArg (swing Y Y p g) b.id

end Coeff

lemma Keeps.splitting {N : Type} (p) (x : WW L) (y : WW M) (z : WW N)
    (f : x.coeff ⟶ y.coeff) (g : y.coeff ⟶ z.coeff)
    (b : Matrix.Splitting f.matrix g.matrix)
    {lo hi : ℤ} (hy : y.coeff.DRWeights lo hi)
    (h : z.coeff.DRWeights lo lo ∨ x.coeff.DRWeights hi hi) (i : I) (c : ℝ) :
    Keeps p (y.focus i c) (x.focus i c) b.r 0 ∧ Keeps p (z.focus i c) (y.focus i c) b.s 0 := by
  have he (q : Phase p) :=
    (x.isFrame_diskBasis p (freq p c q)).splitting (y.isFrame_diskBasis ..) (z.isFrame_diskBasis ..)
      (fun _ => f.act p ((ratPlace p).loc _))
      (fun _ => g.act p ((ratPlace p).loc _))
      (Coeff.swung (f := f) (h := g) q.rep.g (b.map _))
      (hy.localRep p)
      (h.imp (fun hw => hw.localRep p) (fun hw => hw.localRep p))
  constructor
  · refine of_unary_zero i (y.focused_axes_here ..) (x.focused_axes_here ..) fun q => ?_
    rw [WW.maple_focus, WW.maple_focus, WW.atlas_transition]
    exact (he q).1
  · refine of_unary_zero i (z.focused_axes_here ..) (y.focused_axes_here ..) fun q => ?_
    rw [WW.maple_focus, WW.maple_focus, WW.atlas_transition]
    exact (he q).2


lemma MatRep.act_mer_descends (X : Coeff) (p : Nat.Primes) (g : GalAbs ℚ) :
    (((X.matRep p).actIso g).map (algebraMap _ (Mer p))).Descends (Mer.of p) :=
  ⟨((X.matRep p).actIso g).map (algebraMap _ _), rfl⟩

namespace Letter

variable (a : Letter) (q : Phase p) (c : ℝ) {lo hi : ℤ}

lemma atlas_upper (h : a.coeff.DRWeights lo hi) :
    ((Mer.dUnit p (freq p c q) ^ hi).val • (a.atlas q c).val).Descends (Mer.of p) := by
  rw [atlas, MIso.val_mul, ← Matrix.mul_smul]
  exact (MatRep.act_mer_descends ..).val.mul
    ((a.isFrame_diskBasis ..).upper (h.localRep p))

lemma atlas_lower (h : a.coeff.DRWeights lo hi) :
    ((Mer.dUnit p (freq p c q) ^ (-lo)).val • (a.atlas q c).inv).Descends (Mer.of p) := by
  rw [atlas, MIso.inv_mul, ← Matrix.smul_mul]
  exact ((a.isFrame_diskBasis ..).lower (h.localRep p)).mul
    (MatRep.act_mer_descends ..).inv

end Letter

namespace Keeps

lemma mul {x y z : Wrd I} {F : Matrix y.ι x.ι ℤ} {G : Matrix z.ι y.ι ℤ}
    {l k : I → Leg} (hg : Keeps p y z G k) (hf : Keeps p x y F l) :
    Keeps p x z (G*F) (l+k) := by
  intro i q
  rw [Matrix.castInt_mul, add_comm, Pi.add_apply, Leg.xiAt_add, Units.val_mul]
  have ht := (hg i q).mul (hf i q)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at ht
  simpa only [Matrix.mul_assoc, MIso.val_inv_mul] using ht

end Keeps
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
