module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi
public import OAI.NumberTheory.BirchSwinnertonDyer.Descends

/-!
# Phase atlas and preservation of lattices

We give a convenient criterion `Keeps` for matrices to preserve
the lattices of words, possibly with an additional leg fee.
Unlike the sensor construction itself, this criterion uses
only pointwise meromorphic bases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common.Hodge Disk P3 _root_.MeasureTheory MeasureTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.MeasureTheory.SimpleFunc (evalRingHom)
open scoped _root_.Matrix Kronecker
variable {p : Nat.Primes}

section

namespace Letter

/-- A meromorphic basis in étale coordinates, at a point of the phase space. -/
def atlas (a : Letter) (q : Phase p) (c : ℝ) : MIso a.ι a.ι (Mer p) :=
  ((a.coeff.matRep p).actIso q.rep.g).map (algebraMap _ (Mer p)) * a.diskBasis p (freq p c q)

variable (a : Letter) (q : Phase p) (c : ℝ)

@[simp] lemma atlas_dual : a.dual.atlas q c = (a.atlas q c).dual := by
  rw [atlas, atlas, MIso.dual_mul, ← MIso.map_dual, diskBasis_dual]
  congr 2
  rcases a with ⟨A,_|_⟩
  · exact MIso.ext (Coeff.dual_act ..)
  · rw [show (((mk A true).coeff.matRep p).actIso q.rep.g) =
        ((A.obj.matRep p).actIso q.rep.g).dual from MIso.ext (Coeff.dual_act ..)]
    rfl

lemma atlas_toWLoc (n : ℕ) :
    (a.atlas q c).map (Mer.toWLoc p n) =
      (a.phaseEt p n c).map (evalRingHom q) := by
  rw [phaseEt_eval, atlas, MIso.map_mul]
  rw [MIso.map_map]
  have : (Mer.toWLoc p n).comp (algebraMap ℤ_[p] _) = algebraMap _ _ := by
    apply RingHom.ext
    intro x
    rw [IsScalarTower.algebraMap_apply _ (AInf p) (WLoc p n) x]
    exact Mer.toWLoc_of ..
  rw [this]

end Letter

namespace WW

variable {L M I J : Type}

def atlas (x : WW L) (q : Phase p) (c : L → ℝ) : MIso x.ι x.ι (Mer p) :=
  x.actIso (fun a l => a.atlas q (c l))

variable (x y : WW L) (q : Phase p) (c : L → ℝ)

lemma atlas_def :
    x.atlas q c = ((x.coeff.matRep p).actIso q.rep.g).map (algebraMap _ (Mer p)) *
      x.diskBasis p (fun l => freq p (c l) q) := by
  simp only [atlas, Letter.atlas]
  rw [actIso_muls, ← map_actIso]; rfl

lemma atlas_toWLoc (n : ℕ) :
    (x.atlas q c).map (Mer.toWLoc p n) =
      (x.phaseEt p n c).map (evalRingHom q) := by
  simp only [atlas, phaseEt, map_actIso, Letter.atlas_toWLoc]

@[simp] lemma atlas_base (s : Shape) : (base s).atlas q c = 1 := rfl
@[simp] lemma atlas_one : (1 : WW L).atlas q c = 1 := rfl
@[simp] lemma atlas_atom (a : Letter) (l : L) : (atom a l).atlas q c = a.atlas q (c l) := rfl
@[simp] lemma atlas_mul :
    (x * y).atlas q c = (x.atlas q c).tensor (y.atlas q c) := rfl
@[simp] lemma atlas_dual :
    x.dual.atlas q c = (x.atlas q c).dual := by simp [atlas,dual_actIso]

@[simp] lemma atlas_map (x : WW M) (f : M → L) :
    (x.map f).atlas q c = x.atlas q (fun m => c (f m)) :=
  actIso_map ..

open Classical in
/-- Axiswise meromorphic basis. -/
def maple (x : Wrd I) (q : Phase p) (i : I) :
    MIso x.ι x.ι (Mer p) :=
  x.actIso fun a t => if i = t.1 then a.atlas q t.2 else 1

variable (i : I) (x y : Wrd I)

@[simp] lemma maple_base (s : Shape) : (base s).maple q i = 1 := rfl
@[simp] lemma maple_one : (1 : Wrd I).maple q i = 1 := rfl
@[simp] lemma maple_mul :
    (x * y).maple q i = (x.maple q i).tensor (y.maple q i) := rfl

lemma maple_of_not_mem (hi : i ∉ x.axes) : x.maple q i = 1 := by
  refine (actIso_congr ?_).trans (actIso_ones x)
  refine ((x.axes_subset _).mp Set.Subset.rfl).imp fun a t ht => _root_.ite_eq_right ?_
  rintro rfl
  exact hi ht

lemma maple_unary (h : x.axes ⊆ {i}) :
    x.maple q i = x.atlas q Prod.snd :=
  actIso_congr (((x.axes_subset _).mp h).imp fun _ _ ht => _root_.ite_eq_left (Eq.symm ht))

@[simp] lemma maple_ins (a : Letter) (r : ℝ) :
    (Wrd.ins a i r).maple q i = a.atlas q r :=
  _root_.ite_eq_left rfl

@[simp] lemma maple_dual :
    x.dual.maple q i = (x.maple q i).dual := by
  rw [maple, actIso_dual, maple, dual_actIso]
  refine actIso_congr (fun a t _ => ?_)
  dsimp only
  split
  · exact Letter.atlas_dual ..
  · exact MIso.dual_one.symm

lemma maple_reaxis {f : I → J} (hf : Function.Injective f) :
    (x.reaxis f).maple q (f i) = x.maple q i := by
  unfold reaxis; rw [maple, actIso_map, maple]
  refine actIso_congr (fun a t _ => ?_)
  dsimp only
  split
  · rename_i h; rw [_root_.ite_eq_left (hf h)]; rfl
  · rename_i h; rw [_root_.ite_eq_right (h.imp (congrArg f))]

@[simp] lemma maple_focus (u : WW L) (r : ℝ) :
    (u.focus i r).maple q i = u.atlas q (fun _ => r) := by
  simp [maple, focus, atlas]


lemma maple_toWLoc (n : ℕ) :
    (x.maple q i).map (Mer.toWLoc p n) =
      (x.phaseAxis p n i).map (evalRingHom q) := by
  rw [maple, phaseAxis, map_actIso, map_actIso]
  refine actIso_congr (fun a t _ => ?_)
  dsimp only
  split
  · exact Letter.atlas_toWLoc ..
  · rw [MIso.map_one, MIso.map_one]

end WW
end

namespace Leg

/-- Evaluation of meromorphic unit. -/
def xiAt (x : Leg) (q : Phase p) : (Mer p)ˣ :=
  Units.map (evalRingHom q).toMonoidHom (x.xiMer p)

variable (x y : Leg) (q : Phase p)
@[simp] lemma xiAt_zero : xiAt 0 q = 1 := by simp [xiAt]
@[simp] lemma xiAt_add : xiAt (x+y) q = xiAt x q * xiAt y q := by simp [xiAt]
@[simp] lemma xiAt_neg : xiAt (-x) q = (xiAt x q)⁻¹ := by simp [xiAt]

lemma xiAt_of_nonneg {x : Leg} (h : 0 ≤ x) :
    (xiAt x q).val = Mer.of p (x.xi p q) :=
  DFunLike.congr_fun (of_xi p h).symm q

lemma xiAt_band (a b : ℝ) :
    xiAt (band a b) q = Mer.dUnit p (freq p b q) / Mer.dUnit p (freq p a q) := by
  rw [xiAt, xiMer_band, map_div]
  rfl

end Leg

variable {I J : Type}

/-- A global integer matrix preserves unary lattices at all phases (possibly
with leg fee). -/
def Keeps (p : Nat.Primes) (x y : Wrd I) (F : Matrix y.ι x.ι ℤ) (l : I → Leg) : Prop :=
  ∀ i (q : Phase p),
    ((Leg.xiAt (l i) q).val •
        ((y.maple q i).inv * F.castInt (Mer p) * (x.maple q i).val)).Descends (Mer.of p)

private lemma cast_descends (p) {m n : Type} (F : Matrix m n ℤ) :
    (F.castInt _).Descends (Mer.of p) :=
  ⟨F.castInt _, by ext i j; exact map_intCast (Mer.of p) (F i j)⟩

namespace Keeps

variable {x x' y y' z : Wrd I} {F : Matrix y.ι x.ι ℤ} {l k : I → Leg}

lemma zero_fee_iff :
    Keeps p x y F 0 ↔ ∀ i (q : Phase p),
      ((y.maple q i).inv * F.castInt (Mer p) * (x.maple q i).val).Descends (Mer.of p) := by
  simp [Keeps]

lemma of_intertwines (h : ∀ i (q : Phase p),
      (y.maple q i).val * F.castInt (Mer p) = F.castInt (Mer p) * (x.maple q i).val) :
    Keeps p x y F 0 := by
  refine zero_fee_iff.mpr fun i q => ?_
  rw [Matrix.mul_assoc, ← h, MIso.inv_val_mul]
  exact cast_descends ..

lemma one (p : Nat.Primes) (x : Wrd I) : Keeps p x x 1 0 :=
  of_intertwines fun i q => by simp

lemma tensor (h : Keeps p x y F l)
    {G : Matrix y'.ι x'.ι ℤ} (h' : Keeps p x' y' G k) :
    Keeps p (x*x') (y*y') (F ⊗ₖ G) (l+k) := by
  intro i q
  rw [Matrix.castInt_kronecker, WW.maple_mul, WW.maple_mul, MIso.inv_tensor, MIso.val_tensor,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Pi.add_apply, Leg.xiAt_add, Units.val_mul, ← smul_smul, ← Matrix.kronecker_smul,
    ← Matrix.smul_kronecker]
  exact (h i q).tensor (h' i q)

lemma left (h : Keeps p x y F l) (z : Wrd I) :
    Keeps p (z*x) (z*y) ((1 : Matrix z.ι z.ι ℤ) ⊗ₖ F) l := by
  simpa only [zero_add] using (one p z).tensor h

lemma right (h : Keeps p x y F l) (z : Wrd I) :
    Keeps p (x*z) (y*z) (F ⊗ₖ (1 : Matrix z.ι z.ι ℤ)) l := by
  simpa only [add_zero] using h.tensor (one p z)

lemma reaxis (h : Keeps p x y F l) {f : I → J} (hf : Function.Injective f)
    {k : J → Leg} (hin : ∀ i, k (f i) = l i) (hout : ∀ j ∉ Set.range f, k j = 0) :
    Keeps p (x.reaxis f) (y.reaxis f) F k := by
  intro j q
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    rw [hin, WW.maple_reaxis _ _ _ hf, WW.maple_reaxis _ _ _ hf]
    exact h i q
  · have eq (w : Wrd I) : (w.reaxis f).maple q j = 1 := by
      apply WW.maple_of_not_mem
      rw [WW.axes_reaxis]
      exact fun hm => hj (Set.image_subset_range _ _ hm)
    rw [hout j hj, eq, eq, MIso.inv_one, MIso.val_one, Matrix.one_mul, Matrix.mul_one,
      Leg.xiAt_zero, Units.val_one, one_smul]
    exact cast_descends ..

lemma transpose (h : Keeps p x y F l) : Keeps p y.dual x.dual Fᵀ l := by
  intro i q
  rw [Matrix.castInt_transpose, WW.maple_dual, WW.maple_dual, MIso.inv_dual, MIso.val_dual,
    Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_smul]
  exact (h i q).transpose

lemma of_unary (i : I) (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i})
    (hl : ∀ j, j ≠ i → l j = 0)
    (h : ∀ q : Phase p, ((Leg.xiAt (l i) q).val •
          ((y.maple q i).inv * F.castInt (Mer p) * (x.maple q i).val)).Descends (Mer.of p)) :
    Keeps p x y F l := by
  intro j q
  by_cases hj : j = i
  · exact hj ▸ h q
  rw [hl _ hj, WW.maple_of_not_mem _ _ _ (fun hj' => hj (hy hj')),
    WW.maple_of_not_mem _ _ _ (fun hj' => hj (hx hj')), MIso.inv_one, MIso.val_one,
    Matrix.one_mul, Matrix.mul_one, Leg.xiAt_zero, Units.val_one, one_smul]
  exact cast_descends ..

lemma of_unary_zero (i : I) (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i})
    (h : ∀ q : Phase p, ((y.maple q i).inv * F.castInt (Mer p) * (x.maple q i).val).Descends
      (Mer.of p)) :
    Keeps p x y F 0 := by
  refine of_unary i hx hy (fun _ _ => rfl) ?_
  simpa only [Pi.zero_apply,Leg.xiAt_zero,Units.val_one,one_smul]

end Keeps
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
