module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Residue
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Chern
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.MuSteps
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PowerSpan
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic.Laws

/-! # Rational first Chern class normalized by a system of roots -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

lemma Tower.lim.val_padic {ℓ : ℕ} [Fact ℓ.Prime] {T : Tower ℓ}
    (a : ℤ_[ℓ]) (x : T.lim) (n) :
    (a • x).val n = (PadicInt.toZModPow (n+1) a).val • x.val n := by
  let := AddCommGroup.zmodModule (T.killed n)
  rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ^(n+1))), ZMod.natCast_zmod_val]
  rfl

namespace Mu

/-- A compatible system of bases for the finite root sheaves. -/
@[ext]
structure Wheel (X : Spc) (ℓ : ℕ) [Fact ℓ.Prime] where
  b (n : ℕ) : Basis X (ℓ^(n+1))
  compat (n : ℕ) : (b (n+1)).down (pow_dvd_pow _ (Nat.le_succ _)) = b n

namespace Wheel

variable {X Y Z : Spc} {ℓ : ℕ} [Fact ℓ.Prime]

def pull (w : Wheel X ℓ) (f : Y ⟶ X) : Wheel Y ℓ where
  b n := (w.b n).pull f
  compat n := by rw [Basis.down_pull,w.compat]

lemma pull_comp (w : Wheel X ℓ) (g : Z ⟶ Y) (f : Y ⟶ X) :
    w.pull (g ≫ f) = (w.pull f).pull g := by
  ext n p
  rfl

lemma pull_id (w : Wheel X ℓ) : w.pull (𝟙 _) = w := by
  ext n p
  rfl

/-- The coordinates of the second in the first are the scalar a. -/
def Change (w v : Wheel X ℓ) (a : ℤ_[ℓ]) : Prop :=
  ∀ n p, (w.b n).coord p ((v.b n).pt p) = PadicInt.toZModPow (n+1) a

lemma Change.pull {w v : Wheel X ℓ} {a} (h : w.Change v a) (f : Y ⟶ X) :
    (w.pull f).Change (v.pull f) a := by
  intro n p
  change ((w.b n).pull f).coord p _ = _
  rw [Basis.coord_pull]
  exact h _ _

variable {K : Type} [Field K]

def ofRoots (ζ : ℕ → K) (h : ∀ n, IsPrimitiveRoot (ζ n) (ℓ^(n+1)))
    (s : ∀ n, ζ (n+1) ^ ℓ = ζ n) : Wheel (spec K) ℓ where
  b n := Basis.ofRoot _ (h n)
  compat n := by
    rw [Basis.down_ofRoot]
    congr 1
    rw [pow_succ' _ (n+1), Nat.mul_div_cancel _ (NeZero.pos _),s]

lemma nonempty [IsAlgClosed K] (h : (ℓ : K) ≠ 0) :
    Nonempty (Wheel (spec K) ℓ) :=
  let ⟨ζ,r,s⟩ := compatible_primitive h
  ⟨ofRoots ζ r s⟩

lemma Change.toResidue {w v : Wheel X ℓ} {a} (h : w.Change v a) (n) :
    (w.b n).toResidue = (PadicInt.toZModPow (n+1) a).val • (v.b n).toResidue := by
  ext p x
  rw [Sh.Hom.nsmul_pt, AddMonoidHom.smul_apply, Basis.toResidue_pt, Basis.toResidue_pt]
  rw [Basis.change _ _ (v.b n), h]
  apply ULift.ext
  change _ * _ = _ • _
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val]

variable [Concrete]

open RAdic

def level (w : Wheel X ℓ) (n) : Pic X →+ (co etale ℓ X 2).obj n :=
  ((w.b n).toResidue.H 2).comp (Mu.c (w.b n).inv)

def int (w : Wheel X ℓ) : Pic X →+ (co etale ℓ X 2).lim where
  toFun x := ⟨fun n => w.level n x, fun n => by
    let d := pow_dvd_pow ℓ (Nat.le_succ (n+1))
    change (Sh.residueCast _ _ d).H 2 ((w.b (n+1)).toResidue.H 2 _) = _
    rw [← AddMonoidHom.comp_apply, ← Sh.Hom.comp_H, ← Basis.down_to,
      Sh.Hom.comp_H, AddMonoidHom.comp_apply, compat, Mu.down_c _ (w.b n).inv]
    rfl⟩
  map_zero' := Tower.lim.ext' fun n => map_zero (w.level n)
  map_add' _ _ := Tower.lim.ext' fun n => map_add (w.level n) _ _

def c (w : Wheel X ℓ) : Pic X →+ alg etale ℓ X 2 :=
  (co etale ℓ X 2).of.toAddMonoidHom.comp w.int

lemma c_eq (w : Wheel X ℓ) (x) : w.c x = (co etale ℓ X 2).of (w.int x) := rfl

lemma val_int (w : Wheel X ℓ) (x n) :
    (w.int x).val n = (w.b n).toResidue.H 2 (Mu.c (w.b n).inv x) := rfl

lemma Change.int {w v : Wheel X ℓ} {a} (h : w.Change v a) (x) :
    w.int x = a • v.int x := Tower.lim.ext' fun n => by
  rw [Tower.lim.val_padic,val_int,val_int,h.toResidue,Sh.Hom.nsmul_H]
  rfl

lemma Change.c {w v : Wheel X ℓ} {a} (h : w.Change v a) (x) :
    w.c x = (a : ℚ_[ℓ]) • v.c x := by
  rw [c_eq,c_eq,h.int,map_smul]
  exact (algebraMap_smul ℚ_[ℓ] a ((co etale ℓ X 2).of _)).symm

variable [IsScheme X] [IsScheme Y]

lemma pull_int (w : Wheel X ℓ) (f : Y ⟶ X) (x) :
    (intPull etale ℓ f 2).lim (w.int x) = (w.pull f).int (Pic.pull f x) :=
  Tower.lim.ext' fun n => by
    change (Sh.residue _ _ _).pullH f 2 ((w.b n).toResidue.H 2 _) = _
    rw [Sh.Hom.pullH, Mu.pull_c]
    rfl

lemma c_pull (w : Wheel X ℓ) (f : Y ⟶ X) (x) :
    RAdic.pull etale ℓ f 2 (w.c x) = (w.pull f).c (Pic.pull f x) := by
  rw [pull_apply,c_eq,Tower.Hom.Q_of,pull_int,c_eq]

end Wheel
end Mu

namespace RAdic

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
  [Concrete]

def chern (w : Mu.Wheel (spec K) ℓ) : Chern K ℓ := fun X => (w.pull X.hom).c

lemma pull_chern (w : Mu.Wheel (spec K) ℓ) {X Y : Over (spec K)} (f : Y ⟶ X)
    [IsScheme X.left] [IsScheme Y.left] (x) :
    pull etale ℓ f.left 2 (chern w X x) = chern w Y (Pic.pull f.left x) := by
  unfold chern
  rw [Mu.Wheel.c_pull, ← Mu.Wheel.pull_comp, Over.w]

/-- More explicit version of ExistsLaws, valid for any normalization. -/
class WheelLaws [Concrete] : Prop where
  laws {K : Type} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime]
      (w : Mu.Wheel (spec K) ℓ) :
    (theory (chern w)).EtaleLaws

lemma existsLaws [WheelLaws] : ExistsLaws where
  laws h := let ⟨w⟩ := Mu.Wheel.nonempty h; ⟨_, WheelLaws.laws w⟩

open HTheory

lemma chern_ne [IsAlgClosed K] [WheelLaws] (w : Mu.Wheel (spec K) ℓ) :
    chern w (proj K 2) (projO K 2) ≠ 0 := by
  have h := WheelLaws.laws w
  have h' := (GAlg.PowerBasis.tower h.lyn h.basic.point).nonzero (i := 1) (by decide)
  rw [GAlg.pow_first] at h'
  exact h'

end RAdic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
