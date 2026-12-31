module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Flint

/-!
# Generator naturality
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

variable {T : Zoom E} {L : Fabric T.target.R (Paint K)} {S : Finset (Place ℚ)}
  {k : ℝ} {x y : ℕ} {a c : ℝ} {d : Paint K}

namespace Flint
variable (D : Day K E) (f : Flint K)

lemma input_mono {e} (le : d ≤ e) : f.inputD S k x y d ≤ f.inputD S k x y e :=
  add_le_add_left (sub_le_sub le le_rfl) _

variable (S k x y c)

lemma cast_eval (m v) :
    (f.cast S k x y D c d).f m v =
    (f.pierce x y ((D.bulb x c).F m) d).δ
      (((((f.ignite S k x y D c).op m).map (f.pay S k x y d)).H 0) v) := rfl

lemma cast_up {e} (le : d ≤ e) (m v) :
    ((((D.bulb x c).F m).up ∅ le).H 1) ((f.cast S k x y D c d).f m v) =
      (f.cast S k x y D c e).f m
        ((((D.base.F m).up (f.cuts x y) (f.input_mono le)).H 0) v) := by
  let A := (D.bulb x c).F m
  let h := add_le_add_left le (f.mark x y)
  let g := (f.ignite S k x y D c).op m
  rw [cast_eval,cast_eval]
  refine ((f.pierce _ _ _ _).move (f.pierce x y A e) (A.to_up ∅ le) (A.to_up ∅ h)
    (A.to_up _ h) _).symm.trans ?_

  apply congrArg
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, ← LinearMap.comp_apply
     (f := ((g.map (f.pay S k x y e)).H 0)), ← DC.Hom.comp_H]
  exact congrArg (fun s => (DC.Hom.H s 0) v) ((g.post (f.pay S k x y d) h).trans
    (g.pre (f.input_mono le) (f.pay S k x y e)).symm)

end Flint

variable {D : Day K E} {M : Mallet T L D.scalar}

lemma grow_burn (m : M.Aligned) (s : Spark L S k x y c d) {e} (le : d ≤ e) :
    grow T (D.lit x c) ∅ le 1 (s.burn M) = (s.grow le).burn M := by
  change _ = s.f.gen S k x y M c e (((L.up _ (s.f.input_mono le)).H 0) s.seed)
  simp only [Spark.burn,Flint.gen,LinearMap.comp_apply]
  have bit : Bits (s.f.cuts x y) := Bits.empty.insert (seam_nonneg s.f.sash.nonneg)
  rw [← m.grow bit]
  apply twice_sq
  intro i v
  exact s.f.cast_up S k x y c D le _ v

/-- Cutoff raise compatibility for igniting operators. -/
def Scorch (D : Day K E) (S : Finset (Place ℚ)) (k : ℝ) : Prop :=
  ∀ (f : Flint K) ⦃a c⦄, f.b < a → a ≤ c → ∀ ⦃x y⦄, x ≠ y → ∀ m,
    ((D.ascend x a c (f.cuts x y)).op m).putL ((f.ignite S k x y D a).op m) =
      (f.ignite S k x y D c).op m

lemma Scorch.climb_cast (u : Scorch D S k) (f : Flint K) (n : x ≠ y)
    (h : f.b < a) (le : a ≤ c) (m v) :
    (D.climb x a c ∅ d 1).f m ((f.cast S k x y D a d).f m v) =
      (f.cast S k x y D c d).f m v := by
  rw [Flint.cast_eval,Flint.cast_eval]
  refine ((f.pierce _ _ _ _).op (f.pierce x y _ _) ((D.ascend x a c ∅).op m)
    (add_zero _).le (add_zero _).le _).symm.trans ?_
  apply congrArg
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, ← u f h le n m,
    Fabric.Op.putL_map]
  simp only [Day.ascend,Warp.CoOp.cut_op,Fabric.Op.cut_cut]
  rfl

lemma Scorch.raise_cast (u : Scorch D S k) (f : Flint K) (n : x ≠ y)
    (h : f.b < a) (le : a ≤ c) (v) :
    D.raise T x a c ∅ d 1 (showpiece T D.p (f.cast S k x y D a d) v) =
      showpiece T D.p (f.cast S k x y D c d) v := by
  apply twice_tri
  exact fun _ => u.climb_cast f n h le _

lemma Scorch.raise_burn (u : Scorch D S k) (s : Spark L S k x y a d) (n : x ≠ y)
    (le : a ≤ c) :
    D.raise T x a c ∅ d 1 (s.burn M) = (s.raise le).burn M :=
  u.raise_cast s.f n s.affordable le _

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
