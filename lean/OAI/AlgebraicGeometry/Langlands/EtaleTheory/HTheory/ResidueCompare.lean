module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Residue
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Comparison
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Pieces
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.ContractionBase

/-!
# Comparing residue classes

Once the period map scales `c` by a fixed `τ`, it respects the correction
and thus scales `z` by `τ^d`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space
open scoped TensorProduct

variable {K R : Type} [Field K] [Field R]
variable {D : HTheory K K} {E : HTheory K R}
variable {B : Type} [Field B] [Algebra K B] [Algebra R B]
variable {F : D.Filtration} {U : ℤ → AddSubgroup B} {cmp : PeriodMap D E B}
variable {X Y : Over (spec K)} {d i n : ℕ} {S : Square X d}

variable {ρ : Resolution d S.diag}

section
omit [Algebra K B]
variable (B)

namespace Residue
variable (h : E.Residue ρ)

def corrB : E.HB B ρ.E n →ₗ[B] E.HB B ρ.B n := h.corr.baseChange B

lemma corrB_inc (x : E.H ρ.E n) :
    h.corrB B ((E.H _).inc B x) = (E.H _).inc B (h.corr x) :=
  LinearMap.baseChange_tmul ..

lemma corrB_slot (s : GAlg.PSlot d n) (x : E.HB B X s.j) :
    h.corrB B ((E.HB B ρ.E).cup s.eq (E.pullB B ρ.p _ x)
      ((E.H _).inc B ((E.H ρ.E).pow (ρ.t E) s.i.val))) =
    if s.i.val = 0 then 0 else
    (E.HB B ρ.B).cup s.eq (E.pullB B (ρ.π ≫ S.l) _ x)
      ((E.H _).inc B ((E.H ρ.B).pow (ρ.e E) s.i.val)) := by
  induction x using GAlg.baseChange_induction with
  | add _ _ a b => split <;> simp_all
  | smul _ _ a => split <;> simp_all
  | inc x =>
    rw [GAlg.Hom.baseChange_inc, ← GAlg.inc_cup, corrB_inc, ← ρ.slot_apply, corr_slot]
    split
    · exact map_zero _
    · rw [ρ.term_apply, GAlg.inc_cup, GAlg.Hom.baseChange_inc]

end Residue
end

namespace PeriodLaws

variable (hp : PeriodLaws D E F U cmp)

def hom (hx : SP X) : (D.HB B X).Hom (E.HB B X) where
  f n := extendSL (cmp hx n)
  map_one := hp.extend_one hx
  map_cup := hp.extend_cup hx

lemma hom_pull (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (x : D.HB B Y n) :
    hp.hom hx n (D.pullB B f n x) = E.pullB B f n (hp.hom hy n x) :=
  hp.extend_pull hx hy f x

lemma hom_inc (hx : SP X) (x : D.H X n) :
    hp.hom hx n ((D.H _).inc B x) = cmp hx n x :=
  (extendSL_tmul _ (1 : B) x).trans (one_smul _ _)

lemma hom_cross {W : Over (spec K)} (hx : SP X) (hy : SP Y) (hw : SP W)
    (f : W ⟶ X) (g : W ⟶ Y) {j : ℕ} (e : i+j=n)
    (x : D.HB B X i) (y : D.HB B Y j) :
    hp.hom hw n (GAlg.cross (D.pullB B f) (D.pullB B g) e x y) =
      GAlg.cross (E.pullB B f) (E.pullB B g) e (hp.hom hx _ x) (hp.hom hy _ y) := by
  simp [GAlg.cross_apply, hp.hom_pull hw hx, hp.hom_pull hw hy]

structure Scales (τ : B) : Prop where
  ne : τ ≠ 0
  inv : τ⁻¹ ∈ U (-1)
  c {X : Over (spec K)} (hx : SP X) (l : Pic X.left) :
    hp.hom hx 2 ((D.H _).inc B (D.c X l)) = τ • (E.H _).inc B (E.c X l)

namespace Scales

variable {hp} {τ : B} (h : hp.Scales τ)
include h

lemma e_pow (i : ℕ) :
    hp.hom ρ.spB _ ((D.H _).inc B ((D.H ρ.B).pow (ρ.e D) i)) =
      τ^i • (E.H _).inc B ((E.H ρ.B).pow (ρ.e E) i) := by
  unfold Resolution.e
  rw [GAlg.inc_pow, GAlg.inc_pow, GAlg.Hom.map_pow, h.c, GAlg.pow_smul]

lemma t_pow (i : ℕ) :
    hp.hom ρ.spE _ ((D.H _).inc B ((D.H ρ.E).pow (ρ.t D) i)) =
      τ^i • (E.H _).inc B ((E.H ρ.E).pow (ρ.t E) i) := by
  unfold Resolution.t
  rw [← GAlg.Hom.map_pow, ← GAlg.Hom.baseChange_inc, hp.hom_pull _ ρ.spB,
    h.e_pow, map_smul, GAlg.Hom.baseChange_inc, GAlg.Hom.map_pow]

lemma corr (hd : D.Residue ρ) (he : E.Residue ρ) (x : D.H ρ.E n) :
    hp.hom ρ.spB _ ((D.H _).inc B (hd.corr x)) =
      he.corrB B (hp.hom ρ.spE _ ((D.H _).inc B x)) := by
  induction x using ρ.induction hd.basis with
  | zero => simp
  | add _ _ a b => simp [a, b]
  | slot s x =>
    rw [hd.corr_slot, ρ.slot_apply, GAlg.inc_cup, GAlg.Hom.map_cup, h.t_pow,
      ← GAlg.Hom.baseChange_inc, hp.hom_pull _ S.spX, map_smul, map_smul, he.corrB_slot B s]
    split
    · simp
    · rw [ρ.term_apply, GAlg.inc_cup, GAlg.Hom.map_cup, h.e_pow,
        ← GAlg.Hom.baseChange_inc, hp.hom_pull _ S.spX, map_smul]

lemma diagonal (hd : D.Residue ρ) (he : E.Residue ρ) :
    hp.hom S.spY _ ((D.H _).inc B hd.z) = τ^d • (E.H _).inc B he.z := by
  apply GAlg.Hom.baseChange_injective B (he.descent.injective _)
  rw [← hp.hom_pull ρ.spB S.spY, GAlg.Hom.baseChange_inc, hd.pull_z,
    map_smul, GAlg.Hom.baseChange_inc, he.pull_z, map_sub, map_sub, map_sub, smul_sub,
    h.e_pow, h.corr hd he, h.t_pow, map_smul, he.corrB_inc B]

end Scales
end PeriodLaws
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
