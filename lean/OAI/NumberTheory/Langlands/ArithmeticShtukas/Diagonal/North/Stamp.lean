module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read
public import OAI.NumberTheory.Langlands.WireSys.ULSpec
public import OAI.NumberTheory.Langlands.RawPP.Length.LengthAlg

/-!
# Reading from normalized ultraproducts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North

open FundamentalCurve Ranked WireSys
open scoped Ac

variable {C : Ac.{0}} [Tensor C]

structure Stamp (T : WireSys C) (d : ℝ) where
  mark : ℝ → T.toPP.Mark
  anti : Antitone mark
  cyl (t X Y) : T.ten.cyl Y (mark t X) = mark t (X ⊗ₒ Y)
  rank (t X) : d * rk (mark t X) = max (d - max t 0) 0 * T.mass X

namespace Stamp

variable {S T : WireSys C} {d : ℝ} (a : Stamp T d) (hd : 0 < d) (f : S.Spec T)

def read : WinRead S where
  toPP := T.toPP
  len := d • T.len
  strict _ _ _ h := mul_lt_mul_of_pos_left (T.strict h) hd
  ten := T.ten
  sp := f.sp
  mark := a.mark

theorem good : (a.read hd f).Good d := by
  have e (Y) : T.mass Y = S.mass Y := by
    have h := f.rk_sp (⊤ : S.pred Y)
    rwa [f.sp_top] at h
  refine ⟨f.sp_top, f.inc, ?_, f.sp_cyl, ?_, a.cyl, a.anti, ?_⟩
  · intro X p
    change d * rk (f.sp p) = _
    rw [f.rk_sp, max_eq_left hd.le]
  · intro Y X p
    change d * rk (T.ten.cyl Y p) = d * rk (show T.pred X from p) * _
    erw [T.rk_cyl, e, mul_assoc]
  · intro t X
    change d * rk (a.mark t X) = _
    rw [a.rank, e, max_eq_left hd.le]

theorem dist_sp {X} (p q : S.pred X) :
    dist ((a.read hd f).sp p) ((a.read hd f).sp q) =
    d * dist (f.sp p) (f.sp q) := by
  rw [RankPP.dist_eq, RankPP.dist_eq]
  change d * rk (f.sp p ⊔ f.sp q) - d * rk (f.sp p ⊓ f.sp q) = _
  rw [← mul_sub]
  rfl

open Filter Topology

variable {I : Type} {U : UFrame I} {T' : I → WireSys C}
  (u : UL U T' T) (b : ∀ i, Stamp (T' i) d)

def limit : Stamp T d where
  mark t := {
    val X := u.cls fun i => (b i).mark t X
    stable f := by
      rw [← u.cls_map]
      exact u.cls_le (.of_forall fun i => ((b i).mark t).stable f) }
  anti _ _ h X := u.cls_le (.of_forall fun i => (b i).anti h X)
  cyl t X Y := by
    change T.ten.cyl Y (u.cls _) = u.cls _
    rw [← u.cls_cyl]
    exact congrArg _ (funext fun i => (b i).cyl t X Y)
  rank t X := tendsto_nhds_unique
    ((u.tendsto_rk _).const_mul d)
    (((u.tendsto_mass X).const_mul _).congr (fun i => ((b i).rank t X).symm))

variable {V : C → Type*} {J : Type*} {X : C}

theorem clsTrial (z : PPTrial V J X)
    (x : ∀ i {Y}, V Y → (T' i).pred Y) (m : ∀ i {Y}, J → (T' i).pred Y) :
    u.cls (fun i => z.read (x i) (m i)) =
      z.read (fun v => u.cls fun i => x i v) (fun k => u.cls fun i => m i k) := by
  induction z with
  | var v => cases v <;> rfl
  | _ => simp only [PPTerm.read_top, PPTerm.read_bot, PPTerm.read_inf, PPTerm.read_sup,
      PPTerm.read_map, PPTerm.read_pre, u.cls_top, u.cls_bot, u.cls_inf, u.cls_sup,
      u.cls_map, u.cls_pre, *]

/-- Ultraproduct computes all trial lengths on the nose as limits. -/
theorem tendsto_trial (g : ∀ i, S.Spec (T' i)) (z : PPTrial V J X)
    (x : ∀ {Y}, V Y → S.pred Y) (t : J → ℝ) :
    Tendsto (fun i => d * rk (z.read (fun v => (g i).sp (x v))
      (fun k => (b i).mark (t k) _)))
      U.f (𝓝 (((limit u b).read hd (u.liftSpec g)).val z x t)) := by
  have h := (u.tendsto_rk (fun i => z.read (fun v => (g i).sp (x v))
    (fun k => (b i).mark (t k) _))).const_mul d
  rw [clsTrial] at h
  exact h

end Stamp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
