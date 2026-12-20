module
public import OAI.NumberTheory.BSD.RADCOM.C11.Projection.Service
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Interval
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Cover
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Projection.Eval
import OAI.NumberTheory.BSD.RADCOM.C11.Projection.Transfer
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Model
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.IntervalCall
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColHom

namespace OAI.NumberTheory.BSD.RADCOM.C11.Projection
noncomputable section
open Sheet C11EC AG Matrix
open scoped Sheet.Ob.Hom

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I Λ Ω : Type} [Fintype I]
variable {g : Grid W I Λ} {act : (Ω → KB) →ₐ[KB] W.End}
variable (A : Atlas I Λ) (b : Matrix I (Fin 2) ℤ)
variable (m : ℕ) [NeZero m]

/-- Scalar gauges, varying on grid base. -/
private abbrev Cover :=
  (u : GridBase I Λ) → GaugeCover ((A.L u.1).pull (aff u.2 b)) m

private lemma exists_cover [CoverFacts] (iso : ∀ l, bᵀ * A.T l * b = 0) :
    Nonempty (Cover A b m) := by
  refine ⟨fun u => Classical.choice (CoverFacts.exists_cover ?_ _)⟩
  simpa only [iso] using (A.isMat u.1).pull_aff u.2 b


private def shiftPos (t : Tor2) (k : Fin (m^4)) : I → Γ :=
  affT 0 b (branch m t k)

variable {A b m}
variable (s : Slots g act (m^4)) (P : Cover A b m)

private def dual (ω : Ω) := (P (s.loc ω)).y (s.slot ω)

/-- The initial gauge. -/
private def gauge (t : Tor2) : W.Endˣ :=
  unit s (shiftPos b m t) (fun u => (P u).F t) (fun u => (P u).unitF t)

/-! ## Comparison along one path -/

variable (a : Tor2) (w : BVec)

section
variable (g A b m)

private def basePos (c : Fin (m^2)) : I → Γ :=
  affT 0 b (start m a w c)

/-- Section code upstairs on one component. -/
private abbrev upstairs (L : Line M) (c : Fin (m^2)) : SectCode W Γ :=
  g.curve A (b *ᵥ w) (basePos b m a w c) (L.pull (stepM 0 m))

omit [Fintype I] in
private lemma shiftPos_slot (c : Fin (m^2)) (z : Γ) :
    shiftPos b m (pathT a w (m • z)) (slot m a w c z) =
      pathT (basePos b m a w c) (b *ᵥ w) z := by
  rw [shiftPos, branch_slot, affT_pathT, basePos]

end

private abbrev downstairs (L : Line M) (d : ℤ) :=
  evalCode (dual s P) act (gauge s P) a w L d

section

variable (L : Line M) (d : ℤ) (c : Fin (m^2))

/-- Scalar sections indexed by slot `j` and column `i`. -/
private def scalar (j : Fin (m^4)) (i : Fin d.toNat) (u : GridBase I Λ) (z : Γ) : KB :=
  (P u).F (pathT a w (m • z)) (slot m a w c z) j *
    pathRow a w L d (m • z) () i (torspt ((P u).y j))

variable {L d}

private lemma scalar_mem (hL : IsTwist L d) (hd : 0 < d)
    (j : Fin (m^4)) (i : Fin d.toNat) (u : GridBase I Λ) :
    scalar P a w L d c j i u ∈
      A.curveCode (b *ᵥ w) (basePos b m a w c) (L.pull (stepM 0 m)) u := by
  have h := (P u).to_code hL hd a w j i c
  have e : affT u.2 b (start m a w c) = u.2 + basePos b m a w c := by
    funext i
    simp [basePos, affT_apply, rowT]
  rw [← Line.pull_comp, path_aff, e, add_comm] at h
  exact h

variable (L d)

/-- The readout transferred by a matrix unit. -/
private lemma row_slot (ℓ : Fin (m^4)) (z : Γ) (i : Fin d.toNat) :
    s.μ.e ℓ (slot m a w c z) * row (dual s P) act (gauge s P) a w L d (m • z) i =
      ∑ j, g.curveReturn (b *ᵥ w) (basePos b m a w c) z *
        g.B (fun u => scalar P a w L d c j i u z) * s.μ.e ℓ j := by
  rw [Grid.curveReturn, ← shiftPos_slot]
  exact unit_slot s _ _ _
    (fun j u => pathRow a w L d (m • z) () i (torspt ((P u).y j))) _ _

end

variable [Fintype Λ] {L : Line M} {d : ℤ}

open Sheet.Ob.Hom in
private lemma transfer [CodeFacts] [C.Reg] (hL : IsTwist L d) (hd : 0 < d) :
    Transfer (downstairs s P a w L d) (upstairs g A b m a w L)
      (m • ·) (slot m a w) s.μ := by
  intro c ℓ
  let code' := upstairs g A b m a w L c
  have h := g.curve_model A (b *ᵥ w) (basePos b m a w c) (hL.pull_stepM 0 m)
  choose col hcol using fun j i =>
    h.generate _ (scalar_mem P a w c hL hd j i)
  let col' : Fin d.toNat → W.Hom code'.obj :=
    fun i => ∑ j, col j i ⊚ₜ s.μ.e ℓ j
  refine ⟨cdesc col', fun z => ?_⟩
  change code'.eval z ⊚ₜ cdesc col' = _ ⊚ₜ cdesc (row _ _ _ _ _ _ _ _)
  rw [comp_cdesc, comp_cdesc]
  apply congrArg cdesc
  funext i
  rw [← mul_def, row_slot]
  dsimp only [col']
  rw [comp_finset_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← comp_assoc, hcol j i z]
  rfl

/-! ## Loss comparison -/

open OAI.NumberTheory.HeckeWeil.AR

private lemma scaled_bound (r : ℝ) (hr : 0 < r) (u E h : ℝ)
    (hb : r^4 * u ≤ r^2 * (r^2 * h + E)) :
    u ≤ h + E / r^2 := by
  have hr' : 0 < r^2 := by positivity
  rw [show r^4 = r^2 * r^2 by ring, mul_assoc] at hb
  rw [← sub_le_iff_le_add', le_div_iff₀ hr']
  linarith only [le_of_mul_le_mul_left hb hr']

variable [DecidableEq I] [C.Length] [C.Complete] [C.Ab]
variable [CodeFacts] [SectionInterval]

private lemma loss_le (hw : IsCoprime (w 0) (w 1))
    (hL : IsTwist L d) (hd : 0 < d)
    (x : I → ℝ) (hx : ∀ i, ((b *ᵥ w) i : ℝ) = m * x i)
    {U V : Set.Iic W.full} (le : U ≤ V)
    (hu : (g.dLat A).Reg U) (hv : (g.dLat A).Reg V)
    (lo : ∀ i j, (s.μ.e i j).arr.map U ≤ U)
    (hi : ∀ i j, (s.μ.e i j).arr.map V ≤ V)
    (R : Finset Γ) (t : ℝ) (ht : t ≤ R.card - (d : ℝ)) :
    loss (downstairs s P a w L d) R U V ≤
      (((g.dLat A).test ((1 : Beta).sq x)).interval U V).H t +
      2 * (len (V : C.Cut) - len (U : C.Cut)) / (m : ℝ)^2 := by
  rw [Grid.H_dLat]
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  apply scaled_bound _ hm
  have h := (transfer s P a w hL hd).le (covers_slot m a hw) le lo hi R
  rw [Fintype.card_fin, Nat.cast_pow] at h
  apply h.trans
  have e (v : ℝ) : (m : ℝ)^2 * v = ∑ _ : Fin (m^2), v := by simp
  rw [e]
  refine Finset.sum_le_sum (fun c _ => ?_)
  have hm' : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have z : (m • ·) ⁻¹' (R : Set Γ) = Γ.zpull m R := by
    ext
    simp [Γ.mem_zpull hm']
  rw [z]
  refine SectionInterval.call_bound g A le hu hv _ _ (hL.pull_stepM 0 m)
    _ _ hm _ hx _ ?_
  rw [Γ.card_zpull hm', Int.natAbs_natCast]
  push_cast
  rw [mul_comm (d : ℝ), ← mul_sub]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

private lemma spec [PathFacts] :
    Spec g act A b m s (dual s P) (gauge s P) where
  mem R hB hσ hμ t := unit_mem s _ _ _ R hB hσ hμ
  bound a w hw x hx {L d} hL hd c hc lo hi S R hr t ht := by
    dsimp only
    rw [sec_eq _ _ _ _ _ hL hd]
    let f := downstairs s P a w L d
    have h (i : c.ι) := (siteLoss_le f (hr i)
      (show (c.lo i : C.Cut) ≤ c.hi i from c.le i)).trans
      (add_le_add (loss_le s P a w hw hL hd x hx (c.le i) (hc.lo i) (hc.hi i)
        (fun _ _ => lo _ _ i) (fun _ _ => hi _ _ i) _ _ (ht i)) le_rfl)
    apply (Finset.sum_le_sum (fun i _ => h i)).trans
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, c.telesc (fun U => len (U : C.Cut)),
      c.telesc (fun U => error f S U)]
    rw [show ((⊤ : Set.Iic W.full) : C.Cut) = W.full from rfl,
      show ((⊥ : Set.Iic W.full) : C.Cut) = ⊥ from rfl,
      Cut.len_bot, sub_zero, error_full]
    exact add_le_of_nonpos_right (sub_nonpos.mpr (error_nonneg _ _ _))

end

open C11EC

public theorem initialGauge [CodeFacts] [PathFacts] [CoverFacts]
    [SectionInterval] : Service where
  make g act A b iso m hm s := by
    let : NeZero m := ⟨hm.ne'⟩
    obtain ⟨P⟩ := exists_cover A b m iso
    exact ⟨_,_,spec s P⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Projection
