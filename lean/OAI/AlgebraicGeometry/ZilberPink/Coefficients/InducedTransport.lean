module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SheetPermutation
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.WreathProduct

/-!
# Arithmetic transport in a system induced along a finite étale cover
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace EtaleBasis
open FlagGeneration.CurveDetection.CocycleAction

variable {H J : Hall} {I : Type}
  [Algebra H.A J.A] [Algebra.Etale H.A J.A] [Module.Finite H.A J.A] [Module.Free H.A J.A]
  [DecidableEq I] [Fintype I] (g : EtaleBasis H J I)
local notation "ℛ[" s ", " t "]" => H.Route (H.loc s) (H.loc t)
local notation "𝒯[" s ", " i "; " t ", " j "]" => J.Route (J.loc (g.sheetLift i s)) (J.loc (g.sheetLift j t))

variable {n : Type} [DecidableEq n] [Fintype n] (V : ArithmeticSystem 2 J n)

def band (s t) (r : ℛ[s,t]) (i : I) : GL n ℚ_[2] :=
  V.tr _ _ ((g.lift_exists r (i := i) rfl).choose)

def strand (s t) (e : H.loc s = H.loc t) (i : I) : GL n ℚ :=
  V.shift _ _ (g.sheetLift_dock e i)

variable {s t : H.Mark} {i j : I}

lemma band_via (r : ℛ[s,t]) (q : 𝒯[s,i; t,j]) (h : g.send s i t j q = r) :
    g.band V s t r i = V.tr _ _ q := by
  have e : g.perm s t r i = j := by rw [← h, g.perm_send]
  subst j
  exact congrArg _ (g.injective_send
    ((g.lift_exists r (i := i) rfl).choose_spec.trans h.symm))

lemma strand_eq (e : H.loc s = H.loc t) (d : J.loc (g.sheetLift i s) = J.loc (g.sheetLift j t)) :
    g.strand V s t e i = V.shift _ _ d := by
  have h := g.perm_dock e d
  subst j
  rfl

def tr (s t) (r : ℛ[s,t]) : GL (I × n) ℚ_[2] :=
  wreath (g.perm s t r) (g.band V s t r)

lemma tr_row (r : ℛ[s,t]) (q : 𝒯[s,i; t,j]) (h : g.send s i t j q = r) :
    proj n ℚ_[2] j * (g.tr V s t r).val =
      (V.tr _ _ q).val * proj n ℚ_[2] i := by
  have e : g.perm s t r i = j := by rw [← h, g.perm_send]
  subst j
  rw [tr, wreath_row, g.band_via _ r q h]

lemma tr_trans {u} (r : ℛ[s,t]) (r' : ℛ[t,u]) :
    g.tr V s u (r.trans r') = g.tr V t u r' * g.tr V s t r := by
  refine Units.ext (proj_ext (fun k => ?_))
  obtain ⟨j,e⟩ := (g.perm t u r').surjective k
  obtain ⟨i,d⟩ := (g.perm s t r).surjective j
  obtain ⟨p,h⟩ := g.lift_exists r d
  obtain ⟨q,l⟩ := g.lift_exists r' e
  have m : g.send s i u k (p.trans q) = r.trans r' :=
    (g.f.send_trans _ (g.sheetLift_over j t) _ p q).trans (congrArg₂ _ h l)
  rw [Units.val_mul, ← Matrix.mul_assoc, g.tr_row _ _ q l, Matrix.mul_assoc,
    g.tr_row _ _ p h, ← Matrix.mul_assoc, g.tr_row _ _ _ m, V.tr_trans]
  rfl

def arithmeticSystem : ArithmeticSystem 2 H (I × n) where
  tr := g.tr V
  shift s t e := wreath (g.perm s t (H.dock e)) (g.strand V s t e)
  continuous_tr s t := by
    refine continuous_wreath (g.loc_perm s t) fun i => ?_
    refine g.continuous_via i (fun j => ?_)
    exact (V.continuous_tr (g.sheetLift i s) (g.sheetLift j t)).congr
      (fun q => (g.band_via V _ q rfl).symm)
  tr_trans _ _ _ := g.tr_trans V
  tr_sail s t p := Units.ext (proj_ext (fun i => by
    rw [g.tr_row _ _ _ (g.send_sail i p), V.tr_sail]
    simp))
  tr_dock s t e := by
    rw [map_wreath, tr]
    refine congrArg _ (funext fun i => ?_)
    have h := g.sheetLift_dock e i
    exact (g.band_via V _ (J.dock h) (g.f.send_dock _ _ h)).trans (V.tr_dock _ _ h)

lemma integral (h : V.Integral) : (g.arithmeticSystem V).Integral :=
  fun _ _ _ => whole_wreath _ _ _ fun _ => h ..

lemma bettiIntegral (h : V.BettiIntegral) : (g.arithmeticSystem V).BettiIntegral :=
  fun _ _ _ => whole_wreath _ _ _ fun _ => h ..

lemma shift_row (e : H.loc s = H.loc t) (d : J.loc (g.sheetLift i s) = J.loc (g.sheetLift j t)) :
    proj n ℚ j * ((g.arithmeticSystem V).shift s t e).val = (V.shift _ _ d).val * proj n ℚ i := by
  rw [← g.strand_eq V e d, ← g.perm_dock e d]
  exact wreath_row _ _ _

lemma shift (e : H.loc s = H.loc t) (d : J.loc (g.sheetLift i s) = J.loc (g.sheetLift j t)) (k u v) :
    ((g.arithmeticSystem V).shift s t e).val (j,u) (k,v) =
      if k = i then (V.shift _ _ d).val u v else 0 := by
  have h := g.shift_row V e d
  rw [proj_mul] at h
  exact (congrFun (congrFun h u) (k,v)).trans (mul_proj ..)

/-- Transport to the complex vector spaces. -/
abbrev mc {X : Hall} (V : ArithmeticSystem 2 X n) {s t} (e : X.loc s = X.loc t) :=
  (V.shift s t e).val.map (algebraMap ℚ ℂ)

lemma row (e : H.loc s = H.loc t) (d : J.loc (g.sheetLift i s) = J.loc (g.sheetLift j t)) :
    proj n ℂ j * mc (g.arithmeticSystem V) e = mc V d * proj n ℂ i :=
  map_proj_row _ (g.shift_row V e d)

lemma col (e : H.loc s = H.loc t) (d : J.loc (g.sheetLift i s) = J.loc (g.sheetLift j t)) :
    mc (g.arithmeticSystem V) e * (proj n ℂ i)ᵀ = (proj n ℂ j)ᵀ * mc V d := by
  have h := wreath_col (g.perm s t (H.dock e)) (g.strand V s t e) i
  rw [g.perm_dock e d, g.strand_eq V e d] at h
  have h' := congrArg (·.map (algebraMap ℚ ℂ)) h
  simp only [Matrix.map_mul, transpose_map, proj_map] at h'
  exact h'

end EtaleBasis
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
