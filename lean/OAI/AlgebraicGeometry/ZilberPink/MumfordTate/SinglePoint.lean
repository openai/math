module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Invariants
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.PolynomialCost
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Sparse

/-!
# Paid singleton context
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ArithmeticOrbits Filter

open IntermediateField

def PointContext {i : FI} (X : AffineSystem i) (s : X.H.Mark) {Z : Hall} (f : Pass Z X.H) :=
  Tune.Spot Z ∧ Complex.I ∈ Z.E ∧ f.lift Z.zero = s

private lemma find_cap {i : FI} {X : AffineSystem i} (g : X.Good)
    {s : X.H.Mark} {d h : ℝ} (p : ReturnEstimates.Load (X.place s) d h) :
    ∃ Z, ∃ f : Pass Z X.H, PointContext X s f ∧
      (Module.finrank ℚ Z.E : ℝ) ≤ d * 2 * Module.finrank ℚ X.H.E := by
  let x := Sum.elim (X.place s) (fun _ : Unit => Complex.I)
  have l : ReturnEstimates.Load x (d*2) (h+1) := p.sumElim (ReturnEstimates.Load.single.mpr ReturnEstimates.Cost.I)
  let E := adjoin ℚ (Set.range x)
  have : Module.Finite ℚ E := Module.finite_of_finrank_pos l.pos
  have left : E ≤ E ⊔ X.H.E := le_sup_left
  have right : X.H.E ≤ E ⊔ X.H.E := le_sup_right
  have loc a : X.H.loc s a ∈ E ⊔ X.H.E := by
    have u : a ∈ Algebra.adjoin X.H.E (Set.range X.coord) := by rw [g.adjoin];trivial
    induction u using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨j,rfl⟩ := h
      exact left (subset_adjoin _ _ ⟨Sum.inl j,rfl⟩)
    | algebraMap r => rw [(X.H.loc s).commutes];exact right r.property
    | add _ _ _ _ a b => rw [_root_.map_add]; exact add_mem a b
    | mul _ _ _ _ a b => rw [_root_.map_mul]; exact mul_mem a b
  obtain ⟨Z,spot,e,f,eq⟩ := cap inferInstance loc
  refine ⟨Z,f,⟨spot,by rw [e]; exact left (subset_adjoin _ _ ⟨Sum.inr (),rfl⟩),eq⟩,?_⟩
  rw [e]
  refine ((Nat.cast_le (α:=ℝ)).mpr (finrank_sup_le E _)).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right l.degree (by positivity)

private lemma depth {i : Type} [Fintype i] {x : i → ℂ} {d h : ℝ} (p : ReturnEstimates.Load x d h) :
    Real.log (2 + ‖x‖) ≤ 2 + d*h := by
  have u := Real.add_one_le_exp 2
  have b := (pi_norm_le_iff_of_nonneg (by positivity)).mpr p.norm_le
  have t := Real.one_le_exp (mul_nonneg p.nonneg p.height_nonneg)
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  nlinarith

lemma perch : ∀ᵂ M, ∀ {X : InternalSystem}, ☆(X.X.Good) → LimitedSize X →
    ∀ {s : Head X} {k}, Huge k → ReturnEstimates.Pays (i:=X.index) (.low k) ☆(X.X.place s) →
    ∃ (Z : ★Hall) (f : ★(Pass Z X.X.H)),
      ☆(PointContext X.X s f) ∧ Subpower k ☆(toll X.X s Z.E) := by
  eventually M =>
  intro X g sz s k hk pay
  have std : ReturnEstimates.StdArity X.index := by
    have := ‡indexWorld
    have := ‡finite_index sz
    exact (Ix.finite_iff _).mp inferInstance
  obtain ⟨d,h,cd,ch,n,-,p⟩ := (‡ReturnEstimates.Pays.load (ReturnEstimates.strongLow hk) std pay).get (ReturnEstimates.strongLow hk)
  change Subpower k d at cd
  change Subpower k h at ch
  let v := ☆(Module.finrank ℚ X.X.H.E)
  have cv := (show Standard v from ‡LimitedSize.finrank sz).limited.subpower hk
  have t := Subpower.ofNat hk 2
  have pd := zero_le_one.trans n
  have w := ((Subpower.one hk).max ((cd.mul t pd hk).mul cv (by positivity) hk)).max
    (ch.max (t.add (cd.mul ch pd hk) hk))
  obtain ⟨Z,f,perch,le⟩ : ∃ (Z : ★Hall) (f : ★(Pass Z X.X.H)),
      ☆(PointContext X.X s f) ∧
        ☆(toll X.X s Z.E) ≤ max (max 1 (d*2*(v : ★ℝ))) (max h (2+d*h)) := by
    transfer +zeta [g,p]
    obtain ⟨Z,f,e,l⟩ := find_cap g p
    exact ⟨_,_,e,max_le_max (max_le_max le_rfl l)
      (max_le_max p.height (depth p))⟩
  exact ⟨_,_,perch,w.of_le le⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
