
module
public import OAI.NumberTheory.RankCircuits.Aero.Convoy

/-! # Interpolation with arbitrary asset context

A static asset needn't itself have been produced by a motion rule. Its
presence doesn't obstruct the convexity inequality. This includes
assets on infinitely many sites (not even assumed layout with finite
support). We can restrict the context independently at each letter of a
sector trial.
-/

public section
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.ScoreSector OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

lemma sector_le_of_finite_pull (p : Price W v) {L : Layout S X}
    {w} (hw : L.IsScore w) (f : X → K) (z : EReal)
    (h : ∀ (Y : Type) [Finite Y] (M : Layout S Y) (g : Y → X),
       M.Local L g → p.sector M (w ∘ g) (f ∘ g) ≤ z) :
    p.sector L w f ≤ z := by
  refine p.sector_le (fun t ht a ha => ?_)
  let g (i : t.I) := fun b => t.word b i
  have hup : p.sector t.M (t.score w) (t.read f) ≤ t.len • z := by
    let diag (b : t.A) (_ : t.I) := b
    calc
      _ ≤ p.sector (Layout.pi fun _ : t.I => t.M)
          (fun x => ∑ i, w (g i (x i))) (tpi (fun i => f ∘ g i)) :=
        p.sector_pull_le _ _ (f:=diag) (fun _ _ _ e _ => e)
      _ = ∑ i, p.sector t.M (w ∘ g i) (f ∘ g i) :=
        p.sector_tpi (fun i => hw.pull (t.loc i)) _
      _ ≤ ∑ _i : t.I, z := Finset.sum_le_sum fun i _ => h _ _ _ (t.loc i)
      _ = _ := by simp [Trial.len]
  have const : t.score w = fun _ => t.score w a := funext fun b => ht b a
  have ne : t.read f ≠ 0 := fun e => ha (congrFun e a)
  rw [const, p.sector_const_score _ _ ne, EReal.nsmul_eq_mul, ← EReal.coe_natCast] at hup
  rw [Trial.payoff, div_eq_inv_mul, EReal.coe_mul]
  simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ t.cast_len_pos.ne',
    EReal.coe_one, one_mul] using mul_le_mul_of_nonneg_left hup
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr t.cast_len_pos.le))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price


namespace OAI.NumberTheory.RankCircuits.Aero
open Bose

variable {p : Price W v} {A : Type} [CommRing A] [Algebra K A]

lemma charge_le_of_finite (L : A →ₗ[K] K) (x r : Asset (sectorMarket p) A) (z : EReal)
    (h : ∀ D : Device S A, Finite D.X → mint _ D ≤ r → charge L (mint _ D + x) ≤ z) :
    charge L (r + x) ≤ z := by
  obtain ⟨D,rfl⟩ := mint_surj _ r
  obtain ⟨H,rfl⟩ := mint_surj _ x
  rw [← mint_prod, charge_mint]
  refine p.sector_le_of_finite_pull (D.prod H).isScore _ _ (fun Y _ M g hg => ?_)
  let f : Y → D.X := fun y => (g y).1
  have hf : M.Local D.loc f := fun s _ _ e => (hg s e).1
  let E : Device S A := ⟨Y,M,D.w ∘ f,D.isScore.pull hf,D.val ∘ f⟩
  have hb : mint (sectorMarket p) E ≤ mint _ D := by
    refine asset_le fun R => ?_
    rw [run_mint, run_mint]
    exact p.sector_le_of_pull (f := fun y => (y.1, f y.2))
      (fun s _ _ e => ⟨e.1,hf s e.2⟩) (fun _ => rfl) (fun _ => rfl)
  have ht := h E (show Finite Y from inferInstance) hb
  rw [← mint_prod, charge_mint] at ht
  apply le_trans _ ht
  exact p.sector_le_of_pull (f := fun y => (y, (g y).2))
    (fun s _ _ e => ⟨e,(hg s e).2⟩) (fun _ => rfl) (fun _ => rfl)

variable {T : Type} {t : ℝ}

lemma convoy_stationary (w : Window p t T) (D : Device S A)
    (h : D.loc.supp.Finite) :
    Convoy w (mint _ D) (mint _ D) (mint _ D) 0 := by
  let f (s : S) : Lane w := ⟨s,s,w.inc s,w.paths_refl s⟩
  let g : Truck w A := {
    X := D.X
    lay := D.loc.map f
    few := by rw [Layout.supp_map]; exact h.image _
    val := D.val
    l := D.w
    r := D.w
    m := D.w
    ls := D.isScore.map _
    rs := D.isScore.map _
    ms := D.isScore.map _
    bound := fun _ => by rw [← add_mul, sub_add_cancel, one_mul]
  }
  refine ⟨g,D,h,?_,?_,rfl,?_⟩
  · apply congrArg
    refine dev_congr ?_
    rw [show g.lay = D.loc.map f from rfl, ← Layout.map_comp]
    exact D.loc.map_id.symm
  · apply congrArg
    refine dev_congr ?_
    rw [show g.lay = D.loc.map f from rfl, ← Layout.map_comp]
    exact D.loc.map_id.symm
  · rw [map_zero, add_zero]
    refine le_of_eq (congrArg _ (dev_congr ?_))
    exact Layout.map_comp D.loc f Lane.mid

variable {w : Window p t T} {c : ℝ}

lemma Convoy.charge_context {x y z : Asset (sectorMarket p) A}
    (h : Convoy w x y z c) (L : A →ₗ[K] K) (r) :
    charge L (r+z) ≤ ↑(1-t)*charge L (r+x) + t*charge L (r+y) + c := by
  refine charge_le_of_finite _ _ _ _ (fun D _ hd => ?_)
  have g := ((convoy_stationary w D (Layout.finite_supp _)).add h).charge_le L
  rw [zero_add] at g
  refine g.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
  · exact mul_le_mul_of_nonneg_left ((charge L).monotone (add_le_add_left hd _))
      (EReal.coe_nonneg.mpr (sub_nonneg.mpr w.frac.2))
  · exact mul_le_mul_of_nonneg_left ((charge L).monotone (add_le_add_left hd _))
      (EReal.coe_nonneg.mpr w.frac.1)

variable {α : Type} [Finite α] {x y z : Ledger (sectorMarket p) α}

lemma Convoy.cost_context (h : Convoy w x y z c) (r) :
    cost (r+z) ≤ ↑(1-t)*cost (r+x) + t*cost (r+y) + c :=
  h.charge_context ..

lemma Convoy.context (h : Convoy w x y z c) (r)
    {a b : ℝ} (ha : cost (r+x) ≤ a) (hb : cost (r+y) ≤ b) :
    cost (r+z) ≤ ↑((1-t)*a+t*b+c) := by
  apply (h.cost_context r).trans
  rw [EReal.coe_add,EReal.coe_add,EReal.coe_mul,EReal.coe_mul]
  gcongr
  · exact EReal.coe_nonneg.mpr (sub_nonneg.mpr w.frac.2)
  · exact EReal.coe_nonneg.mpr w.frac.1
