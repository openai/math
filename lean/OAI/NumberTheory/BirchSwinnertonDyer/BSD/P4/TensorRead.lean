module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DewPolar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ReadMatrices

/-!
# Tensor formulas in white coordinates

The two-letter laws are `law_polar` and `law_copolar`.
When the background is itself unary,
we have expected joint coordinates.
We use this to verify tensor formulas for columns.
-/

@[expose] public section
noncomputable section

/-!
## Reading spectator jets in joint coordinates
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Leg.Card

lemma Reads.of_nsmul
    {K : Type*} [Field K] [CharZero K] {R : Type*} [CommRing R] [Algebra K R]
    {C : Type*} [Category* C] [Preadditive C] [Linear K C] {X Y A : C}
    {I J : Type*} {p : Deck A X I} {q : Deck A Y J} {σ : R →ₐ[K] End A}
    {n : ℕ} {f : X ⟶ Y} {M : Matrix J I R}
    (h : Reads σ p q (n • f) (n • M)) (hn : n ≠ 0) : Reads σ p q f M := by
  rw [← Nat.cast_smul_eq_nsmul K n f, ← Nat.cast_smul_eq_nsmul K n M] at h
  have nz : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have t := h.smul (n : K)⁻¹
  rwa [inv_smul_smul₀ nz, inv_smul_smul₀ nz] at t

def frameCol {R I : Type*} [Zero R] (J : Type*) [DecidableEq J]
    (M : Matrix I Unit R) : Matrix (I × J) J R :=
  Matrix.of fun i j => if i.2 = j then M i.1 () else 0

end BSD.P4.Leg.Card

namespace BSD.P4.WX
open P2 SharedCat Tray Leg.Card Log Module
open scoped ObjLinear

variable {C : Context} {W : WX C}
variable {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}

namespace Chamber
variable (h : W.Chamber ps x a b τ) (p : Nat.Primes) (V : Primary)
variable (w : Wrd W.I) (u : w.axes ⊆ {x})

/-- Carry an auxiliary word while taking the jet. -/
abbrev withWord (h : W.Chamber ps x a b τ) : W.Rear :=
  .withBg (fun _ => w) (C.model.valid h.toHolster.light W.allows (.const ..))

abbrev whole (u : w.axes ⊆ {x}) :=
  h.berth.deck p .solo (Wrd.ins (.plus V) x b * w) (by simpa using u)

/-- Column in joint white coordinates, by comparing
to probes after clearing a denominator. -/
lemma reads_whole_col (v : V.dR p) :
    Reads (h.action p .solo) (h.berth.deck p .solo w u) (h.whole p V w u)
      ((h.ward.jetRear (h.withWord w) V p).col v)
      (frameCol w.ι (Vapor.col V a b τ b v)) := by
  obtain ⟨n, z, e⟩ := (Vapor.eventually_repCol V a b τ b v).exists
  let m := p.val ^ n
  have t := h.ward.puff h p (h.withWord w) V ((m : ℕ) • v) _ e
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Columns.col_smul, Nat.cast_smul_eq_nsmul] at t
  refine Reads.of_nsmul ?_ (show m ≠ 0 from pow_ne_zero _ p.prop.ne_zero)
  refine Reads.change (h.reads_solo p (w := w) (v := Wrd.ins (.plus V) x b * w)
    (M := (Wrd.ins (.plus V) x b).putVec (some w) (Brume.ofMist p ∘ z)) t
    (fun i n => (probe% W p i n).sense.tints_puff ..)) ?_
  ext ⟨i, j⟩ k : 1
  rw [Matrix.map_apply, WW.putVec_some_apply, Matrix.smul_apply, frameCol, Matrix.of_apply]
  split
  · rw [e, map_nsmul]
    rfl
  · rw [map_zero, smul_zero]

end Chamber
end BSD.P4.WX

/-! ## Two-letter rule -/

namespace BSD.P4.WX.Chamber

open CategoryTheory P2 SharedCat Tray Leg.Card Log Module
open scoped ObjLinear

variable {C : Context} {W : WX C}
variable {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}
variable (h : W.Chamber ps x a b τ) (p : Nat.Primes) (X Y Z : Primary)

abbrev twoCol (u : X.dR p) (v : Y.dR p) :=
  (h.ward.jet Y p).col v ≫
    (h.ward.jetRear (h.withWord (.ins (.plus Y) x b)) X p).col u

abbrev two :=
  h.whole p X (.ins (.plus Y) x b) (by simp)

/-- Thus two-column insertion reads the product matrix. -/
lemma reads_twoCol (u : X.dR p) (v : Y.dR p) :
    Reads (h.action p .solo) (solo _) (h.two p X Y) (h.twoCol p X Y u v)
      (Vapor.colProduct X Y a b τ b u v) := by
  refine ((h.ward.reads_col h p .solo Y v).comp
    (h.reads_whole_col p X (.ins (.plus Y) x b) (by simp) u)).change ?_
  ext ⟨i, j⟩ ⟨⟩ : 1
  simp [frameCol, Matrix.mul_apply, Vapor.colProduct]

lemma law_polar (f : X.obj.tensor Y.obj ⟶ Z.obj)
    (t : W.station.Works .glob 0 (fun _ => WOp.polar X Y Z x b f))
    (u : X.dR p) (v : Y.dR p) (w : Z.dR p)
    (e : Polar.Combines X Y Z p f u v w) :
    h.twoCol p X Y u v ≫
    W.evalG0 (.towerPlus _ p) ps (fun _ => WOp.polar X Y Z x b f) =
      (h.ward.jet Z p).col w := by
  have r := h.reads_dew p _ _ (Brume.dew_polar p X Y Z b f x) t
    (u := by simp) (j := by simp)
  exact ((h.reads_twoCol p X Y u v).comp r).eq (h.ward.reads_col h p .solo Z w)
    (Vapor.col_polar X Y Z le_rfl f e)

lemma law_copolar (f : Z.obj ⟶ X.obj.tensor Y.obj)
    (t : W.station.Works .glob 0 (fun _ => WOp.copolar X Y Z x b f))
    (w : Z.dR p) {ι : Type*} [Fintype ι] (u : ι → X.dR p) (v : ι → Y.dR p)
    (e : Polar.Disperses X Y Z p f w u v) :
    (h.ward.jet Z p).col w ≫
    W.evalG0 (.towerPlus _ p) ps (fun _ => WOp.copolar X Y Z x b f) =
      ∑ i, h.twoCol p X Y (u i) (v i) := by
  have r := h.reads_dew p _ _ (Brume.dew_copolar p X Y Z b f x) t
    (u := by simp) (j := by simp)
  exact ((h.ward.reads_col h p .solo Z w).comp r).eq
    (.sum Finset.univ (fun i => h.reads_twoCol p X Y (u i) (v i)))
    (Vapor.col_copolar X Y Z le_rfl f e)

end BSD.P4.WX.Chamber

end OAI.NumberTheory.BirchSwinnertonDyer
