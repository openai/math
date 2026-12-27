module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia

/-!
# Arithmetic contact at unramified places
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil} {F : Level}

open Real

lemma multiple (v : FPlace F) (hu : F.Unram v.p) (x : F) (hx : v.abs x ≠ 0)
    (ht : v.abs x < 1) :
    ∃ j : ℕ, 0 < j ∧ -log (v.abs x) = j * logPeriod v.p := by
  have n := v.isCompletionTower_rat.localRam_eq.trans
    ((Level.unram_iff_ramificationIdx v).mp hu)
  obtain ⟨a,ea⟩ := LocalFld.exists_norm_eq _ _ n (algebraMap F v.Completion x)
  let b : ℚ_[v.p.val] := a
  change v.abs x = ‖b‖ at ea
  have pos : 0 < -log (v.abs x) := neg_pos.mpr
    (log_neg ((v.abs.nonneg _).lt_of_ne hx.symm) ht)
  have eb : -log (v.abs x) = b.valuation * logPeriod v.p := by
    rw [ea, Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.mp (ea ▸ hx)), log_zpow,
      Int.cast_neg,neg_mul,neg_neg]
    rfl
  have bp : 0 < b.valuation := by
    exact_mod_cast (pos_of_mul_pos_left (eb ▸ pos) (logPeriod_pos v.p).le)
  have e : (b.valuation.toNat : ℝ) = b.valuation := by exact_mod_cast Int.toNat_of_nonneg bp.le
  exact ⟨b.valuation.toNat, by omega, by rw [eb,e]⟩

variable {g : GQ} {x y : P.Point} {v : AbsPlace}

lemma IsFull.contact_multiple (h : P.IsFull) (hx : P.Based x F) (hy : P.Based y F)
    (hv : ¬ v.IsArch) (hn : P.contact v x y ≠ 0)
    {w : FPlace F} (hw : v.res F = .finite w) (hu : F.Unram w.p) :
    ∃ j : ℕ, 0 < j ∧ P.contact v x y = j * logPeriod w.p := by
  obtain ⟨i,j,e⟩ := (h.chord_formula hv x y).2
  have mem : P.wedge v x y i j ∈ F.toIntermediateField :=
    sub_mem (mul_mem (hx.coord ..) (hy.coord ..)) (mul_mem (hx.coord ..) (hy.coord ..))
  have a := v.abs_res (F := F) ⟨_,mem⟩
  rw [hw] at a
  have eq : w.abs ⟨_,mem⟩ = P.chord v x y := a.trans e
  rw [← neg_log_chord, ← eq] at hn ⊢
  apply multiple w hu
  · intro f; simp [f] at hn
  · refine lt_of_le_of_ne (eq.le.trans (P.chord_le_one ..)) ?_
    intro f; simp [f] at hn


lemma IsFull.chord_lt (h : P.IsFull) (hv : ¬ v.IsArch)
    (d : ∀ i, v.abs (P.coord v y i - P.coord v x i) < 1) :
    P.chord v x y < 1 := by
  obtain ⟨i,j,e⟩ := (h.chord_formula hv x y).2
  rw [← e,wedge,mul_comm (P.coord v x j)]
  refine lt_of_le_of_lt (NA.mul_sub hv (P.abs_coord v hv ..) (P.abs_coord v hv ..)
    (le_max_left ..) (le_max_right ..)) (max_lt ?_ (d j))
  rw [NA.flip]
  exact d i

private def little (v : AbsPlace) (g : GQ) :=
  g • v = v ∧ ∀ z, v.abs z ≤ 1 → v.abs (g z - z) < 1

private lemma little_origin (w : FPlace ℚ) (hg : g ∈ w.inertia) :
    ∃ v, v.base = .finite w ∧ little v g := by
  obtain ⟨hd,hc⟩ := w.mem_inertia_iff.mp hg
  refine ⟨_,(PlaceOver.origin (.finite w)).property,?_,?_⟩
  · rw [← PlaceOver.val_smul]
    rw [(PlaceOver.smul_origin_eq_iff (v:=.finite w)).mpr hd]
  · simp only [AbsPlace.abs_origin]
    exact hc

private lemma little_transport (h : little v g) (b : GQ) :
    little (b⁻¹ • v) (b⁻¹*g*b) := by
  refine ⟨by simp [mul_smul,h.1],fun z hz ↦ ?_⟩
  rw [← AbsPlace.abs_smul_apply b,smul_inv_smul] at hz ⊢
  rw [map_sub,show b ((b⁻¹*g*b) z) = g (b z) from b.apply_symm_apply _]
  exact h.2 _ hz

/-- An inertia move at a prolongation above p gives chord <1 there. -/
lemma Moves.near_inertia (h : P.IsFull) {p : Nat.Primes} (hg : g ∈ (ratPlace p).inertia)
    (b : GQ) (m : P.Moves (b⁻¹*g*b) x y) :
    ∃ v : AbsPlace, v.base = .finite (ratPlace p) ∧ P.chord v x y < 1 := by
  obtain ⟨u,ub,hu⟩ := little_origin _ hg
  let v := b⁻¹ • u
  have little := little_transport hu b
  have vb : v.base = .finite (ratPlace p) := by simp [v,ub]
  have hv : ¬ v.IsArch := by simp [AbsPlace.IsArch,vb]
  have e : (b⁻¹*g*b) • v = v := little.1
  refine ⟨v,vb,h.chord_lt hv (fun i ↦ ?_)⟩
  have r := m.coord v i
  rw [e] at r
  rw [r]
  exact little.2 _ (P.abs_coord v hv ..)


private lemma vecLevel {ι : Type} [Fintype ι] (z : ι → Qbar)
    (hz : ∀ i, z i ∈ F.toIntermediateField) : (Pole.vecGrowth z).AtLevel F := by
  unfold Pole.vecGrowth
  dsimp
  split
  · refine Finset.sup'_induction _ _ (p:=fun p : Pole ↦ p.AtLevel F) (fun _ h _ ↦ Pole.AtLevel.sup h) ?_
    intro i _
    exact Pole.growth_atLevel (F:=F) ⟨_,hz i⟩
  · exact .zero _

lemma Based.depth (hx : P.Based x F) (hy : P.Based y F) :
    (P.depth x y).AtLevel F := by
  rw [Pencil.depth]
  split
  · exact .zero _
  refine Pole.AtLevel.sup ?_ (.zero _)
  refine ((vecLevel _ hx.embeddingVec).add (vecLevel _ hy.embeddingVec)).sub (vecLevel _ ?_)
  intro i
  exact sub_mem (mul_mem (hx.embeddingVec _) (hy.embeddingVec _))
    (mul_mem (hx.embeddingVec _) (hy.embeddingVec _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
