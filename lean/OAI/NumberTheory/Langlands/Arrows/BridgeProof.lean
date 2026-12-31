module

public import OAI.NumberTheory.Langlands.Arrows.Bridge
import OAI.NumberTheory.Langlands.AF.AFProdSb
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.ArrowSys.GradingBasic
import OAI.NumberTheory.Langlands.ArrowSys.Representation
import OAI.NumberTheory.Langlands.RealizationRank
import OAI.Logic.Langlands.RealizationClosure
import OAI.CategoryTheory.Langlands.DensityClosure
import OAI.NumberTheory.Langlands.DensityLength
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Arrow realization and lifts from positive primitive systems
-/

namespace OAI.NumberTheory.Langlands.Arrows

open scoped Ac

section
variable {C D E : Ac} [Abel D] [Abel E]

/-- A lattice map preserving the arrow relation preserves all images
and preimages. The key is the graph of a map, which is a product after
a shear. -/
theorem natural_of_test (F : AF C D) (G : AF C E)
    (f : ∀ X, Sb (F X) → Sb (G X))
    (bot : ∀ X, f X ⊥ = ⊥)
    (top : ∀ X, f X ⊤ = ⊤)
    (inf : ∀ X u v, f X (u ⊓ v) = f X u ⊓ f X v)
    (sup : ∀ X u v, f X (u ⊔ v) = f X u ⊔ f X v)
    (test : ∀ {X Y} (g : Mor X Y) {u v}, (F.map g).push u ≤ v →
      (G.map g).push (f X u) ≤ f Y v) {X Y} (g : Mor X Y) :
    (∀ u, f Y ((F.map g).push u) = (G.map g).push (f X u)) ∧
    (∀ v, f X ((F.map g).pull v) = (G.map g).pull (f Y v)) := by
  have iso {X Y} (e : IsoA X Y) (u) :
      f _ ((F.map e.hom).push u) = (G.map e.hom).push (f _ u) := by
    refine le_antisymm ?_ (test _ le_rfl)
    have h : (F.map e.inv).push ((F.map e.hom).push u) = u := by
      simp [← Mor.seq_push, ← F.map_seq]
    simpa [← Mor.seq_push, ← G.map_seq] using (G.map e.hom).push_mono (test _ h.le)
  have pair (u : Sb (F X)) (v : Sb (F Y)) :
      f _ (F.prodSb u v) = G.prodSb (f X u) (f Y v) := by
    apply le_antisymm
    · refine le_inf (Mor.push_le_iff.mp (test _ ?_)) (Mor.push_le_iff.mp (test _ ?_)) <;> simp
    · rw [G.prodSb_eq_sup]
      refine sup_le (test _ ?_) (test _ ?_) <;> rw [F.prodSb_eq_sup]
      exacts [le_sup_left, le_sup_right]
  have graph (u) : f _ (F.graphOver (F.map g) u) = G.graphOver (G.map g) (f _ u) := by
    rw [← F.push_shear, iso, pair, bot, G.push_shear]
  constructor
  · intro u
    have h := congrArg (f _) (F.graphOver_sup_prodSb (F.map g) u ⊥)
    rw [sup, graph, pair, pair, top, bot, G.graphOver_sup_prodSb,
      sup_bot_eq, sup_bot_eq, G.prodSb_inj] at h
    exact h.2.symm
  · intro v
    have h := congrArg (f _) (F.graphOver_inf_prodSb (F.map g) ⊤ v)
    rw [inf, graph, pair, top, G.graphOver_inf_prodSb, top_inf_eq, graph, top_inf_eq] at h
    simpa using congrArg (G.map bip.fst).push h.symm

theorem scales_of_dense {F : AF C D} (d : F.SubquotDense) [Measured D] [Measured E]
    {H : AF D E} (e : H.Exact) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ {X} (u : Sb (F X)), (len E).sb (H.sub u) = r * (len D).sb u) :
    H.Scales r := by
  refine ⟨e, fun Y => ?_, hr⟩
  obtain ⟨X, U, i, p, hi, hp⟩ := d Y
  have t := ((len E).precomp e).presentation hi hp
  rw [Length.precomp_sb, Length.precomp_sb, h, h, ← (len D).presentation hi hp,
    mul_add] at t
  exact add_left_cancel t

end

noncomputable def asRankPP {C : Ac} {P : C → Type _} [∀ X, CompleteLattice (P X)]
    [∀ X, Ranked (P X)] [∀ X, CutOK (P X)]
    (A : ArrowSys P) (hb : A.Bounds) (hg : A.Grading (fun _ => rk)) : RankPP C where
  toRawPP := A.rawPP
  sound := A.rawPP_sound (hg.beck fun _ => rk_strictMono) hb
  len := {
    val := fun {X} => (rk : P X → ℝ)
    bot := fun {X} => CutOK.rk_bot (α := P X)
    add := by
      intro X Y f x
      change P X at x
      change rk x = rk (x ⊓ A.restrict ⊤ f ⊥) + rk (A.addImage x f ⊥)
      have e : x ⊓ A.restrict ⊤ f ⊥ = A.restrict x f ⊥ :=
        eq_of_forall_le_iff fun _ => by simp [A.le_restrict]
      rw [e, add_comm]
      simpa [CutOK.rk_bot] using (hg.addImage_restrict x f ⊥).symm
  }
  strict := fun {X} _ _ h => rk_strictMono (α := P X) h

public theorem bridge : Bridge := by
  constructor
  · intro C P _ _ _ A hb hg
    let S := asRankPP A hb hg
    have : S.Complete :=
      ⟨fun X => letI := Ranked.metricSpace (P X); RankMetric.completeSpace (P X)⟩
    obtain ⟨D, _, _, F, R, h⟩ := S.exists_measured_realization
    refine ⟨D, _, _, h.lengthComplete, F, fun X => (R.cutIso X).symm, R.dense, ?_,
      fun X u => (h.len_read u).symm⟩
    intro X Y f u v
    rw [← (R.cutIso Y).symm.le_iff_le, R.cutIso_symm_apply, R.read_push]
    exact show (A.addImage (R.read u) f ⊥ ≤ (R.read v : P Y)) ↔ _ from
      (A.addImage_le ..).trans (and_iff_left bot_le)
  · intro C D E _ _ _ _ F G dense r hr f bot top inf sup scale test
    let m : F.pp.Hom G.pp := {
      app := f _
      app_bot := bot _
      app_top := top _
      app_inf := inf _
      app_sup := sup _
      app_map g := (natural_of_test F G f bot top inf sup test g).1
      app_pre g := (natural_of_test F G f bot top inf sup test g).2
    }
    obtain ⟨H, e, a, t⟩ := dense.exists_extension m
    change ∀ {X} (u), (a.app X).hom.push (H.sub u) = f X u at t
    refine ⟨H, a, scales_of_dense dense e hr ?_, @t⟩
    intro X u
    rw [← scale, ← t, (len E).sb_push_monic (a.app X).hom_monic]

end OAI.NumberTheory.Langlands.Arrows
