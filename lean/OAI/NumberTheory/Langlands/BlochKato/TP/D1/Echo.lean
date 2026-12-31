module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Gauge

/-!
# Naturality of matched readings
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

  {D D' : Day K E} {M : Mallet T L D.scalar} {M' : Mallet T L D'.scalar}
  {J N : Set (Paint K)} {δ : ℝ} {j : ℤ}

lemma shine_run (w) :
    shine M y δ J d j w =
      run T (fun _ => (D.beam y δ J).op _) (add_zero d).le j (M.head J d j w) := rfl

lemma grow_shine (m : M.Aligned) (b : Bits J) {e} (le : d ≤ e) (w) :
    grow T (D.lit y δ) J le j (shine M y δ J d j w) =
      shine M y δ J e j (((L.up J le).H j) w) := by
  rw [shine_run,shine_run,← m.grow b,run_pre,run_post]

lemma Day.cut_beam (sub : J ⊆ N) (r) :
    ((D.beam y δ J).op r).cut sub = (D.beam y δ N).op r := by
  simp only [beam,ascend,lamp,Warp.CoOp.putR_op,Warp.CoOp.cut_op,
    Fabric.Op.cut_putR,Fabric.Op.cut_cut]

lemma inlay_shine (m : M.Aligned) (sub : J ⊆ N) (b : Bits N) (w) :
    inlay T (D.lit y δ) sub d j (shine M y δ J d j w) =
      shine M y δ N d j (((L.res sub d).H j) w) := by
  rw [shine_run,shine_run,inlay_run,m.inlay sub b]
  simp only [Day.cut_beam]

variable {u : D.room T y δ J d j} {v : D'.room T y δ J d j}
variable (m : M.Aligned) (m' : M'.Aligned)
include m m'

lemma Echo.rise (h : Echo M M' u v) (b : Bits J) {e} (le : d ≤ e) :
    Echo M M' (grow T (D.lit y δ) J le j u) (grow T (D'.lit y δ) J le j v) := by
  obtain ⟨w,rfl,rfl⟩ := h
  exact ⟨_,grow_shine m b le w,grow_shine m' b le w⟩

lemma Echo.insert (h : Echo M M' u v) (sub : J ⊆ N) (b : Bits N) :
    Echo M M' (inlay T (D.lit y δ) sub d j u) (inlay T (D'.lit y δ) sub d j v) := by
  obtain ⟨w,rfl,rfl⟩ := h
  exact ⟨_,inlay_shine m sub b w,inlay_shine m' sub b w⟩

lemma Echo.thin (sub : J ⊆ N) (b : Bits N) (l : L.Covers N J)
    (p : ∀ i, (D.lit y δ i).Covers N J)
    (q : ∀ i, (D'.lit y δ i).Covers N J)
    (h : Echo M M' (inlay T (D.lit y δ) sub d j u) (inlay T (D'.lit y δ) sub d j v)) :
    Echo M M' u v := by
  obtain ⟨w,f,g⟩ := h
  have eq : ((L.res sub d).H j) (((l.map d).H j) w) = w := by
    have t : (L.res sub d).comp (l.map d) = DC.id _ := by
      ext
      exact ((l.to d).map_trans (L.to_res sub d) _).trans
        (((l.to d).trans (L.to_res sub d)).map_self _)
    rw [← LinearMap.comp_apply, ← DC.Hom.comp_H,t,DC.id_H]
    rfl
  refine ⟨((l.map d).H j) w,?_,?_⟩
  · have e : LeftInverse (overlap T p d j) (inlay T _ sub d j) := by
      intro; rw [pass_trans,pass_self]
    apply e.injective
    rw [inlay_shine m sub b,eq,f]
  · have e : LeftInverse (overlap T q d j) (inlay T _ sub d j) := by
      intro; rw [pass_trans,pass_self]
    apply e.injective
    rw [inlay_shine m' sub b,eq,g]

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
