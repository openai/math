module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Clearance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Log BSD.Bound

open Depth

/-- Impose denominator clearance through budgets in addition to L. -/
def chill {R : Type*} [Ring R] (L : Plot R) (S : Subring R) : Plot R where
  Tame b x := L.Tame b x ∧ Clearance b.v (fun i d ↦ d • x i ∈ S)
  bit h := ⟨L.bit h, .const Nat.one_pos (by intro i; rcases h i with h|h <;> simp [h])⟩
  sub hx hy := ⟨L.sub hx.1 hy.1, hx.2.mul hy.2 fun i d d' h k ↦ by
    rw [Pi.sub_apply, smul_sub]
    exact S.sub_mem (by rw [mul_comm, mul_smul]; exact S.nsmul_mem h _)
      (by rw [mul_smul]; exact S.nsmul_mem k _)⟩
  mul hx hy := ⟨L.mul hx.1 hy.1, hx.2.mul hy.2 fun i d d' h k ↦ by
    rw [Pi.mul_apply, mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
    exact S.mul_mem h k⟩
  reindex r h hx := ⟨L.reindex r h hx.1, (hx.2.reindex r).mono h.rel⟩
  sum x hn hx := ⟨L.sum x hn hx.1, by
    refine (Clearance.sigma (b := fun i j d ↦ d • x i j ∈ S) hx.2).imp fun i d _ h ↦ ?_
    rw [Finset.smul_sum]; exact S.sum_mem fun j _ ↦ h j⟩
  prod x hn hx := ⟨L.prod x hn hx.1, by
    refine (Clearance.sigma (b := fun i j d ↦ d • x i j ∈ S) hx.2).power hn ?_
    rintro i d _ ⟨k, rfl⟩ h
    rw [mul_comm, mul_smul]
    exact S.nsmul_mem (LocalDenom.scaled_prod h) _⟩

namespace P4.Rect
variable (C : Context)

/-- Price for strong tameness, expressed as a Plot on AQ. We use
through-basic-budget clearance; in fact through the relative size v.
Strong prices are consumed only at basic budgets. -/
def cold : Plot C.R.W.AQ :=
  (chill C.R.W.plot C.R.W.integral).comap C.R.W.aqΛ

variable {I : Type} {b : Budget I} {m n : I → Log.Shape}

theorem cold_tame_iff {x : I → C.R.W.AQ} :
    (cold C).Tame b x ↔ C.R.W.plot.Tame b (fun i ↦ C.R.W.aqΛ (x i)) ∧
      Clearance b.v (fun i d ↦ d • C.R.W.aqΛ (x i) ∈ C.R.W.integral) := Iff.rfl

theorem cold_good_iff {x : CMat C.R.W.AQ m n} :
    (cold C).Good b x ↔ C.R.W.plot.Good b (fun i ↦ (x i).map C.R.W.aqΛ) ∧
      Clearance b.v (fun i d ↦ ∀ r s, d • C.R.W.aqΛ (x i r s) ∈ C.R.W.integral) := by
  constructor
  · intro h
    refine ⟨⟨h.row,h.col,h.tame.1⟩, ?_⟩
    obtain ⟨p,hp⟩ := h.tame.2
    refine ⟨p,fun t ht ↦ ?_⟩
    obtain ⟨d,hd,hc,h⟩ := hp t ht
    exact ⟨d,hd,hc,fun i hi r s ↦ h ⟨i,r,s⟩ hi⟩
  · rintro ⟨h,k⟩
    refine ⟨h.row,h.col,h.tame, ?_⟩
    exact (k.reindex Sigma.fst).imp fun ⟨_,r,s⟩ _ _ q ↦ q r s


theorem cold_tame_aAQ_iff {x : I → C.R.A} :
    (cold C).Tame b (fun i ↦ C.R.W.aAQ (x i)) ↔ C.R.plot.Tame b x := by
  refine ⟨fun h ↦ h.1,fun h ↦ ⟨h, ?_⟩⟩
  exact .const Nat.one_pos fun _ ↦ by rw [one_smul]; exact C.R.W.aAQ_mem _

@[instance_reducible] def aCold : PlotHom C.R.plot (cold C) :=
  .of C.R.W.aAQ (cold_tame_aAQ_iff C).mpr

theorem cold_good_aAQ_iff {x : CMat C.R.A m n} :
    (cold C).Good b (fun i ↦ (x i).map C.R.W.aAQ) ↔ C.R.plot.Good b x :=
  ⟨fun h ↦ ⟨h.row,h.col,h.tame.1⟩, (aCold C).map_good⟩


/-- Thaw cold prices to the more usual rational Plot prices. -/
@[instance_reducible] def thaw : PlotHom (cold C) C.R.W.plotAQ := by
  apply PlotHom.relax
  intro I b x h
  apply C.R.W.plotAQ_tame_of_plot h.1
  obtain ⟨p,hp⟩ := h.2
  intro t
  obtain ⟨d,hd,_,hc⟩ := hp _ (abs_nonneg t)
  refine ⟨d,hd,fun i hi ↦ ?_⟩
  rw [C.R.W.mem_iAQ, map_nsmul]
  exact hc i (by linarith [b.v_le_u i, le_abs_self t])

theorem cold_tame_of_bounded {x : I → C.R.W.AQ}
    (h : C.R.W.plotAQ.Tame b x) (t : ℝ) (hb : ∀ i, b.u i ≤ t) :
    (cold C).Tame b x := by
  obtain ⟨d,hd,hc⟩ := h.2 t
  have hc' (i) : d • C.R.W.aqΛ (x i) ∈ C.R.W.integral := by
    rw [← map_nsmul]
    exact hc i (hb i)
  refine ⟨(C.R.W.plot_tame_iff).mpr ⟨h.1, .of_nsmul hd (.of_integral fun i ↦ ?_)⟩,
    .const hd hc'⟩
  have hi := hc' i
  rw [C.R.W.mem_integral, map_nsmul] at hi
  exact hi


theorem cold_good_of_bounded {x : CMat C.R.W.AQ m n}
    (h : C.R.W.plotAQ.Good b x) (t : ℝ) (hb : ∀ i, b.u i ≤ t) :
    (cold C).Good b x :=
  ⟨h.row,h.col,cold_tame_of_bounded C h.tame t (fun i ↦ hb i.1)⟩

/-- Pay through any basic parameter if Plot price available at zero. -/
theorem cold_good_of_zero {x : CMat C.R.W.AQ m n}
    (u : I → ℝ) (h : C.R.W.plotAQ.Good (.basic 0) x) :
    (cold C).Good (.basic u) x :=
  (cold_good_of_bounded C h 1 (by simp [Budget.basic_u])).mono
    (.of_same_scale (.const ..) rfl)

theorem cold_tame_const (u : I → ℝ) (x : C.R.W.AQ) :
    (cold C).Tame (.basic u) (fun _ ↦ x) := by
  refine ⟨C.R.W.plot_tame_const .., ?_⟩
  obtain ⟨d,hd,h⟩ := C.R.W.clears_iAQ x
  exact .const hd (fun _ ↦ by rw [← map_nsmul]; exact h)

theorem cold_good_const (u : I → ℝ) {a b : Log.Shape} (x : Matrix a b C.R.W.AQ) :
    (cold C).Good (.basic u) (m := fun _ ↦ a) (n := fun _ ↦ b) (fun _ ↦ x) := by
  refine ⟨.const ..,.const ..,?_⟩
  refine Plot.Tame.cover (fun p : a × b ↦ {i | i.2 = p}) (fun i ↦ ⟨_,rfl⟩) fun p ↦ ?_
  exact (cold_tame_const C _ (x p.1 p.2)).congr fun i ↦ by rw [i.property]


end P4.Rect
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
