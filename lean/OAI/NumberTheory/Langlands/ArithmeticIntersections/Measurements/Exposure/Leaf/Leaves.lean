module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request.Fair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Run

/-!
# Leaf blocks for pattern pricing

A record strip and one test.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {N X D : Type} [Finite X]
variable (G : Game p X D)

structure Leaf where
  t : ℝ
  strip : List Plane
  f : Plane → ℝ≥0∞

namespace Leaf

def Index (s : List Plane) := {v : Plane // v ∈ 0 :: s}

instance (s) : Finite (Index s) := (0 :: s).finite_toSet

def rays (t : ℝ) (v q : Plane) := t*q.im + ⟪v,q⟫

def rayMax (t : ℝ) : List Plane → Plane → ℝ
| [] => fun q => t*q.im
| v :: s => rayMax t s ⊔ rays t v

lemma ray_le (t) (s) (q) : t*q.im ≤ rayMax t s q := by
  induction s with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_left ..)

lemma ray_eq (t) (s) (q) : ∃ v ∈ 0 :: s, rayMax t s q = rays t v q := by
  induction s with
  | nil => exact ⟨0,by simp,by simp [rays,rayMax]⟩
  | cons v s ih =>
    rw [rayMax,Pi.sup_apply]
    rcases le_total (rayMax t s q) (rays t v q) with h|h
    · exact ⟨v,by simp,max_eq_right h⟩
    · obtain ⟨u,hu,e⟩ := ih
      exact ⟨u, by simp at *; tauto,(max_eq_left h).trans e⟩


variable (b : Leaf) (a : Apt N)

/-- Maximum record support. -/
def g := rayMax b.t b.strip

/-- With test. -/
def j := b.g ⊔ fun q => (b.f q).toReal + b.t*q.im

def request : Request p N X Unit (Index b.strip) where
  a := a
  t := b.t
  v := Subtype.val
  r _ := G.r
  f _ := b.f

structure Valid : Prop where
  depth : LowerSemicontinuous b.f
  onShell : (∫⁻ q, b.f q ∂G.μ) < ∞
  offShell : ∀ᵐ q ∂Λ Plane, q ∉ G.shell → b.f q ≤ ENNReal.ofReal (b.g q - b.t*q.im)

lemma support (q) :
    ENNReal.ofReal (b.g q - b.t*q.im) ≤ (request G b a).support q := by
  obtain ⟨v,hv,e⟩ := ray_eq b.t b.strip q
  rw [g,e,rays,add_sub_cancel_left]
  exact le_iSup (fun x : Index b.strip => ENNReal.ofReal ⟪x.val,q⟫) ⟨v,hv⟩

variable {G b}

lemma Valid.fair (h : Valid G b) (hr : G.r.Valid) :
    (request G b a).Fair := by
  refine ⟨⟨⟨⟨0,List.mem_cons_self⟩,rfl⟩,fun _ => hr,fun _ => h.depth⟩,fun _ => ?_⟩
  have l := h.onShell
  rw [Game.μ, ← lintegral_indicator G.measurableSet_shell] at l
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) l
  filter_upwards [h.offShell] with q hq
  by_cases hn : q ∈ G.shell
  · rw [Set.indicator_of_mem hn]
    exact tsub_le_self
  · exact (tsub_eq_zero_of_le ((hq hn).trans (support G b a q))).trans_le zero_le

omit [Finite X] in
lemma Valid.fin (h : Valid G b) : ∀ᵐ q ∂Λ Plane, b.f q < ⊤ := by
  have l := ae_lt_top h.depth.measurable h.onShell.ne
  rw [Game.μ, ae_restrict_iff' G.measurableSet_shell] at l
  filter_upwards [h.offShell,l] with q hq h
  classical
  exact if h' : q ∈ G.shell then h h' else (hq h').trans_lt ENNReal.ofReal_lt_top


variable (G) (c : LocalScene p N)

def chain (t : ℝ) (s : List Plane) : State c.D.data X :=
  ⨆ v : Index s, c.D.record (a.atTime t v.val) id

lemma chain_zero (t) (s) :
    c.D.record (0,t) id ≤ chain (X:=X) a c t s := by
  rw [show (0,t) = a.atTime t 0 by simp [Apt.atTime]]
  exact le_iSup (fun v : Index s => c.D.record (a.atTime t v.val) id) ⟨0,List.mem_cons_self⟩

lemma chain_le (t) (s) (z : State c.D.data X) :
    chain a c t s ≤ z ↔ ∀ v ∈ 0 :: s, c.D.record (a.atTime t v) id ≤ z :=
  iSup_le_iff.trans Subtype.forall

variable [Finite D] [VerticalSystem] [Nontrivial N]

lemma run_chain (t) (s) :
    G.Run c a (chain a c t s) (rayMax t s) (rayMax t s) (rayMax t s) := by
  induction s with
  | nil =>
    have e : chain (X:=X) a c t [] = c.D.record (0,t) id := by
      refine le_antisymm ((chain_le ..).mpr ?_) (chain_zero ..)
      simp [Apt.atTime]
    rw [e]
    exact .center t
  | cons v s ih =>
    let u : Plane := ⟨v.re,t + v.im⟩
    have es : a.site u = a.atTime t v := by simp [Apt.site,Apt.atTime,u]
    have er : rays t v = fun q => ⟪u,q⟫ := by
      funext q
      simp [rays,u]
      ring
    have e : chain (X:=X) a c t (v :: s) = chain a c t s ⊔ c.D.record (a.site u) id := by
      apply eq_of_forall_ge_iff
      intro z
      rw [chain_le,es,sup_le_iff,chain_le,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons]
      tauto
    rw [e,rayMax,er]
    exact ih.record u

variable {G}

theorem Valid.run (h : Valid G b) :
    G.Run c a ((request G b a).exactObs c) b.g b.j b.g := by
  have e : (request G b a).exactObs c = chain a c b.t b.strip ⊔ c.etest a b.t G.r b.f := by
    rw [Request.exactObs]
    exact congrArg (_ ⊔ ·) (show (⨆ _ : Unit, c.etest a b.t G.r b.f) = _ from iSup_const)
  rw [e]
  refine (run_chain G a c b.t b.strip).test b.t (chain_zero ..) (ray_le _ _)
    h.depth (h.fin.mono fun q h => (ENNReal.ofReal_toReal h.ne).symm) ?_ ?_
  · simp only [posPart_eq_self.mpr ENNReal.toReal_nonneg]
    exact integrable_toReal_of_lintegral_ne_top h.depth.measurable.aemeasurable h.onShell.ne
  · filter_upwards [h.offShell] with q hq hn
    exact le_sub_iff_add_le.mp (ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr
      (ray_le b.t b.strip q)) (hq hn))

end Leaf
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
