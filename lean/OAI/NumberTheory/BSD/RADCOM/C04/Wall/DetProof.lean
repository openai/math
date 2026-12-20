module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.Region.Tangent

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob
open HMat

namespace WallRep.DetRay

variable {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
  {s : Finset ℕ} {v : QRow ℕ} {A B E : HMat ℕ} {c : ℝ}

variable (d : D.On s)
include d

theorem row (hv : D.Ray v) : v.RowLE (diagId s).mat := QMat.rowLE_diagId.mpr (d.cols hv)

variable [RegionTheory]

theorem capacity_regular
    (loc : W.IsLocal D ℓ)
    (cost : (diagId s).IsCost E)
    (len : ∀ ⦃A⦄, D.Valid A → ℓ.obj (W.X A) = c * (diagId s).capacity E A) :
    W.Regular D ℓ ∧ ∀ ⦃v⦄, D.Ray v → ¬v.RowLE E.mat → W.Grows D ℓ v := by
  have g {v : QRow ℕ} (hv : D.Ray v) (ne : ¬v.RowLE E.mat) :
      W.Grows D ℓ v := by
    intro A hA
    obtain ⟨a,pr⟩ := cost.capacity_ray A (row d hv) ne
    have p : W.Profile D ℓ A v a (c * (diagId s).capacity (E + v.sq) A) := by
      intro t ht
      rw [len (d.step' hA hv ht), pr, mul_assoc]
    exact p.growsAt d.toClosed loc hA hv
  refine ⟨⟨loc, ?_⟩, fun _ hv => g hv⟩
  intro A v hA hv
  by_cases e : v.RowLE E.mat
  · right
    intro t ht
    rw [len (d.step' hA hv ht), len hA, cost.capacity_ray_const A e]
  · exact Or.inl (g hv e hA)

/-- Also used at shifted widths in strip quotients. -/
theorem det_ray (hv : D.Ray v) (A : HMat ℕ) (c : ℝ) :
    ∃ a, ∀ t : ℝ, c * ((A + t • v.sq).restr s).detP =
      (c * (diagId s).capacity v.sq A) * max (a + t) 0 := by
  obtain ⟨a,g⟩ := (isCost_zero (diagId_nonneg s)).capacity_ray A (row d hv)
    (by simpa using d.ne hv)
  exact ⟨a,fun t => by rw [← relDelta_diagId, ← capacity_zero_cost, g, zero_add, mul_assoc]⟩

theorem profile (h : W.IsDet D ℓ s c) (hv : D.Ray v) (hA : D.Valid A) :
    ∃ a, W.Profile D ℓ A v a (c * (diagId s).capacity v.sq A) :=
  let ⟨a,g⟩ := det_ray d hv A c
  ⟨a,fun t ht => (h.len (d.step' hA hv ht)).trans (g t)⟩

theorem det_translate (loc : W.IsLocal D ℓ)
    (len : ∀ ⦃A⦄, D.Valid A → ℓ.obj (W.X A) = c * ((A-B).restr s).detP) :
    W.Regular D ℓ := by
  refine ⟨loc, ?_⟩
  intro A v hA hv
  obtain ⟨a,g⟩ := det_ray d hv (A-B) c
  have p : W.Profile D ℓ A v a (c * (diagId s).capacity v.sq (A-B)) := by
    intro t ht
    rw [len (d.step' hA hv ht), ← sub_add_eq_add_sub, g]
  exact Or.inl (p.growsAt d.toClosed loc hA hv)

theorem det_regular (loc : W.IsLocal D ℓ)
    (len : ∀ ⦃A⦄, D.Valid A → ℓ.obj (W.X A) = c * (A.restr s).detP) :
    W.Regular D ℓ :=
  det_translate (B := 0) (c := c) d loc (fun _ a => by rw [len a, sub_zero])

omit [RegionTheory] in
theorem span_profile (h : W.IsDet D ℓ s c) (hv : D.Ray v)
    (hA : D.Valid A) (pd : A.PosDefOn s) :
    W.Profile D ℓ A v (A.span s v) (c * (A.restr s).detP / A.span s v) := by
  have pos := pd.span_pos (d.cols hv) (d.ne hv)
  intro t ht
  have e : 1 - -t / A.span s v = (A.span s v)⁻¹ * (A.span s v + t) := by
    rw [mul_add, inv_mul_cancel₀ pos.ne']
    ring
  rw [h.len (d.step' hA hv ht),
    show A + t • v.sq = A - (-t) • v.sq by simp,
    pd.detP_restr_sub, e]
  have mono : Monotone (fun t => (A.span s v)⁻¹ * t) :=
    fun _ _ le => mul_le_mul_of_nonneg_left le (by positivity)
  have hm : (A.span s v)⁻¹ * max (A.span s v + t) 0 = _ := mono.map_max
  rw [mul_zero] at hm
  rw [← hm]
  ring

theorem freeze_length [WallRayTheory] [ℓ.Strict] [Nontrivial J]
    {p : Wall J} {V : WallRep C J} {f : HMat ℕ → C.Arr}
    (h : W.IsDet D ℓ s c)
    (hp : D.Step p) (fz : W.Freeze D p V f) (t : V.Typed D) (hA : D.Valid A) :
    ℓ.obj (V.X A) = c * p.t * (diagId s).capacity p.v.sq A := by
  obtain ⟨a,g⟩ := profile d h hp.ray hA
  rw [fz.len d.toClosed hp h.isLocal h.laws h.cover t hA g]
  ring

omit [RegionTheory] in
theorem cost_sq (hv : D.Ray v) : (diagId s).IsCost v.sq :=
  isCost_sq (diagId_nonneg s) (row d hv)

end WallRep.DetRay
open WallRep.DetRay

theorem wall_det_theory [WallFreezeTheory] [RegionTheory] : WallDetTheory where
  toWallFreezeTheory := inferInstance
  grows h d hv :=
    fun _ a =>
      let ⟨_,g⟩ := profile d h hv a
      g.growsAt d.toClosed h.isLocal a hv
  profile h d := span_profile d h
  freeze_shape h d hp fz t := by
    obtain ⟨r,g⟩ := capacity_regular d (fz.isLocal d.toClosed hp t h.isLocal) (cost_sq d hp.ray)
      (fun _ => freeze_length d h hp fz t)
    exact ⟨r, fun _ hv ne => g hv (fun le => ne (le.trans ⟨_,rfl⟩))⟩

end OAI.NumberTheory.BSD.RADCOM
