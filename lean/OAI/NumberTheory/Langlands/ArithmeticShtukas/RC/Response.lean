module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Probe
public import OAI.NumberTheory.Langlands.ActionA.Measured
import OAI.NumberTheory.Langlands.ActionA.Orbit
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.LawObservations

/-! # Scaling responses -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open Law

variable {κ : Type}

namespace Reply

theorem ext {u v : Reply κ} (h : u.src = v.src) (k : u.tgt = v.tgt)
    (r : ∀ t, u.rank t = v.rank t) : u = v := by
  cases u; cases v
  exact congr (congr (congrArg Reply.mk h) k) (funext r)

def scale (u : Reply κ) (s : ℝ) : Reply κ :=
  ⟨s * u.src,s * u.tgt, fun t => s * u.rank t⟩

theorem cancel (u : Reply κ) {s : ℝ} (hs : s ≠ 0) :
    (u.scale s⁻¹).scale s = u := by
  refine ext ?_ ?_ (fun _ => ?_) <;> simp [scale,hs]

theorem Close.refl (u : Reply κ) {ε : ℝ} (h : 0 < ε) : u.Close u ε := by simp [Close,h]

theorem Close.scale {u v : Reply κ} {ε s : ℝ} (hs : 0 < s) (h : u.Close v (ε/s)) :
    (u.scale s).Close (v.scale s) ε := by
  have k {x y : ℝ} (h : |x - y| < ε/s) : |s*x - s*y| < ε := by
    rw [← mul_sub, abs_mul, abs_of_pos hs]
    exact (lt_div_iff₀' hs).mp h
  exact ⟨k h.1, k h.2.1, fun t => k (h.2.2 t)⟩

end Reply

namespace Arena

open CategoryTheory.Langlands

variable {N I L K H : Ac.{0}} [Tensor N] [Tensor I] [Tensor L]
  [Tensor K] [Abel K] [Measured K] [Abel H] [Measured H]
  {i : TFun N I} {l : TFun N L} (k : Arena i l K) {ι : Type} [Fintype ι]
  (q : κ → Probe i l ι)
  {S : ActionA H K}

theorem response_scale (h : S.IsMeasured) (p : Fmt H ι) (u : K) :
    k.response q S.toBiAF (p.map (S.right u)) =
      (k.response q S.toBiAF p).scale (len K u) := by
  have s := h.right_scales u
  refine Reply.ext (s.len_mul _) (s.len_mul _) (fun t => ?_)
  let e : BiAI (S.pre (S.right u) (AF.id K)) (S.post (S.right u)) :=
    ⟨fun x => S.swap x u,fun f g => S.swap_nat f (aid u) g⟩
  apply Eq.trans _ (s.rk_mul _)
  rw [Fmt.map_pair]
  exact (len _).respectsSplit.sq _ _ (Fmt.pair_biAI e p ((q t).fmt k))

theorem rank_zero (h : S.IsMeasured) {p : Fmt H ι} (hx : len H p.src = 0)
    (t : κ) : (k.response q S.toBiAF p).rank t = 0 := by
  apply le_antisymm _ ((len _).rk_nonneg _)
  apply ((len _).rk_le_src _).trans
  rw [h.len_mul,hx,zero_mul]

variable [TensorMeasured K] [AllLengths K] {k q}

theorem Feasible.scale {v} (h : k.Feasible q v) {s} (hs : 0 < s) :
    k.Feasible q (v.scale s) := by
  obtain ⟨u,hu⟩ := AllLengths.exists_len (C := K) s hs.le
  intro ε hε
  obtain ⟨p,hp⟩ := h _ (div_pos hε hs)
  refine ⟨p.map ((ActionA.regular K).right u),?_⟩
  erw [response_scale _ _ (ActionA.regular_isMeasured K),hu]
  exact hp.scale hs

/-- Remove normalization restriction. -/
theorem denormalize (h : S.IsMeasured)
    (hv : ∀ (X : H), len _ X = 1 → ∀ x,
      k.Feasible q (k.response q S.toBiAF ⟨X,X,x⟩))
    (X : H) (x) :
    k.Feasible q (k.response q S.toBiAF ⟨X,X,x⟩) := by
  rcases ((len _).nonneg X).eq_or_lt with hx|hx
  · let p : Fmt K ι := ⟨0,0,fun _ => 0⟩
    have h0 : len _ p.src = 0 := Length.zero _
    have e : k.response q (tensorBi K) p = k.response q S.toBiAF ⟨X,X,x⟩ :=
      Reply.ext (h0.trans hx) (h0.trans hx) fun t =>
        (rank_zero k q (ActionA.regular_isMeasured K) h0 t).trans (rank_zero k q h hx.symm t).symm
    exact fun _ hε => ⟨p,e.symm ▸ Reply.Close.refl _ hε⟩
  · obtain ⟨u,hu⟩ := AllLengths.exists_len (C := K) _ (inv_pos_of_pos hx).le
    rw [← Reply.cancel (k.response ..) hx.ne']
    apply Feasible.scale _ hx
    rw [← hu, ← response_scale _ _ h]
    exact hv (S X u) (by rw [h.len_mul,hu,mul_inv_cancel₀ hx.ne']) _

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
