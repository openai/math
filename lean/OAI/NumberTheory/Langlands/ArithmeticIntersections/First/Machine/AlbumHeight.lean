module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws
public import OAI.NumberTheory.Langlands.SeriesHeight

/-!
# Height under amplification
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed Filter
open scoped Ac

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {E : Set Nat.Primes}
  {F : GField} {m : o.Axes} {U W : o.Width} {n : ℕ} {p : Nat.Primes}
  {f g : Profile F.G}

namespace Machine
namespace Album

variable {K : GField} {h : F ≤ K} (a : M.Album h)
include a

lemma card_pos : 0 < Nat.card a.I :=
  Nat.pos_of_mul_pos_left (a := F.d) (by rw [a.card]; exact Module.finrank_pos)

lemma r_eq (m : o.Axes) : m.r K = Nat.card a.I * m.r F := by
  simp only [Axes.r, ← a.card]
  push_cast
  ring

lemma height (hf : f.Step) :
    M.h (M.slot K m W (refineSlot h f)) = Nat.card a.I • M.h (M.slot F m W f) := by
  have e : M.d _ (((a.copy m W).map M.gen).up (M.slot F m W f)) =
      Nat.card a.I • M.d _ (M.slot F m W f) :=
    Series.d_up (M.ar 0) (a.copy m W) _
  rw [← a.refine_slot hf, Engine.h, e, Engine.h, EReal.nsmul_eq_mul, EReal.nsmul_eq_mul,
    mul_comm (Nat.card a.I : EReal) (-_), EReal.neg_mul,mul_comm]

omit a in
private lemma cancel {r s : EReal} {k : ℕ} (hk : 0 < k) (e : k • r = k • s) : r = s := by
  rw [EReal.nsmul_eq_mul,EReal.nsmul_eq_mul, ← EReal.coe_natCast] at e
  have d := congrArg (fun y => (↑((k:ℝ)⁻¹) : EReal) * y) e
  simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ (by positivity : (k:ℝ) ≠ 0),
    EReal.coe_one, one_mul] using d

omit a in
lemma step_refine (hf : f.Step) : (refineSlot h f).Step :=
  hf.step.map (fun x g => x (GField.res h g))

lemma affine (hk : M.Affine K) : M.Affine F := by
  intro m U W f hf hu hw
  apply cancel a.card_pos
  rw [smul_add, ← a.height hf, ← a.height hf]
  refine (hk m U W _ (step_refine hf) (by simpa) (by simpa)).trans ?_
  rw [refineSlot_moment,a.r_eq, ← EReal.coe_nsmul,nsmul_eq_mul,mul_assoc,mul_assoc]
  simp only [mul_assoc]

end Album

lemma Slots.affine (s : M.Slots) (h : ∀ n, M.Affine (T.K n)) (F : GField) : M.Affine F := by
  obtain ⟨n,hn⟩ := T.cofinal F
  obtain ⟨a⟩ := s.amp hn
  exact a.affine (h n)

end Machine
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
