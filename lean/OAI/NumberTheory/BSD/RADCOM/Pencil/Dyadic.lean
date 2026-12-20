module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Row
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Doubling
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.MapAdd

/-!
# Dyadic fans on zero-intercept rays

Choose sections from one to two-to-the-k times the direction.
These are universal direct-sum inclusions for any Pen zero on this ray.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

set_option maxHeartbeats 60000

variable {T : Tower} {D : HMat ℕ} {k : ℕ}

structure Dyadic (T : Tower) (D : HMat ℕ) (k : ℕ) (f : Fin (2^k) → T.A) : Prop where
  mem (i) : f i ∈ T.H ((2^k:ℚ) • D - D)
  row {C : Sheet} {ℓ : C.LocLen} [ℓ.Strict] {F : Pen T C} {u : HMat ℕ} :
    F.ZeroRay ℓ u D → F.Lex → F.IsLocal ℓ →
    StackRow (F.obj (u+D)) (F.obj (u+(2^k:ℚ) • D))
      (fun i => F.map (u+D) (u+(2^k:ℚ) • D) (f i))

variable [T.Laws] [Steps]

theorem exists_dyadic (hD : D.Step) (k : ℕ) : ∃ f, Dyadic T D k f := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun _ => by simpa using T.one_mem, ?_⟩
    intro C ℓ _ F u hr hf hl
    simp only [pow_zero, one_smul, hf.map_one hr.mem_one]
    exact StackRow.unique (Fin 1) _
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih
    let e : Fin (2^k.succ) ≃ Bool × Fin (2^k) :=
      Fintype.equivOfCardEq (by simp [pow_succ'])
    let d := (2^k:ℚ) • D
    have hd : 0 < (2^k:ℚ) := by positivity
    obtain ⟨s,t,hp⟩ := T.exists_pencil (hD.rat_smul hd.le)
    let g (b : Bool) := cond b s (-t)
    have hg (b) : g b ∈ T.H d := by
      cases b
      · exact neg_mem hp.right
      · exact hp.left
    have e2 : (2^k.succ:ℚ) • D = d + d := by rw [pow_succ',two_mul,add_smul]
    refine ⟨fun i => g (e i).1 * f (e i).2, fun i => ?_, ?_⟩
    · rw [e2,add_sub_assoc]
      exact T.mul_mem (hg _) (hf.mem _)
    · intro C ℓ _ F u hr hL hl
      have hr' : F.ZeroRay ℓ u d := hr.rescale hd
      have hg' : StackRow (F.obj (u+d)) (F.obj (u+d+d))
          (fun b => F.map (u+d) (u+d+d) (g b)) := by
        refine StackRow.pair _ (fun _ => by wt) ?_
        dsimp only [g,cond]
        rw [hL.map_neg hr'.mem_one hr'.mem_two (by simpa using hp.right)]
        exact hr'.row_iso hL hl hp
      rw [e2, ← add_assoc]
      convert (hg'.prod (hf.row hr hL hl)).reindex e using 1
      funext i
      exact (hL.map_comp hr.mem_one hr'.mem_one hr'.mem_two
        (by simpa using hf.mem _) (by simpa using hg _)).symm

end OAI.NumberTheory.BSD.RADCOM.Pen
