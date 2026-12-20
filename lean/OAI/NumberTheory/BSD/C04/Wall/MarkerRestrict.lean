module
public import OAI.NumberTheory.BSD.C04.Wall.Marker
public import OAI.NumberTheory.BSD.C04.Wall.Restrict
public import OAI.NumberTheory.BSD.C05.Mark.Basic

/-! Restrict marker actions using a matrix on marker columns. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MarkerAct
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj MarkAlg

variable {C : Stage} {I J : Type*} [AddCommGroup I] [AddCommGroup J]
variable {X Y : J → C.Obj} {ι κ : Type} [Finite ι] [Finite κ]
variable {M : MarkAlg} {inc : Herm κ ℚ →+ J}

section
variable (m : MarkerAct M inc X) (s : I → J) (inc' : Herm ι ℚ →+ I) (P : Matrix κ ι ℚ)
  (h : ∀ B i, s (i + inc' B) = s i + inc (B.push P))

def restrict (h : ∀ B i, s (i + inc' B) = s i + inc (B.push P)) :
    MarkerAct M inc' (fun i => X (s i)) where
  op a := (m (a.pull P)).restrict s (inc' a.wt)
  deg _ := rfl
  one := by simp [Lbl.one_pull]
  mul a b := by
    rw [Lbl.mul_pull, Lbl.wt_mul, map_add, m.mul, GOp.restrict_mul]
    rw [m.deg]
    exact h b.wt
  add {a b c} hc i j := by
    rw [← hc.1, ← hc.2.1]
    by_cases e : i + inc' a.wt = j
    · rw [GOp.run_restrict _ e, GOp.run_restrict _ e, GOp.run_restrict _ e]
      exact m.add (hc.pull _) _ _
    · rw [GOp.off, GOp.off, GOp.off, add_zero] <;> exact e

theorem restrict_apply (a : M.Lbl ι) :
    m.restrict s inc' P h a = (m (a.pull P)).restrict s (inc' a.wt) := rfl

theorem restrict_range (a : M.Lbl ι) (j) :
    (m.restrict s inc' P h a).range j = (m (a.pull P)).range (s j) :=
  GOp.range_restrict _ (by rw [m.deg]; exact h _) _

theorem restrict_ker (a : M.Lbl ι) (i) :
    (m.restrict s inc' P h a).ker i = (m (a.pull P)).ker (s i) :=
  GOp.ker_restrict _ (by rw [m.deg]; exact h _) _

theorem restrict_run (a : M.Lbl ι) {i j} (e : i + inc' a.wt = j) :
    (m.restrict s inc' P h a).run i j = (m (a.pull P)).run (s i) (s j) :=
  GOp.run_restrict _ e

end

variable {m : MarkerAct M inc X} {s t : I → J} {inc' : Herm ι ℚ →+ I} {P : Matrix κ ι ℚ}

theorem Linear.restrict {K} (hm : m.Linear K) (h : ∀ B i, s (i + inc' B) = s i + inc (B.push P)) :
    (m.restrict s inc' P h).Linear K := by
  intro r i
  rw [restrict_run, Lbl.scalar_pull]
  · exact hm _ _
  · simp

theorem Intertwine.restrict {m' : MarkerAct M inc Y} {f : GOp X Y}
    (hf : m.Intertwine m' f)
    (hs : ∀ B i, s (i + inc' B) = s i + inc (B.push P))
    (ht : ∀ B i, t (i + inc' B) = t i + inc (B.push P))
    {d} (hd : ∀ i, t (i+d) = s i + f.deg) :
    (m.restrict s inc' P hs).Intertwine (m'.restrict t inc' P ht) (f.restrict₂ s t d) := by
  intro a
  rw [restrict_apply, restrict_apply]
  unfold GOp.restrict
  rw [← GOp.restrict₂_comp f _ (by rw [m.deg]; exact hs a.wt), ← GOp.restrict₂_comp _ _ hd,
    hf, add_comm]

theorem Commutes.restrict {ν ν' R R' : Type*}
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    [AddCommMonoid R'] [Preorder R'] [IsOrderedAddMonoid R']
    {w : WallPos ν R →+ J} {w' : WallPos ν' R' →+ I}
    {D : WallAct w X} (hc : m.Commutes D)
    {pull : WallPos ν' R' →+ WallPos ν R}
    (h : ∀ B i, s (i + inc' B) = s i + inc (B.push P))
    (hw : ∀ p i, s (i + w' p) = s i + w (pull p)) :
    (m.restrict s inc' P h).Commutes (D.restrict s w' pull hw) :=
  fun a p => GOp.commute_restrict (hc (a.pull P) (pull p))
    (by rw [m.deg]; exact h _) (by rw [D.deg]; exact hw _)

end OAI.NumberTheory.BSD.MarkerAct
