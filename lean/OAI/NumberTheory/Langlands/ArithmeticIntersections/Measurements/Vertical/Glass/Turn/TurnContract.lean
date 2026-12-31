module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Turn

/-!
Contraction identity for an endpoint shift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

namespace Turn

variable (u : Turn) (M : Osc p L)

private def old (x y : Ix) : Ix :=
  match u.k with
  | .row => M.rowIx y x
  | .power => M.powerIx y x

private theorem old_eq (h : M.port u.o = u.r) (y x : Ix) :
    u.pane.oldIx y x u.o = u.old M x y u.o := by
  rcases u with ⟨_|_,o,r,n⟩
  all_goals
    change M.port o = r at h
    simp only [Pane.oldIx, pane, keep_apply, old, Osc.rowIx_apply, Osc.powerIx_apply, End.low,h]
    rcases Bool.eq_false_or_eq_true r.rowFirst with e|e <;> simp [e]

private def setIndex (x : Ix) (b : ℕ) := x.erase u.o + Finsupp.single u.o b

private def indices (i j : Ix) (b : ℕ) :=
  match u.k with
  | .row => (u.setIndex i b,j)
  | .power => (i,u.setIndex j b)

private theorem indices_eq (h : M.port u.o = u.r) (y x b : Ix) :
    let y' := u.pane.newY y b
    let x' := u.pane.newX x b
    let w := u.indices (M.rowIx y x) (M.powerIx y x) (b u.o)
    M.rowIx y' x' = w.1 ∧ M.powerIx y' x' = w.2 := by
  suffices ∀ a,
      M.rowIx (u.pane.newY y b) (u.pane.newX x b) a =
        (u.indices (M.rowIx y x) (M.powerIx y x) (b u.o)).1 a ∧
      M.powerIx (u.pane.newY y b) (u.pane.newX x b) a =
        (u.indices (M.rowIx y x) (M.powerIx y x) (b u.o)).2 a from
    ⟨Finsupp.ext fun a ↦ (this a).1,Finsupp.ext fun a ↦ (this a).2⟩
  intro a
  by_cases ha : a = u.o
  · subst a
    rw [Osc.rowIx_apply,Osc.powerIx_apply,h]
    unfold Pane.newY Pane.newX pane indices
    cases u.k <;> cases he : u.r.rowFirst <;>
      simp [End.low,he,setIndex,Osc.rowIx_apply,Osc.powerIx_apply,h]
  have y' : u.pane.newY y b a = y a := by unfold Pane.newY; split <;> simp [pane,ha]
  have x' : u.pane.newX x b a = x a := by unfold Pane.newX; split <;> simp [pane,ha]
  unfold indices
  cases u.k <;>
    simp [setIndex,ha,Osc.rowIx_apply,Osc.powerIx_apply,y',x']

private theorem seat_sum (f : Frame s) (i)
    (a : u.pane.seats f i → QpBar p) (b : ℕ → QpBar p)
    (h : ∀ z, a z = b (u.pane.index f z u.o)) :
    ∑ᶠ z, a z = ∑ k ∈ Finset.range (u.n*f.k i + 1), b k := by
  let := Fintype.ofFinite (u.pane.seats f i)
  have ho : u.o ∈ u.pane.bank := Finset.mem_singleton_self _
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun z _ ↦ (z ⟨u.o,ho⟩).val)
    (fun z _ ↦ Finset.mem_range.mpr (z _).isLt) ?_ ?_ ?_
  · intro x _ y _ e
    funext a
    rw [show a = ⟨u.o,ho⟩ from Subtype.ext (Finset.mem_singleton.mp a.2)]
    exact Fin.ext e
  · exact fun k hk ↦ ⟨fun _ ↦ ⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _,rfl⟩
  · intro z _
    rw [h,Pane.index,Frame.foot_apply,dite_eq_left ho]

variable {Z Z' D : Signal p L} {l : L}

theorem contract (h : M.Valid) (ho : u.o ∉ M.dom) (hz : Z l = Z' l + D l)
    (free : Free u.o (Z' l)) (hd : Free u.o (D l))
    (f : Frame s) (T : Stamp s p N L) (t i) (y x : Ix) (yr xr)
    (le : MvPolynomial.degreeOf u.o (T.tile l t i yr xr) + max (x u.o) (y u.o) ≤ u.n*f.k i) :
    u.pane.contract f (M.insert u.o u.r Z') T (u.patch D) l t () i y x yr xr () () =
      (M.insert u.o u.r Z).extract l y x ((u.k.transStamp u.o D T).tile l t i yr xr) := by
  rw [End.trans_tile]
  let B := M.insert u.o u.r Z'
  have hr : B.port u.o = u.r := Osc.insert_port ho
  trans ∑ b ∈ Finset.range (u.n*f.k i + 1),
    let w := u.indices (B.rowIx y x) (B.powerIx y x) b
    B.ex l w.1 w.2 (T.tile l t i yr xr * u.k.jump (u.old B x y u.o) b (D l))
  · refine u.seat_sum f i _ _ fun z ↦ ?_
    dsimp only [patch,jump]
    obtain ⟨a,c⟩ := u.indices_eq B hr y x (u.pane.index f z)
    rw [Osc.extract_apply,a,c,u.old_eq B hr]
  · have le' : MvPolynomial.degreeOf u.o (T.tile l t i yr xr) +
        B.powerIx y x u.o ≤ u.n*f.k i := by
      rw [Osc.powerIx_apply]; split <;> omega
    symm
    rw [Osc.extract_apply]
    rcases u with ⟨_|_,_,_,_⟩
    · exact ex_row h ho hz free hd _ _ _ _ le'
    · exact ex_power ho hz _ (B.rowIx y x) _ _ ((Nat.le_add_left ..).trans le')

end Turn
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
