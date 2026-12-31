module

public import OAI.NumberTheory.Langlands.DG.Vertical
public import OAI.NumberTheory.Langlands.DG.ReDiag
public import OAI.NumberTheory.Langlands.DG.ShiftH

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Diag

variable {K : Shape} {D : DGCat} (x : Diag K D) (n : ℤ)
    (s : ∀ i, D.Shift (x.ob i) n)

private def shifts : Strict (D.reindex x.ob) D where
  obj i := (s i).obj
  map := (s _).move (s _)
  map_id i := (s i).move_id
  map_comp _ _ := DGCat.Shift.move_comp ..

private theorem extShift {X} {s t : D.Shift X n}
    (e : s.obj = t.obj) (p : s.to_ ≍ t.to_) (q : s.from_ ≍ t.from_) : s = t := by
  cases s
  cases t
  cases e
  cases p
  cases q
  rfl

theorem shift' :
    ∃ l : (K ⤇ D).Shift x n, l.obj.ob = (fun i => (s i).obj) ∧
      ∀ i, l.map (vert D i) = s i := by
  let y := ((shifts x n s).post K).obj (shrink x)
  let a : ∀ i, D.hom (x.ob i) (y.ob i) := fun i => (s i).to_
  let b : ∀ i, D.hom (y.ob i) (x.ob i) := fun i => (s i).from_
  have ha : ∀ i, Deg (-n) (a i) := fun i => (s i).to_deg
  have hb : ∀ i, Deg n (b i) := fun i => (s i).from_deg

  have z : ((K ⤇ D).hom _ _).d (vertex x y a _ ha) = 0 := by
    refine vertex_d_closed _ _ _ (fun i => (s i).d_to) ?_
    intro i j k u hu
    dsimp only [y]
    rw [Strict.post_on]
    change D.comp (s j).to_ _ =
      sign _ • D.comp ((s i).moveLin (s j) (x.on u)) (s i).to_
    rw [DGCat.Shift.moveLin_formula _ _ (x.deg_on hu),map_smul,LinearMap.smul_apply,
      D.assoc,D.assoc,(s i).left_inv,D.comp_id,smul_smul,
      neg_mul,sign_neg,sign_sq,one_smul]
  let l : (K ⤇ D).Shift x n := {
    obj := y
    to_ := vertex x y a _ ha
    from_ := vertex y x b _ hb
    to_deg := deg_vertex ..
    from_deg := deg_vertex ..
    d_to := z
    left_inv := vertex_left_inv _ _ _ _ (fun i => (s i).left_inv)
    right_inv := vertex_left_inv _ _ _ _ (fun i => (s i).right_inv) }
  exact ⟨l,rfl,fun i => extShift _ rfl
    (heq_of_eq (vert_vertex _ _ ha i)) (heq_of_eq (vert_vertex _ _ hb i))⟩

end Diag
end OAI.NumberTheory.Langlands.DG
