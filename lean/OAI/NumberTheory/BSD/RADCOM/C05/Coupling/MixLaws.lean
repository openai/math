module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Mix
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-! Combining two kinds: laws. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Mix
open Sheet Sheet.Arr Half

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB]
  {k : Kinds} {pool : Set ℕ} (M : Mix T C k pool)
  {s t u : Finset ℕ} {A B H : HMat ℕ} {p q : Wall ℤ} {x y : T.A}

theorem laws (hs : ↑s ⊆ pool) : (M.W.wall s).Laws (D k s) := by
  have l := M.L.laws hs
  have r := M.R.laws hs
  dsimp only [Half.W] at l r
  constructor
  all_goals dsimp only [W, d, X]
  · intro A p a hp
    have := M.L.on hs a hp; have j := M.R.on hs a hp
    wt
  · intro A p a hp z
    rw [Ob.id_mul]
    exact congrArg₂ _ (l.zero a hp z) (r.zero a hp z)
  · intro A p q a hp hq same
    have lp := M.L.on hs a hp; have rp := M.R.on hs a hp
    have lq := M.L.on hs (a.add_wt hp) hq
    have rq := M.R.on hs (a.add_wt hp) hq
    rwₒ [← comp_mul_comp]
    exact congrArg₂ _ (l.add a hp hq same) (r.add a hp hq same)
  · intro A p q a hp hq
    have lp := M.L.on hs a hp; have rp := M.R.on hs a hp
    have lq := M.L.on hs a hq; have rq := M.R.on hs a hq
    have lp' := M.L.on hs (a.add_wt hq) hp
    have rp' := M.R.on hs (a.add_wt hq) hp
    have lq' := M.L.on hs (a.add_wt hp) hq
    have rq' := M.R.on hs (a.add_wt hp) hq
    rwₒ [← comp_mul_comp, l.comm a hp hq, r.comm a hp hq, comp_mul_comp]


theorem markLaws (hs : ↑s ⊆ pool) :
    (M.W.wall s).MarkLaws (D k s) (k.Allows s) (M.mark s) := by
  have r := M.m_laws hs
  dsimp only [Half.W] at r
  constructor
  all_goals dsimp only [W, mark, X, d]
  · intro A H x a h hx
    have := M.m_on hs a h hx
    rw [M.XL h]
    wt
  · intro A a
    rw [r.one a, Ob.id_mul]
  · intro A H x y a h hx hy
    have := M.m_on hs a h hx
    have u := M.m_on hs a h hy
    rwₒ [r.add a h hx hy, mul_add_arr]

  · intro A H K x y a h j hx hy
    have m := M.m_on hs a h hx
    have m' := M.m_on hs (a.add_mark h) j hy
    rwₒ [M.XL h, ← comp_mul_comp, id_comp, r.mul a h j hx hy]
  · intro A H x p a h hx hp
    have m := M.m_on hs a h hx
    have m' := M.m_on hs (a.add_wt hp) h hx
    have ld := M.L.on hs a hp
    have rd := M.R.on hs a hp
    have rd' := M.R.on hs (a.add_mark h) hp
    rwₒ [M.dL h, ← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id]
    exact congrArg _ (r.comm a h hx hp)

theorem linear [C.Compatible KB] (hs : ↑s ⊆ pool) :
    (M.W.wall s).MarkLinear (D k s) (M.mark s) := by
  intro A a x
  dsimp only [W, X, mark]
  rw [M.m_linear hs a x, Ob.sca_tensor']; rfl

theorem on_mul (hs : ↑s ⊆ pool) (ht : ↑t ⊆ pool) (st : Disjoint s t)
    (a : (D k s).Valid A) (b : (D k t).Valid B) :
    M.mul s t A B :ₒ M.X s A * M.X t B ⟶ M.X (s ∪ t) (A+B) := by
  have l := M.L.on_mul hs ht st a b
  have r := M.R.on_mul hs ht st a b
  unfold X mul; wt


theorem pre_mul (hs : ↑s ⊆ pool) (ht : ↑t ⊆ pool) (st : Disjoint s t)
    (a : (D k s).Valid A) (b : (D k t).Valid B)
    {f g h j : C.Arr} {U V R S : C.Ob}
    (f₀ : f :ₒ U ⟶ M.L.X s A) (g₀ : g :ₒ V ⟶ M.R.X s A)
    (h₀ : h :ₒ R ⟶ M.L.X t B) (j₀ : j :ₒ S ⟶ M.R.X t B) :
    M.mul s t A B ⊚ f * g * (h * j) =
      (M.L.mul s t A B ⊚ f*h) * (M.R.mul s t A B ⊚ g*j) ⊚ U.interchange V R S := by
  have l := M.L.on_mul hs ht st a b
  have r := M.R.on_mul hs ht st a b
  rwₒ [mul, comp_assoc, Ob.interchange_nat_on f₀ g₀ h₀ j₀, ← comp_assoc, ← comp_mul_comp]

theorem post_mul (hs : ↑s ⊆ pool) (ht : ↑t ⊆ pool) (st : Disjoint s t)
    (a : (D k s).Valid A) (b : (D k t).Valid B)
    {f g : C.Arr} (f₀ : f.src = M.L.X (s ∪ t) (A+B)) (g₀ : g.src = M.R.X (s ∪ t) (A+B)) :
    f * g ⊚ M.mul s t A B =
      (f ⊚ M.L.mul s t A B) * (g ⊚ M.R.mul s t A B) ⊚
        (M.L.X s A).interchange (M.R.X s A) (M.L.X t B) (M.R.X t B) := by
  have l := M.L.on_mul hs ht st a b
  have r := M.R.on_mul hs ht st a b
  rwₒ [mul, ← comp_assoc, ← comp_mul_comp]

private theorem un (hs : ↑s ⊆ pool) (ht : ↑t ⊆ pool) : ↑(s ∪ t : Finset ℕ) ⊆ pool := by
  simpa using Set.union_subset hs ht

private theorem id_on {C : Sheet} {U : C.Ob} : U.id :ₒ U ⟶ U := ⟨rfl,rfl⟩

theorem compat :
    M.W.MarkCompat pool (D k) (D k) k.Allows M.W.toTensorWalls := by
  intro s t A B H x hs ht st a b h hx
  dsimp only [TensorWalls.X, W, X, mark]
  have im : (M.L.X s A).id :ₒ M.L.X s A ⟶ M.L.X s (A+H) := by rw [M.XL h]; exact id_on
  have mr := M.m_on (un hs ht) (a.add_union b) (h.mono Finset.subset_union_left) hx
  have ml := M.L.on_mul hs ht st a b
  rw [Ob.id_mul, M.pre_mul hs ht st (a.add_mark h) b im (M.m_on hs a h hx) id_on id_on,
    M.post_mul hs ht st a b _ mr.src,
    M.mulL h, M.m_compat hs ht st a b h hx,
    ← Ob.id_mul, comp_id ml.src, id_comp ml.tgt]
  rfl


theorem assoc (hs : ↑s ⊆ pool) (ht : ↑t ⊆ pool) (hu : ↑u ⊆ pool)
    (st : Disjoint s t) (su : Disjoint s u) (tu : Disjoint t u)
    (a : (D k s).Valid A) (b : (D k t).Valid B) (h : (D k u).Valid H) :
    M.mul (s ∪ t) u (A+B) H ⊚ M.mul s t A B * (M.X u H).id =
      M.mul s (t ∪ u) A (B+H) ⊚ (M.X s A).id * M.mul t u B H := by
  have fl := M.L.on_mul hs ht st a b
  have fr := M.R.on_mul hs ht st a b
  have gl := M.L.on_mul ht hu tu b h
  have gr := M.R.on_mul ht hu tu b h
  have d1 := Finset.disjoint_union_left.mpr ⟨su,tu⟩
  have d2 := Finset.disjoint_union_right.mpr ⟨st,su⟩
  unfold X
  rwₒ [mul.eq_def M s t, comp_mul_id, ← comp_assoc]
  have l := M.pre_mul (un hs ht) hu d1 (a.add_union b) h fl fr id_on id_on
  rw [← Ob.id_mul] at l
  rw [l, comp_assoc, Ob.interchange_three_rows]
  symm
  rwₒ [mul.eq_def M t u, id_mul_comp, ← comp_assoc]
  have r := M.pre_mul hs (un ht hu) d2 a (b.add_union h) id_on id_on gl gr
  rw [← Ob.id_mul] at r
  rw [r, comp_assoc]
  symm
  exact congrArg (· ⊚ _) (congrArg₂ _
    (M.L.action.assoc hs ht hu st su tu a b h)
    (M.R.action.assoc hs ht hu st su tu a b h))


theorem action :
    M.W.toTensorWalls.RightAction pool (D k) (D k) M.W.toTensorWalls where
  on hs ht st a b := M.on_mul hs ht st a b
  iso {s t A B} hs ht st a b := by
    have l : (M.L.mul s t A B).Iso := M.L.action.iso hs ht st a b
    have r : (M.R.mul s t A B).Iso := M.R.action.iso hs ht st a b
    have ol := M.L.on_mul hs ht st a b
    have orr := M.R.on_mul hs ht st a b
    dsimp only [W, mul]
    wt
  mul_unit hs a := by
    have l := M.L.action.mul_unit hs a
    have r := M.R.action.mul_unit hs a
    dsimp only [TensorWalls.X, Half.W] at l r
    dsimp only [TensorWalls.X, W, X, mul]
    rw [l, r, M.L.unit, M.R.unit, Ob.interchange_one_right, mul_one, ← Ob.id_mul, comp_id]; rfl
  assoc hs ht hu st su tu a b h := M.assoc hs ht hu st su tu a b h
  d_left {s t _ _ p} hs ht st a b hp := by
    dsimp only [TensorWalls.X, TensorWalls.d, W, X, d]
    have hp' : (D k (s ∪ t)).Step p := (Kinds.dom_mono k false Finset.subset_union_left).step hp
    have l := M.L.on (un hs ht) (a.add_union b) hp'
    have r := M.R.on (un hs ht) (a.add_union b) hp'
    rw [Ob.id_mul, M.pre_mul hs ht st (a.add_wt hp) b
      (M.L.on hs a hp) (M.R.on hs a hp) id_on id_on,
      M.post_mul hs ht st a b l.src r.src]
    exact congrArg (· ⊚ _) (congrArg₂ _
      (M.L.action.d_left hs ht st a b hp)
      (M.R.action.d_left hs ht st a b hp))

  d_right {s t _ _ p} hs ht st a b hp := by
    dsimp only [TensorWalls.X, TensorWalls.d, W, X, d]
    have hp' : (D k (s ∪ t)).Step p := (Kinds.dom_mono k false Finset.subset_union_right).step hp
    have l := M.L.on (un hs ht) (a.add_union b) hp'
    have r := M.R.on (un hs ht) (a.add_union b) hp'
    rw [Ob.id_mul, M.pre_mul hs ht st a (b.add_wt hp)
      id_on id_on (M.L.on ht b hp) (M.R.on ht b hp),
      M.post_mul hs ht st a b l.src r.src]
    exact congrArg (· ⊚ _) (congrArg₂ _
      (M.L.action.d_right hs ht st a b hp)
      (M.R.action.d_right hs ht st a b hp))

theorem coherent : M.W.toTensorWalls.Coherent pool (D k) where
  toRightAction := M.action
  unit := by
    dsimp only [TensorWalls.X, W, X]
    rw [M.L.unit, M.R.unit, one_mul]
  comm hs ht st a b := by
    dsimp only [TensorWalls.X, W, X, mul]
    have l := M.L.on_mul ht hs st.symm b a
    have r := M.R.on_mul ht hs st.symm b a
    rwₒ [comp_assoc, Ob.interchange_swap_rows, ← comp_assoc, ← comp_mul_comp]
    exact congrArg (· ⊚ _) (congrArg₂ _
      (M.L.coherent.comm hs ht st a b)
      (M.R.coherent.comm hs ht st a b))

end OAI.NumberTheory.BSD.RADCOM.C05.Mix
