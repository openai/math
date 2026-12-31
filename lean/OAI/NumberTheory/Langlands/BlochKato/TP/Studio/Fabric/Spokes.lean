module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Put
public import Mathlib.Data.Matrix.Basic

/-!
# Matrix coordinates for fabric operators

Explicit biproduct coordinates. This lets us work interchangeably with a fabric-valued
coefficient system on a free object and a power of the underlying fabric.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H B : Fabric R D} {K L : Set D} {r p : D}

/-- Biproduct coordinates for G as a power of F. -/
structure Spokes (F G : Fabric R D) (ι : Type) [Fintype ι] where
  incl (i : ι) : F.Op G ∅ 0
  proj (i : ι) : G.Op F ∅ 0
  diag (i) : (proj i).putL (incl i) = Op.id F ∅
  cross {i j} (h : i ≠ j) : (proj i).putL (incl j) = 0
  sum : ∑ i, (incl i).putL (proj i) = Op.id G ∅

namespace Spokes

variable {ι : Type} [Fintype ι]
variable (s : F.Spokes G ι)

def inl (K) (i : ι) : F.Op G K 0 :=
  (s.incl i).cut (Set.empty_subset K)

def pr (K) (i : ι) : G.Op F K 0 :=
  (s.proj i).cut (Set.empty_subset K)

theorem pr_inl (K) (i) :
    (s.pr K i).putL (s.inl K i) = Op.id F K := by
  rw [pr, inl, ← Op.cut_putL, s.diag, Op.cut, Op.restrict_id]

theorem pr_inl_of_ne (K) {i j} (h : i ≠ j) :
    (s.pr K i).putL (s.inl K j) = 0 := by
  rw [pr, inl, ← Op.cut_putL, s.cross h, Op.cut, Op.restrict_zero]

theorem sum_inl_pr (K) :
    ∑ i, (s.inl K i).putL (s.pr K i) = Op.id G K := by
  simp only [inl, pr, ← Op.cut_putL]
  unfold Op.cut
  rw [← Op.restrict_sum, s.sum, Op.restrict_id]

theorem restrict_inl (i) (h : G.Covers K L) : (s.inl K i).restrict h = s.inl L i :=
  Op.restrict_restrict _ _ _

theorem restrict_pr (i) (h : F.Covers K L) : (s.pr K i).restrict h = s.pr L i :=
  Op.restrict_restrict _ _ _

def col (f : ι → H.Op F K r) : H.Op G K r :=
  ∑ i, (s.inl K i).putL (f i)

def row (f : ι → F.Op H K r) : G.Op H K r :=
  ∑ i, (f i).putR (s.pr K i)

theorem pr_col (f : ι → H.Op F K r) (i) :
    (s.pr K i).putL (s.col f) = f i := by
  rw [col, Op.putL_sum, Finset.sum_eq_single i]
  · rw [← Op.putL_assoc, pr_inl, Op.id_putL]
  · intro j _ h
    rw [← Op.putL_assoc, pr_inl_of_ne _ _ h.symm, Op.zero_putL]
  · simp

theorem row_inl (f : ι → F.Op H K r) (i) :
    (s.row f).putR (s.inl K i) = f i := by
  rw [row, Op.sum_putR, Finset.sum_eq_single i]
  · rw [Op.putR_assoc, Op.putR_zeroFee (s.pr K i), pr_inl, Op.putR_id]
  · intro j _ h
    rw [Op.putR_assoc, Op.putR_zeroFee (s.pr K j), pr_inl_of_ne _ _ h, Op.putR_zero]
  · simp

theorem col_pr (f : H.Op G K r) :
    s.col (fun i => (s.pr K i).putL f) = f := by
  simp only [col, ← Op.putL_assoc, ← Op.sum_putL, s.sum_inl_pr, Op.id_putL]

theorem row_of_inl (f : G.Op H K r) :
    s.row (fun i => f.putR (s.inl K i)) = f := by
  simp only [row, Op.putR_assoc, Op.putR_zeroFee, ← Op.putR_sum, s.sum_inl_pr, Op.putR_id]

theorem ext_pr {f g : H.Op G K r} (h : ∀ i, (s.pr K i).putL f = (s.pr K i).putL g) :
    f = g :=
  (s.col_pr f).symm.trans ((congrArg _ (funext h)).trans (s.col_pr g))

theorem ext_inl {f g : G.Op H K r} (h : ∀ i, f.putR (s.inl K i) = g.putR (s.inl K i)) :
    f = g :=
  (s.row_of_inl f).symm.trans ((congrArg _ (funext h)).trans (s.row_of_inl g))

theorem comp (g : G.Op B K p) (f : H.Op G K r) :
    g.comp f = ∑ i, (g.putR (s.inl K i)).comp ((s.pr K i).putL f) := by
  simp only [Op.putR_comp, ← Op.comp_sum]
  exact congrArg _ (s.col_pr f).symm

theorem restrict_col (f : ι → H.Op F K r) (h : G.Covers K L) (k : F.Covers K L) :
    (s.col f).restrict h = s.col (fun i => (f i).restrict k) := by
  simp only [col, Op.restrict_sum, Op.restrict_putL _ _ h k, s.restrict_inl]

theorem restrict_row (f : ι → F.Op H K r) (h : H.Covers K L) (k : F.Covers K L) :
    (s.row f).restrict h = s.row (fun i => (f i).restrict h) := by
  simp only [row, Op.restrict_sum, Op.restrict_putR _ _ h k, s.restrict_pr]

variable {κ : Type} [Fintype κ] (t : H.Spokes B κ)

/-- Entries of an operator. -/
def entry (f : B.Op G K r) : Matrix ι κ (H.Op F K r) :=
  Matrix.of fun i j => ((s.pr K i).putL f).putR (t.inl K j)

/-- Operator from entries. -/
def block (m : Matrix ι κ (H.Op F K r)) : B.Op G K r :=
  s.col fun i => t.row (m i)

theorem entry_apply (f : B.Op G K r) (i j) :
    s.entry t f i j = ((s.pr K i).putL f).putR (t.inl K j) := rfl

theorem entry_block (m : Matrix ι κ (H.Op F K r)) :
    s.entry t (s.block t m) = m := by
  apply Matrix.ext
  intro i j
  rw [entry_apply, block, pr_col, row_inl]

theorem block_entry (f : B.Op G K r) :
    s.block t (s.entry t f) = f := by
  apply s.ext_pr
  intro i
  apply t.ext_inl
  intro j
  rw [block, pr_col, row_inl, entry_apply]

theorem ext_entry {f g : B.Op G K r}
    (h : ∀ i j, s.entry t f i j = s.entry t g i j) : f = g := by
  rw [← block_entry s t f, ← block_entry s t g, Matrix.ext h]

theorem entry_zero : s.entry t (0 : B.Op G K r) = 0 := by
  apply Matrix.ext; simp [entry_apply]

theorem entry_add (f g : B.Op G K r) :
    s.entry t (f+g) = s.entry t f + s.entry t g := by
  apply Matrix.ext; simp [entry_apply, Op.putL_add, Op.add_putR]

def equiv (K r) : B.Op G K r ≃+ Matrix ι κ (H.Op F K r) where
  toFun := s.entry t
  invFun := s.block t
  left_inv := s.block_entry t
  right_inv := s.entry_block t
  map_add' := s.entry_add t

@[simp] theorem equiv_apply (f : B.Op G K r) : s.equiv t K r f = s.entry t f := rfl

@[simp] theorem equiv_symm (m : Matrix ι κ (H.Op F K r)) :
    (s.equiv t K r).symm m = s.block t m := rfl

theorem entry_id (i j) [Decidable (i = j)] (K) :
    s.entry s (Op.id G K) i j = if i = j then Op.id F K else 0 := by
  rw [entry_apply, Op.put_assoc, Op.putR_zeroFee, Op.id_putL]
  split_ifs with h
  · subst j; exact s.pr_inl _ _
  · exact s.pr_inl_of_ne _ h

theorem entry_pay (f : B.Op G K r) (h : r ≤ p) (i j) :
    s.entry t (f.pay h) i j = (s.entry t f i j).pay h := by
  rw [entry_apply, Op.putL_pay, Op.pay_putR, entry_apply]

theorem entry_comp {α : Type} [Fintype α] {F' G' : Fabric R D}
    (u : F'.Spokes G' α) (g : B.Op G K p) (f : G'.Op B K r) (i j) :
    s.entry u (g.comp f) i j =
      ∑ k, (s.entry t g i k).comp (t.entry u f k j) := by
  rw [entry_apply, Op.putL_comp, Op.comp_putR, t.comp]
  simp only [entry_apply, Op.put_assoc]

theorem entry_restrict (f : B.Op G K r)
    (h : G.Covers K L) (k : F.Covers K L) (l : B.Covers K L) (i j) :
    s.entry t (f.restrict h) i j = (s.entry t f i j).restrict k := by
  rw [entry_apply, entry_apply, Op.restrict_putR _ _ _ l,
    Op.restrict_putL _ _ _ h, restrict_inl, restrict_pr]

theorem entry_cut (f : B.Op G K r) (h : K ⊆ L) (i j) :
    s.entry t (f.cut h) i j = (s.entry t f i j).cut h :=
  s.entry_restrict t f _ _ (B.covers_subset h) i j

/-! ### Slots -/

theorem pr_inl_diag (K) (i j) [Decidable (i = j)] (d) :
    ((s.pr K i).diag d).comp ((s.inl K j).diag d) =
      if i = j then (F.slot K d).id else 0 := by
  rw [← Op.putL_diag]
  split_ifs with h
  · subst j; rw [pr_inl, Op.id_diag]
  · rw [pr_inl_of_ne _ _ h, Op.zero_diag]

theorem sum_inl_pr_diag (K d) :
    (∑ i, ((s.inl K i).diag d).comp ((s.pr K i).diag d)) = (G.slot K d).id := by
  simp only [← Op.putL_diag, ← Op.sum_diag, sum_inl_pr, Op.id_diag]

open Classical in
private theorem split_bij {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y]
    (P : ι → Y →ₗ[R] X) (I : ι → X →ₗ[R] Y)
    (h : ∀ i j, (P i).comp (I j) = if i = j then LinearMap.id else 0)
    (sum : ∑ i, (I i).comp (P i) = LinearMap.id) :
    Function.Bijective (LinearMap.pi P) := by
  constructor
  · intro x y hxy
    change LinearMap.id (R := R) x = LinearMap.id (R := R) y
    rw [← sum]
    have h' : ∀ i, P i x = P i y := congrFun hxy
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, h']
  · intro x
    refine ⟨∑ i, I i (x i), funext fun j => ?_⟩
    rw [LinearMap.pi_apply, map_sum, Finset.sum_eq_single j]
    · rw [← LinearMap.comp_apply, h, ite_eq_left rfl, LinearMap.id_apply]
    · intro i _ hne
      rw [← LinearMap.comp_apply, h, ite_eq_right hne.symm, LinearMap.zero_apply]
    · simp

def slot (K d) : G.slot K d ⟶d pi (fun _ : ι => F.slot K d) :=
  DC.piLift fun i => (s.pr K i).diag d

theorem slot_f (K d) (x) (i) : (s.slot K d).f x i = ((s.pr K i).diag d).f x := rfl

theorem slot_bij (K d) : Function.Bijective (s.slot K d).f := by
  classical
  apply split_bij (fun i => ((s.pr K i).diag d).f) (fun i => ((s.inl K i).diag d).f)
  · intro i j
    rw [← Hom.comp_f, pr_inl_diag]
    split <;> rfl
  · simp only [← Hom.comp_f, ← Hom.sum_f, sum_inl_pr_diag, id_f]

theorem H_bij (K d n) : Function.Bijective
    (LinearMap.pi fun i => ((s.pr K i).diag d).H n) := by
  classical
  refine split_bij _ (fun i => ((s.inl K i).diag d).H n) (fun i j => ?_) ?_
  · rw [← Hom.comp_H, pr_inl_diag]
    split <;> simp
  · simpa using congrArg (End.hRing (G.slot K d) n) (s.sum_inl_pr_diag K d)

def slotH (K d n) : (G.slot K d).H n ≃ₗ[R] (ι → (F.slot K d).H n) :=
  LinearEquiv.ofBijective _ (s.H_bij K d n)

theorem slotH_apply (K d n) (x) (i) : s.slotH K d n x i = ((s.pr K i).diag d).H n x := rfl

theorem pr_map (f : B.Op G K r) {d e} (k : d+r ≤ e) (i) :
    ((s.pr K i).diag e).comp (f.map k) =
      ∑ j, ((s.entry t f i j).map k).comp ((t.pr K j).diag d) := by
  simp only [← Op.putL_map, ← Op.putR_map, ← Op.sum_map, entry_apply]
  exact congrArg (fun v => v.map k) (t.row_of_inl ((s.pr K i).putL f)).symm

theorem slot_map (f : B.Op G K r) {d e} (k : d+r ≤ e) (x) (i) :
    (s.slot K e).f ((f.map k).f x) i =
      ∑ j, ((s.entry t f i j).map k).f ((t.slot K d).f x j) := by
  simp only [slot_f, ← LinearMap.comp_apply, ← Hom.comp_f,
    ← LinearMap.sum_apply, ← Hom.sum_f, ← s.pr_map t]

private theorem Hsum {X Y : DC R} (f : ι → (X ⟶d Y)) (n) :
    (∑ i, f i).H n = ∑ i, (f i).H n :=
  map_sum (AddMonoidHom.mk' (fun g : X ⟶d Y => g.H n) (fun _ _ => Hom.add_H ..)) f _

theorem slotH_map (f : B.Op G K r) {d e} (k : d+r ≤ e) (n x i) :
    s.slotH K e n ((f.map k).H n x) i =
      ∑ j, ((s.entry t f i j).map k).H n (t.slotH K d n x j) := by
  simp only [slotH_apply, ← LinearMap.comp_apply, ← Hom.comp_H,
    ← LinearMap.sum_apply, ← Hsum, ← s.pr_map t]

/-! ### Identity basis -/

def unit (F : Fabric R D) : F.Spokes F Unit where
  incl _ := Op.id _ _
  proj _ := Op.id _ _
  diag _ := Op.id_putL _
  cross h := (h (Subsingleton.elim ..)).elim
  sum := by simp

theorem unit_pr (K i) : (unit F).pr K i = Op.id F K := Op.restrict_id _

theorem unit_inl (K i) : (unit F).inl K i = Op.id F K := Op.restrict_id _

/-! ### Replication -/
variable (w : H.Spokes B ι)

/-- Replicate an operator on each copy. -/
def repeatOp (f : H.Op F K r) : B.Op G K r :=
  s.col fun i => f.putR (w.pr K i)

theorem pr_repeatOp (f : H.Op F K r) (i) :
    (s.pr K i).putL (s.repeatOp w f) = f.putR (w.pr K i) :=
  s.pr_col _ _

theorem repeatOp_inl (f : H.Op F K r) (i) :
    (s.repeatOp w f).putR (w.inl K i) = (s.inl K i).putL f := by
  rw [repeatOp, col]
  simp only [← Op.put_assoc]
  change (w.row _).putR (w.inl K i) = _
  rw [w.row_inl]

theorem entry_repeatOp (f : H.Op F K r) (i j) [Decidable (i = j)] :
    s.entry w (s.repeatOp w f) i j = if i = j then f else 0 := by
  rw [entry_apply, pr_repeatOp, Op.putR_assoc, Op.putR_zeroFee (w.pr K i)]
  split_ifs with h
  · subst j; rw [pr_inl, Op.putR_id]
  · rw [w.pr_inl_of_ne _ h, Op.putR_zero]

theorem repeatOp_id (K) : s.repeatOp s (Op.id F K) = Op.id G K := by
  apply s.ext_pr
  intro i
  rw [pr_repeatOp, Op.putR_zeroFee, Op.id_putL, ← Op.putR_zeroFee, Op.putR_id]

theorem repeatOp_comp {F' G' : Fabric R D} (u : F'.Spokes G' ι)
    (g : H.Op F K p) (f : F'.Op H K r) :
    s.repeatOp u (g.comp f) = (s.repeatOp w g).comp (w.repeatOp u f) := by
  apply s.ext_pr
  intro i
  rw [pr_repeatOp, Op.putL_comp, pr_repeatOp, Op.putR_comp, pr_repeatOp, Op.comp_putR]

theorem repeatOp_pay (f : H.Op F K r) (h : r ≤ p) :
    s.repeatOp w (f.pay h) = (s.repeatOp w f).pay h := by
  apply s.ext_pr
  intro i
  rw [pr_repeatOp, Op.putL_pay, pr_repeatOp, Op.pay_putR]

theorem repeatOp_cut (f : H.Op F K r) (h : K ⊆ L) :
    s.repeatOp w (f.cut h) = (s.repeatOp w f).cut h := by
  simp only [repeatOp, Op.cut, s.restrict_col _ _ (F.covers_subset h),
    Op.restrict_putR _ _ _ (H.covers_subset h), restrict_pr]

theorem repeatOp_slot (f : H.Op F K r) {d e} (k : d+r ≤ e) (x) (i) :
    (s.slot K e).f (((s.repeatOp w f).map k).f x) i =
      (f.map k).f ((w.slot K d).f x i) := by
  simp only [slot_f, ← LinearMap.comp_apply, ← Hom.comp_f, ← Op.putL_map, ← Op.putR_map,
    pr_repeatOp]

end Spokes

end Studio.Fabric
end OAI.NumberTheory.Langlands.BlochKato.TP
