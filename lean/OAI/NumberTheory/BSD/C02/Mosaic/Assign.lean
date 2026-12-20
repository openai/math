module

public import OAI.NumberTheory.BSD.C02.Mosaic.Cover

/-!
# Linear realizations of shapes

Interpret a shape as the vector space of tuples from given vector spaces
per atom; incidence projections restrict tuples with an inverse move.
This semantics will let us handle array decompositions across grades
by ordinary subspace calculus (membership) instead of diagram chasing.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open Atom Shape

structure Assign (F : Frame) where
  V : Atom F → Type 1
  [add (a) : AddCommGroup (V a)]
  [modQ (a) : Module ℚ (V a)]
  mv {a b} : Move a b → V a ≃ₗ[ℚ] V b
  mv_id (a) : mv (Move.refl a) = LinearEquiv.refl _ _
  mv_trans {a b c} (u : Move a b) (v : Move b c) :
    mv (u.trans v) = (mv u).trans (mv v)

namespace Assign
attribute [instance] add modQ

variable {F : Frame} (A : Assign F) {x y z : Shape F} {a b c : Atom F}


attribute [simp] mv_id

@[simp] theorem mv_symm (u : Move a b) : A.mv u.symm = (A.mv u).symm := by
  ext t
  apply (A.mv u).injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply, ← A.mv_trans]
  simp

abbrev Space (x : Shape F) := ∀ i : x.I, A.V (x i)

open Classical in
def run : Hom x y →ₗ[ℚ] A.Space x →ₗ[ℚ] A.Space y :=
  Finsupp.linearCombination _ fun g =>
    (LinearMap.single ℚ (fun i => A.V (y i)) g.dst).comp
      ((A.mv g.move).toLinearMap.comp (LinearMap.proj g.src))

open Classical in
theorem run_elementary (i : x.I) (j : y.I) (u : Move (x i) (y j)) (t : A.Space x) :
    A.run (elementary i j u) t = Pi.single j (A.mv u (t i)) := by
  simp [run, elementary]

theorem run_seq (f : Hom x y) (g : Hom y z) (t : A.Space x) :
    A.run (seq f g) t = A.run g (A.run f t) := by
  classical
  induction f using hom_induction <;> try simp [*]
  rename_i i j u
  induction g using hom_induction <;> try simp [*]
  rename_i j' k v
  by_cases h : j = j'
  · subst j'; simp [run_elementary, mv_trans]
  · simp [h, run_elementary]

theorem run_recv (f : y.I → x.I) (u : ∀ i, Move (x (f i)) (y i)) (t : A.Space x) (i) :
    A.run (recv f u) t i = A.mv (u i) (t (f i)) := by
  classical
  rw [recv, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [run_elementary]
  · intro j _ h
    rw [run_elementary, Pi.single_eq_of_ne (Ne.symm h)]
  · simp

@[simp] theorem run_id (t : A.Space x) : A.run (identity x) t = t := by
  change A.run (recv (fun i => i) (fun i => Move.refl (x i))) t = t
  ext
  rw [run_recv, mv_id]
  rfl

theorem run_pr (e : Inc x y) (t : A.Space y) (i) :
    A.run e.pr t i = (A.mv (e.mv i)).symm (t (e.idx i)) := by
  rw [Inc.pr, run_recv, mv_symm]

@[simp] theorem run_hom_pr (e : Inc x y) (t : A.Space x) :
    A.run e.pr (A.run e.hom t) = t := by rw [← run_seq, Inc.hom_pr, run_id]

theorem run_pr_hom {e : Inc x y} (h : e.Onto) (t : A.Space y) :
    A.run e.hom (A.run e.pr t) = t := by rw [← run_seq, e.pr_hom h, run_id]

theorem run_hom (e : Inc x y) (t : A.Space x) (i) :
    A.run e.hom t (e.idx i) = A.mv (e.mv i) (t i) := by
  apply (A.mv (e.mv i)).symm.injective
  rw [← run_pr, run_hom_pr, LinearEquiv.symm_apply_apply]

theorem run_hom_miss (e : Inc x y) (t : A.Space x) (j : y.I) (h : ∀ i, j ≠ e.idx i) :
    A.run e.hom t j = 0 := by
  classical
  rw [Inc.hom, send, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [run_elementary, Pi.single_eq_of_ne (h i)]

variable {ι : Type} [Fintype ι] {a b : ι → Shape F}
variable {d : ∀ i, Inc (a i) x} {e : ∀ i, Inc (b i) y}

theorem run_diagonal_pr (he : Cover e) (f : ∀ i, Hom (a i) (b i)) (t : A.Space x) (i) :
    A.run (e i).pr (A.run (diagonal d e f) t) = A.run (f i) (A.run (d i).pr t) := by
  rw [← run_seq, he.diagonal_pr, run_seq]

def split (hd : Cover d) : A.Space x ≃ₗ[ℚ] (∀ i, A.Space (a i)) where
  toFun t i := A.run (d i).pr t
  map_add' x y := by funext i; exact map_add (A.run (d i).pr) _ _
  map_smul' r x := by funext i; exact map_smul (A.run (d i).pr) _ _
  invFun s := ∑ i, A.run (d i).hom (s i)
  left_inv t := by
    have h := A.run_id t
    rw [← hd.total, map_sum, LinearMap.sum_apply] at h
    simpa only [run_seq] using h
  right_inv s := by
    funext i
    dsimp only
    rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ h
      rw [← run_seq, hd.disjoint _ _ h]
      simp
    · simp

@[simp] theorem run_pr_split_symm (hd : Cover d) (s : ∀ i, A.Space (a i)) (i) :
    A.run (d i).pr ((A.split hd).symm s) = s i :=
  congrFun ((A.split hd).apply_symm_apply s) i

theorem space_ext (hd : Cover d) {t s : A.Space x}
    (h : ∀ i, A.run (d i).pr t = A.run (d i).pr s) : t = s :=
  (A.split hd).injective (funext h)

abbrev Sub (x : Shape F) := Submodule ℚ (A.Space x)

/-- Direct sum of subspaces across a partition. -/
def blocks (hd : Cover d) (U : ∀ i, A.Sub (a i)) : A.Sub x :=
  (Submodule.pi Set.univ U).comap (A.split hd).toLinearMap

theorem mem_blocks (hd : Cover d) (U : ∀ i, A.Sub (a i)) (t) :
    t ∈ A.blocks hd U ↔ ∀ i, A.run (d i).pr t ∈ U i :=
  ⟨fun h i => h i (Set.mem_univ _), fun h i _ => h i⟩

theorem mem_blocks_inc (hd : Cover d) (U : ∀ i, A.Sub (a i)) (i) (t) :
    A.run (d i).hom t ∈ A.blocks hd U ↔ t ∈ U i := by
  rw [mem_blocks]
  refine ⟨fun h => by simpa using h i, fun h j => ?_⟩
  by_cases hij : i = j
  · subst j; simpa
  · rw [← run_seq, hd.disjoint _ _ hij]
    simp

@[simp] theorem blocks_le (hd : Cover d) (U V : ∀ i, A.Sub (a i)) :
    A.blocks hd U ≤ A.blocks hd V ↔ U ≤ V := by
  constructor
  · intro h i t ht
    exact (A.mem_blocks_inc hd V i t).mp (h ((A.mem_blocks_inc hd U i t).mpr ht))
  · intro h t ht
    exact (A.mem_blocks ..).mpr fun i => h i ((A.mem_blocks ..).mp ht i)

@[simp] theorem blocks_eq (hd : Cover d) (U V : ∀ i, A.Sub (a i)) :
    A.blocks hd U = A.blocks hd V ↔ U = V := by
  rw [le_antisymm_iff, blocks_le, blocks_le, ← le_antisymm_iff]

@[simp] theorem blocks_bot (hd : Cover d) : A.blocks hd (fun _ => ⊥) = ⊥ := by
  rw [← le_bot_iff]
  intro t ht
  rw [A.mem_blocks] at ht
  rw [Submodule.mem_bot]
  apply A.space_ext hd
  simpa using ht

@[simp] theorem blocks_top (hd : Cover d) : A.blocks hd (fun _ => ⊤) = ⊤ := by
  ext t
  simp [mem_blocks]

theorem blocks_inf (hd : Cover d) (U V : ∀ i, A.Sub (a i)) :
    A.blocks hd (fun i => U i ⊓ V i) = A.blocks hd U ⊓ A.blocks hd V := by
  ext t
  simp [mem_blocks, forall_and]

theorem blocks_sup (hd : Cover d) (U V : ∀ i, A.Sub (a i)) :
    A.blocks hd (fun i => U i ⊔ V i) = A.blocks hd U ⊔ A.blocks hd V := by
  refine le_antisymm ?_ (sup_le
    ((A.blocks_le ..).mpr fun _ => le_sup_left)
    ((A.blocks_le ..).mpr fun _ => le_sup_right))
  intro t ht
  choose s hs v hv h using (fun i => Submodule.mem_sup.mp ((A.mem_blocks ..).mp ht i))
  rw [Submodule.mem_sup]
  refine ⟨(A.split hd).symm s,?_,(A.split hd).symm v,?_,?_⟩
  · simpa [mem_blocks] using hs
  · simpa [mem_blocks] using hv
  · apply A.space_ext hd
    simpa using h

theorem blocks_diagonal (hd : Cover d) (he : Cover e) (f : ∀ i, Hom (a i) (b i))
    (U : ∀ i, A.Sub (a i)) :
    (A.blocks hd U).map (A.run (diagonal d e f)) =
      A.blocks he (fun i => (U i).map (A.run (f i))) := by
  ext t
  rw [mem_blocks]
  constructor
  · rintro ⟨s,hs,rfl⟩ i
    rw [A.run_diagonal_pr he]
    exact ⟨_,(A.mem_blocks ..).mp hs i,rfl⟩
  · intro h
    choose s hs h using h
    refine ⟨(A.split hd).symm s,by simpa [mem_blocks] using hs,?_⟩
    apply A.space_ext he
    simpa [A.run_diagonal_pr he]

/-! ## Pairs -/

open Shape.Inc

def fst : A.Space (x.sum y) →ₗ[ℚ] A.Space x := A.run (inl x y).pr
def snd : A.Space (x.sum y) →ₗ[ℚ] A.Space y := A.run (inr x y).pr

def pair (s : A.Space x) (t : A.Space y) : A.Space (x.sum y) :=
  A.run (inl x y).hom s + A.run (inr x y).hom t

@[simp] theorem fst_pair (s : A.Space x) (t : A.Space y) : A.fst (A.pair s t) = s := by
  rw [pair, fst, map_add, run_hom_pr, ← run_seq,
    disjoint _ _ (fun i j h => by cases h)]
  simp

@[simp] theorem snd_pair (s : A.Space x) (t : A.Space y) : A.snd (A.pair s t) = t := by
  rw [pair, snd, map_add, run_hom_pr, ← run_seq,
    disjoint _ _ (fun i j h => by cases h)]
  simp

@[simp] theorem pair_proj (w : A.Space (x.sum y)) : A.pair (A.fst w) (A.snd w) = w := by
  rw [pair, fst, snd, ← run_seq, ← run_seq, ← LinearMap.add_apply,
    ← map_add, total, run_id]

theorem pair_ext {s t : A.Space (x.sum y)} (l : A.fst s = A.fst t) (r : A.snd s = A.snd t) :
    s = t := by rw [← A.pair_proj s, l, r, pair_proj]

def prod (U : A.Sub x) (V : A.Sub y) : A.Sub (x.sum y) :=
  U.comap A.fst ⊓ V.comap A.snd

theorem mem_prod (U : A.Sub x) (V : A.Sub y) (w) :
    w ∈ A.prod U V ↔ A.fst w ∈ U ∧ A.snd w ∈ V := Iff.rfl

@[simp] theorem pair_mem_prod (U : A.Sub x) (V : A.Sub y) (s t) :
    A.pair s t ∈ A.prod U V ↔ s ∈ U ∧ t ∈ V := by simp [mem_prod]

@[simp] theorem prod_le (U U' : A.Sub x) (V V' : A.Sub y) :
    A.prod U V ≤ A.prod U' V' ↔ U ≤ U' ∧ V ≤ V' := by
  constructor
  · intro h
    constructor
    · intro s hs
      have hh : A.pair s (0:A.Space y) ∈ A.prod U' V' := h (by simpa)
      simpa using hh
    · intro t ht
      have hh : A.pair (0:A.Space x) t ∈ A.prod U' V' := h (by simpa)
      simpa using hh
  · rintro ⟨l,r⟩ _ ⟨a,b⟩
    exact ⟨l a,r b⟩

end Assign
end OAI.NumberTheory.BSD.C02.Mosaic
