module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Filter Topology

universe v u₀


namespace BSD.Log

/-! # The ordinary tameness system of a log ring

On raw projectives, use actual matrices (concrete presentations).
For arbitrary-scale budgets see `Raw.GoodMaps`.

The system allows zero maps with arbitrary shapes via a nonzero-locus
convention. On controlled objects this makes no difference,
`Raw.goodMap_iff`.
-/

variable {R : Type v} [Ring R] {P : Plot R}
  {I : Type} {b : Budget I} {u : I → ℝ} {X Y : I → Raw R} {f : ∀ i, X i ⟶ Y i}

namespace Raw

abbrev GoodObjs (P : Plot R) (b : Budget I) (X : I → Raw R) :=
  P.Good b (m:=fun i => (X i).shape) (n:=fun i => (X i).shape) (fun i => (X i).proj)

abbrev GoodMaps (P : Plot R) (b : Budget I) {X Y : I → Raw R} (f : ∀ i, X i ⟶ Y i) :=
  P.Good b (m:=fun i => (Y i).shape) (n:=fun i => (X i).shape) (fun i => (f i).matrix)

/-- Good matrices on the nonzero locus. The reindexing formulation
avoids carrying explicit restrictions. -/
structure OnSupport (P : Plot R) (u : I → ℝ) {X Y : I → Raw R} (f : ∀ i, X i ⟶ Y i) : Prop where
  good {J : Type} (r : J → I) (hr : ∀ j, f (r j) ≠ 0) :
    GoodMaps P (.basic fun j : J => u (r j)) (fun j => f (r j))

/-- Ordinary tameness on raw objects, using actual matrices. -/
def tameSys (P : Plot R) : TameSys (Raw R) where
  GoodObj u := GoodObjs P (.basic u)
  GoodMap u := OnSupport P u

theorem onSupport (h : (tameSys P).GoodMap u f) : OnSupport P u f := h

end Raw

namespace Plot.Good

theorem patch {m n : I → Shape} {x : CMat R m n} (p : I → Prop)
    (h : P.Good (m:=fun i : {i//p i} => m i) (n:=fun i => n i)
      (b.comp Subtype.val) (fun i => x i))
    (h' : P.Good (m:=fun i : {i//¬p i} => m i) (n:=fun i => n i)
      (b.comp Subtype.val) (fun i => x i)) :
    P.Good b x :=
  cover (fun b : Bool => if b then {i | p i} else {i | ¬p i})
    (fun i => (em (p i)).elim (fun hi => ⟨true,hi⟩) (fun hi => ⟨false,hi⟩))
    (by rintro (_|_); exact h'; exact h)

private theorem empty' [IsEmpty I] {m n : I → Shape} {x : CMat R m n} :
    P.Good b x :=
  cover (fun e : Empty => e.elim) (fun i => isEmptyElim i) (fun e => e.elim)

end Plot.Good

namespace Raw

section Chain

variable {n : ℕ}

private def consEqv (α : Fin (n+1) → Type) :
    α fstV × (∀ j, α (tgt j)) ≃ (∀ j, α j) where
  toFun p := consV p.1 p.2
  invFun t := (t fstV, fun j => t (tgt j))
  left_inv _ := rfl
  right_inv t := consV_eta t

variable {Z : Fin (n+1) → Raw R}

private abbrev coord (Z : Fin (n+1) → Raw R) :=
  ∀ j, (Z (tgt j)).shape

private abbrev vertex (a : (Z fstV).shape) (v : coord Z) :=
  consV (X:=fun j => (Z j).shape) a v

private def term (g : ∀ j, Z (src j) ⟶ Z (tgt j)) (b : (Z lastV).shape)
    (a : (Z fstV).shape) (v : coord Z) : R :=
  if vertex (Z:=Z) a v lastV = b then
    (List.ofFn (fun j => (g j.rev).matrix (v j.rev) (vertex (Z:=Z) a v (src j.rev)))).prod
  else 0

private theorem rev_prod (x : Fin (n+1) → R) :
    (List.ofFn (fun i => x i.rev)).prod =
      (List.ofFn (fun i => x (tgt i.rev))).prod * x fstV := by
  rw [List.ofFn_succ']
  simp [Fin.rev_castSucc, tgt_eq]

private theorem term_cons {Z : Fin (n+2) → Raw R}
    (g : ∀ j, Z (src j) ⟶ Z (tgt j))
    (b : (Z lastV).shape) (a : (Z fstV).shape)
    (c : (Z (tgt fstV)).shape) (v : coord (fun j => Z (tgt j))) :
    term g b a ((consEqv _) (c,v)) =
      term (Z:=fun j => Z (tgt j)) (fun j => g (tgt j)) b c v * (g fstV).matrix c a := by
  unfold term
  rw [rev_prod (fun j => (g j).matrix ((consEqv (fun j => (Z (tgt j)).shape)) (c,v) j)
    (vertex (Z:=Z) a ((consEqv _) (c,v)) (src j))), ite_mul, zero_mul]
  rfl

private theorem expand (g : ∀ j, Z (src j) ⟶ Z (tgt j))
    (b : (Z lastV).shape) (a : (Z fstV).shape) (hn : 0 < n) :
    (chain g).matrix b a = ∑ v, term g b a v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [← Equiv.sum_comp (consEqv _), Fintype.sum_prod_type]
    simp only [term_cons, ← Finset.sum_mul]
    rw [chain_cons]
    cases n with
    | zero =>
      rw [chain_nil, Category.comp_id]
      have nil (Z : Fin (0+1) → Raw R) (g : ∀ j, Z (src j) ⟶ Z (tgt j))
          (b : (Z lastV).shape) (a : (Z fstV).shape) :
          ∑ v, term g b a v = if a = b then (1 : R) else 0 := by
        rw [Fintype.sum_unique, term, List.ofFn_zero, List.prod_nil]
        rfl
      specialize nil (fun j => Z (tgt j)) (fun j => g (tgt j)) b
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
      · erw [nil, _root_.ite_eq_left rfl, one_mul]
      intro c _ hc
      erw [nil, _root_.ite_eq_right hc, zero_mul]
    | succ n =>
      rw [Proj.Hom.matrix_comp, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [ih _ _ _ (by omega)]

end Chain

/-- Joint tameness of polynomial matrix chains, including varying
intermediate shapes, by coordinate path expansion. -/
theorem goodMaps_chain {n : I → ℕ} {Z : ∀ i, Fin (n i + 1) → Raw R}
    {g : ∀ i j, Z i (src j) ⟶ Z i (tgt j)} (hn : Poly b.v fun i => n i)
    (hpos : ∀ i, 0 < n i)
    (h : GoodMaps P (b.comp (Sigma.fst (β:=fun i => Fin (n i)))) (fun p => g p.1 p.2)) :
    GoodMaps P b (fun i => chain (X:=Z i) (g i)) := by
  let s (i) : Fin (n i) := ⟨n i - 1,by have := hpos i; omega⟩
  have row : b.Fits (fun i => (Z i lastV).shape) := by
    have eq (i) : lastV = tgt (s i) := Fin.ext (by simp only [s]; have := hpos i; omega)
    simp only [show (fun i => (Z i lastV).shape) = (fun i => (Z i (tgt (s i))).shape) from
      funext fun i => by rw [eq i]]
    exact h.row.comp (fun i => ⟨i,s i⟩)
  apply Plot.Good.test row (h.col.comp (fun i => ⟨i,⟨0,hpos i⟩⟩))
  intro J r y x
  have card : ScaledModerate b.v b.T (fun i => Fintype.card (coord (Z i))) := by
    simp only [coord, Fintype.card_pi, Nat.cast_prod]
    exact ScaledModerate.prod _ (by simpa only [Fintype.card_fin]) h.row
  refine (P.sum (b:=b.comp r) (fun j => term (g (r j)) (y j) (x j)) (card.comp r) ?_).congr
    (fun j => (expand (g (r j)) (y j) (x j) (hpos _)).symm)
  let K := Σ j, coord (Z (r j))
  let s' (v : K) := r v.1
  unfold term
  refine Plot.Tame.ite _ ?_ Plot.Tame.zero
  apply P.prod _ (hn.comp s')
  exact h.entry_reindex (fun p : Σ v, Fin (n (s' v)) => ⟨s' p.1,p.2.rev⟩)
    .rfl (fun p => p.1.2 p.2.rev)
    (fun p => vertex (Z:=Z (s' p.1)) (x _) p.1.2 (src p.2.rev))

theorem goodObj_iff :
    (tameSys P).GoodObj u X ↔ GoodObjs P (.basic u) X := Iff.rfl

theorem goodMap (h : GoodMaps P (.basic u) f) : (tameSys P).GoodMap u f :=
  ⟨fun r _ => h.comp r⟩

theorem goodMap_of_fits
    (hX : (Budget.basic u).Fits (fun i => (X i).shape))
    (hY : (Budget.basic u).Fits (fun i => (Y i).shape))
    (h : (tameSys P).GoodMap u f) :
    GoodMaps P (.basic u) f := by
  refine Plot.Good.patch (fun i => f i ≠ 0) ((onSupport h).good Subtype.val Subtype.property) ?_
  refine (Plot.Good.zero (hY.comp Subtype.val) (hX.comp Subtype.val)).congr (fun i => ?_)
  rw [not_ne_iff.mp i.property]
  rfl

theorem goodMap_iff (hX : (tameSys P).GoodObj u X) (hY : (tameSys P).GoodObj u Y) :
    (tameSys P).GoodMap u f ↔ GoodMaps P (.basic u) f :=
  ⟨goodMap_of_fits (goodObj_iff.mp hX).row (goodObj_iff.mp hY).row, goodMap⟩

private theorem reindex (h : (tameSys P).GoodMap u f) {J} (r : J → I) :
    (tameSys P).GoodMap (fun j => u (r j)) (fun j => f (r j)) :=
  ⟨fun s => (onSupport h).good (fun k => r (s k))⟩

private theorem entry_sum {V W : Raw R} {K : Type} (g : K → (V ⟶ W)) (y) (x) (s : Finset K) :
    (∑ j ∈ s, g j).matrix y x = ∑ j ∈ s, (g j).matrix y x := by
  classical
  induction s using Finset.induction_on <;> simp_all

private theorem sum {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, J i → (X i ⟶ Y i)} (hc : Moderate u fun i => Fintype.card (J i))
    (h : (tameSys P).GoodMap (fun p : Σ i, J i => u p.1) (fun p => g p.1 p.2)) :
    (tameSys P).GoodMap u (fun i => ∑ j, g i j) := by
  constructor
  intro K r hr
  have hex (k) : ∃ j, g (r k) j ≠ 0 := by
    by_contra! e; exact hr k (Finset.sum_eq_zero fun j _ => e j)
  choose j hj using hex
  have h₀ := (onSupport h).good (fun k => ⟨r k,j k⟩) hj
  apply Plot.Good.test h₀.row h₀.col
  intro L s y x
  simp only [entry_sum]
  apply P.sum _ ((hc.comp (fun l => r (s l))).scaled _)
  let K' := Σ l, J (r (s l))
  let t (p : K') := s p.1
  let e (p : K') : Sigma J := ⟨r (t p),p.2⟩
  exact (goodMap_of_fits (h₀.col.comp t) (h₀.row.comp t) (reindex h e)).entry
    (fun p => y p.1) (fun p => x p.1)

private theorem add_piece {g : ∀ i, X i ⟶ Y i} (h : GoodMaps P (.basic u) f)
    (k : (tameSys P).GoodMap u g) :
    GoodMaps P (.basic u) (fun i => f i + g i) :=
  h.add (goodMap_of_fits h.col h.row k)

instance (P : Plot R) : (tameSys P).Law where
  obj_reindex h := (goodObj_iff.mp h).comp
  obj_mono h hu := (goodObj_iff.mp h).mono (.of_same_scale hu rfl)
  obj_empty := Plot.Good.empty'
  obj_glue p h h' := Plot.Good.patch p h h'
  reindex h r := reindex h r
  mono h hu := ⟨fun r hr => ((onSupport h).good r hr).mono (.of_same_scale (hu.comp r) rfl)⟩
  glue p h h' := by
    constructor
    intro K r hr
    apply Plot.Good.patch (fun k => p (r k))
    · exact (onSupport h).good (fun k : {k//p (r k)} => ⟨r k,k.2⟩) (fun k => hr k)
    · exact (onSupport h').good (fun k : {k//¬ p (r k)} => ⟨r k,k.2⟩) (fun k => hr k)
  zero {_ _ _ _} := by
    constructor
    intro K r hr
    let : IsEmpty K := ⟨fun k => hr k rfl⟩
    exact Plot.Good.empty'
  id h := goodMap h
  neg h := ⟨fun r hr => ((onSupport h).good r (fun k => neg_ne_zero.mp (hr k))).neg⟩
  comp h h' := by
    constructor
    intro K r hr
    exact ((onSupport h').good r (fun k e => hr k (by rw [e, Limits.comp_zero]))).mul
      ((onSupport h).good r (fun k e => hr k (by rw [e, Limits.zero_comp])))
  sum := sum
  add {I u X Y f g} h h' := by
    constructor
    intro K r hr
    apply Plot.Good.patch (fun k => f (r k) ≠ 0)
    · let s (k : {k//f (r k) ≠ 0}) := r k
      exact add_piece ((onSupport h).good s Subtype.property) (reindex h' s)
    · let s (k : {k//¬f (r k) ≠ 0}) := r k
      have eq (k) : f (s k) + g (s k) = g (s k) := by
        rw [show f (s k) = 0 from not_ne_iff.mp k.2, zero_add]
      apply ((onSupport h').good s (fun k => (eq k) ▸ hr k)).congr
      exact fun k => congrArg Proj.Hom.matrix (eq k).symm
  chain_pos {I u n Z g} hn hpos h := by
    constructor
    intro K r hr
    apply goodMaps_chain (hn.comp r) (fun k => hpos (r k))
    exact (onSupport h).good (fun p : Σ k, Fin (n (r k)) => ⟨r p.1,p.2⟩)
      (fun p e => hr p.1 (chain_zero _ p.2 e))

end Raw
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
