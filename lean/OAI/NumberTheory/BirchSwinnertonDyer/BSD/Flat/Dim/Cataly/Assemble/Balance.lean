module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble.Join
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BN.Bitonic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop
import Mathlib.Data.Prod.Lex

/-!
### Balancing; stage-value comparison

Given the per-block path records, choose the layout (a permutation
arranging old blocks into cells) by sorting on mass, so every cell is
close to average; an easy sorting network rearranges the records.

We then compare old stage to the expansion given such a layout:
* `Layout.target`: target splice recovers original value on each active path;
* `Layout.through`: numerical expansion after clipping;
* `Layout.approximate`: after price discards.

`Layout.nextVal` is the expression we'll encode by the new planner.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble

noncomputable section

/-! ### Routing certificate for a sorting network -/

section

open BN
variable {I Ω α : Type} [View α] {t w : ℕ}
variable (x : Ω → I → ℕ × α)

def key (ω : Ω) (i : I) := (x ω i).1

lemma comparator (ht : ∀ ω i, (x ω i).1 < 2^t)
    (hw : Thin w α) (s : Stage I) (i : I) :
    Reads (64*(t+1) + 3*(t+w)) x (fun ω => x ω (s.route (key x ω) i)) := by
  let j := s.mate i
  let a := if s.hi i then i else j
  let b := if s.hi i then j else i
  let move ω := decide ((x ω a).1 < (x ω b).1)
  have out (ω) : x ω (s.route (key x ω) i) = if move ω then x ω j else x ω i := by
    dsimp [Stage.route, key,move,a,b,j]
    by_cases h : s.hi i <;> simp [h, apply_ite (x ω)]
  simp_rw [out]
  have m : Reads (64*(t+1)) x move :=
    ((Reads.wired x (.pair (Wired.id.app a).fst (Wired.id.app b).fst)).trans
      (Honors.nat_lt (fun ω => ht ω a) (fun ω => ht ω b)).reads).mono (by simp)
  let z := Sum.elim (fun ω => x ω j) (fun ω => x ω i)
  have f0 : Fits t (fun q => (z q).1) := Fits.nat (by
    rintro (ω | ω)
    · exact ht ω j
    · exact ht ω i)
  have f : Fits (t+w) z := f0.pair (hw.fits _)
  exact (m.pair (Reads.wired x (.pair (Wired.id.app j) (Wired.id.app i)))).trans
    (Honors.ite move f).reads

lemma sort_reads [Fintype I] (ht : ∀ ω i, (x ω i).1 < 2^t)
    (hw : Thin w α) (l : List (Stage I)) :
    ∃ e : Ω → Equiv.Perm I,
      (∀ ω i, run l (key x ω) i = key x ω (e ω i)) ∧
      Reads (l.length * (Fintype.card I * (64*(t+1) + 3*(t+w)))) x
        (fun ω i => x ω (e ω i)) := by
  induction l generalizing x with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact ⟨fun _ => Equiv.refl _, fun _ _ => rfl, Reads.id _⟩
  | cons s l ih =>
    let p ω := (s.route_involutive (key x ω)).toPerm
    let y ω i := x ω (p ω i)
    obtain ⟨e,ke,re⟩ := ih y (fun ω i => ht ω _)
    refine ⟨fun ω => (e ω).trans (p ω), fun ω i => ?_, ?_⟩
    · have h : s.run (key x ω) = key y ω := funext (s.run_apply (key x ω))
      rw [run_cons,h]
      exact ke ω i
    rw [List.length_cons,add_mul,one_mul,add_comm]
    exact (Reads.pi_const (comparator x ht hw s)).trans re

end

/-! ### Cyclic order averaging -/

lemma cyclic_close {n M : ℕ} (a b : Fin n → ℕ) (max : ∀ i, a i ≤ M)
    (mono : ∀ i j, i < j → a i ≤ b j) :
    ∑ i, a i ≤ (∑ i, b i) + M := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc a,Fin.sum_univ_succ b]
    exact Nat.add_le_add
      ((Finset.sum_le_sum fun i _ => mono i.castSucc i.succ (Nat.lt_succ_self _)).trans
        (Nat.le_add_left ..))
      (max _)

lemma cyclic_bound {C : Type} [Fintype C] {n M : ℕ}
    (a : C × Fin n → ℕ) (max : ∀ i, a i ≤ M)
    (mono : ∀ i j, i.2 < j.2 → a i ≤ a j) (c : C) :
    Fintype.card C * (∑ r, a (c,r)) ≤ (∑ i, a i) + Fintype.card C * M := by
  have t (c') : ∑ r, a (c,r) ≤ (∑ r, a (c',r)) + M :=
    cyclic_close _ _ (fun _ => max _) (fun i j => mono (c,i) (c',j))
  simpa [Finset.sum_add_distrib,Fintype.sum_prod_type]
    using Finset.sum_le_sum (s := Finset.univ) (fun c' _ => t c')

open BN

lemma row_sorter (C : Type) [Fintype C] {n k : ℕ}
    (card : Fintype.card (C × Fin n) = 2^k) :
    ∃ l : List (Stage (C × Fin n)), l.length ≤ k^2 ∧
      ∀ (x : C × Fin n → ℕ) i j, i.2 < j.2 → run l x i ≤ run l x j := by
  let e := Fintype.equivFin (C × Fin n)
  let lex (i) := toLex (i.2, e i)
  have inj : Function.Injective lex :=
    fun _ _ h => e.injective (congr_arg (fun p => (ofLex p).2) h)
  obtain ⟨l,sz,sorts⟩ := @exists_sorter _ _ (LinearOrder.lift' lex inj) _ card
  refine ⟨l,sz,fun x i j h => sorts x ?_⟩
  exact Prod.Lex.toLex_le_toLex.mpr (.inl h)

/-! ### Layout -/

@[expose] public section

variable {s : Size} {i : ℕ} {p : Port s} {h : Hard p i}

/-- Locations of old blocks. -/
abbrev Size.Loc (s : Size) (i : ℕ) := s.Cell i × s.Row i

/-- Planner data per block. -/
abbrev Plan.record (q : Plan h) (y : q.Path) (b : s.Blk i) :=
  (q.mass y b,q.opt y b,q.atW y b)

/-- The cyclic layout. -/
structure Layout (q : Plan h) where
  old : q.Path → s.Loc i ≃ s.Blk i
  sort : Reads (s.T^100) q.record (fun y l => q.record y (old y l))
  fit (y : q.Path) (act : q.act y) (c : s.Cell i) :
    ∑ a, q.mass y (old y (c,a)) ≤ s.cap i

lemma Plan.fit_sorted (q : Plan h) (g : s.Going i) (y : q.Path) (act : q.act y)
    (old : s.Loc i ≃ s.Blk i)
    (mono : ∀ a b : s.Loc i, a.2 < b.2 → q.mass y (old a) ≤ q.mass y (old b))
    (c : s.Cell i) :
    ∑ a, q.mass y (old (c,a)) ≤ s.cap i := by
  have t := cyclic_bound (fun l => q.mass y (old l) * s.R i)
    (fun l => q.mass_bound y (old l))
    (fun a b lt => Nat.mul_le_mul_right _ (mono a b lt)) c
  rw [←Finset.sum_mul, ←Finset.sum_mul, old.sum_comp] at t
  have tc : Fintype.card (s.Cell i) * ((∑ a, q.mass y (old (c,a))) * s.R i) ≤
      (∑ b, q.mass y b) * s.R i + Fintype.card (s.Cell i) * (s.B^100 * s.w i) := t
  trop only [tc,q.load y act,g.cells,g.ok.total,g.ok.d_big,s.cap_volume i,
    (s.dyrVol i).pos,g.ok.dy_r.pos]

lemma exists_layout (q : Plan h) (g : s.Going i) : Nonempty (Layout q) := by
  have card : Fintype.card (s.Loc i) = s.r i := by
    rw [Fintype.card_prod,s.card_Row,g.cells]
  let e : s.Loc i ≃ s.Blk i := Fintype.equivFinOfCardEq card
  obtain ⟨k,hk⟩ := g.ok.dy_r
  obtain ⟨l,sz,sorts⟩ := row_sorter _ (card.trans hk)
  have pay : Thin (s.T^8) (h.O × (h.J → Fin s.T)) := by
    refine (h.thin.prod (Thin.pi fun _ => Thin.fin (Nat.lt_two_pow_self (n := s.T)).le)).mono ?_
    rw [h.card]
    trop only [g.ok.shape,s.Tbig]
  let x (y : q.Path) (l : s.Loc i) := q.record y (e l)
  obtain ⟨perm,keys,reads⟩ := sort_reads x (fun y a => q.mass_bits g.ok y (e a)) pay l
  refine ⟨⟨fun y => (perm y).trans e, ?_, fun y act c => q.fit_sorted g y act _ ?_ c⟩⟩
  · have before : Reads 0 q.record x := Reads.wired _ (.pi fun a => Wired.id.app (e a))
    refine (before.trans reads).mono ?_
    have le : k ≤ s.r i := by rw [hk]; exact Nat.lt_two_pow_self.le
    rw [zero_add,card]
    refine (Nat.mul_le_mul_right _ sz).trans ?_
    trop only [le,g.ok.shape,s.Tbig]
  · intro a b lt
    change key x y (perm y a) ≤ key x y (perm y b)
    rw [← keys, ← keys]
    exact sorts _ _ _ lt

namespace Layout
variable {q : Plan h} (l : Layout q)

def base (y : q.Path) : Join.Bases h :=
  fun b c a => q.opt y (l.old y ((b,c),a))

def atW (y : q.Path) (b : s.Blk (i+1)) (t : h.Pos) :=
  q.atW y (l.old y ((b,t.1),t.2.1)) t.2.2

def work (y : q.Path) (w : Fin s.T → p.W) : Join.Work h :=
  fun b t => w (l.atW y b t)

lemma perm (y) : Function.Bijective (Function.uncurry (l.atW y)) := by
  let e : s.Blk (i+1) × h.Pos ≃ s.Loc i × h.J :=
    ⟨fun t => (((t.1,t.2.1),t.2.2.1),t.2.2.2),
      fun u => (u.1.1.1,u.1.1.2,u.1.2,u.2),fun _ => rfl,fun _ => rfl⟩
  exact (q.perm y).comp (e.trans ((l.old y).prodCongr (.refl _))).bijective

lemma target (j : Join h) (y : q.Path) (act : q.act y) (w : Fin s.T → p.W) :
    j.target (l.base y) (l.work y w) = q.blocks y w := by
  unfold Plan.blocks Join.target Join.full
  rw [← (l.old y).prod_comp,Fintype.prod_prod_type,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun b _ => ?_
  refine (j.sp.contract_target (h.pack (l.base y b) (h.priv (l.work y w b)))
    (fun _ t => ∏ c, (t c).wt) (h.frame (l.work y w b))).trans ?_
  exact Finset.prod_congr rfl fun c _ =>
    q.closes_cell y (fun a => l.old y ((b,c),a))
      (fun a => q.socket y w (l.old y ((b,c),a))) (fun _ => rfl) (l.fit y act _)

end Layout

/-! ### Stage-value comparison using the layout -/

namespace Plan

def Keep (q : Plan h) (y : q.Path) (r : s.Report i) : Prop :=
  (q.Use y ∧ (s.cfg i).Cut r) ∧ s.Light i r

instance (q : Plan h) (y : q.Path) (r : s.Report i) : Decidable (q.Keep y r) := by
  unfold Keep; infer_instance

end Plan

namespace Layout
variable {q : Plan h} (l : Layout q) (j : Join h)

/-- The term of the expansion before active masks. -/
def value (y : q.Path) (r : s.Report i) (w : Fin s.T → p.W) : ℚ :=
  2^(s.expStep i (q.exp y) r) * j.output (l.base y) (l.work y w) r

def raw (y : q.Path) (r : s.Report i) (w : Fin s.T → p.W) : ℚ :=
  if q.Use y ∧ (s.cfg i).Cut r then l.value j y r w else 0

def kept (y : q.Path) (r : s.Report i) (w : Fin s.T → p.W) : ℚ :=
  if q.Keep y r then l.value j y r w else 0

lemma through (y w) : Through s.prec (q.term y w) (∑ r, l.raw j y r w) := by
  have eq : (∑ r, l.raw j y r w) = if q.Use y then
      2^(q.exp y) * j.replacement (l.base y) (l.work y w) else 0 := by
    split
    next h =>
      simp [raw,h,value,Size.expStep,Join.replacement,zpow_add₀,Finset.mul_sum,mul_assoc]
    next h => simp [raw,h]
  rw [eq]
  refine q.through_clip j.g.ok _ _ _ fun act => ?_
  rw [← l.target j y act w]
  exact j.accurate ..

lemma value_high (y r w) : High (-(s.denom : ℤ)) (l.value j y r w) := by
  unfold value
  refine (High.two_zpow.mul (j.output_int ..).high).mono ?_
  have := (j.g.exp_bound (q.bound y) r).trans j.g.next.denom
  omega

lemma value_cheap (y r) (cut : (s.cfg i).Cut r) (heavy : ¬s.Light i r)
    (v : Fin s.T → p.A) :
    RailCheap s.priceBase (fun x => l.value j y r (p.deal v x)) :=
  Cheap.scale (j.output_cheap (l.base y) (l.atW y) v cut heavy) _

lemma drops (y r) (v : Fin s.T → p.A) :
    s.Err 0 (fun x => l.raw j y r (p.deal v x)) (fun x => l.kept j y r (p.deal v x)) := by
  by_cases h : q.Use y ∧ (s.cfg i).Cut r
  · by_cases light : s.Light i r
    · simp only [raw,kept,_root_.ite_eq_left h,_root_.ite_eq_left (show q.Keep y r from ⟨h,light⟩)]
      exact .refl _
    · simp only [raw,kept,_root_.ite_eq_left h,_root_.ite_eq_right (show ¬q.Keep y r from fun m => light m.2)]
      exact .ofCheap (l.value_cheap j y r h.2 light v)
        (fun x => l.value_high j y r (p.deal v x))
  · simp only [raw,kept,_root_.ite_eq_right h,_root_.ite_eq_right (show ¬q.Keep y r from fun m => h m.1)]
    exact .refl _

def nextVal (w : Fin s.T → p.W) := ∑ y, ∑ r, l.kept j y r w

lemma approximate (v : Fin s.T → p.A) :
    s.Err (s.T^600) (fun x => q.val (p.deal v x)) (fun x => l.nextVal j (p.deal v x)) := by
  unfold Plan.val nextVal
  refine (Size.Err.sum (m := max 0 (0+s.T^3) + 1) (q.path_count j.g.ok) (fun y => ?_)).mono ?_
  · have a : s.Err 0 (fun x => q.term y (p.deal v x))
        (fun x => ∑ r, l.raw j y r (p.deal v x)) := .ofThrough fun _ => l.through j ..
    exact a.trans (.sum j.g.report_box.thin.card (fun r => l.drops j y r v))
  · trop only [s.Tbig]

end Layout
end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble
