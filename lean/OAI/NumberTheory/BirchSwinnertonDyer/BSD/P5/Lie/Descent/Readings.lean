module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Desk.Fill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Desk.Discrepancy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Domain

/-!

# Unitary placement of exact pairs

For each p, the near-full growth on exact pairs at p and the two forms of
entropy amplification imply that its **column** matrix induces a map on
rational wires and that this map also works at the real place. Hence these
maps are a single one, working at all places.

We also include a simple observation with a view to the second (negative)
step: if at even one place the row matrix works over the rationals, the same
row works everywhere.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real
open scoped ENNReal

structure Readings (r : Realization) (i j : Type) [Fintype i] [Fintype j] [DecidableEq j] where
  E : Matrix i i r.AQ
  rows : Matrix j i (End r.W.arch)
  cols : Matrix i j (End r.W.arch)
  row (p : Nat.Primes) : Matrix j i (r.F p)
  col (p : Nat.Primes) : Matrix i j (r.F p)
  rows_cols : rows * cols = 1
  cols_rows : cols * rows = E.map r.W.archAQ
  row_col (p) : row p * col p = 1
  col_row (p) : col p * row p = E.map (r.af p)
  trials (p) : (r.lie p).Teams E (row p) rows
  mobile (p) : Mobile (domain (col p))

variable {r : Realization} {i j : Type} [Fintype i] [Fintype j]

structure Matches (c : Matrix i j (End r.W.arch))
    (m : ∀ p, Matrix i j (r.F p)) (f : Q r j ⟶ Q r i) : Prop where
  arch : f ≫ ar r i = ar r j ≫ (Ban.vecMat c).hom
  fin (p) : f ≫ ad r p i = ad r p j ≫ vfin (m p)

namespace Readings

variable [DecidableEq j] (L : Readings r i j)

lemma pair {p : Nat.Primes} {U} {x : Q r i U} {y : Q r j U}
    (xe : rat L.E x = x) (h : vfin (L.row p) (ad r p i x) = ad r p j y) :
    vfin (L.col p) (ad r p j y) = ad r p i x := by
  rw [← h,← comp_apply,← vfin_mul,col_row, ← ad_rat,xe]

section
variable (p : Nat.Primes)

def desk : Desk r p i j := ⟨L.E, L.row p, L.rows⟩

lemma inverse {U} {z : Docket r i j U} (h : (L.desk p).perfect z) :
    vfin (L.col p) (ad r p j z.2) = ad r p i z.1 := by
  obtain ⟨xe,e⟩ := (L.desk p).perfect_iff.mp h
  exact L.pair xe e

lemma detect : (L.desk p).Detect := by
  intro U z h
  have hy : z.2 = 0 := h.2
  refine Prod.ext ?_ hy
  change z.1 = 0
  apply injective (ad r p i)
  beta_reduce
  rw [← L.inverse p h.1, hy]
  simp

lemma growth :
    Quite (fun t => (L.desk p).target (exp t)) (Fintype.card j) :=
  Desk.target_growth (L.desk p) ⟨_, L.col_row p⟩ (L.trials p)

lemma no_discrepancy {U} {z : Docket r i j U} (h : (L.desk p).perfect z) :
    (L.desk p).diff z = 0 :=
  Desk.discrepancy_zero _ (L.detect p) (L.growth p).near z h

lemma ledger_eq (s : ℝ) :
    (L.desk p).ledger s = (L.desk p).target s := by
  refine le_antisymm (le_inf le_rfl ?_) inf_le_left
  intro U z h
  rw [Desk.close, Part.preimage_apply, L.no_discrepancy p h.2]
  exact Part.zero _

/-- Two-sided exact pair entropy bound. -/
theorem entropy_bounds :
    Quite (fun t => (L.desk p).ledger (exp t)) (Fintype.card j) ∧
      ∀ s ≥ (1 : ℝ), h ((L.desk p).ledger s) 0 ≤
        ENNReal.ofReal (Fintype.card j * (log s + log 2)) := by
  constructor
  · simpa only [ledger_eq] using L.growth p
  · exact fun _ hs => (L.detect p).upper hs

lemma col_full : Full (domain (L.col p)) :=
  (L.detect p).near (L.entropy_bounds p).1.near (fun _ => inf_le_right)
    (fun _ _ z h => ⟨h.1.2, (domain_iff ..).mpr ⟨z.1,(L.inverse p h.2).symm⟩⟩)

end

lemma col_returns [r.World] (p) : Returns (L.col p) :=
  (returns_iff _).mpr
    (digit_recovery (domain_rational _) (L.mobile p) (L.col_full p))

section
variable {L} {p : Nat.Primes} {f : Q r j ⟶ Q r i}
variable (hf : f ≫ ad r p i = ad r p j ≫ vfin (L.col p))
include hf

lemma pair_f {U} {x : Q r i U} {y : Q r j U}
    (xe : rat L.E x = x) (h : vfin (L.row p) (ad r p i x) = ad r p j y) : f y = x := by
  apply injective (ad r p i)
  beta_reduce
  rw [← comp_apply,hf,comp_apply,L.pair xe h]

lemma f_row :
    f ≫ ad r p i ≫ vfin (L.row p) = ad r p j := by
  rw [← Category.assoc,hf,Category.assoc,← vfin_mul,row_col,vfin_one,Category.comp_id]

lemma f_proj : f ≫ rat L.E = f := by
  rw [← cancel_mono (ad r p i),Category.assoc,rat_ad,← L.col_row,vfin_mul,
    ← Category.assoc (ad ..), ← Category.assoc,f_row hf,hf]

lemma f_rows :
    f ≫ ar r i ≫ (Ban.vecMat L.rows).hom = ar r j := by
  ext U y : 2
  exact sub_eq_zero.mp (L.no_discrepancy p (z := ⟨f y, y⟩)
    ((L.desk p).perfect_iff.mpr ⟨congr_apply (f_proj hf) y, congr_apply (f_row hf) y⟩))

lemma f_cols :
    f ≫ ar r i = ar r j ≫ (Ban.vecMat L.cols).hom := by
  rw [← f_rows hf,Category.assoc,Category.assoc,← Ban.comp_hom,← Ban.vecMat_mul,
    cols_rows, ← rat_ar, ← Category.assoc,f_proj hf]

end

theorem matches_column [r.World] :
    ∃ f, Matches L.cols L.col f := by
  obtain ⟨f,hf⟩ := L.col_returns ⟨2,Nat.prime_two⟩
  refine ⟨f,f_cols hf,?_⟩
  intro p
  obtain ⟨g,hg⟩ := L.col_returns p
  have e : f = g := (cancel_mono _).mp ((f_cols hf).trans (f_cols hg).symm)
  rw [e,hg]

theorem matches_row [r.World] (p) (h : Returns (L.row p)) :
    ∃ g, Matches L.rows L.row g := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨f,hf⟩ := L.matches_column
  have inv : g ≫ f = rat L.E := by
    rw [← cancel_mono (ad r p i),Category.assoc,hf.fin,← Category.assoc,hg,
      Category.assoc,← vfin_mul,col_row,rat_ad]
  refine ⟨g,?_,?_⟩
  · rw [← f_rows (hf.fin p),← Category.assoc,inv, ← Category.assoc,rat_ar,
      Category.assoc,← Ban.comp_hom, ← Ban.vecMat_mul, ← L.cols_rows,
      ← Matrix.mul_assoc,rows_cols,Matrix.one_mul]
  · intro q
    rw [← f_row (hf.fin q),← Category.assoc,inv, ← Category.assoc,rat_ad,
      Category.assoc, ← vfin_mul, ← L.col_row,
      ← Matrix.mul_assoc,row_col,Matrix.one_mul]

/-- Near-full integer graph (for chart integrality test). -/
theorem near_graph {f} (hf : Matches L.cols L.col f) :
    Near (fun t => ball r j (exp t) ⊓ (ball r i (exp t)).preimage f) (Fintype.card j) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  refine (L.detect p).near (L.entropy_bounds p).1.near (fun _ => inf_le_right) ?_
  intro t U z h
  obtain ⟨xe,e⟩ := (L.desk p).perfect_iff.mp h.2
  refine ⟨h.1.2, ?_⟩
  change ball r i (exp t) (f z.2)
  rw [pair_f (hf.fin p) xe e]
  exact h.1.1

end Readings

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
