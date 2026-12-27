module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Rate.Series
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Interpolating rows from coherent readings

Here we prove existence (`Rich.interpolate`) of the row in the
through-depth interpolation problem of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Defs`.
For uniqueness see `Detects.ext`, `Rich.detects`, `RowWt.decays`.

We first lift single basis columns through increasing depths.
The readings have successive differences controlled by coherence,
hence tend to limits (the desired row). This row fits a uniform test:
for any lifts the readings agree with the row entries up to through-depth
decay. Varying the depth, we also get decay in the column index for
the row itself. Finally by jointly lifting whole windows we verify that
applying the row recovers the readings on every section.

There are two variants here. `Rich.interpolate` recovers exact readings
from coherent data. More generally, readings may themselves be given
only modulo errors with through-depth decay, compatibly varying the
through-depth (`Gradated`); in this case the row interpolates the readings
up to such errors. See `Rich.fit`, `Fits.error`. These apply even to
recover readings on columns outside the given book of sections, given
coherence for comparisons with it.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound CategoryTheory

namespace BSD.Depth.Read

universe w v u₀

variable {C : Type u₀} [Category.{v} C]
    [Preadditive C] [∀ U V : C, TopologicalSpace (U ⟶ V)]
    {S : WSys.{w} C Unit} [S.Law]

open Filter Topology

variable {A : Type w} {u r K : A → ℝ}
    {X : A → DSeq C} {Y : A → C} {B : ∀ a, Book (X a)}
    {F : ∀ a, ℤ → Reading (B a) (Y a)} {f : ∀ a, Row (X a) (Y a)}

variable (S) in
/-- Through-depth compatibility for readings that are themselves only known through
some depth. The reading at depth `n` may be represented by any arrow, but only its
class up to decay at `n` matters (in families as here). -/
@[expose] public def Gradated (u r K : A → ℝ) (B : ∀ a, Book (X a))
    (F : ∀ a, ℤ → Reading (B a) (Y a)) : Prop :=
  ∀ ⦃I : Type w⦄ ⦃v : I → ℝ⦄ (e : I → A), Poly v (fun i => u (e i)) →
    ∀ (n : I → ℤ), Moderate v (fun i => n i) →
    ∀ (m : I → ℤ), Moderate v (fun i => m i) → (∀ i, n i ≤ m i) →
    ∀ (s t : ∀ i, (B (e i)).Sec),
      Poly v (fun i => (B (e i)).ht (s i)) →
      Poly v (fun i => (B (e i)).ht (t i)) →
    ∀ {Z : I → C}
      (g : ∀ i, Z i ⟶ (B (e i)).dom (s i))
      (g' : ∀ i, Z i ⟶ (B (e i)).dom (t i)),
      S.Good v (fun _ => ()) (fun _ => 0) g →
      S.Good v (fun _ => ()) (fun _ => 0) g' →
      (∀ i, Through (n i) (pre (g i) ((B (e i)).col (s i)))
        (pre (g' i) ((B (e i)).col (t i)))) →
      S.Good v (fun _ => ()) (fun i => decay (r (e i)) (K (e i)) (n i))
        (fun i => (g i ≫ F (e i) (m i) (s i)) - (g' i ≫ F (e i) (n i) (t i)))

/-- Test: after reindexing, any lifted basis column gives a reading
close to the corresponding row entry. -/
@[expose] public def Fits (S : WSys.{w} C Unit) (u r K : A → ℝ)
    (B : ∀ a, Book (X a)) (F : ∀ a, ℤ → Reading (B a) (Y a))
    (f : ∀ a, Row (X a) (Y a)) : Prop :=
  ∀ ⦃I : Type w⦄ ⦃v : I → ℝ⦄ (e : I → A), Poly v (fun i => u (e i)) →
    ∀ (n : I → ℤ), Moderate v (fun i => n i) →
    ∀ (j : ∀ i, (X (e i)).ι), Moderate v (fun i => (X (e i)).d (j i)) →
    ∀ (s : ∀ i, (B (e i)).Sec), Poly v (fun i => (B (e i)).ht (s i)) →
    ∀ (g : ∀ i, (X (e i)).obj (j i) ⟶ (B (e i)).dom (s i)),
      S.Good v (fun _ => ()) (fun _ => 0) g →
      (∀ i, Through (n i) (pre (g i) ((B (e i)).col (s i)))
        (basis (X (e i)) (j i))) →
      S.Good v (fun _ => ()) (fun i => decay (r (e i)) (K (e i)) (n i))
        (fun i => f (e i) (j i) - (g i ≫ F (e i) (n i) (s i)))

/-- Lift a single coordinate through any given depth. -/
public theorem Rich.lift_entry (h : Rich S u B)
    {I : Type w} {v : I → ℝ} (e : I → A) (he : Poly v (fun i => u (e i)))
    (n : I → ℕ) (hn : Moderate v (fun i => n i))
    (j : ∀ i, (X (e i)).ι) (hj : Moderate v (fun i => (X (e i)).d (j i))) :
    ∃ (s : ∀ i, (B (e i)).Sec)
      (g : ∀ i, (X (e i)).obj (j i) ⟶ (B (e i)).dom (s i)),
      Poly v (fun i => (B (e i)).ht (s i)) ∧
      S.Good v (fun _ => ()) (fun _ => 0) g ∧
      ∀ i, Through (n i) (pre (g i) ((B (e i)).col (s i)))
        (basis (X (e i)) (j i)) := by
  let m i := max (n i) ((X (e i)).d (j i)).natAbs
  have hm : Moderate v (fun i => m i) := by
    simp only [m, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    exact hn.max hj.abs
  obtain ⟨s,gs,hs,hgs,hl⟩ := h.lift e he m hm
  let j' i : (X (e i)).Ball (m i) := ⟨j i, le_max_right ..⟩
  exact ⟨s, fun i => gs i (j' i), hs,
    hgs.reindex (fun i => ⟨i,j' i⟩),
    fun i => (hl i (j' i)).mono (by unfold m; omega)⟩

/-- First lift basis columns one at a time through all depths,
then take the limit of the readings. -/
public theorem Rich.fit [IsTopCat C] (h : Rich S u B) (hr : Rate u r K)
    (hF : Gradated S u r K B F) :
    ∃ f : ∀ a, Row (X a) (Y a), Fits S u r K B F f := by
  -- Lift all coordinates through all depths.
  let J := Σ a, (X a).ι
  let p (j : J) := |u j.1| + ell ((X j.1).d j.2)
  let v (x : J × ℕ) := |p x.1| + ell x.2
  have hb : Poly v (fun x => u x.1.1) := by unfold v p; growth_bound
  have hn : Moderate v (fun x => x.2) := by unfold v; growth_bound
  obtain ⟨s,g,hs,hg,hl⟩ := h.lift_entry _ hb _ hn (fun x => x.1.2)
    (by unfold v p; growth_bound)
  let F₀ (j : J) (m : ℕ) : (X j.1).obj j.2 ⟶ Y j.1 := g (j,m) ≫ F j.1 m (s (j,m))
  -- Successive differences are small by coherence.
  have hdiff : S.Good v (fun _ => ())
      (fun x => decay (r x.1.1) (K x.1.1) x.2)
      (fun x => F₀ x.1 (x.2+1) - F₀ x.1 x.2) := by
    let t (x : J × ℕ) := (x.1,x.2+1)
    have ht : Poly v (fun x => v (t x)) := by
      unfold v t; push_cast; growth_bound
    simpa only [Int.cast_natCast] using
      hF _ hb (fun x => x.2) (by simpa using hn)
        (fun x => (t x).2) (by simpa using ((hn.comp t).mono ht)) (by simp [t])
        (fun x => s (t x)) s
        ((hs.comp t).mono ht) hs (fun x => g (t x)) g
        ((hg.reindex t).mono ht) hg
        (fun x => ((hl (t x)).mono (by simp [t])).trans (hl x).symm)
  -- Take the limit.
  have hp : Poly p (fun j => u j.1) := by unfold p; growth_bound
  have hlim := (hr.reindex _ hp).limit (S := S) (t := fun _ => ())
    (X := fun j => (X j.1).obj j.2) (Y := fun j => Y j.1) (f := F₀) hdiff
  obtain ⟨L,-,herr⟩ := hlim
  refine ⟨fun a i => L ⟨a,i⟩, ?_⟩
  -- For any other lift, compare it to a sufficiently deep one from
  -- our list.
  intro I z e he n hnm j hj s' hs' g' hg' hl'
  let t (i : I) : J × ℕ := (⟨e i, j i⟩, (n i).natAbs)
  have ht : Poly z (fun i => v (t i)) := by
    simp only [v, p, t, Nat.cast_natAbs, Int.cast_abs]
    growth_bound
  have through (i : I) : n i ≤ ((t i).2 : ℤ) := by dsimp [t]; omega
  have hc := hF e he n hnm
    (fun i => (t i).2) (by simpa using ((hn.comp t).mono ht)) through (fun i => s (t i)) s'
    ((hs.comp t).mono ht) hs' (fun i => g (t i)) g'
    ((hg.reindex t).mono ht) hg'
    (fun i => ((hl (t i)).mono (through i)).trans (hl' i).symm)
  refine ((((herr.reindex t).mono ht).of_le ?_).add hc).congr ?_
  · intro i
    apply decay_anti (hr.pos _).le
    exact_mod_cast through i
  · intro i
    exact sub_add_sub_cancel _ _ _

/-- The test already gives row weight: take depth equal to the
index depth and lift by zero. -/
public theorem Fits.rowWt (hf : Fits S u r K B F f) (h : Rich S u B) :
    RowWt S u r K f := by
  let v (p : Σ a, (X a).ι) := |u p.1| + ell ((X p.1).d p.2)
  have he : Poly v (fun p => u p.1) := by unfold v; growth_bound
  have hj : Moderate v (fun p => (X p.1).d p.2) := by unfold v; growth_bound
  obtain ⟨s,_,hs,-⟩ := h.lift _ he (fun _ => 0) (Moderate.const ..)
  unfold RowWt
  simpa only [Limits.zero_comp, sub_zero] using
    hf _ he _ hj (fun p => p.2) hj s hs (fun _ => 0) WSys.Good.zero
      (fun p i hi => Limits.zero_comp.trans ((through_basis _ _) i hi).symm)

local instance (X : Shape) (n : ℕ) : Fintype (X.Ball n) :=
  Fintype.ofFinite _

omit [∀ U V : C, TopologicalSpace (U ⟶ V)] in
/-- Lift a whole column window as a sum of lifts. -/
theorem through_ball {X : DSeq C} {Y Z : C} {n : ℕ}
    (x : Col Y X) (h0 : Through (-(n : ℤ)) x 0)
    (z : Col Z X) (g : ∀ j : X.Ball n, X.obj j ⟶ Z)
    (hl : ∀ j, Through n (pre (g j) z) (basis X j)) :
    Through n (pre (∑ j : X.Ball n, x j ≫ g j) z) x := by
  intro i hi
  calc
    _ = ∑ j : X.Ball n, x j ≫ basis X j i := by
      rw [pre, Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      rw [Category.assoc, ← hl j i hi]
    _ = x i := by
      by_cases h : (X.d i).natAbs ≤ n
      · rw [Finset.sum_eq_single_of_mem ⟨i, h⟩ (Finset.mem_univ _)]
        · simp
        intro j _ hj
        rw [basis_ne, Limits.comp_zero]
        exact fun e => hj (Subtype.ext e.symm)
      · rw [h0 i (by omega)]
        apply Finset.sum_eq_zero
        intro j _
        rw [basis_ne, Limits.comp_zero]
        rintro rfl
        exact h j.property

variable [IsTopCat C]

/-- Applying the row to a (possibly external) column recovers its reading `L`
up to through-depth decay. Proof: work in a large window;
approximate each summand using an individual basis lift, then move
the sum of readings to one reading (all lifts use the *same* section
space). Compare to the original reading by coherence. -/
public theorem Fits.error (hf : Fits S u r K B F f)
    (h : Rich S u B) (hr : Rate u r K)
    {I : Type w} {v : I → ℝ} (e : I → A) (he : Poly v (fun i => u (e i)))
    (d : I → ℤ) (hn' : Moderate v (fun i => d i))
    {Z : I → C} (x : ∀ i, Col (Z i) (X (e i))) (L : ∀ i, Z i ⟶ Y (e i))
    (hx : ColWt S v x)
    {m : I → ℤ} (hm : Moderate v (fun i => m i))
    (h0 : ∀ i, Through (m i) (x i) 0)
    {P : ∀ i, Z i ⟶ Y (e i)} (hP : ∀ i, Pairing (x i) (f (e i)) (P i))
    (hF : ∀ t : ∀ i, (B (e i)).Sec, Poly v (fun i => (B (e i)).ht (t i)) →
      ∀ g : ∀ i, Z i ⟶ (B (e i)).dom (t i), S.Good v (fun _ => ()) (fun _ => 0) g →
        (∀ i, Through (d i) (pre (g i) ((B (e i)).col (t i))) (x i)) →
          S.Good v (fun _ => ()) (fun i => decay (r (e i)) (K (e i)) (d i))
            (fun i => (g i ≫ F (e i) (d i) (t i)) - L i)) :
    S.Good v (fun _ => ()) (fun i => decay (r (e i)) (K (e i)) (d i))
      (fun i => P i - L i) := by
  -- Work in a window that both captures all negative degrees of the
  -- column and reaches the precision threshold.
  let n i := max (m i).natAbs (d i).natAbs
  have hn : Moderate v (fun i => n i) := by
    unfold n
    simp only [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    exact hm.abs.max hn'.abs
  have hd' i : d i ≤ (n i : ℤ) := by unfold n; omega
  have h0 i : Through (-(n i : ℤ)) (x i) 0 := (h0 i).mono (by unfold n; omega)
  obtain ⟨t,g,ht,hg,hl⟩ := h.lift e he n hn
  let J i := (X (e i)).Ball (n i)
  -- The tail of the row-column product has the same decay, by propagation.
  let z (i : I) : Col (Z i) (X (e i)) :=
    fun j => if ((X (e i)).d j).natAbs ≤ n i then x i j else 0
  have hz : ColWt S v z := by
    refine WSys.Good.glue (fun q => ((X (e q.1)).d q.2).natAbs ≤ n q.1) ?_ ?_
    · exact (WSys.Good.reindex hx Subtype.val).congr (fun q => (_root_.ite_eq_left q.property).symm)
    · exact WSys.Good.zero.congr (fun q => (_root_.ite_eq_right q.property).symm)
  have th i : Through (d i) (x i) (z i) := by
    intro j hj
    unfold z
    split
    · rfl
    · exact h0 i j (by have := hd' i; omega)
  have hzP i : Pairing (z i) (f (e i)) (∑ j : J i, x i j ≫ f (e i) j) := by
    refine (hasSum_subtype_iff_indicator (s := {j | ((X (e i)).d j).natAbs ≤ n i})
      (f := fun j => x i j ≫ f (e i) j) |>.mp
      (hasSum_fintype (β := J i) _)).congr_fun ?_
    intro j
    by_cases hj : ((X (e i)).d j).natAbs ≤ n i <;> simp [z, hj]
  have tail := ((hf.rowWt h).reindex e he).difference (h.format.reindex e he)
    (hr.reindex e he) hx hz hn' th hP hzP
  -- Lift the window.
  let p : Sigma J → I := Sigma.fst
  have hl' (i : I) (j : J i) := (hl i j).mono (le_add_of_nonneg_right zero_le_one)
  have hd : Moderate (fun q => v (p q)) (fun q => (X (e (p q))).d q.2) :=
    (hn.comp p).of_le' fun q => by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.cast_le.mpr q.2.property
  have hcard := (h.format.reindex e he).moderate n hn
  have hx := hx.entry p (Poly.refl _) _ hd
  let a (i : I) := ∑ j : J i, x i j ≫ g i j
  have ha : S.Good v (fun _ => ()) (fun _ => 0) a :=
    WSys.Good.sum hcard ((hx.comp hg).of_le (fun _ => (zero_add _).le))
  -- Compare the two readings.
  have hc := hF t ht a ha (fun i => (through_ball _ (h0 i) _ _ (hl' i)).mono (hd' i))
  -- Individual summand estimates.
  have hi := hf _ (he.comp p) _ (hn'.comp p) _ hd
    _ (ht.comp p) _ hg (fun q => (hl' _ _).mono (hd' _))
  let err (i : I) (j : J i) := x i j ≫ (f (e i) j - (g i j ≫ F (e i) (d i) (t i)))
  have herr : S.Good v (fun _ => ()) (fun i => decay (r (e i)) (K (e i)) (d i))
      (fun i => ∑ j, err i j) :=
    WSys.Good.sum hcard ((hx.comp hi).of_le (fun _ => (zero_add _).le))
  refine (tail.add (herr.add hc)).congr fun i => ?_
  simp [err, a, J, Preadditive.sum_comp, Finset.sum_sub_distrib]

/-- The same row recovers the reading of any column (even outside the book)
satisfying the lower bound and weight conditions, provided it is compatible
with book readings through arbitrary depth. -/
public theorem Fits.pairing (hf : Fits S u r K B F f)
    (h : Rich S u B) (hr : Rate u r K)
    (a : A) {Z : C} (x : Col Z (X a)) (L : Z ⟶ Y a)
    {m : ℤ} (hm : Through m x 0)
    (hx : ColWt S (fun _ : PUnit => 0) (fun _ => x))
    (agree : ∀ {I : Type w} {v : I → ℝ} (n : I → ℕ),
      Moderate v (fun i => n i) →
      ∀ t : I → (B a).Sec, Poly v (fun i => (B a).ht (t i)) →
      ∀ g : ∀ i, Z ⟶ (B a).dom (t i), S.Good v (fun _ => ()) (fun _ => 0) g →
        (∀ i, Through (n i) (pre (g i) ((B a).col (t i))) x) →
          S.Good v (fun _ => ()) (fun i => decay (r a) (K a) (n i))
            (fun i => (g i ≫ F a (n i) (t i)) - L)) :
    Pairing x (f a) L := by
  have sum : Summable (fun j => x j ≫ f a j) := by
    let e : PUnit.{w+1} → A := fun _ => a
    have he : Poly (fun _ => 0) (fun i => u (e i)) := Poly.const _ (u a)
    exact (((hf.rowWt h).reindex e he).pair (h.format.reindex e he)
      (hr.reindex e he) hx
      (m := fun _ => m) (Moderate.const ..) (fun _ => hm)).1 ⟨⟩
  have approx : Tendsto (fun _ : ℕ => (∑' j, x j ≫ f a j) - L) atTop (𝓝 0) := by
    apply tendsto_decay (S := S) (r := r a) (hr.pos a)
    let v := fun q : PUnit.{w+1} × ℕ => ell q.2
    have hn : Moderate v (fun q => q.2) := by unfold v; growth_bound
    have h := hf.error h hr (fun _ => a) (Poly.const ..)
      (fun q => q.2) (by simpa using hn) (fun _ => x) (fun _ => L)
      (hx.reindex (fun _ => .unit) (Poly.const ..)) (Moderate.const v (m : ℝ))
      (fun _ => hm) (fun _ => sum.hasSum)
    simp only [Int.cast_natCast] at h
    exact h (agree _ hn)
  rw [← sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds approx)]
  exact sum.hasSum

variable {F : ∀ a, Reading (B a) (Y a)}

omit [∀ U V : C, TopologicalSpace (U ⟶ V)] [S.Law] [IsTopCat C] in
public theorem Coherent.gradated (hF : Coherent S u r K B F) :
    Gradated S u r K B (fun a _ => F a) :=
  fun _ _ _ he _ hn _ _ _ => hF _ he _ hn

public theorem Fits.reads (hf : Fits S u r K B (fun a _ => F a) f)
    (h : Rich S u B) (hr : Rate u r K)
    (hF : Coherent S u r K B F) (a : A) :
    Reads (B a) (f a) (F a) := by
  intro s
  obtain ⟨m,hm⟩ := h.lower a s
  refine hf.pairing h hr a _ _ hm
    (h.col _ (Poly.const ..) (fun _ => s) (Poly.const ..)) ?_
  intro I v n hn t ht g hg th
  simpa only [Int.cast_natCast, Category.id_comp] using
    hF (fun _ => a) (Poly.const ..) (fun i => n i)
      (by simpa using hn) t (fun _ => s) ht (Poly.const ..)
      g (fun _ => 𝟙 _) hg WSys.Good.id
      (fun i k hk => (th i k hk).trans (Category.id_comp _).symm)

/-- Interpolate a coherent family of readings. -/
public theorem Rich.interpolate (h : Rich S u B) (hr : Rate u r K)
    (hF : Coherent S u r K B F) :
    ∃ f : ∀ a, Row (X a) (Y a), RowWt S u r K f ∧
      ∀ a, Reads (B a) (f a) (F a) := by
  obtain ⟨f,hf⟩ := h.fit hr hF.gradated
  exact ⟨f, hf.rowWt h, hf.reads h hr hF⟩

end BSD.Depth.Read

end OAI.NumberTheory.BirchSwinnertonDyer
