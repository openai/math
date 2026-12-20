module

public import OAI.NumberTheory.BSD.C12.Division.Scale
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.Widths.Cross
public import OAI.NumberTheory.BSD.C06.Lex.Grid
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.Widths.Level
import OAI.NumberTheory.BSD.AG.FMat.Vec

@[expose] public section
noncomputable section

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C12.Recipe

/-- Row of a pencil with column `p`, using first coordinate `false`. -/
def row (p : Bool → MarkVal) : Bool → MarkVal
  | false => -p true
  | true => p false

structure Tile where
  n : ℕ
  p : Bool → MarkVal
  q : Bool → MarkVal
  nb_p : NoBase (p false) (p true)
  nb_q : NoBase (q false) (q true)
  x : Fin n → MarkVal
  y : Fin n → Bool → Bool → MarkVal
  identity (i j : Bool) : ∑ k, x k * y k i j = q i * row p j

namespace Tile
variable (t : Tile)

/-- Section membership conditions. -/
structure Fits (P Q X Y : Submodule Kalg MarkVal) : Prop where
  p : ∀ i, t.p i ∈ P
  q : ∀ i, t.q i ∈ Q
  x : ∀ k, t.x k ∈ X
  y : ∀ k i j, t.y k i j ∈ Y

@[implicit_reducible] def pull (A : Width) : Tile where
  n := t.n
  p i := pullM A (t.p i)
  q i := pullM A (t.q i)
  nb_p := t.nb_p.pullM A
  nb_q := t.nb_q.pullM A
  x k := pullM A (t.x k)
  y k i j := pullM A (t.y k i j)
  identity i j := by
    simp_rw [← map_mul, ← map_sum, t.identity]
    rw [map_mul]
    congr 1
    cases j <;> simp [row]

open Filter

variable {P Q X Y : Submodule Kalg MarkVal} {t}

lemma Fits.row (h : t.Fits P Q X Y) (j : Bool) : Recipe.row t.p j ∈ P := by
  cases j
  · exact P.neg_mem (h.p _)
  · exact h.p _

lemma Fits.eventually_pull {ι : Type*} {l : Filter ι} {A : ι → Width}
    {P' Q' X' Y' : ι → Submodule Kalg MarkVal} (h : t.Fits P Q X Y)
    (hp : ∀ s ∈ P, ∀ᶠ i in l, pullM (A i) s ∈ P' i)
    (hq : ∀ s ∈ Q, ∀ᶠ i in l, pullM (A i) s ∈ Q' i)
    (hx : ∀ s ∈ X, ∀ᶠ i in l, pullM (A i) s ∈ X' i)
    (hy : ∀ s ∈ Y, ∀ᶠ i in l, pullM (A i) s ∈ Y' i) :
    ∀ᶠ i in l, (t.pull (A i)).Fits (P' i) (Q' i) (X' i) (Y' i) := by
  have ep := eventually_all.mpr fun j => hp _ (h.p j)
  have eq := eventually_all.mpr fun j => hq _ (h.q j)
  have ex := eventually_all.mpr fun k => hx _ (h.x k)
  have ey := eventually_all.mpr fun k => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => hy _ (h.y k i j)
  filter_upwards [ep, eq, ex, ey] with _ pp qq xx yy
  exact ⟨pp, qq, xx, yy⟩

private lemma factor {s : MarkVal} (h : s ∈ X * Y) :
    ∀ᶠ t : Finset X in atTop,
      ∃ f : X → Y, ∑ x ∈ t, (x : MarkVal) * (f x : MarkVal) = s := by
  classical
  refine Submodule.mul_induction_on h ?_ ?_
  · intro x hx y hy
    let x' : X := ⟨x, hx⟩
    filter_upwards [eventually_ge_atTop ({x'} : Finset X)] with t ht
    refine ⟨fun z => if z = x' then ⟨y, hy⟩ else 0, ?_⟩
    beta_reduce
    rw [Finset.sum_eq_single_of_mem x' (ht (by simp))]
    · rw [ite_eq_left rfl]
    · intro _ _ ne; rw [ite_eq_right ne, Submodule.coe_zero, mul_zero]
  · intro x y hx hy
    filter_upwards [hx, hy] with t ht ht'
    obtain ⟨f, hf⟩ := ht
    obtain ⟨g, hg⟩ := ht'
    exact ⟨fun x => f x + g x, by simp only [Submodule.coe_add, mul_add,
      Finset.sum_add_distrib, hf, hg]⟩

lemma exists_fits
    (hp : ∃ x ∈ P, ∃ y ∈ P, NoBase x y)
    (hq : ∃ x ∈ Q, ∃ y ∈ Q, NoBase x y)
    (h : P * Q ≤ X * Y) : ∃ t : Tile, t.Fits P Q X Y := by
  obtain ⟨a, ha, b, hb, hab⟩ := hp
  obtain ⟨c, hc, d, hd, hcd⟩ := hq
  let p : Bool → MarkVal := fun i => cond i b a
  let q : Bool → MarkVal := fun i => cond i d c
  have hp (j) : p j ∈ P := by cases j <;> assumption
  have hq (i) : q i ∈ Q := by cases i <;> assumption
  have hp' (j) : row p j ∈ P := by
    cases j
    · exact P.neg_mem hb
    · exact ha
  have hr (i j) : q i * row p j ∈ X * Y := by
    rw [mul_comm (q i)]
    exact h (Submodule.mul_mem_mul (hp' j) (hq i))
  obtain ⟨S, hS⟩ := (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => factor (hr i j)).exists
  choose f hf using hS
  let e := (Fintype.equivFin S).symm
  refine ⟨⟨_, p, q, hab, hcd, fun k => (e k).val, fun k i j => f i j (e k).val, ?_⟩,
    hp, hq, fun k => (e k).val.property, fun k i j => (f i j _).property⟩
  intro i j
  let t (x : X) := (x : MarkVal) * (f i j x : MarkVal)
  exact (e.sum_comp (fun w => t w.val)).trans ((S.sum_coe_sort t).trans (hf i j))

end Tile

/-- Shape of two successive pencils. -/
structure Shape where
  p : Width
  q : Width
  x : Width
  y : Width

namespace Shape

structure Valid (s : Shape) (i j : Axis) : Prop where
  ne : i ≠ j
  p : RawWidth true s.p
  q : RawWidth true s.q
  p_in : s.p.In ({i} ∪ {j})
  q_in : s.q.In ({i} ∪ {j})
  x : GoodWidthIn {i} s.x
  y : GoodWidthIn {j} s.y
  eq : s.p + s.q = s.x + s.y

variable {i j : Axis} {s : Shape}

def scale (s : Shape) (k : ℤ) : Shape :=
  ⟨k • s.p, k • s.q, k • s.x, k • s.y⟩

lemma Valid.scale (h : s.Valid i j) (k : ℤ) : (s.scale k).Valid i j :=
  ⟨h.ne, h.p.zsmul k, h.q.zsmul k, h.p_in.smul k, h.q_in.smul k,
    h.x.zsmul k, h.y.zsmul k, by
      change k • s.p + k • s.q = k • s.x + k • s.y
      rw [← smul_add k s.p s.q, h.eq, smul_add]⟩

def flip (s : Shape) : Shape := ⟨s.q, s.p, s.x, s.y⟩

lemma Valid.flip (h : s.Valid i j) : s.flip.Valid i j :=
  ⟨h.ne, h.q, h.p, h.q_in, h.p_in, h.x, h.y, (add_comm _ _).trans h.eq⟩

def standard (i j : Axis) : Shape :=
  ⟨2 • FMat.outer (i.row + j.row), 2 • FMat.outer (i.row - j.row),
   4 • i.sq, 4 • j.sq⟩

lemma four_good (k : Axis) : GoodWidthIn {k} (4 • k.sq) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, mul_smul]
  exact GoodWidthIn.nsmul
    ⟨k.goodWidth_two_smul, (FMat.In.sq (Finset.mem_singleton_self k)).smul _⟩ _

lemma standard_valid (hne : i ≠ j) (hc : i.color = j.color) : (standard i j).Valid i j := by
  have ai : AGRow true i.color i.row := i.agRow
  have aj : AGRow true i.color j.row := hc.symm ▸ j.agRow
  have hs : i.row.support ∪ j.row.support ⊆ {i} ∪ {j} := by simp
  refine ⟨hne, (ai.add aj).outer.nsmul 2, (ai.sub aj).outer.nsmul 2,
    (FMat.In.outer (Finsupp.support_add.trans hs)).smul (2 : ℕ),
    (FMat.In.outer (Finsupp.support_sub.trans hs)).smul (2 : ℕ),
    four_good _, four_good _, ?_⟩
  change 2 • FMat.outer (i.row + j.row) + 2 • FMat.outer (i.row - j.row) =
    4 • FMat.outer i.row + 4 • FMat.outer j.row
  rw [outer_add, outer_sub]
  abel

lemma Valid.good_p (h : s.Valid i j) (di : i.div = true) (dj : j.div = true) :
    GoodWidthIn ({i} ∪ {j}) s.p :=
  ⟨AllDiv.goodWidth (by simp [AllDiv, di, dj]) h.p.toRatBlock h.p.herm h.p_in.1, h.p_in⟩

end Shape

open RankCircuits.EC (Geo)

/-- Tile sections have the corresponding widths. -/
abbrev Tile.On (t : Tile) (E : Geo) (s : Shape) :=
  t.Fits (marks E s.p) (marks E s.q) (marks E s.x) (marks E s.y)

namespace Shape
variable {i j : Axis} {s : Shape} [MarkAPI]

private lemma Valid.tile (h : s.Valid i j) {E : Geo}
    (hp : ∃ x ∈ marks E s.p, ∃ y ∈ marks E s.p, NoBase x y)
    (hq : ∃ x ∈ marks E s.q, ∃ y ∈ marks E s.q, NoBase x y) :
    ∃ t : Tile, t.On E s := by
  apply Tile.exists_fits hp hq
  apply (mul_sections_le E true s.p s.q).trans
  rw [h.eq, sections_add_of_disjoint E h.x.1.toRawWidth h.y.1.toRawWidth h.x.2 h.y.2
    (by simpa using h.ne)]

private lemma pencil (E : Geo) {r : MarkRow} {c : Color} (hr : AGRow true c r) :
    ∃ x ∈ marks E (2 • FMat.outer r), ∃ y ∈ marks E (2 • FMat.outer r), NoBase x y :=
  ⟨_, rowZ_sq_mem E hr, _, rowX_mem E hr, (rowZX_noBase E c r).pow_left 2⟩

lemma standard_tile (E : Geo) (hne : i ≠ j) (hc : i.color = j.color) :
    ∃ t : Tile, t.On E (standard i j) := by
  have aj : AGRow true i.color j.row := hc.symm ▸ j.agRow
  exact (standard_valid hne hc).tile
    (pencil E (i.agRow.add aj)) (pencil E (i.agRow.sub aj))

lemma flip_standard_tile (E : Geo) (hne : i ≠ j) (hc : i.color = j.color) :
    ∃ t : Tile, t.On E (standard i j).flip := by
  have aj : AGRow true i.color j.row := hc.symm ▸ j.agRow
  exact (standard_valid hne hc).flip.tile
    (pencil E (i.agRow.sub aj)) (pencil E (i.agRow.add aj))

end Shape
end OAI.NumberTheory.BSD.C12.Recipe

namespace OAI.NumberTheory.BSD.C12.Division

open Filter FMat Recipe

/-- On the divided rows in J this is n! times the corresponding plain row.
Factor as first change of level to ordinary, then axis rename.
This need not give a morphism of stages with target the divided stage!
It's for *eventually* substituting in any given section. -/
def zoom (J : Scope) (n : ℕ) : Width :=
  lev J (N n) * graphW J plain

lemma plain_graph (J : Scope) : AGSubst true false (graphW J plain) :=
  AGSubst.graph (fun _ _ => rfl) (by simp)

lemma rat_zoom (J : Scope) (n : ℕ) : RatBlock (zoom J n) :=
  RatBlock.lev.mul (plain_graph J).toRatBlock

variable {J : Scope} {i j : Axis} (n : ℕ)

lemma zoom_apply (hi : i ∈ J) (hd : i.div = true) (k : Axis) :
    zoom J n i k = (N n : ℂ) * (plain i).row k := by
  simp [zoom, lev, diag_mul_apply, graphW, graph_apply, hi, hd, Axis.row_apply,
    eq_comm (a := k)]

lemma zoom_vecMul (hi : i ∈ J) (hd : i.div = true) :
    (zoom J n).vecMul i.row = N n • (plain i).row := by
  ext1 k
  simp [zoom_apply n hi hd]

lemma pull_zoom_sq (hi : i ∈ J) (hd : i.div = true) :
    pullW (zoom J n) i.sq = (N n : ℤ)^2 • (plain i).sq := by
  rw [Axis.sq, pullW_outer, zoom_vecMul n hi hd, outer_smul_of_trivial]
  simp only [Axis.sq, ← Nat.cast_pow, natCast_zsmul]

lemma pull_zoom_step (hi : i ∈ J) (hd : i.div = true) (k : ℤ) :
    pullW (zoom J n) (k • i.sq) = step n k • (plain i).sq := by
  rw [pullW_smul, pull_zoom_sq n hi hd, smul_smul]
  rfl

def pairShape (i j : Axis) (n : ℕ) : Shape :=
  (Shape.standard (plain i) (plain j)).scale ((N n : ℤ)^2)

lemma pull_zoom_pair (hi : i ∈ J) (hj : j ∈ J) (di : i.div = true) (dj : j.div = true) :
    let s := Shape.standard i j
    let t := pairShape i j n
    let f := pullW (zoom J n)
    f s.p = t.p ∧ f s.q = t.q ∧ f s.x = t.x ∧ f s.y = t.y := by
  simp only [Shape.standard, Shape.scale, pairShape, pullW_smul]
  rw [pull_zoom_sq n hi di, pull_zoom_sq n hj dj, pullW_outer, pullW_outer, add_vecMul,
    sub_vecMul, zoom_vecMul n hi di, zoom_vecMul n hj dj, ← smul_add, ← smul_sub,
    outer_smul_of_trivial, outer_smul_of_trivial, ← Nat.cast_pow]
  simp only [natCast_zsmul]
  exact ⟨smul_comm .., smul_comm .., smul_comm .., smul_comm ..⟩

lemma pullM_zoom_unary (hi : i ∈ J) (hd : i.div = true) {s : MarkVal} (hs : s.In {i}) :
    pullM (zoom J n) s = pullM (zoom {i} n) s := by
  apply hs.pullM_congr (rat_zoom ..) (rat_zoom ..)
  intro i' hi' k
  obtain rfl := Finset.mem_singleton.mp hi'
  rw [zoom_apply n hi hd, zoom_apply n hi' hd]

lemma pairShape_valid (hd : i.div = j.div) (hc : i.color = j.color) (hne : i ≠ j) :
    (pairShape i j n).Valid (plain i) (plain j) :=
  (Shape.standard_valid (plain_ne hd hne) hc).scale _

lemma plain_inj (hd : AllDiv J) : Set.InjOn plain J :=
  fun _ hi _ hj he => by
    by_contra h
    exact plain_ne ((hd hi).trans (hd hj).symm) h he

section
open RankCircuits.EC (Geo)
variable {E : Geo} [MarkAPI]

/-- Every given section is eventually usable, by its finite-level origin. -/
lemma eventually_zoom (hd : AllDiv J)
    {U : Width} (hU : U.In J) {V : ℕ → Width}
    (hUV : ∀ m, pullW (zoom J m) U = V m)
    {f : MarkVal} (hf : f ∈ marks E U) :
    ∀ᶠ m in u, pullM (zoom J m) f ∈ marks E (V m) := by
  obtain ⟨d, h⟩ := eventually_pullM_lev hf hU
  filter_upwards [eventually_dvd_N d.pos] with m hm
  rw [← hUV, zoom, pullW_mul, ← pullM_pullM RatBlock.lev (plain_graph J).toRatBlock]
  apply pullM_mem (plain_graph J) (SimpleCols.graph (plain_inj hd)).pullOK
  exact h ⟨N m, N_pos m⟩ (PNat.dvd_iff.mpr hm)

lemma eventually_tile (di : i.div = true) (dj : j.div = true)
    (hc : i.color = j.color) (hne : i ≠ j) {t : Tile}
    (h : t.On E (Shape.standard i j)) :
    ∀ᶠ m in u, (t.pull (zoom ({i} ∪ {j}) m)).On E (pairShape i j m) := by
  have d : AllDiv ({i} ∪ {j}) := by simp [AllDiv, di, dj]
  have hst := Shape.standard_valid hne hc
  have H (m) := pull_zoom_pair (J := {i} ∪ {j}) m (by simp) (by simp) di dj
  refine h.eventually_pull ?_ ?_ ?_ ?_ <;> intro s hs
  · exact eventually_zoom d hst.p_in (fun m => (H m).1) hs
  · exact eventually_zoom d hst.q_in (fun m => (H m).2.1) hs
  · exact eventually_zoom d (hst.x.2.mono Finset.subset_union_left) (fun m => (H m).2.2.1) hs
  · exact eventually_zoom d (hst.y.2.mono Finset.subset_union_right) (fun m => (H m).2.2.2) hs

lemma tile_x (di : i.div = true) {t : Tile} (h : t.On E (Shape.standard i j)) (k : Fin t.n) :
    (t.pull (zoom ({i} ∪ {j}) n)).x k = pullM (zoom {i} n) (t.x k) :=
  pullM_zoom_unary n (by simp) di (in_of_mem_sections (h.x k) (Shape.four_good i).2)

lemma tile_y (dj : j.div = true) {t : Tile} (h : t.On E (Shape.standard i j))
    (k : Fin t.n) (r c : Bool) :
    (t.pull (zoom ({i} ∪ {j}) n)).y k r c = pullM (zoom {j} n) (t.y k r c) :=
  pullM_zoom_unary n (by simp) dj (in_of_mem_sections (h.y k r c) (Shape.four_good j).2)

end

/-! ## A bilateral grid and its scaled widths -/

def rail (i : Axis) : Set Width :=
  Set.range fun k : ℤ => k • (2 • i.sq)

lemma zero_rail (i : Axis) : 0 ∈ rail i :=
  ⟨0, zero_smul ℤ _⟩

lemma four_rail (i : Axis) : 4 • i.sq ∈ rail i := by
  refine ⟨2, show (2 : ℤ) • (2 • i.sq) = _ from ?_⟩
  rw [two_smul]
  abel

lemma rail_grid (i : Axis) : IsGrid {i} (rail i) where
  nonempty := ⟨0, zero_rail i⟩
  valid := by
    rintro _ ⟨k, rfl⟩
    exact (GoodWidthIn.step (Finset.mem_singleton_self i)).zsmul k
  step := by
    rintro _ j ⟨k, rfl⟩ hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact ⟨k+1, by simp only [add_smul, one_smul]⟩

variable {U V : Width}

lemma rail_back (hi : U ∈ rail i) (hj : j ∈ ({i} : Scope)) :
    U - 2 • j.sq ∈ rail i := by
  obtain ⟨k, rfl⟩ := hi
  obtain rfl := Finset.mem_singleton.mp hj
  exact ⟨k-1, by simp only [sub_smul, one_smul]⟩

open scoped Classical in
/-- Scaled width on this grid. Off grid, also produce an even-integer width. -/
def wt (i : Axis) (U : Width) (n : ℕ) : Width :=
  if U ∈ rail i then pullW (zoom {i} n) U else 0

lemma wt_eq (hu : U ∈ rail i) : wt i U n = pullW (zoom {i} n) U := by rw [wt, ite_eq_left hu]

lemma wt_zero (i : Axis) : wt i 0 n = 0 := by rw [wt_eq n (zero_rail _), pullW_zero]

lemma wt_four (hd : i.div = true) :
    wt i (4 • i.sq) n = (N n : ℤ)^2 • (4 • (plain i).sq) := by
  rw [wt_eq n (four_rail _), pullW_smul, pull_zoom_sq n (by simp) hd, smul_comm]

lemma wt_good (hd : i.div = true) (U : Width) :
    GoodWidthIn {plain i} (wt i U n) := by
  unfold wt; split
  · rename_i hu
    obtain ⟨k, rfl⟩ := hu
    rw [pullW_smul, pullW_smul, pull_zoom_sq n (by simp) hd, smul_comm (2 : ℕ)]
    exact ((GoodWidthIn.step (Finset.mem_singleton_self (plain i))).zsmul _).zsmul _
  · exact GoodWidthIn.zero

lemma wt_steps (hd : i.div = true) (U : Width) :
    ∃ k : ℤ, ∀ m, wt i U m = step m k • (plain i).sq := by
  by_cases hu : U ∈ rail i
  · simp_rw [fun m => wt_eq m hu]
    obtain ⟨k, rfl⟩ := hu
    refine ⟨k * 2, fun m => ?_⟩
    rw [← pull_zoom_step m (Finset.mem_singleton_self i) hd, mul_smul,
        two_smul ℤ, two_smul ℕ]
  · exact ⟨0, by simp [wt, hu, step]⟩

lemma wt_step (hu : U ∈ rail i) :
    wt i (U + 2 • i.sq) n = wt i U n + pullW (zoom {i} n) (2 • i.sq) := by
  rw [wt_eq n ((rail_grid i).step hu (Finset.mem_singleton_self i)), wt_eq n hu, pullW_add]

lemma wt_inc_good (hd : i.div = true) :
    GoodWidthIn {plain i} (pullW (zoom {i} n) (2 • i.sq)) := by
  rw [pullW_smul, pull_zoom_sq n (by simp) hd, smul_comm]
  exact (GoodWidthIn.step (Finset.mem_singleton_self (plain i))).zsmul _

lemma eventually_zoom_act [MarkAPI] {E : RankCircuits.EC.Geo} (hd : i.div = true)
    (hu : U ∈ rail i) (hv : V ∈ rail i) {f : MarkVal} (hf : f ∈ marks E (V - U)) :
    ∀ᶠ m in u, pullM (zoom {i} m) f ∈ marks E (wt i V m - wt i U m) := by
  have supp := ((rail_grid i).valid hv).2.sub ((rail_grid i).valid hu).2
  exact eventually_zoom (by simp [AllDiv, hd]) supp
    (fun m => by rw [wt_eq m hv, wt_eq m hu, pullW_sub]) hf

/-- The basic pencil sections pull to sections even without passing far out. -/
lemma zoom_pencil [MarkAPI] (E : RankCircuits.EC.Geo) (hd : i.div = true) :
    let A := zoom {i} n
    let W := pullW A (2 • i.sq)
    pullM A (markZ E i ^ 2) ∈ marks E W ∧ pullM A (markX E i) ∈ marks E W := by
  dsimp only
  have ri := (i.agRow (t := true)).toRatRow
  rw [markZ, markX, map_pow, pullM_rowZ E ri (rat_zoom ..), pullM_rowX E ri (rat_zoom ..),
    pullW_smul, Axis.sq, pullW_outer, zoom_vecMul n (by simp) hd]
  have h : AGRow true i.color (N n • (plain i).row) := (plain i).agRow.nsmul _
  exact ⟨rowZ_sq_mem E h, rowX_mem E h⟩

end OAI.NumberTheory.BSD.C12.Division
