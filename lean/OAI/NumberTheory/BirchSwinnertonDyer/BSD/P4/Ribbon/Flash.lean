module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.PrismBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.RasterAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpLat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Carve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Ticks

/-!
# Relative grids on the band
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open P5 _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth RankCat

open Time Rays

/-- A list of intervals. No bounds on widths or edges needed. -/
structure Etch where
  ι : Type
  [fin : Fintype ι]
  cell : ι → Set ℝ
  interval (j) : (cell j).OrdConnected

namespace Etch

attribute [instance] fin

variable (c : Etch)

def size : ℝ := Fintype.card c.ι

lemma nonneg : 0 ≤ c.size := Nat.cast_nonneg _

abbrev area (x y) := {t : ℝ → ℝ | t x - t y ∈ ⋃ j, c.cell j}

lemma sector {I : Finset ℝ} {x y} (hx : x ∈ I) (hy : y ∈ I) :
    IsSector I (c.area x y) := by
  simp only [area, Set.mem_iUnion, Set.ofPred_exists]
  exact .iUnion (fun j => (RectSector.interval hx hy (c.interval j)).isSector)

def point (g : Ticks) (n : ℤ) := g.atBin n + g.h/2

def sample (g : Ticks) : Etch where
  ι := c.ι
  cell j := (point g ∘ g.bin) ⁻¹' c.cell j
  interval j := (c.interval j).preimage_mono <| Monotone.comp (by
    intro a b le
    have := g.pos
    unfold point Ticks.atBin
    gcongr) g.bin_mono

lemma sampled (g : Ticks) (x y) :
    ∃ z : Set ℤ, ∀ t, t ∈ (c.sample g).area x y ↔ g.bin (t x - t y) ∈ z :=
  ⟨point g ⁻¹' (⋃ j, c.cell j),by simp [area,sample]⟩

lemma gap {C : Context} {X : Ribbon} (hx : X.Valid C)
    {p : Nat.Primes} (hp : X.ShortAt p) (k l)
    {x} (mx : x ∈ X.leaves)
    {B M : ℝ}
    (hB : ∀ i ∈ X.leaves, X.flare C k l i ≤ B)
    (hM : ∀ i ∈ X.leaves, ∀ g t, X.star.spoke i g t ≤ M)
    (g : Ticks) :
    rk ((hx.bandPrism hp k l).cut (c.area x X.star.root) -
      (hx.bandPrism hp k l).cut ((c.sample g).area x X.star.root)) ≤
    4*(B*M)*(c.size*g.h) := by
  choose a ha using fun j => BoxSector.nearEnds (c.interval j)
  obtain ⟨m,n⟩ := X.mem_leaves.mp mx
  have r := X.star.root_mem
  let w (p : c.ι × Bool) := slab x X.star.root (a p.1 p.2) g.h
  have sw j : IsSector X.star.face (w j) := .slab m r ..
  refine ((hx.bandPrism_supported hp k l).rk_gap
    (c.sector m r) ((c.sample g).sector m r) (.iUnion sw) ?_).trans ?_
  swap
  · refine ((hx.bandPrism hp k l).rk_iUnion sw).trans ((Finset.sum_le_sum
      (fun j _ => hx.bandPrism_slab hp k l m r n hB hM (a j.1 j.2) g.pos.le)).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,
      Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,size]
    exact le_of_eq (by ring)
  · intro t _ off
    rw [area, area, Set.mem_ofPred_eq,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iUnion]
    let z := t x - t X.star.root
    refine exists_congr (fun j => ha j z (point g (g.bin z)) (fun b => ?_))
    have : |z - point g (g.bin z)| ≤ g.h := by
      change |z - (g.round z + _)| ≤ _
      rw [abs_le]
      constructor <;> linarith [g.round_le z, g.lt_round_add z]
    refine lt_of_le_of_lt this ?_
    by_contra! e
    have := abs_le.mp e
    exact off (Set.mem_iUnion.mpr ⟨(j,b),
      (show z ∈ Set.Icc (a j b - g.h) (a j b + g.h) from ⟨by linarith, by linarith⟩)⟩)


def grid (z : ℝ) : Ticks :=
  ⟨0,Real.exp (-(ell c.size + z)),Real.exp_pos _⟩

lemma tiny (z) : c.size * (c.grid z).h ≤ Real.exp (-z) := by
  have n := c.nonneg
  dsimp only [grid,ell]
  rw [abs_of_nonneg n,neg_add,Real.exp_add,Real.exp_neg,Real.exp_log (by positivity),
    ← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact le_add_of_nonneg_left zero_le_one

end Etch

open Rack
variable {C : Context} {I : Type} {u : I → ℝ} {X : I → Ribbon}
variable {p : I → Nat.Primes} {k l x : I → ℝ}

variable {c : I → Etch}

private lemma quality (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (mx : ∀ i, x i ∈ (X i).leaves) (c : I → Etch) (z : I → ℝ) :
    ∃ a, ∀ i,
      let P := (hx.valid i).bandPrism (hp i) (k i) (l i)
      let y := (X i).star.root
      let h := (c i).sample ((c i).grid (z i))
      rk (P.cut ((c i).area (x i) y) - P.cut (h.area (x i) y)) ≤
        Real.exp (a*pace (u i)-z i) := by
  obtain ⟨B,bB,nB,hB⟩ := hx.flares hz.k hz.l
  obtain ⟨M,bM,nM,hM⟩ := hx.heights
  obtain ⟨a,_,b⟩ := ((ExpLin.const _ 4).mul (bB.mul bM)).bound
  refine ⟨a,fun i => ((c i).gap (hx.valid i) (hp i) (k i) (l i) (mx i)
    (fun _ _ => hB i _) (hM i) _).trans ?_⟩
  rw [sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul ((le_abs_self _).trans (b i)) ((c i).tiny _)
    (mul_nonneg (c i).nonneg (Ticks.pos _).le) (by positivity)

open Filter

private lemma affordableGrid (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (pair : ∀ i, (X i).leaves = {x i})
    (solo : ∀ i, (X i).axes C ⊆ (X i).star.face)
    (hc : ExpLin u (fun i => ell (c i).size)) :
    ∃ g, Cheap u g ∧ ∀ᶠ i in large u,
      rk (((hx.valid i).bandPrism (hp i) (k i) (l i)).cut ((c i).area (x i) (X i).star.root)
        - g i) ≤ Real.exp (-8 * pace (u i)) := by
  have mx i : x i ∈ (X i).leaves := by simp [pair]
  let z i := pace (u i)^2
  obtain ⟨a,h⟩ := quality hx hp hz mx c z
  have e := Budget.quick_speed u
  have ez : ExpLin (Budget.quick u).u z := ((lin_pace _).mono e).expLin.pow _
  let t i := (c i).grid (z i)
  have hloss : ExpLin (Budget.quick u).u (fun i => (t i).loss) := by
    simpa [Ticks.loss,t,Etch.grid] using ((hc.mono e).add ez).max (.const _ 0)
  obtain ⟨b,g,good,hg⟩ := (hx.ctrl.mono e).approx_grid pair solo hx.scalar hp
    (hz.size.mono e) (hz.k.mono e) (hz.l.mono e) hloss
    (fun i => ((c i).sample (t i)).sector ((X i).mem_leaves.mp (mx i)).1 (X i).star.root_mem)
    (fun i => ((c i).sampled ..).imp (fun _ h t _ => h t))
    ((ExpLin.const _ 2).mul ez)
  refine ⟨g,P3.Vol.Lat.plotA_cheap _ good, ?_⟩
  filter_upwards [eventually_le_pace u (a+9),eventually_le_pace u (b+9)] with i hi hj
  rw [← dist_eq_rk]
  have t1 := h i
  have t2 := hg i
  dsimp only at t1
  rw [← dist_eq_rk] at t1
  rw [Budget.quick_u, dist_comm,abs_of_nonneg (show 0 ≤ 2*z i by unfold z; positivity)] at t2
  refine (dist_triangle _ _ _).trans ((add_le_add t1 t2).trans ?_)
  have one := one_le_pace (u i)
  calc
    _ ≤ Real.exp (-9*pace (u i)) + Real.exp (-9*pace (u i)) := by
      unfold z
      gcongr <;> nlinarith
    _ ≤ _ := by
      rw [← two_mul,show -8*pace (u i) = pace (u i) + -9*pace (u i) by ring,Real.exp_add]
      gcongr
      linarith [Real.add_one_le_exp (pace (u i))]

private lemma p_price (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (pair : ∀ i, (X i).leaves = {x i})
    (hc : ExpLin u (fun i => ell (c i).size))
    (solo : ∀ i, (X i).axes C ⊆ (X i).star.face) :
    Cheap u (fun i =>
      ((hx.valid i).bandPrism (hp i) (k i) (l i)).cut ((c i).area (x i) (X i).star.root)) := by
  have b := lin_boostedScale u
  exact .bootstrapA _ (affordableGrid ((hx.comp Prod.fst).mono b)
    (fun _ => hp _) ((hz.comp _).mono b) (fun _ => pair _) (fun _ => solo _)
    ((hc.comp _).mono b))

private lemma peel_price (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (pair : ∀ i, (X i).leaves = {x i})
    (hc : ExpLin u (fun i => ell (c i).size)) :
    Cheap u (fun i =>
      ((hx.valid i).bandPrism (hp i) (k i) (l i)).cut ((c i).area (x i) (X i).star.root)) := by
  let s i : Set ℝ := (X i).star.face
  have sp : Sparse X := by
    unfold Sparse
    simp_rw [pair,Finset.coe_singleton]
    exact BoundedCard.ofSingle _
  obtain ⟨D,a⟩ := hx.carve sp.face (fun _ => Set.Subset.rfl)
  have h i : (trunk C X s i).ShortAt (p i) := hp i
  have price := p_price a.trunk_skinny h hz pair hc a.axes_trunk
  refine (a.affordable a hz.size hz.k hz.l price ?_).congr (fun i =>
    (a.more i).peel_bandPrism (h i) ..)
  exact fun i _ _ => C.inBlock_mono (a.pocket.axes i)
    ((a.more i).src.bandPrism_over (h i) _ _ _ _ _)

private lemma ghost_price (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (mx : ∀ i, x i ∈ (X i).leaves)
    (hc : ExpLin u (fun i => ell (c i).size)) :
    Cheap u (fun i =>
      ((hx.valid i).bandPrism (hp i) (k i) (l i)).cut ((c i).area (x i) (X i).star.root)) := by
  let s i : Set ℝ := {x i}
  let Y i := (X i).ghost (.finite (p i)) (s i)
  have pair i : (Y i).leaves = {x i} := by
    ext j
    rw [Finset.mem_singleton,(Y i).mem_leaves]
    exact ((X i).leaf_keep (s i)).trans
      ⟨fun e => e.2,fun e => by subst j; exact ⟨(X i).mem_leaves.mp (mx i),rfl⟩⟩
  have price := peel_price (hx.ghost _ s) (fun i => (hp i).keep _) hz pair hc
  have e i := ((hx.valid i).ghost_eq (.finite (p i)) (s i)).B (k i) (l i)
  refine price.of_eq_square e e fun i => (hx.valid i).bandPrism_ghost (s i)
    ((c i).sector ?_ (Y i).star.root_mem) (hp i) _ _
  exact ((Y i).mem_leaves.mp (show x i ∈ (Y i).leaves by simp [pair])).1

/-- Sharp price of an indicator step function of a spoke time,
on good finite bands. Only log of interval count is charged. -/
lemma Skinny.cheap_etch (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (mx : ∀ i, x i ∈ (X i).star.face)
    (hc : ExpLin u (fun i => ell (c i).size)) :
    Cheap u (fun i =>
      ((hx.valid i).bandPrism (hp i) (k i) (l i)).cut ((c i).area (x i) (X i).star.root)) := by
  refine .cases (fun i => x i = (X i).star.root) ?_ <|
    ghost_price (hx.comp Subtype.val) (fun _ => hp _) (hz.comp _)
      (fun i => (X _).mem_leaves.mpr ⟨mx _,i.property⟩) (hc.comp _)
  have e i (h : x i = (X i).star.root) :
      (c i).area (x i) (X i).star.root = Set.univ ∨
      (c i).area (x i) (X i).star.root = ∅ := by
    simp only [Etch.area,h,sub_self]
    by_cases h : (0:ℝ) ∈ ⋃ j, (c i).cell j
    · left; rw [show (0:ℝ) ∈ ⋃ j, (c i).cell j ↔ True from iff_true_intro h]; rfl
    · right; rw [show (0:ℝ) ∈ ⋃ j, (c i).cell j ↔ False from iff_false_intro h]; rfl
  refine .cases (fun i => (c i).area (x i) (X i).star.root = Set.univ)
    ((Affordable.id _).congr (fun i => ?_)) (Affordable.zero.congr (fun i => ?_))
  · rw [i.property,SectorProj.univ]
  · rw [(e _ i.val.property).resolve_left i.property, PartialSectorProj.empty]

variable {s : I → Set (ℝ → ℝ)}

private lemma Skinny.cheap_three (hx : Skinny C u X)
    (sh : ∀ i, (X i).ShortAt (p i))
    (e : Zone.Small u (fun i => port (p i) (k i) (l i)))
    {a b : I → ℝ}
    (ha : ∀ i, a i ∈ (X i).star.face)
    (hb : ∀ i, b i ∈ (X i).star.face)
    (hs : ∀ i, BoxSector {a i,b i,(X i).star.root} (X i).star.root (s i)) :
    Cheap u (fun i => ((hx.valid i).bandPrism (sh i) (k i) (l i)).cut (s i)) := by
  let r i := (X i).star.root
  choose w ord g using fun i => (hs i).shape
  let v i j : Etch := {
    ι := Unit
    cell _ := w i j
    interval _ := ord i j }
  have c (j : I → ℝ) m := hx.cheap_etch sh e (x:=j) (c:=fun i => v i (j i)) m
    (.const _ (ell (Fintype.card Unit)))
  have hr i := (X i).star.root_mem
  refine ((c a ha).comp ((c b hb).comp (c r hr))).congr fun i => ?_
  have ea := (v i (a i)).sector (ha i) (hr i)
  have eb := (v i (b i)).sector (hb i) (hr i)
  have er := (v i (r i)).sector (hr i) (hr i)
  rw [← PartialSectorProj.inter _ eb er,
    ← PartialSectorProj.inter _ ea (eb.inter er),g i]
  congr 1
  ext; simp [v,r,Etch.area]

lemma Skinny.cheap_interval (hx : Skinny C u X)
    (sh : ∀ i, (X i).ShortAt (p i))
    (e : Zone.Small u (fun i => port (p i) (k i) (l i)))
    {a b : I → ℝ}
    (ha : ∀ i, a i ∈ (X i).star.face)
    (hb : ∀ i, b i ∈ (X i).star.face)
    {w : I → Set ℝ} (ord : ∀ i, (w i).OrdConnected) :
    Cheap u (fun i =>
      ((hx.valid i).bandPrism (sh i) (k i) (l i)).cut {t | t (a i) - t (b i) ∈ w i}) := by
  refine hx.tilt sh e (A:=fun i => {a i,b i,(X i).star.root})
    (fun i => by simp [Finset.insert_subset_iff,ha,hb,(X i).star.root_mem]) (fun _ => by simp)
    (fun i => BoxSector.interval (by simp) (by simp) (ord i)) ?_
  intro J f v t l h
  exact ((hx.comp f).mono l).cheap_three (fun _ => sh _) ((e.comp f).mono l)
    (fun _ => ha _) (fun _ => hb _) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
