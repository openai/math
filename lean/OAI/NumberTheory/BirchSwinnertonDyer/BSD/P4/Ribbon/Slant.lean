module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tomorrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.ReliefSlab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cell

/-!
# Tilted interval cuts

After unary cuts are realized on Laurent systems, build approximate
comparisons by rows on successively finer grids. Total-rank convergence
on global columns. This allows extending again.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Atlantic Wide Rays Filter Topology

variable {C : Context}

namespace Valid

variable {x : Ribbon} {hx : x.Valid C} {a : Pole (Place ℚ)}

lemma Pure.fsum {K : Type} [Fintype K] {s : K → Times} {f : K → (hx.atl ⟶ hx.atl)}
    (p : ∀ k, hx.Pure (s k) (f k)) (hs : ∀ k, IsSector x.star.face (s k))
    (h : Pairwise (Function.onFun Disjoint s)) :
    hx.Pure (⋃ k, s k) (∑ k, f k) := by
  simpa using Pure.sum Finset.univ s f (fun k _ => p k) (fun k _ => hs k)
    (fun _ _ _ _ ne => h ne)

lemma Pure.reflects {s : Times} {f : hx.atl ⟶ hx.atl} (p : hx.Pure s f)
    (ha : hx.atl.wide.High a) :
    hx.Reflects s ha ((rule f).put ha) where
  yes hy g n i := by rw [rule_put, ← G.act_comp, p.yes hy g n i, rule_put]
  no hy g n i := by rw [rule_put, ← G.act_comp, p.no hy g n i, G.act_zero]

private lemma reflects_limit {ha : hx.atl.wide.High a} {s : Set ℝ}
    {i j c L : ℝ} (hj : j ∈ x.star.face) (h : Gate s c)
    (l : x.FitsWithin L)
    {y : ℕ → hx.atl.G (hx.atl.wide.E a)}
    (p : ∀ n, hx.Reflects ((Comb.mk L n).round x i j c) ha (y n))
    {z} (t : Tendsto y atTop (𝓝 z)) :
    hx.Reflects (tilt i j s) ha z where
  yes hy g ne k := by
    have even : Tendsto (fun n : ℕ => n+n) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n => Nat.le_add_right ..) tendsto_id
    refine tendsto_nhds_unique
      ((G.continuous_act _).continuousAt.tendsto.comp (t.comp even))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => Eq.symm ?_))
    exact (p _).yes hy g ne (fun _ e => Comb.upper hj h l (g.times e) ⟨n,rfl⟩ (k e))
  no hy g ne k := by
    have odd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      tendsto_atTop_mono (f := fun n => n) (fun n => by omega) tendsto_id
    refine tendsto_nhds_unique
      ((G.continuous_act _).continuousAt.tendsto.comp (t.comp odd))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => Eq.symm ?_))
    exact (p _).no hy g ne (fun _ e a => k e (Comb.lower h ⟨n,rfl⟩ a))

variable {ha : hx.atl.wide.High a}

private lemma comb_relief
    {i j c L : ℝ} (hj : j ∈ x.star.face) (l : x.FitsWithin L)
    {y : ℕ → hx.atl.G (hx.atl.wide.E a)}
    (p : ∀ n, hx.Reflects ((Comb.mk L n).round x i j c) ha (y n))
    (n : ℕ) :
    hx.InSlab i j c (Comb.mk L n).mesh (y (n+1) - y n) := by
  have mesh : (Comb.mk L (n+1)).mesh ≤ (Comb.mk L n).mesh := by
    simp [Comb.mesh]
  intro Y hy g ne k
  rw [map_sub]
  cases k with
  | inl k =>
    rw [(p (n+1)).yes hy g ne (fun _ e => Comb.below hj l (g.times e)
        ((Set.mem_Iio.mp (k e)).le.trans (sub_le_sub_left mesh _))),
      (p n).yes hy g ne (fun _ e => Comb.below hj l (g.times e) (Set.mem_Iio.mp (k e)).le),
      sub_self]
  | inr k =>
    rw [(p (n+1)).no hy g ne (fun _ e => Comb.above
        ((add_le_add le_rfl mesh).trans (Set.mem_Ioi.mp (k e)).le)),
      (p n).no hy g ne (fun _ e => Comb.above (Set.mem_Ioi.mp (k e)).le),
      sub_self]

end Valid
namespace Speed

variable {I J : Type} {u v m : I → ℝ} {N : I → ℕ}
  {X : I → Ribbon} (hx : Speed C u v X)
  {a b : I → Pole (Place ℚ)}
  {i j c L : I → ℝ}

section
variable {hx} {K : I → Type} [∀ i, Fintype (K i)]

lemma Day.sum (ha : hx.High a)
    {M : I → ℕ}
    (cnt : Relief u (fun i => (N i : ℝ) - M i) (fun i => Fintype.card (K i)))
    (hm : Poly (noon u N) (fun i => M i))
    {R : I → Raw C.R.A}
    {y : ∀ i, K i → (hx.valid i).atl.G (R i)}
    {H : ∀ i, K i → (R i ⟶ (hx.valid i).atl.wide.E (a i))}
    (d : (hx.comp Sigma.fst).Day (fun x : Σ i, K i => M x.1)
      (fun x => y x.1 x.2) (fun x => H x.1 x.2)) :
    hx.Day N (fun i => ∑ k, y i k) (fun i => ∑ k, H i k) where
  high := ha
  tame := .sum
    (moderate_of_relief ((poly_noon_right ..).sub hm)
      (cnt.mono (poly_noon ..)) (fun _ => by positivity))
    (d.tame.mono (((poly_noon ..).abs.add hm).comp Sigma.fst))
  error := by
    simp only [map_sum]
    exact dist_sum_loss cnt d.error

/-- Combine a row of cuts. Quick means each cut as an actual Laurent
endomorphism. Approximate the column of the sum endomorphism; spend
extra precision on each summand. -/
lemma Timely.sum
    (mn : Moderate u (fun i => N i))
    (ma : SmallPole Place.sizeR u a) (ha : hx.High a)
    {s : ∀ i, K i → Times}
    (hs : ∀ i k, IsSector (X i).star.face (s i k))
    (disj : ∀ i, Pairwise (Function.onFun Disjoint (s i)))
    (cnt : Relief u (fun i => -(N i : ℝ)) (fun i => Fintype.card (K i)))
    (q : (hx.comp Sigma.fst).Quick 0 (fun x : Σ i, K i => s x.1 x.2)) :
    hx.Timely 0 (fun i => ⋃ k, s i k) N ha := by
  obtain ⟨f,p,g,c,t⟩ := q
  let r : hx.Arrows := fun i => ∑ k : K i, f ⟨i,k⟩
  let M i := 2 * N i
  have mm : Moderate u (fun i => M i) := by
    simpa only [M, Nat.cast_mul, Nat.cast_ofNat] using (Moderate.const _ 2).mul mn
  obtain ⟨b,_,two⟩ := le_rate ((ExpLin.const _ 2).mul (rate_expLin v c))
  refine ⟨fun i => (rule (r i)).put (ha i),
    fun i => (Valid.Pure.fsum (fun k => p ⟨i,k⟩) (hs i) (disj i)).reflects _,
    fun i => ((hx.valid i).guarded_iff (r i)).mp (.sum _ _ (fun k _ => g ⟨i,k⟩)) (ha i),
    b, _, ma.add (hx.small_fee c (.const _ 0) mm), fun i => add_le_add le_rfl ?_, ?_⟩
  · simp only [M, Nat.cast_mul, Nat.cast_ofNat]
    exact tariff_faster (by norm_num) (two i)
  obtain ⟨H,d⟩ := t.exact_fee (.const ..) (mm.comp Sigma.fst) (ma.comp Sigma.fst) (fun _ => ha _)
  refine ⟨_, (Day.sum (H := fun i k => H ⟨i,k⟩)
    (y := fun i k => (rule (f ⟨i,k⟩)).put (ha i))
    (fun i => (ha i).mono (le_add_of_nonneg_right tariff_nonneg)) ?_ ?_ d).change ?_⟩
  · refine cnt.shift fun i => ?_
    simp only [M, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · simp only [M, Nat.cast_mul, Nat.cast_ofNat]
    exact (Poly.const _ 2).mul (poly_noon_right ..)
  · intro; simp only [r, rule_put, G.act_sum]

end

lemma timely_round
    (hi : ∀ k, i k ∈ (X k).star.face) (hj : ∀ k, j k ∈ (X k).star.face)
    (c : I → ℝ) (g : I → Comb)
    (mn : Moderate u (fun k => N k)) (n : ∀ k, (g k).N ≤ N k)
    (ml : Moderate u (fun k => (g k).L)) (l : ∀ k, 0 ≤ (g k).L)
    (ma : SmallPole Place.sizeR u a) (ha : hx.High a) :
    hx.Timely 0 (fun k => (g k).round (X k) (i k) (j k) (c k)) N ha := by
  refine Timely.sum mn ma ha (fun k => Comb.tooth_sector (hi k) (hj k))
    (fun k => Comb.disjoint_tooth ..)
    ((Comb.count ml l).shift (fun k => neg_le_neg (Nat.cast_le.mpr (n k)))) ?_
  exact (quick_root_Ico _ (fun _ => hj _) _ _).inter
    (quick_root_lt _ (fun _ => hi _) _) (fun _ => .lt (hi _) (X _).star.root_mem _)

private lemma Day.gap {hx : Speed C u v X} {R : I → Raw C.R.A}
    {y z : ∀ k, (hx.valid k).atl.G (R k)} {H K}
    (d : hx.Day N y (b:=a) H)
    (e : hx.Day (fun k => N k + 1) z (b:=b) K)
    (ma : SmallPole Place.sizeR u a) (mb : SmallPole Place.sizeR u b)
    (hi : ∀ k, i k ∈ (X k).star.face) (hj : ∀ k, j k ∈ (X k).star.face)
    (ne : ∀ k, i k ≠ j k)
    (p : ∀ k, (hx.valid k).InSlab (i k) (j k) (c k) (Real.exp (-(N k : ℝ))) (z k - y k)) :
    Relief u (fun k => N k) (fun k => dist (z k) (y k)) := by
  have poly : Poly (noon u N) (fun k => ((N k + 1 : ℕ) : ℝ)) := by
    simpa using (poly_noon_right u N).add (.const _ 1)
  have m := ma.sup mb
  have g := ((e.post_inc mb m (fun _ => le_sup_right)).earlier (fun _ => Nat.le_succ _) poly).sub
    (d.post_inc ma m (fun _ => le_sup_left))
  simp only [dist_eq_norm]
  exact hx.relief_slab hi hj ne (.of_exp (fun _ => le_rfl)) (fun _ => Real.exp_nonneg _)
    m g.high g.error p

private lemma gate_date
    (hi : ∀ k, i k ∈ (X k).star.face) (hj : ∀ k, j k ∈ (X k).star.face)
    (ne : ∀ k, i k ≠ j k)
    {s : I → Set ℝ} (h : ∀ k, Gate (s k) (c k))
    (mn : Moderate u (fun k => N k))
    (ma : SmallPole Place.sizeR u a) (ha : hx.High a) :
    hx.Timely 0 (fun k => tilt (i k) (j k) (s k)) N ha := by
  obtain ⟨l,ml,nn,fit⟩ := hx.toGeo.fitsWithin
  let w := Relief.cost u
  have eu : Poly w (fun p => u p.1) :=
    (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  have en : Moderate w (fun p => p.2) :=
    (Poly.refl _).of_le' fun _ => (abs_of_nonneg (ell_nonneg _)).le.trans
      (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨y,p,q,r,b,mb,bnd,_,d⟩ := (hx.test Prod.fst eu).timely_round (fun _ => hi _) (fun _ => hj _)
    (fun p => c p.1) (fun p => ⟨l p.1,p.2⟩) en (fun _ => le_rfl)
    ((((ml.poly.mono hx.poly).moderate).comp Prod.fst).mono eu) (fun _ => zero_le_one.trans (nn _))
    ((ma.comp Prod.fst).mono eu) (fun _ => ha _)
  let S (p : I × ℕ) := (p.1,p.2+1)
  have es : Poly w (fun p => w (S p)) := by
    refine eu.abs.add ?_
    dsimp [S]
    push_cast
    exact (en.add (.const _ 1)).ell
  have gap : Relief w Relief.step (fun x => dist (y (S x)) (y x)) :=
    d.gap (d.test S es) mb ((mb.comp S).mono es) (fun _ => hi _) (fun _ => hj _) (fun _ => ne _)
      (c := fun x => c x.1) fun x =>
        Valid.comb_relief (hx := hx.valid x.1) (ha := ha x.1)
          (i := i x.1) (j := j x.1) (c := c x.1) (L := l x.1)
          (y := fun n => y (x.1,n)) (hj _) (fit _) (fun n => p (x.1,n)) x.2
  obtain ⟨z,t,err⟩ := relief_limit
    (A := fun k => (hx.valid k).atl.G ((hx.valid k).atl.wide.E (a k)))
    (f := fun k n => y (k,n)) gap
  let date k := (k,N k)
  have ed : Poly u (fun k => w (date k)) := (Poly.refl _).abs.add mn.ell
  exact ⟨z, fun k => Valid.reflects_limit (hj k) (h k) (fit k) (fun n => p (k,n)) (t k),
    fun k => ((hx.valid k).shield_closed _).mem_of_tendsto (t k)
      (Eventually.of_forall fun n => q (k,n)),
    r, _, (mb.comp date).mono ed, fun k => bnd (date k),
    _, (d.test date ed).close (err.reindex date ed)⟩

lemma quick_gate
    (hi : ∀ k, i k ∈ (X k).star.face) (hj : ∀ k, j k ∈ (X k).star.face)
    {s : I → Set ℝ} (h : ∀ k, Gate (s k) (c k)) :
    hx.Quick 0 (fun k => tilt (i k) (j k) (s k)) := by
  apply Quick.glue (fun k => i k = j k)
  · exact Quick.trivial _ (fun k => by rw [k.property]; exact tilt_diag ..)
  · refine Quick.of_timely (fun k => tilt_sector (hi k) (hj k) (h k).interval) ?_
    intro _ r _ _ _ mn _
    exact gate_date _ (fun _ => hi _) (fun _ => hj _) (fun k => (r k).property)
      (fun _ => h _) mn

lemma quick_wall
    (hi : ∀ k, i k ∈ (X k).star.face) (hj : ∀ k, j k ∈ (X k).star.face)
    {s : I → Set ℝ} (h : ∀ k, RectSector.Wall (s k)) :
    hx.Quick 0 (fun k => tilt (i k) (j k) (s k)) := by
  obtain ⟨l,_,_,fit⟩ := hx.toGeo.fitsWithin
  choose t c g e using fun k => Gate.fit (h k) (l k)
  exact (hx.quick_gate hi hj g).congr fun k x hx =>
    (e k (fit k x hx _ (hi k) _ (hj k))).symm

/-- Tilted interval cuts are cheap. -/
theorem quick_interval {s : I → Times}
    (h : ∀ k, IntervalSector (X k).star.face (s k)) :
    hx.Quick 0 s := by
  choose i hi j hj t w ht hw e using h
  refine ((hx.quick_wall hi hj ht).inter (hx.quick_wall hj hi hw)
    (fun k => (RectSector.wall (hj k) (hi k) (hw k)).isSector)).congr ?_
  intro k x _
  rw [e]
  rfl

end Speed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
