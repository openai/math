module

public import OAI.NumberTheory.BSD.Dyad
public import OAI.NumberTheory.BSD.C04.Col

/-!
# Dyadic moving labels in the first diagram

We construct additive targets on columns together with an integer label.
For a finite set of nonzero inputs one can hit them all nontrivially
using an integer-valued form (avoid finitely many bad
values when combining forms), thus eventually also after reducing
modulo `L l`. Diagonalize over
the countable domain, so that at step `l` the targets are killed by `L l`
and each nonzero input is eventually hit nontrivially.

These targets are later pulled back by multiplication by `L l`.
-/

noncomputable section

open Filter OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C04.First.Label

variable (ι : Type*) [Fintype ι]

@[expose] public def L (l : ℕ) : ℕ := 2 ^ l

public lemma L_pos (l : ℕ) : 0 < L l := pow_pos (by decide) _
public instance (l : ℕ) : NeZero (L l) := ⟨(L_pos l).ne'⟩
public lemma L_tendsto : Tendsto L atTop atTop :=
  tendsto_atTop_mono (f := id) (fun _ => Nat.lt_two_pow_self.le) tendsto_id

private abbrev X := (ι → ℤ) × ℤ

variable {ι}
omit [Fintype ι] in
private lemma exists_form_single {x : X ι} (hx : x ≠ 0) :
    ∃ f : X ι →+ ℤ, f x ≠ 0 := by
  by_contra! h
  exact hx (Prod.ext (funext fun i => h
    ((Pi.evalAddMonoidHom _ i).comp (.fst _ _))) (h (.snd _ _)))

private lemma evPerturb (a b : ℤ) (ha : a ≠ 0) :
    ∀ᶠ n : ℤ in atTop, n * a + b ≠ 0 := by
  by_cases h : ∃ m, m * a + b = 0
  · obtain ⟨m, hm⟩ := h
    filter_upwards [eventually_ne_atTop m] with n hn he
    exact hn (mul_right_cancel₀ ha (add_right_cancel (he.trans hm.symm)))
  · exact Eventually.of_forall fun n he => h ⟨n, he⟩

omit [Fintype ι] in
private lemma exists_form (S : Finset {x : X ι // x ≠ 0}) :
    ∃ f : X ι →+ ℤ, ∀ x ∈ S, f x.val ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert z S _ ih =>
    obtain ⟨f, hf⟩ := ih
    by_cases hz : f z.val ≠ 0
    · exact ⟨f, (Finset.forall_mem_insert _ _ _).mpr ⟨hz, hf⟩⟩
    push Not at hz
    obtain ⟨g, hg⟩ := exists_form_single z.property
    have ev : ∀ᶠ n : ℤ in atTop, ∀ x ∈ S, n * f x.val + g x.val ≠ 0 :=
      S.eventually_all.mpr fun x hx => evPerturb _ _ (hf x hx)
    obtain ⟨n, hn⟩ := ev.exists
    refine ⟨n • f + g, ?_⟩
    simpa [Finset.forall_mem_insert, hz, hg] using hn

omit [Fintype ι] in
private lemma ev_exists_grid (S : Finset {x : X ι // x ≠ 0}) :
    ∀ᶠ l : ℕ in atTop, ∃ f : X ι →+ Grid (L l), ∀ x ∈ S, f x.val ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_form S
  have ev : ∀ᶠ l in atTop, ∀ x ∈ S, (f x.val).natAbs < L l :=
    S.eventually_all.mpr fun _ _ => L_tendsto.eventually (eventually_gt_atTop _)

  filter_upwards [ev] with l hl
  refine ⟨Grid.ofPair.toAddMonoidHom.comp (((Int.castAddHom _).comp f).prod 0), ?_⟩
  intro x hx he
  change Grid.ofPair ((f x.val : ZMod (L l)), 0) = 0 at he
  rw [map_eq_zero_iff _ Grid.ofPair.injective] at he
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (show (f x.val : ZMod (L l)) = 0 from congrArg Prod.fst he)
  exact (hl x hx).not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hd (hf x hx))

variable (ι) in
private lemma exists_grid_seq :
    ∃ f : ∀ l, X ι →+ Grid (L l), ∀ x ≠ 0, ∀ᶠ l in atTop, f l x ≠ 0 := by
  classical
  let : Nonempty {x : X ι // x ≠ 0} := ⟨(0,1), by simp⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {x : X ι // x ≠ 0}
  let S (n : ℕ) := (Finset.range n).image e
  let P l n := ∃ f : X ι →+ Grid (L l), ∀ x ∈ S n, f x.val ≠ 0
  have hP (l) : P l (Nat.findGreatest (P l) l) :=
    Nat.findGreatest_spec (Nat.zero_le _) (show P l 0 from ⟨0, by simp [S]⟩)
  unfold P at hP
  choose f hf using hP
  refine ⟨f, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := he ⟨x,hx⟩
  filter_upwards [eventually_ge_atTop (n+1), ev_exists_grid (S (n+1))] with l hl hPl
  exact hf l ⟨x,hx⟩ (Finset.mem_image.mpr ⟨n,
    Finset.mem_range.mpr (Nat.le_findGreatest (P := P l) hl hPl), hn⟩)

variable (ι) in
/-- Additive targets on columns together with a label. -/
public def mu (l : ℕ) : ((ι → ℤ) × ℤ) →+ Pt :=
  (grid (L l)).subtype.comp ((exists_grid_seq ι).choose l)

public lemma mu_grid (l : ℕ) (x : (ι → ℤ) × ℤ) : mu ι l x ∈ grid (L l) :=
  ((exists_grid_seq ι).choose l x).prop

public lemma mu_ev {x : (ι → ℤ) × ℤ} (hx : x ≠ 0) :
    ∀ᶠ l in atTop, mu ι l x ≠ 0 := by
  filter_upwards [(exists_grid_seq ι).choose_spec x hx] with l hl he
  exact hl (Subtype.ext he)


variable {l : ℕ} {v : Col ι} {k : ℤ}

@[expose] public def target (l : ℕ) (v : Col ι) (k : ℤ) : Pt := mu ι l (v,k)

public lemma target_grid (l : ℕ) (v : Col ι) (k : ℤ) : target l v k ∈ grid (L l) :=
  mu_grid ..

public lemma target_dyad (l : ℕ) (v : Col ι) (k : ℤ) : target l v k ∈ dyad :=
  grid_le_dyad _ (target_grid ..)

@[simp]
public lemma target_neg (l : ℕ) (v : Col ι) (k : ℤ) :
    target l (-v) (-k) = -target l v k := map_neg (mu ι l) (v.entry, k)

public lemma target_ev (v : Col ι) (k : ℤ) : ∀ᶠ l in atTop, target l v k ≠ 0 := by
  apply mu_ev
  intro h
  obtain ⟨i, hi⟩ := v.exists_ne_zero
  exact hi (congrFun (congrArg Prod.fst h) i)

/-- The `L`-division points of the target. -/
public def divs (l : ℕ) (v : Col ι) (k : ℤ) : Finset Pt :=
  Finset.univ.map
    ⟨fun x : Grid (L l) => x.val + DivisibleBy.div (target l v k) (L l),
     fun _ _ h => Subtype.ext (add_right_cancel h)⟩

public lemma card_divs (l : ℕ) (v : Col ι) (k : ℤ) : (divs l v k).card = L l ^ 2 := by
  simp [divs, Grid.card]

public lemma mem_divs {x : Pt} : x ∈ divs l v k ↔ L l • x = target l v k := by
  let y := DivisibleBy.div (target l v k) (L l)
  have hy : L l • y = target l v k := DivisibleBy.div_cancel _ (NeZero.ne _)
  rw [divs, Finset.mem_map]
  constructor
  · rintro ⟨z, -, rfl⟩
    change L l • (z.val + y) = _
    rw [smul_add, hy, mem_grid.mp z.property, zero_add]
  · intro hx
    exact ⟨⟨x - y, by rw [mem_grid, smul_sub, hx, hy, sub_self]⟩,
      Finset.mem_univ _, sub_add_cancel _ _⟩

public lemma divs_grid {x : Pt} (hx : x ∈ divs l v k) : x ∈ grid (L l ^ 2) := by
  rw [mem_grid, sq, mul_smul, mem_divs.mp hx]
  exact target_grid ..

public lemma divs_dyad {x : Pt} (hx : x ∈ divs l v k) : x ∈ dyad :=
  grid_le_dyad (l * 2) (by rw [pow_mul]; exact divs_grid hx)

public lemma ev_disjoint_divs (v : Col ι) {k k' : ℤ} (h : k ≠ k') :
    ∀ᶠ l in atTop, Disjoint (divs l v k) (divs l v k') := by
  have hn : ((v.entry, k) : (ι → ℤ) × ℤ) - (v.entry, k') ≠ 0 :=
    sub_ne_zero.mpr fun h' => h (congrArg Prod.snd h')
  filter_upwards [mu_ev hn] with l hl
  refine Finset.disjoint_left.mpr fun _ hx hx' => hl ?_
  rw [map_sub, sub_eq_zero]
  exact (mem_divs.mp hx).symm.trans (mem_divs.mp hx')

public lemma ev_notMem_divs (v : Col ι) (k : ℤ) (x : Pt) :
    ∀ᶠ l in atTop, x ∉ divs l v k := by
  by_cases hx : x ∈ dyad
  · filter_upwards [target_ev v k, Dyad.eventually_mem_grid ⟨x,hx⟩] with l hl hx' h
    exact hl ((mem_divs.mp h).symm.trans hx')
  · exact Eventually.of_forall fun _ h => hx (divs_dyad h)

@[expose] public def Hit (l : ℕ) (w : Wall ι) (x : ι → Pt) : Prop :=
  L l • (∑ i, w.col i • x i) = target l w.col w.label

public lemma hit_wall (l : ℕ) (v : Col ι) (k : ℤ) (x : ι → Pt) :
    Hit l (v.wall k) x ↔ (∑ i, v i • x i) ∈ divs l v k := by
  rw [Hit, mem_divs]
  rcases Col.wall_eq_wall.mp (v.wall k).wall_col with ⟨hv,hk⟩ | ⟨hv,hk⟩
  · rw [hv,hk]
  · simp [hv,hk]

end OAI.NumberTheory.BSD.C04.First.Label
