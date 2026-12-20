module
public import OAI.NumberTheory.BSD.C02.Tent.Sheet
public import OAI.NumberTheory.BSD.C02.Model.Active
import Mathlib.Analysis.PSeries
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Tiling by cells

We construct representatives from a finite collection of rows per
cell at each level, using tents approximating plateaus. We allow
suppressing the profiles on exceptional cells. Includes estimates
for the box-to-digit approximation. We also prove the shear
criterion: a tensor (with cart caption) prepaying all row-tests
under a given lift grants a shear invisibly.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Momentum Plane
open MeasureTheory Set Filter
open scoped Topology

variable {s : Scale} {K : NF} {v : K.Pl} {p : Nat.Primes}
variable {T : Tower v} {X Y : Coord s} {k : ℕ} {n : ℕ+} {h : ℝ}

/-! ## Cell plateaus -/

/-- Thin edge regions. -/
def thin (p : Nat.Primes) (n : ℕ+) : Set ℝ :=
  ⋃ c : Cell n,
    Icc (c.left p) (c.left p + 1/n^4) ∪ Icc (c.right p - 1/n^4) (c.right p)

theorem thin_bound (p : Nat.Primes) (n : ℕ+) :
    volume (thin p n) ≤ ENNReal.ofReal (2 * (1/(n:ℝ)^3)) := by
  apply (measure_iUnion_fintype_le ..).trans
  apply (Finset.sum_le_sum (fun _ _ => measure_union_le _ _)).trans
  simp only [Real.volume_Icc, add_sub_cancel_left, sub_sub_cancel, Finset.sum_const, Finset.card_univ,
    Cell, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  field_simp
  norm_num

theorem rich_thick (p : Nat.Primes) : Rich (fun n r => r ∉ thin p n) := by
  have s : Summable (fun n : ℕ+ => 2 * (1/(n:ℝ)^3)) :=
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).subtype _).mul_left 2
  have f := ae_finite_setOfPred_mem
    ((lt_of_le_of_lt (ENNReal.tsum_le_tsum (thin_bound p))
      (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) s];
          exact ENNReal.ofReal_lt_top)).ne)
  apply (withDensity_absolutelyContinuous volume _).ae_le
  filter_upwards [f] with r hr
  obtain ⟨b,hb⟩ := hr.bddAbove
  filter_upwards [eventually_ge_atTop (⟨b.val+1, by omega⟩ : ℕ+)] with n hn g
  exact (show b < n from hn).not_ge (hb g)

/-- A plateau inside one cell. -/
structure Plateau (T : Tower v) (h : ℝ) (c : Cell n) (f : ℝ → ℝ) : Prop where
  tent : IsTent ((n:ℝ)^10) f
  le (r) : f r ≤ depth T h c
  supp {r} : 0 < f r → r ∈ Ioo (c.left v.1) (c.right v.1)
  approx {r} : r ∈ box v.1 c → r ∉ thin v.1 n → depth T h c ≤ (n:ℝ)^6 → depth T h c ≤ f r + 1

theorem plateau_exists (T : Tower v) (h : ℝ) (c : Cell n) :
    ∃ f, Plateau T h c f := by
  obtain ⟨f, hf, s, a⟩ := IsTent.ramp (f := fun _ => depth T h c) (B := (n:ℝ)^10)
    (by positivity) (c.left_pos v.1) (fun _ _ => by rw [sub_self]; positivity) zero_lt_one (c.right v.1)
  refine ⟨f,hf,fun r => ?_, fun p => (s _ p).1, ?_⟩
  · exact (le_or_gt (f r) 0).elim (fun e => e.trans (depth_nonneg ..)) (fun e => (s _ e).2)
  · intro r hr t b
    have l : c.left v.1 + 1/(n:ℝ)^4 < r :=
      lt_of_not_ge (fun h => t (mem_iUnion.mpr ⟨c, Or.inl ⟨hr.1,h⟩⟩))
    have g : r < c.right v.1 - 1/(n:ℝ)^4 :=
      lt_of_not_ge (fun h => t (mem_iUnion.mpr ⟨c, Or.inr ⟨h,hr.2.le⟩⟩))
    rw [show (n:ℝ)^6 = (n:ℝ)^10 * (1/(n:ℝ)^4) by field_simp] at b
    exact a r (b.trans (mul_le_mul_of_nonneg_left (by cash only [l]) (by positivity)))
      (b.trans (mul_le_mul_of_nonneg_left (by cash only [g]) (by positivity)))

open scoped Classical in
/-- Cell profile; suppressed when `keep` is false. -/
def plate (T : Tower v) (h : ℝ) (c : Cell n) (keep : Prop) :=
  if keep then (plateau_exists T h c).choose else fun _ => 0

variable {c : Cell n} {keep : Prop}

theorem plate_yes (hc : keep) : Plateau T h c (plate T h c keep) := by
  rw [plate, ite_eq_left hc]
  exact (plateau_exists ..).choose_spec

theorem plate_no (hc : ¬ keep) : plate T h c keep = fun _ => 0 := by
  rw [plate, ite_eq_right hc]

theorem plate_tent : IsTent ((n:ℝ)^10) (plate T h c keep) := by
  by_cases hc : keep
  · exact (plate_yes hc).tent
  rw [plate_no hc]
  exact .zero

theorem plate_le (r : ℝ) : plate T h c keep r ≤ depth T h c := by
  by_cases hc : keep
  · exact (plate_yes hc).le r
  rw [plate_no hc]
  exact depth_nonneg ..

theorem plate_pos {r} (hr : 0 < plate T h c keep r) :
    keep ∧ r ∈ box v.1 c ∧ r ∈ band v.1 1 := by
  have hc : keep := by by_contra g; rw [plate_no g] at hr; exact (lt_irrefl _ hr).elim
  have s := (plate_yes hc).supp hr
  rw [band, mul_one]
  exact ⟨hc, Ioo_subset_Ico_self s, Ioo_subset_Ioo (c.one_le_left _) (c.right_le _) s⟩

/-! ## Tiling -/

structure Tile (T : Tower v) (X : Coord s) (k : ℕ) (n : ℕ+) where
  ι : Type
  [fin : Fintype ι]
  test : ι → (X n → T.R n) →ₗ[T.R n] T.R n

attribute [instance] Tile.fin

def Tile.row (a : Tile T X k n) (i : a.ι) : (T.P n).Row (X n → T.R n) := ⟨n.val*k, a.test i⟩

def Tile.ker (a : Tile T X k n) (h : ℝ) (c : Cell n) :=
  (T.P n).rowKer a.row fun _ => T.d h n c

abbrev Mosaic (T : Tower v) (X : Coord s) (k : ℕ) :=
  (n : ℕ+) → Cell n → Tile T X k n

abbrev Mask := (n : ℕ+) → Cell n → Prop

/-- Cells to keep; eventually all cells meeting a rich set must be kept. -/
def Allowed (p : Nat.Primes) (m : Mask) : Prop :=
  ∃ W, Rich W ∧ ∀ᶠ n in divF, ∀ c r, r ∈ box p c → W n r → m n c

theorem allowed_all : Allowed p (fun _ _ => True) :=
  ⟨_, rich_thick p, .of_forall fun _ _ _ _ _ => trivial⟩

namespace Mosaic

variable (a : Mosaic T X k) (h) (m : Mask)

/-- Per-cell rows combined into a single representative using plateaus.
All rows present in one list, even though a given frequency sees at
most one tile's nonzero profiles. -/
def weave : Draft T X k := fun n => {
  ι := (c : Cell n) × (a n c).ι
  row := fun i => (a n i.1).row i.2
  prec := fun _ => rfl
  f := fun r i => plate T h i.1 (m n i.1) r
  cont := continuous_pi (fun _ => plate_tent.continuous)
  off hr _ := le_of_not_gt fun g => hr.asymm (zero_lt_one.trans (plate_pos g).2.2.1)
  dep := fun c i => if i.1 = c then T.d h n c else 0
}

theorem tents (n : ℕ+) : (a.weave h m n).Tents where
  tent _ := plate_tent
  supp _ _ hr := le_antisymm
    (le_of_not_gt fun g => hr (plate_pos g).2.2)
    (plate_tent.nonneg _)

theorem kernel (n : ℕ+) (c) :
    (a.weave h m n).kernel c = (a n c).ker h c := by
  ext
  rw [Sheet.kernel, Tile.ker, RingPrism.mem_rowKer, RingPrism.mem_rowKer]
  dsimp [weave]
  refine ⟨fun h i => by simpa using h ⟨c,i⟩, ?_⟩
  rintro g ⟨c',i⟩
  by_cases e : c' = c
  · subst c'; simpa using g i
  · rw [ite_eq_right e, RingPrism.gridBox, pow_zero, show Ideal.span {_,_} = ⊤ from
      (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))]
    trivial

/-- Tiles characterize given lattice at duration h. -/
def Covers (U : T.Lat X k) : Prop :=
  ∀ᶠ n in divF, ∀ c, (a n c).ker h c = U.app n c

theorem models {U : T.Lat X k} (hc : a.Covers h U) (hh : 0 ≤ h) (hm : Allowed v.1 m) :
    (a.weave h m).Models U where
  fits := by
    refine ⟨_, topDepth_nonneg hh v.1, (depth_bound T hh).mono fun n b => ⟨?_, ?_⟩⟩
    · intro r _ i
      change |plate T h i.1 (m n i.1) r| ≤ _
      rw [abs_of_nonneg (plate_tent.nonneg _)]
      exact (plate_le _).trans (b _)
    · intro c i
      unfold Sheet.val
      dsimp [weave]
      split
      · exact b c
      simp [topDepth_nonneg hh v.1]
  kernel := hc.mono fun n e c => (a.kernel h m _ _).trans (e c)
  close := by
    obtain ⟨w,rich,keep⟩ := hm
    refine ⟨_, rich.and (rich_thick v.1), fun ε hε => ?_⟩
    filter_upwards [keep, depth_bound T hh, tendsto_real.eventually (eventually_ge_atTop (topDepth v.1 h)),
      tendsto_real.eventually (eventually_ge_atTop (1/ε))] with n g b nD nε c r hr good i
    have hk := g c r hr good.1
    rcases i with ⟨c',j⟩
    dsimp [weave, Sheet.val]
    by_cases e : c' = c
    · subst c'
      rw [ite_eq_left rfl]
      change |plate T h c (m n c) r - depth T h c| ≤ _
      have bd : depth T h c ≤ (n:ℝ)^6 :=
        ((b c).trans (mul_le_mul_of_nonneg_left nD (by positivity))).trans (by
          rw [←sq]
          exact pow_le_pow_right₀ (by exact_mod_cast n.pos) (by decide))
      have p := plate_yes (T:=T) (h:=h) (c:=c) hk
      cash only [p.le r, p.approx hr good.2 bd, nε, hε]
    · have z : plate T h c' (m n c') r = 0 :=
        le_antisymm (le_of_not_gt fun pos =>
          disjoint_left.mp (Cell.pairwise_Ico v.1 n e) (plate_pos pos).2.1 hr) (plate_tent.nonneg _)
      rw [ite_eq_right e, z, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
      positivity

theorem exists_rep [Timbre] [RunFacts] [Synthesis] {U : T.Lat X k}
    (hc : a.Covers h U) (hh : 0 ≤ h) (hm : Allowed v.1 m) :
    ∃ z, Rep U z ∧ (a.weave h m).Render z := by
  obtain ⟨z,r⟩ := Draft.render _ (a.tents h m)
  exact ⟨z, ⟨_, a.models h m hc hh hm, r⟩, r⟩

end Mosaic

namespace Tile

def empty (T : Tower v) (X : Coord s) (k : ℕ) (n : ℕ+) : Tile T X k n where
  ι := Empty
  test := Empty.elim

theorem ker_empty : (empty T X k n).ker h c = ⊤ :=
  top_unique fun _ _ => (RingPrism.mem_rowKer _).mpr (fun i => Empty.elim i)

theorem mosaic {P : ∀ n, Cell n → Tile T X k n → Prop}
    (h : ∀ᶠ n in divF, ∀ c, ∃ a, P n c a) :
    ∃ a : Mosaic T X k, ∀ᶠ n in divF, ∀ c, P n c (a n c) := by
  have this (n c) : ∃ a, (∃ b, P n c b) → P n c a := by
    by_cases h : ∃ b, P n c b
    · exact ⟨_, fun _ => h.choose_spec⟩
    exact ⟨empty .., fun e => (h e).elim⟩
  choose a ha using this
  exact ⟨a, h.mono fun n g c => ha n c (g c)⟩

theorem cover [RingPrism.RowFacts] [BoxFacts] {U : T.Lat X k}
    (hu : T.anchor X k h ≤ U) : ∃ a : Mosaic T X k, a.Covers h U := by
  unfold Mosaic.Covers
  refine mosaic (P := fun n c a => a.ker h c = U.app n c) ?_
  rw [Tower.anchor_le_iff] at hu
  filter_upwards [hu] with n hn c
  have g := hn c
  rw [rect_eq] at g
  obtain ⟨ι, _, r, rk, eq⟩ := RingPrism.exists_rows _ _ _ _ g
  let a : Tile T X k n := { ι := ι, fin := Fintype.ofFinite _, test := fun i => (r i).y }
  have ar : a.row = r := by
    funext i
    change RingPrism.Row.mk (n.val*k) (r i).y = r i
    rw [←rk i]
  exact ⟨a, by rw [ker, ar, eq]⟩

/-- Add to the source tile all target tests pulled back along f. -/
def boost (f : Tbl Y X ℤ) (a : Tile T X k n) (b : Tile T Y k n) : Tile T X k n where
  ι := a.ι ⊕ b.ι
  test := Sum.elim a.test fun i => (b.test i).comp (T.act f n)

theorem ker_boost (f : Tbl Y X ℤ) (a : Tile T X k n) (b : Tile T Y k n) :
    (a.boost f b).ker h c = a.ker h c ⊓ (b.ker h c).comap (T.act f n) := by
  ext
  simp only [Submodule.mem_inf, Submodule.mem_comap, ker, RingPrism.mem_rowKer]
  exact Sum.forall

end Tile

/-- Rows for B are present on A, precomposed with f. This is the
combinatorial criterion we use to realize a matrix shear. -/
def Sheet.Prepares (A : Sheet T X k n) (f : Tbl Y X ℤ) (B : Sheet T Y k n) : Prop :=
  ∀ i, ∃ j, (A.row j).y = (B.row i).y.comp (T.act f n) ∧ ∀ r, A.f r j = B.f r i

section
variable [RingPrism.RowFacts] [BoxFacts] [Timbre] [RunFacts] [Synthesis]

theorem rep_exists (U : T.Lat X k) : ∃ z, Rep U z := by
  obtain ⟨h,hh,hu⟩ := U.exists_anchor
  obtain ⟨a,ha⟩ := Tile.cover hu
  obtain ⟨z,hz,_⟩ := a.exists_rep h _ ha hh allowed_all
  exact ⟨z,hz⟩

theorem paired {U : T.Lat X k} {V : T.Lat Y k} {f : Tbl Y X ℤ} (e : U ≤ V.comap f) :
    ∃ x y, ∃ (A : Draft T X k) (B : Draft T Y k),
      Rep U x ∧ Rep V y ∧ A.Render x ∧ B.Render y ∧ ∀ n, (A n).Prepares f (B n) := by
  obtain ⟨h₁,hh₁,hu⟩ := U.exists_anchor
  obtain ⟨h₂,_,hv⟩ := V.exists_anchor
  let h := max h₁ h₂
  have hh : 0 ≤ h := hh₁.trans (le_max_left ..)
  obtain ⟨a,ha⟩ := Tile.cover ((T.anchor_anti X k (le_max_left h₁ h₂)).trans hu)
  obtain ⟨b,hb⟩ := Tile.cover ((T.anchor_anti Y k (le_max_right h₁ h₂)).trans hv)
  let g : Mosaic T X k := fun n c => (a n c).boost f (b n c)
  have hg : g.Covers h U := by
    filter_upwards [ha, hb, Tower.Lat.le_def.mp e, V.eventually_comap f] with n a b e d c
    unfold g h
    rw [Tile.ker_boost, a, b, ← d]
    exact inf_eq_left.mpr (e c)
  obtain ⟨x,hx,ax⟩ := g.exists_rep _ _ hg hh allowed_all
  obtain ⟨y,hy,by'⟩ := b.exists_rep _ _ hb hh allowed_all
  exact ⟨x,y,_,_,hx,hy,ax,by',fun _ ⟨c,i⟩ => ⟨⟨c,Sum.inr i⟩, rfl, fun _ => rfl⟩⟩

end

/-! ## One-sided approximation for box requests

On an active cell, want to stay under a shifted version of the
box flare. The duration depth suffices on the whole cell unless
the cell is very close to a band endpoint (after shifting);
so we can just suppress whole cells where it fails.
-/

private theorem Rich.all {α : Type} {S : Set α} (hs : S.Finite) {W : α → ℕ+ → ℝ → Prop}
    (h : ∀ i ∈ S, Rich (W i)) : Rich (fun n r => ∀ i ∈ S, W i n r) := by
  unfold Rich
  simp_rw [eventually_all_finite hs]
  exact h

namespace BandKeep

/-- Away from endpoint x. -/
private def Away (p : Nat.Primes) (x : ℝ) (n : ℕ+) (r : ℝ) :=
  Cell.width p n + p.val / (n:ℝ) ≤ |r-x|

private theorem rich_away (p : Nat.Primes) (x : ℝ) : Rich (Away p x) := by
  have t : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr (tendsto_atTop.mpr (fun b =>
      (eventually_ge_atTop (⟨b+1,by omega⟩ : ℕ+)).mono fun _ h => (Nat.le_succ _).trans h))
  have ne : ∀ᵐ r ∂rayLaw, r ≠ x := by simp [ae_iff]
  have l : Tendsto (fun n => Cell.width p n + p.val / (n:ℝ)) atTop (𝓝 0) :=
    (add_zero (0:ℝ)) ▸ ((tendsto_const_nhds.div_atTop t).add (tendsto_const_nhds.div_atTop t))
  exact ne.mono fun _ hr => l.eventually (ge_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hr)))

private theorem room {a b D r x : ℝ} (hd : 0 < D)
    (ha : Away p (a / D) n r) (hb : Away p (b / D) n r)
    (hr : r ∈ box p c) (active : D * c.left p ∈ Ico a b) (hx : x ∈ box p c) :
    D*x ≤ n * (D*x-a) ∧ D*x ≤ n * (b-D*x) := by
  rw [Away, ← c.right_sub_left] at ha hb
  have l := (div_le_iff₀' hd).mpr active.1
  have u := (lt_div_iff₀' hd).mpr active.2
  have pp : 0 < p.val / (n:ℝ) := div_pos (by exact_mod_cast p.property.pos) (by positivity)
  have la : p.val / (n:ℝ) ≤ x - a/D := by cash only [hr.1, hr.2, hx.1, l, ha]
  have ub : p.val / (n:ℝ) ≤ b/D - x := by cash only [hr.1, hr.2, hx.2, u, hb, pp]
  have w (z : ℝ) (h : p.val / (n:ℝ) ≤ z) : D*x ≤ n * (D*z) := by
    rw [mul_left_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (((Cell.Ico_subset p c hx).2.le).trans
      ((div_le_iff₀' (by positivity : (0:ℝ) < n)).mp h)) hd.le
  simpa only [mul_sub, mul_div_cancel₀ _ hd.ne'] using And.intro (w _ la) (w _ ub)

private theorem under {a b D r x : ℝ} (hd : 0 < D)
    (ha : Away v.1 (a / D) n r) (hb : Away v.1 (b / D) n r)
    (hr : r ∈ box v.1 c) (active : D * c.left v.1 ∈ Ico a b) (hx : x ∈ box v.1 c)
    (pa : 0 < a) (ph : 0 ≤ h)
    (g : depth T h c + h / D ≤ n * c.left v.1 * h) :
    D * depth T h c ≤ n * h * flare a b n (D*x) := by
  have l := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hx.1 hd.le).trans
    (le_flare_add pa (room hd ha hb hr active hx).1 (room hd ha hb hr active hx).2))
    (show 0 ≤ n * h by positivity)
  rw [mul_add, show n * h * (1/(n:ℝ)) = h by field_simp] at l
  have g' := mul_le_mul_of_nonneg_left g hd.le
  rw [mul_add, mul_div_cancel₀ _ hd.ne'] at g'
  exact le_of_add_le_add_right ((g'.trans_eq (by ring)).trans l)

end BandKeep

/-- Keep a cell if, for every active shift, the duration depth
fits under the corresponding shifted box profile there. -/
def bandMask (T : Tower v) (h : ℝ) (I : Band) : Mask := fun n c =>
  ∀ j : ℤ, Active v.1 I j (c.left v.1) → ∀ r ∈ box v.1 c,
    (v.1.val : ℝ)^j * depth T h c ≤ n * h * flare I.upper⁻¹ I.lower⁻¹ n ((v.1.val:ℝ)^j * r)

open BandKeep in
theorem bandMask_allowed (T : Tower v) (hh : 0 < h) (I : Band) :
    Allowed v.1 (bandMask T h I) := by
  have s := finite_active v.1 I
  let D (j : ℤ) := (v.1.val : ℝ)^j
  refine ⟨_, Rich.all s (fun j _ =>
    (rich_away v.1 (I.upper⁻¹ / D j)).and (rich_away v.1 (I.lower⁻¹ / D j))), ?_⟩
  filter_upwards [(eventually_all_finite s).mpr (fun j _ => T.d_short h hh (h / D j))]
    with n g c r hr w j active x hx
  have mem : ∃ r ∈ Icc 1 (v.1.val : ℝ), Active v.1 I j r :=
    ⟨_, Ico_subset_Icc_self (c.left_mem _), active⟩
  exact under (D := D j) (zpow_pos (by exact_mod_cast v.1.property.pos) _)
    (w j mem).1 (w j mem).2 hr active hx (inv_pos.mpr I.upper_pos) hh.le (g j mem c)

end OAI.NumberTheory.BSD.C02.Tent

/-! ## Shear algebra -/
namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Filter

variable {s : Scale} {K : NF} {v : K.Pl} {p : Nat.Primes}
variable {T : Tower v} {X Y : Coord s} {k : ℕ} {n d : ℕ+}

variable [Timbre] [RunFacts] [Charge]

omit [Charge] in
private theorem pay_perm {α : Type} [Finite α] (C : Cart p α) (e : Equiv.Perm α)
    (h : C.Gives (C.pull e)) : (C.pull e.symm).Equiv C := by
  apply Cart.Equiv.of
  · simpa only [←Cart.pull_comp, Equiv.self_comp_symm, Cart.pull_id] using h.pull e.symm
  · have a (k : ℕ) : C.Gives (C.pull (e ^ k)) := by
      induction k with
      | zero => rw [pow_zero, Equiv.Perm.coe_one, Cart.pull_id]; exact .refl
      | succ k ih =>
        rw [pow_succ, Equiv.Perm.coe_mul, Cart.pull_comp]
        exact h.trans (ih.pull _)
    change C.Gives (C.pull ⇑(e⁻¹))
    have g : e ^ (orderOf e - 1) * e = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos e), pow_orderOf_eq_one]
    rw [←eq_inv_of_mul_eq_one_left g]
    exact a _

namespace Sheet

variable {α : Type}

def ask (A : Sheet T X k n) (d : ℕ+) (i : A.ι) (f : α → X n → ℤ) : Cart v.1 α :=
  digit 0 (fun a => (T.P n).map ((A.row i).y (fun j => (f a j : T.R n)))) (n.val*k)
    ((shellAt v.1 1 d).indicator fun q => A.f (freq d q) i)

/-- Source cart grants each row test on a specified lift. -/
def Prepaid (A : Sheet T X k n) (d : ℕ+) (C : Cart v.1 α) (f : α → X n → ℤ) : Prop :=
  ∀ i, C.Gives (A.ask d i f)

variable (A : Sheet T X k n)

omit [Timbre] [RunFacts] [Charge] in
theorem cart_eq (d : ℕ+) : A.cart d 0 = hold v.1 0 lift + ∑ i, A.ask d i lift := by
  unfold cart RingPrism.cartRows ask
  simp_rw [A.prec]

omit [Charge] in
theorem prepaid_lift (d : ℕ+) : A.Prepaid d (A.cart d 0) lift := by
  let := (ticker v.1 X k n).fin
  rw [cart_eq]
  exact fun i => .inr (.single (Finset.mem_univ i))

variable {A} [Finite α] {C : Cart v.1 α} {f g : α → X n → ℤ}

theorem Prepaid.add (h : A.Prepaid d C f) (h' : A.Prepaid d C g) :
    A.Prepaid d C (f+g) := by
  intro i
  apply ((h i).join (h' i)).trans
  unfold ask
  have e a :
      (fun j => ((f+g) a j : T.R n)) =
        (fun j => (f a j : T.R n)) + (fun j => (g a j : T.R n)) :=
    funext (fun _ => Int.cast_add ..)
  simp_rw [e, map_add]
  exact Charge.digit_add ..

def readLift (p : Nat.Primes) (X : Coord s) (k : ℕ) (x : X n → ℤ) : ticker p X k n :=
  fun i => (x i : ZMod ((Modulus.digit p k).val n))

theorem prepaid_vanish (s : C.Gives (hold v.1 0 id))
    (e : ∀ a, readLift v.1 X k (f a) = fun _ => 0) :
    A.Prepaid d C f := by
  intro i
  unfold ask
  refine Cart.Gives.trans ?_ (Charge.digit_dvd _ _ _ (fun a => ?_) _).given
  · exact s.held (fun a b (h : a = b) => by rw [h])
  · let m := (Modulus.digit v.1 k).val n
    choose z hz using (fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd (f a j) m).mp (congrFun (e a) j))
    have w : (fun j => (f a j : T.R n)) = (m : T.R n) • (fun j => (z j : T.R n)) := by
      ext; simp [hz]
    rw [w, LinearMap.map_smul, smul_eq_mul, map_mul, map_natCast, show m = _ from Modulus.digit_val _ _ _,
      Nat.cast_pow]
    exact dvd_mul_right ..

theorem Prepaid.cast (h : A.Prepaid d C f) (s : C.Gives (hold v.1 0 id))
    (e : ∀ a, readLift v.1 X k (f a) = readLift v.1 X k (g a)) :
    A.Prepaid d C g := by
  rw [← add_sub_cancel f g]
  exact h.add (prepaid_vanish s (fun a => by
    funext j
    simp only [readLift, Pi.sub_apply, Int.cast_sub, sub_eq_zero]
    exact congrFun (e a).symm j))

omit [Timbre] [RunFacts] [Charge] [Finite α] in
theorem pull_ask (i : A.ι) {β : Type} (p : β → α) :
    (A.ask d i f).pull p = A.ask d i (f ∘ p) := Cart.pull_digit ..

omit [Charge] in
theorem Prepaid.of_pull (h : A.Prepaid d C f)
    {β : Type} [Finite β] (p : β → α) {D : Cart v.1 β} (g : D.Gives (C.pull p)) :
    A.Prepaid d D (f ∘ p) := by
  intro i; rw [←pull_ask]; exact g.trans ((h i).pull p)

theorem Prepaid.gives (h : A.Prepaid d C f) (s : C.Gives (hold v.1 0 id))
    (p : α → ticker v.1 X k n)
    (e : ∀ a, readLift v.1 X k (f a) = p a) :
    C.Gives ((A.cart d 0).pull p) := by
  rw [cart_eq, Cart.pull_add, Cart.pull_hold, Cart.pull_sum]
  simp_rw [pull_ask]
  exact .join (s.held (fun a b (g : a = b) => by rw [g]))
    (.collect fun i _ => h.cast s (fun a => (e a).trans (funext (cast_lift (p a))).symm) i)

end Sheet

/-- Single-level shear criterion. The source tensor grants row tests
on integer lifts of values for the shear. -/
theorem shear_fix {R : HeckeWeil.Ent.Reg s.ent}
    {A : Sheet T X k n} {z : Pouch v.1 (letter R n)} {w : Pouch v.1 (ticker v.1 X k n)}
    {C r} (hz : Caption z 0 C r) (hw : A.Shows d w)
    {g : letter R n → X n → ℤ} (h : A.Prepaid d C g)
    {f : HeckeWeil.Ent.Value R (X.lab (.digit v.1 k))}
    (e : ∀ a, Sheet.readLift v.1 X k (g a) = f n a) :
    Silk.bell v.1 (fun t => ((z t).kron (w t)).reindex (HeckeWeil.Ent.Gate.shear f n)) =
      Silk.bell v.1 (fun t => (z t).kron (w t)) := by
  let := (letter R n).fin
  let := (ticker v.1 X k n).fin
  have c := hz.kron (hw 0)
  apply c.fix
  apply pay_perm
  rw [Cart.pull_add, ←Cart.pull_comp, ←Cart.pull_comp]
  refine Cart.Gives.join Cart.Gives.left
    (((A.prepaid_lift d).of_pull Prod.snd .right).add (h.of_pull Prod.fst .left) |>.gives c.grant _ ?_)
  intro a
  funext i
  change Int.cast (lift a.2 i + g a.1 i) = a.2 i + f n a.1 i
  rw [Int.cast_add, cast_lift, ← e]
  rfl

omit [Charge] in
theorem Sheet.Prepares.prepaid {A : Sheet T X k n} {B : Sheet T Y k n}
    {f : Tbl Y X ℤ} (h : A.Prepares f B) (d : ℕ+) :
    B.Prepaid d (A.cart d 0) (fun a => (f n).mulVec (lift a)) := by
  intro i
  obtain ⟨j,e,l⟩ := h i
  have g := A.prepaid_lift d j
  have act (a : ticker v.1 X k n) :
      T.act f n (fun j => (lift a j : T.R n)) =
        fun j => (((f n).mulVec (lift a)) j : T.R n) :=
    funext fun j => ((Int.castRingHom (T.R n)).map_mulVec (f n) (lift a) j).symm
  unfold Sheet.ask at g ⊢
  simpa only [e,l,LinearMap.comp_apply,act] using g

omit [Timbre] [RunFacts] [Charge] in
theorem readLift_dmap (f : Tbl Y X ℤ) (a : ticker p X k n) :
    Sheet.readLift p Y k ((f n).mulVec (lift a)) =
      f.dmap (.digit p k) n a := by
  funext i
  let φ := Int.castRingHom (ZMod ((Modulus.digit p k).val n))
  exact (φ.map_mulVec (f n) (lift a) i).trans (by
    rw [show (φ ∘ lift a) = a from funext (cast_lift a)]
    rfl)

variable [CourierAPI] [Chime.API] [Rot.InvariantPF] [RingPrism.RowFacts] [LatFacts] [BoxFacts] [Synthesis]

theorem rep_shear {U : T.Lat X k} {V : T.Lat Y k} {f : Tbl Y X ℤ} (e : U ≤ V.comap f) :
    ∃ x, Rep U x ∧ ∃ y, Rep V y ∧ x.Emits (f.dmap (.digit v.1 k)) y := by
  obtain ⟨x,y,A,B,hx,hy,ax,by',prep⟩ := paired e
  refine ⟨x,hx,y,hy,Note.emits_of_tilt hx.funded hy.funded ?_⟩
  filter_upwards [ax.shows, by'.shows] with n a b d
  exact shear_fix (a d 0) (b d) ((prep n).prepaid d) (readLift_dmap f)

end OAI.NumberTheory.BSD.C02.Tent
