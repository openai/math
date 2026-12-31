module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Poly.API
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.ScopedNS

/-!
# Extracting a section by transverse polynomials

Compare PRS VI.E,
"A transverse polynomial".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Poly

set_option autoImplicit false

noncomputable section

open Filter Function Set
open scoped Topology

abbrev B : Type := Set.Icc (-1 : ℝ) 1
abbrev Pair := Panel × Panel

variable {I : Type} {f : Panel → I → ℝ} {n k : ℕ} {σ : Panel → Panel}

def left : B := ⟨-1, by norm_num⟩

def right : B := ⟨1, by norm_num⟩

def mid : B := ⟨0, by norm_num⟩

theorem left_mid : left < mid := (show (-1 : ℝ) < 0 by norm_num)

theorem mid_right : mid < right := (show (0 : ℝ) < 1 by norm_num)

local instance : Nontrivial B := ⟨left, mid, left_mid.ne⟩

local instance : PreconnectedSpace B := Subtype.preconnectedSpace isPreconnected_Icc

/-! ## Vertical slopes

After reading the first n coordinates we'll still have an entire panel
of parameters, the tail supplying vertical directions. We'll maintain
nondegeneracy of its map σ into the original parameter space, just in the
following triangular sense.
-/

def vert (k : ℕ) (p q : Panel) : Prop :=
  ∀ i, i ≠ k → p i = q i

def delta (k : ℕ) (p q : Panel) : ℝ := (q k : ℝ) - p k

structure Slope (k : ℕ) (H : Panel → ℝ) (d : Pair → ℝ) : Prop where
  cont : Continuous d
  eq {p q : Panel} : vert k p q → H q - H p = d (p, q) * delta k p q

/-- Continuous vertical slopes in all directions k ≥ n, with triangular
support and nonzero diagonal (at every pair). -/
def Strap (n : ℕ) (σ : Panel → Panel) : Prop :=
  ∀ k ≥ n, ∃ d : ℕ → Pair → ℝ,
    (∀ i, Slope k (fun x => σ x i) (d i)) ∧
    (∀ z, d k z ≠ 0) ∧ (∀ i, k < i → ∀ z, d i z = 0)

theorem strap_id : Strap 0 id := by
  intro k _
  refine ⟨fun i _ => if i = k then 1 else 0, fun i => ⟨continuous_const, ?_⟩,
    fun _ => by simp, fun i hi _ => ite_eq_right hi.ne'⟩
  intro p q h
  by_cases e : i = k
  · subst i; simp [delta]
  · simp [e, h i e]

-- Normalize the slopes to a panel.

theorem Strap.speed (h : Strap n σ) (hk : n ≤ k) :
    ∃ M : ℝ, 0 < M ∧ ∃ v : Pair → Panel, Continuous v ∧
      (∀ z, (v z k : ℝ) ≠ 0) ∧
      ∀ p q, vert k p q → ∀ i, (σ q i : ℝ) = (σ p i : ℝ) +
        (delta k p q * M) * (v (p, q) i : ℝ) := by
  obtain ⟨d, sl, nz, supp⟩ := h k hk
  obtain ⟨M, hM, bd⟩ : ∃ M : ℝ, 0 < M ∧ ∀ i z, |d i z| ≤ M := by
    choose b hb using fun i => isCompact_univ.bddAbove_image (sl i).cont.abs.continuousOn
    obtain ⟨M, hM⟩ := ((finite_Iic k).image b).bddAbove
    have hm : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
    refine ⟨max M 1, hm, fun i z => ?_⟩
    rcases le_or_gt i k with hi | hi
    · exact (hb i ⟨z, trivial, rfl⟩).trans ((hM ⟨i, hi, rfl⟩).trans (le_max_left ..))
    · rw [supp _ hi, abs_zero]; exact hm.le
  let v (z : Pair) (i : ℕ) : B := ⟨d i z / M, by
    apply abs_le.mp
    rw [abs_div, abs_of_pos hM, div_le_one hM]
    exact bd i z⟩
  refine ⟨M, hM, v,
    continuous_pi fun i => ((sl i).cont.div_const M).subtype_mk _,
    fun z => div_ne_zero (nz z) hM.ne', fun p q hpq i => ?_⟩
  rw [← sub_eq_iff_eq_add', (sl i).eq hpq, mul_assoc,
    show (v (p, q) i : ℝ) = _ / M from rfl, mul_div_cancel₀ _ hM.ne', mul_comm]

-- For k vertical, we apply immersion to the positive secant with the
-- endpoints ordered from low to high. Thus we can work with *all* pairs
-- in the domain of our continuous slope.

def low (k : ℕ) (z : Pair) : Panel := update z.1 k (min (z.1 k) (z.2 k))

def high (k : ℕ) (z : Pair) : Panel := update z.1 k (max (z.1 k) (z.2 k))

theorem continuous_low : Continuous (low k) :=
  continuous_fst.update k
    (((continuous_apply k).comp continuous_fst).min ((continuous_apply k).comp continuous_snd))

theorem continuous_high : Continuous (high k) :=
  continuous_fst.update k
    (((continuous_apply k).comp continuous_fst).max ((continuous_apply k).comp continuous_snd))

theorem vert_lh (z : Pair) : vert k (low k z) (high k z) := by
  intro i h
  simp [low, high, h]

def gap (k : ℕ) (z : Pair) : ℝ := delta k (low k z) (high k z)

theorem continuous_gap : Continuous (gap k) :=
  ((continuous_apply k).comp continuous_high).subtype_val.sub
    ((continuous_apply k).comp continuous_low).subtype_val

def live (k : ℕ) : Set Pair := {z | z.1 k ≠ z.2 k}

theorem gap_pos {z : Pair} (hz : z ∈ live k) : 0 < gap k z := by
  apply sub_pos.mpr
  change low k z k < high k z k
  simp only [low, high, update_self]
  rcases lt_or_gt_of_ne (show z.1 k ≠ z.2 k from hz) with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]; exact h
  · rw [min_eq_right h.le, max_eq_left h.le]; exact h

theorem dense_live : Dense (live k) := by
  rintro ⟨p, q⟩
  by_cases e : p k = q k
  · have c : Continuous (fun s : B => (p, update q k s)) :=
      continuous_const.prodMk (continuous_const.update k continuous_id)
    have t := (c.tendsto (q k)).mono_left
      (nhdsWithin_le_nhds (s := {q k}ᶜ))
    rw [update_eq_self] at t
    refine mem_closure_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ q k)
    change p k ≠ update q k s k
    rw [update_self, e]
    exact hs.symm
  · exact subset_closure e

theorem continuous_limit {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T3Space Y]
    {s : Set X} (h : Dense s) {g y : X → Y}
    (ht : ∀ x, Tendsto g (𝓝[s] x) (𝓝 (y x))) :
    Continuous y := by
  have t (x : X) : Tendsto (s.domRestrict g) (comap Subtype.val (𝓝 x)) (𝓝 (y x)) :=
    (ht x).comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, Eventually.of_forall Subtype.property⟩)
  rw [← show h.extend (s.domRestrict g) = y from funext fun x => h.extend_eq_of_tendsto (t x)]
  exact h.continuous_extend (fun x => ⟨_, t x⟩)

-- Extend the rescaled secant continuously from live pairs. As the
-- endpoints coalesce, the normalized direction v converges and does
-- not vanish, so we get a nonzero limit by immersion.

theorem Strap.secants (h : Strap n σ) (cs : Continuous σ)
    (hc : Continuous f) (hi : Immersed f) (hk : n ≤ k) :
    ∃ y : Pair → I → ℝ, Continuous y ∧ ∀ z,
      (z ∉ live k → y z ≠ 0) ∧
      f (σ (high k z)) - f (σ (low k z)) = gap k z • y z := by
  obtain ⟨M, pos, v, cv, nz, vel⟩ := h.speed hk
  let D (z : Pair) := f (σ (high k z)) - f (σ (low k z))
  let G (z : Pair) := (gap k z)⁻¹ • D z
  have step (z : Pair) : ∃ a, Tendsto G (𝓝[live k] z) (𝓝 a) ∧
      (z ∉ live k → a ≠ 0) ∧ D z = gap k z • a := by
    by_cases e : z ∈ live k
    · have cD : Continuous D :=
        (hc.comp (cs.comp continuous_high)).sub (hc.comp (cs.comp continuous_low))
      have dg := (gap_pos e).ne'
      have cg : ContinuousAt G z := (continuous_gap.continuousAt.inv₀ dg).smul cD.continuousAt
      exact ⟨_, cg.continuousWithinAt, fun h => (h e).elim, (smul_inv_smul₀ dg _).symm⟩

    have lh : high k z = low k z := by
      have : z.1 k = z.2 k := not_not.mp e
      simp [high, low, this]
    have gz : gap k z = 0 := by simp [gap, delta, lh]
    let t (z : Pair) := gap k z * M
    let w (z : Pair) := v (low k z, high k z)
    have cw : Continuous w := cv.comp (continuous_low.prodMk continuous_high)
    have ct : Continuous t := continuous_gap.mul continuous_const
    have tl : Tendsto t (𝓝[live k] z) (𝓝 0) := by
      rw [← show t z = 0 by simp [t, gz]]
      exact (ct.tendsto z).mono_left nhdsWithin_le_nhds
    have up : Tendsto (σ ∘ high k) (𝓝[live k] z) (𝓝 (σ (low k z))) := by
      rw [← lh]
      exact ((cs.comp continuous_high).tendsto z).mono_left nhdsWithin_le_nhds
    have ev : ∀ᶠ x in 𝓝[live k] z, x ∈ live k := self_mem_nhdsWithin
    have : (𝓝[live k] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_live z)
    obtain ⟨y, hy, tny⟩ := hi (𝓝[live k] z) (σ ∘ low k) (σ ∘ high k) w t
      (σ (low k z)) (w z)
      (((cs.comp continuous_low).tendsto z).mono_left nhdsWithin_le_nhds)
      up ((cw.tendsto z).mono_left nhdsWithin_le_nhds) tl
      (ev.mono fun x hx => ⟨mul_pos (gap_pos hx) pos, vel _ _ (vert_lh _)⟩) ⟨k, nz _⟩
    refine ⟨M • y, (tny.const_smul M).congr' ?_, fun _ => smul_ne_zero pos.ne' hy,
      by simp [D, lh, gz]⟩
    exact Eventually.of_forall fun x => by
      change M • (gap k x * M)⁻¹ • D x = (gap k x)⁻¹ • D x
      rw [smul_smul, mul_inv_rev, mul_inv_cancel_left₀ pos.ne']
  choose y ty spec using step
  exact ⟨y, continuous_limit dense_live ty, spec⟩

/-- A continuous vertical slope, nonvanishing on the diagonal. -/
theorem Strap.slopes (h : Strap n σ) (cs : Continuous σ)
    (hc : Continuous f) (hi : Immersed f) (hk : n ≤ k) :
    ∃ d : I → Pair → ℝ,
      (∀ i, Slope k (fun x => f (σ x) i) (d i)) ∧
      ∀ x, ∃ i, d i (x, x) ≠ 0 := by
  obtain ⟨y, c, spec⟩ := h.secants cs hc hi hk
  refine ⟨fun i z => y z i, fun i => ⟨(continuous_apply i).comp c, ?_⟩, fun x => ?_⟩
  · intro p q hpq
    have e : f (σ (high k (p, q))) i - f (σ (low k (p, q))) i =
        y (p, q) i * gap k (p, q) := by
      rw [mul_comm]
      exact congrFun (spec (p, q)).2 i
    simp only [gap, high, low] at e
    have upd : update p k (q k) = q := by
      funext j
      by_cases hj : j = k
      · rw [hj, update_self]
      · rw [update_of_ne hj, hpq j hj]
    rcases le_total (p k) (q k) with hl | hl
    · rw [min_eq_left hl, max_eq_right hl, upd, update_eq_self] at e
      exact e
    · rw [min_eq_right hl, max_eq_left hl, upd, update_eq_self] at e
      rw [← neg_sub, e, ← mul_neg]
      unfold delta
      rw [neg_sub]
  · by_contra! hy
    exact (spec (x, x)).1 (fun hn => hn rfl) (funext hy)

/-! ## Some compactness lemmas -/

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
  {P : X → Y → Prop}

theorem closed_exists (h : IsClosed {z : X × Y | P z.1 z.2}) :
    IsClosed {x | ∃ y, P x y} := by
  have e : {x | ∃ y, P x y} = Prod.fst '' {z : X × Y | P z.1 z.2} := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(x, y), hy, rfl⟩
    · rintro ⟨⟨x, y⟩, hy, rfl⟩
      exact ⟨y, hy⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

theorem open_forall (h : IsOpen {z : X × Y | P z.1 z.2}) :
    IsOpen {x | ∀ y, P x y} := by
  rw [← isClosed_compl_iff, compl_ofPred]
  simp only [not_forall]
  exact closed_exists h.isClosed_compl

theorem solve (h : IsClosed {z : X × Y | P z.1 z.2})
    (e : ∀ x, ∃ y, P x y)
    (u : ∀ x y z, P x y → P x z → y = z) :
    ∃ g : X → Y, Continuous g ∧ ∀ x, P x (g x) := by
  choose g hg using e
  refine ⟨g, continuous_iff_isClosed.mpr fun S hS => ?_, hg⟩
  have : g ⁻¹' S = {x | ∃ y, P x y ∧ y ∈ S} := by
    ext x
    constructor
    · exact fun h => ⟨_, hg x, h⟩
    · rintro ⟨y, hy, hyS⟩
      rwa [mem_preimage, u x _ y (hg x) hy]
  rw [this]
  exact closed_exists (h.inter (hS.preimage continuous_snd))

end

/-! ## Reading via polynomials -/

def cut (n : ℕ) (x : Panel) : Panel :=
  fun j => if j < n then x j else mid

theorem continuous_cut : Continuous (cut n) := by
  refine continuous_pi fun j => ?_
  unfold cut
  by_cases hj : j < n
  · simpa only [ite_eq_left hj] using (continuous_apply j)
  · simp only [ite_eq_right hj]; exact continuous_const

theorem cut_cut (x : Panel) : cut n (cut n x) = cut n x := by
  funext j
  unfold cut
  split <;> rfl

theorem cut_eq {x y : Panel} : cut n x = cut n y ↔ ∀ j < n, x j = y j := by
  constructor
  · intro h j hj
    simpa [cut, hj] using congrFun h j
  · intro h
    funext j
    unfold cut
    split
    · exact h _ ‹_›
    · rfl

theorem vert.cut_same {p q : Panel} (v : vert k p q) (h : n ≤ k) :
    cut n p = cut n q :=
  cut_eq.mpr fun i hi => v i (hi.trans_le h).ne

def Reads (F : Panel → I → ℝ) (g : Panel → ℝ) : Prop :=
  ∃ p : MvPolynomial I ℝ, ∀ x, MvPolynomial.eval (F x) p = g x

structure Stage (f : Panel → I → ℝ) (n : ℕ) (σ : Panel → Panel) : Prop where
  cont : Continuous σ
  strap : Strap n σ
  reads : ∀ j < n, Reads (f ∘ σ) fun x => x j

-- Since the earlier coordinates are readable, the subalgebra
-- of functions readable after cutting separates points.

theorem Stage.dense (s : Stage f n σ) :
    Dense {g : C(Panel, ℝ) | Reads (f ∘ σ) (g ∘ cut n)} := by
  let A : Subalgebra ℝ C(Panel, ℝ) :=
    { carrier := {g | Reads (f ∘ σ) (g ∘ cut n)}
      algebraMap_mem' := fun r => ⟨MvPolynomial.C r, fun _ => MvPolynomial.eval_C r⟩
      add_mem' := by
        rintro g h ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p + q, fun x => by rw [map_add, hp, hq]; rfl⟩
      mul_mem' := by
        rintro g h ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p * q, fun x => by rw [map_mul, hp, hq]; rfl⟩ }
  refine fun g => ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A ?_ g
  intro x y h
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! hn
    exact h (funext hn)
  let coord : C(Panel, ℝ) := ⟨_, (continuous_apply j).subtype_val⟩
  refine ⟨coord, ⟨coord, ?_, rfl⟩, fun e => hj (Subtype.ext e)⟩
  change Reads (f ∘ σ) fun x => (cut n x j : ℝ)
  unfold cut
  by_cases h : j < n
  · simp only [ite_eq_left h]
    exact s.reads j h
  · simp only [ite_eq_right h]
    exact ⟨0, fun _ => by rw [map_zero]; rfl⟩

/-! ## A transverse polynomial

Using immersion, we make one polynomial increasing in the n'th
coordinate, uniformly near the section (the `cut` subpanel).
-/

-- Approximation in an open inequality on a compact set.

theorem choose_coeff {A : Set C(Panel, ℝ)} (ha : Dense A)
    (t : I → C(Panel, ℝ)) (hn : ∀ x, ∃ i, t i x ≠ 0) :
    ∃ (S : Finset I) (a : I → C(Panel, ℝ)), (∀ i, a i ∈ A) ∧
      ∀ x, 0 < ∑ i ∈ S, a i x * t i x := by
  obtain ⟨S, cov⟩ := isCompact_univ.elim_finite_subcover
    (fun i => {x | t i x ≠ 0})
    (fun i => isOpen_ne_fun (t i).continuous continuous_const)
    (fun x _ => mem_iUnion.mpr (hn x))
  let U := {a : I → C(Panel, ℝ) | ∀ x, 0 < ∑ i ∈ S, a i x * t i x}
  have ht : t ∈ U := by
    intro x
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (cov (mem_univ x))
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, hi, mul_self_pos.mpr hx⟩
  have op : IsOpen U :=
    open_forall (isOpen_lt continuous_const <|
      continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp continuous_fst).eval continuous_snd).mul
          ((t i).continuous.comp continuous_snd))
  obtain ⟨a, pos, mem⟩ := mem_closure_iff.mp (dense_pi univ (fun _ _ => ha) t) U op ht
  exact ⟨S, a, fun i => mem i trivial, pos⟩

structure Transverse (n : ℕ) (H : Panel → ℝ) (D : Pair → ℝ) : Prop where
  cont : Continuous H
  slope : Slope n H D
  pos (x : Panel) : 0 < D (cut n x, cut n x)
  other : ∀ k > n, ∃ d, Slope k H d

theorem Stage.transverse (s : Stage f n σ)
    (hc : Continuous f) (hi : Immersed f) :
    ∃ H D, Transverse n H D ∧ Reads (f ∘ σ) H := by
  obtain ⟨d, slopes, nz⟩ := s.strap.slopes s.cont hc hi le_rfl
  let t (i : I) : C(Panel, ℝ) :=
    ⟨fun x => d i (x, x), (slopes i).cont.comp (continuous_id.prodMk continuous_id)⟩
  obtain ⟨S, a, mem, pos⟩ := choose_coeff s.dense t nz
  let H (x : Panel) := ∑ i ∈ S, a i (cut n x) * f (σ x) i
  let D (e : I → Pair → ℝ) (z : Pair) := ∑ i ∈ S, a i (cut n z.1) * e i z
  have ca (i : I) := (a i).continuous.comp (continuous_cut (n := n))
  -- The coefficients are constant in vertical directions, so
  -- the same combination of slopes works, and the slope in
  -- direction n requested in Transverse is positive by construction.
  have combine (k : ℕ) (hk : n ≤ k) (e : I → Pair → ℝ)
      (he : ∀ i, Slope k (fun x => f (σ x) i) (e i)) : Slope k H (D e) := by
    refine ⟨continuous_finsetSum _ (fun i _ =>
      ((ca i).comp continuous_fst).mul (he i).cont), ?_⟩
    intro p q hv
    dsimp only [H, D]
    rw [← hv.cut_same hk, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, (he i).eq hv, mul_assoc]
  refine ⟨H, D d, ⟨continuous_finsetSum _
    (fun i _ => (ca i).mul ((continuous_apply i).comp (hc.comp s.cont))),
    combine n le_rfl d slopes, fun x => ?_, fun k hk => ?_⟩, ?_⟩
  · dsimp only [D]
    rw [cut_cut]
    exact pos (cut n x)
  · obtain ⟨e, he, _⟩ := s.strap.slopes s.cont hc hi hk.le
    exact ⟨_, combine k hk.le e he⟩
  · change ∀ i, Reads (f ∘ σ) (a i ∘ cut n) at mem
    choose p hp using mem
    refine ⟨∑ i ∈ S, p i * MvPolynomial.X i, fun x => ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hp, MvPolynomial.eval_X]; rfl

/-! ## Strip extension

The graph change is made inside a `hole`, the nth and subsequent
coordinates squeezed into [-b,b] and [-c,c] respectively.
-/

variable {X : Type} [TopologicalSpace X]
  {H : Panel → ℝ} {D : Pair → ℝ} {R : Set Pair} {b c : B}

def scale (b u : B) : B :=
  ⟨(b : ℝ) * u, by
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr b.property)).trans (abs_le.mpr u.property)⟩

theorem continuous_scale {b u : X → B} (cb : Continuous b) (cu : Continuous u) :
    Continuous fun t => scale (b t) (u t) :=
  (cb.subtype_val.mul cu.subtype_val).subtype_mk _

def hole (n : ℕ) (b c : B) (x : Panel) (u : B) : Panel :=
  fun j => if j < n then x j else if j = n then scale b u else scale c (x j)

theorem cut_hole (x : Panel) (u : B) :
    cut n (hole n b c x u) = cut n x :=
  cut_eq.mpr fun _ hj => ite_eq_left hj

theorem hole_mid (x : Panel) (u : B) (h : b = mid ∨ u = mid) :
    hole n b mid x u = cut n x := by
  funext j
  unfold hole cut
  split
  · rfl
  split
  · apply Subtype.ext
    rcases h with rfl | rfl
    · exact zero_mul _
    · exact mul_zero _
  · exact Subtype.ext (zero_mul _)

theorem vert_hole (x : Panel) (u v : B) :
    vert n (hole n b c x u) (hole n b c x v) := by
  intro i hi
  simp [hole, hi]

theorem continuous_hole {b c u : X → B} {x : X → Panel}
    (cb : Continuous b) (cc : Continuous c) (cx : Continuous x) (cu : Continuous u) :
    Continuous fun t => hole n (b t) (c t) (x t) (u t) := by
  refine continuous_pi fun j => ?_
  have cj := (continuous_apply j).comp cx
  by_cases h : j < n
  · simp only [hole, ite_eq_left h]
    exact cj
  by_cases e : j = n
  · simp only [hole, ite_eq_right h, ite_eq_left e]
    exact continuous_scale cb cu
  · simp only [hole, ite_eq_right h, ite_eq_right e]
    exact continuous_scale cc cj

/-- A condition open in the width parameters, by compactness. -/
def Works (n : ℕ) (R : Set Pair) (b c : B) : Prop :=
  ∀ (x y : Panel) (u v : B), cut n x = cut n y →
    (hole n b c x u, hole n b c y v) ∈ R

theorem open_works (hr : IsOpen R) :
    IsOpen {z : B × B | Works n R z.1 z.2} := by
  -- Group the quantifiers into compact products.
  suffices IsOpen {z : B × B | ∀ xy : Pair, ∀ uv : B × B, cut n xy.1 ≠ cut n xy.2 ∨
      (hole n z.1 z.2 xy.1 uv.1, hole n z.1 z.2 xy.2 uv.2) ∈ R} by
    simpa only [Prod.forall, ne_eq, or_iff_not_imp_left, not_not, Works] using this
  refine open_forall (open_forall ?_)
  exact (isOpen_ne_fun (continuous_cut.comp continuous_fst.snd.fst)
    (continuous_cut.comp continuous_fst.snd.snd)).union
    (hr.preimage ((continuous_hole continuous_fst.fst.fst continuous_fst.fst.snd
      continuous_fst.snd.fst continuous_snd.fst).prodMk
      (continuous_hole continuous_fst.fst.fst continuous_fst.fst.snd
        continuous_fst.snd.snd continuous_snd.snd)))

theorem Works.inc (w : Works n R b c) (t : Transverse n H D)
    (positive : ∀ z ∈ R, 0 < D z) (hb : 0 < (b : ℝ)) (x : Panel) :
    StrictMono fun u => H (hole n b c x u) := by
  intro u v huv
  apply sub_pos.mp
  rw [t.slope.eq (vert_hole x u v)]
  refine mul_pos (positive _ (w x x u v rfl)) (sub_pos.mpr ?_)
  simp only [hole, lt_self_iff_false, ↓reduceIte]
  exact mul_lt_mul_of_pos_left huv hb

def target (n : ℕ) (c : B) (g : C(Panel, ℝ)) (x : Panel) : ℝ :=
  g (cut n x) + (c : ℝ) * x n

theorem continuous_target {c : X → B} {g : X → C(Panel, ℝ)} {x : X → Panel}
    (cc : Continuous c) (cg : Continuous g) (cx : Continuous x) :
    Continuous fun t => target n (c t) (g t) (x t) :=
  (cg.eval (continuous_cut.comp cx)).add
    (cc.subtype_val.mul ((continuous_apply n).comp cx).subtype_val)

theorem Transverse.strip (t : Transverse n H D)
    (hr : IsOpen R) (diag : ∀ x, (cut n x, cut n x) ∈ R) (positive : ∀ z ∈ R, 0 < D z)
    {A : Set C(Panel, ℝ)} (ha : Dense A) :
    ∃ (b c : B) (g : C(Panel, ℝ)) (u : Panel → B),
      0 < (c : ℝ) ∧ g ∈ A ∧ Works n R b c ∧ Continuous u ∧
      ∀ x, H (hole n b c x (u x)) = target n c g x := by
  have op := open_works (n := n) hr
  have pos : mid ∈ closure (Ioi mid) := by
    rw [closure_Ioi' ⟨right, mid_right⟩]
    exact mem_Ici.mpr le_rfl

  -- First choose a width for the nth coordinate.
  have w0 : Works n R mid mid := by
    intro x y u v e
    rw [hole_mid _ _ (Or.inl rfl), hole_mid _ _ (Or.inl rfl), e]
    exact diag y
  obtain ⟨b, wb, hb⟩ := mem_closure_iff.mp pos {b | Works n R b mid}
    (op.preimage (continuous_id.prodMk continuous_const)) w0
  change Works n R b mid at wb
  change 0 < (b : ℝ) at hb

  -- Approximate the height on the old section by a polynomial;
  -- at the same time take a small width for the rest of the tail.
  let U := {z : B × C(Panel, ℝ) | Works n R b z.1 ∧
    ∀ x, H (hole n b z.1 x left) < target n z.1 z.2 x ∧
         target n z.1 z.2 x < H (hole n b z.1 x right)}
  have ou : IsOpen U := by
    refine (op.preimage (continuous_const.prodMk continuous_fst)).inter (open_forall ?_)
    have ch (v : B) : Continuous (fun z : (B × C(Panel, ℝ)) × Panel =>
        H (hole n b z.1.1 z.2 v)) :=
      t.cont.comp (continuous_hole continuous_const continuous_fst.fst
        continuous_snd continuous_const)
    have ct := continuous_target (n := n) continuous_fst.fst continuous_fst.snd continuous_snd
    exact (isOpen_lt (ch left) ct).inter (isOpen_lt ct (ch right))
  let height : C(Panel, ℝ) := ⟨H, t.cont⟩
  have start : (mid, height) ∈ U := by
    refine ⟨wb, fun x => ?_⟩
    dsimp only
    rw [show target n mid height x = H (hole n b mid x mid) by
      rw [hole_mid _ _ (Or.inr rfl)]
      unfold target
      rw [show (mid : ℝ) = 0 from rfl, zero_mul, add_zero]; rfl]
    have inc := wb.inc t positive hb x
    exact ⟨inc left_mid, inc mid_right⟩
  have cl : (mid, height) ∈ closure (Ioi mid ×ˢ A) := by
    rw [closure_prod_eq]; exact ⟨pos, ha height⟩
  obtain ⟨⟨c, g⟩, hu, hc, hg⟩ := mem_closure_iff.mp cl U ou start
  have w : Works n R b c := hu.1

  -- Invert onto the strip (scalar implicit function).
  obtain ⟨u, cu, eq⟩ : ∃ u : Panel → B, Continuous u ∧
      ∀ x, H (hole n b c x (u x)) = target n c g x := by
    apply solve (P := fun x v => H (hole n b c x v) = target n c g x)
    · exact isClosed_eq
        (t.cont.comp (continuous_hole continuous_const continuous_const
          continuous_fst continuous_snd))
        (continuous_target continuous_const continuous_const continuous_fst)
    · intro x
      have cx : Continuous (fun v => H (hole n b c x v)) :=
        t.cont.comp (continuous_hole continuous_const continuous_const
          continuous_const continuous_id)
      exact intermediate_value_univ left right cx ⟨(hu.2 x).1.le, (hu.2 x).2.le⟩
    · intro x v v' h h'
      exact (w.inc t positive hb x).injective (h.trans h'.symm)
  exact ⟨b, c, g, u, hc, hg, w, cu, eq⟩

/-- Triangular nondegeneracy survives the strip extension.

Compare initially along the kth coordinate, then vertically (nth);
the required vertical shift is determined using H. This uses only
finite differences.
-/
theorem Strap.extend (s : Strap n σ) (t : Transverse n H D)
    (hc : 0 < (c : ℝ)) (hD : ∀ x v w, 0 < D (hole n b c x v, hole n b c x w))
    {g : C(Panel, ℝ)} {u : Panel → B} (cu : Continuous u)
    (eq : ∀ x, H (hole n b c x (u x)) = target n c g x) :
    Strap (n + 1) (fun x => σ (hole n b c x (u x))) := by
  let a (x : Panel) := hole n b c x (u x)
  let m (z : Pair) := hole n b c z.2 (u z.1)
  have ca : Continuous a := continuous_hole continuous_const continuous_const continuous_id cu
  have cm : Continuous m := continuous_hole continuous_const continuous_const
    continuous_snd (cu.comp continuous_fst)
  have c₁ := (ca.comp continuous_fst).prodMk cm
  have c₂ := cm.prodMk (ca.comp continuous_snd)
  have nz (z : Pair) : D (m z, a z.2) ≠ 0 := (hD ..).ne'

  intro k (hk : n < k)
  obtain ⟨dn, hn, _, sn⟩ := s n le_rfl
  obtain ⟨dk, hdk, ne, sk⟩ := s k hk.le
  obtain ⟨E, hE⟩ := t.other k hk
  -- Vertical shift per unit.
  let v (z : Pair) : ℝ := -(E (a z.1, m z) * c) / D (m z, a z.2)
  have cv : Continuous v := ((hE.cont.comp c₁).mul continuous_const).neg.div
    (t.slope.cont.comp c₂) nz

  refine ⟨fun i z => dn i (m z, a z.2) * v z + dk i (a z.1, m z) * c,
    fun i => ⟨(((hn i).cont.comp c₂).mul cv).add
      (((hdk i).cont.comp c₁).mul continuous_const), ?_⟩, fun z => ?_, fun i hi z => ?_⟩
  · intro p q hpq
    have v₁ : vert k (a p) (m (p, q)) := by
      intro j hj
      simp only [a, m, hole, hpq j hj]
    have v₂ : vert n (m (p, q)) (a q) := vert_hole q _ _
    have d₁ : delta k (a p) (m (p, q)) = c * delta k p q := by
      simp only [delta, a, m, hole, ite_eq_right hk.not_gt, ite_eq_right hk.ne', mul_sub]
      rfl
    have e : H (a p) = H (a q) := by
      unfold a
      rw [eq, eq]
      unfold target
      rw [hpq.cut_same hk.le, hpq n hk.ne]
    have d₂ : delta n (m (p, q)) (a q) = v (p, q) * delta k p q := by
      apply mul_left_cancel₀ (nz (p, q))
      dsimp only [v]
      rw [← t.slope.eq v₂, ← e, ← neg_sub, hE.eq v₁, d₁,
        ← mul_assoc (D _), mul_div_cancel₀ _ (nz (p, q)), neg_mul, mul_assoc]
    change (σ (a q) i : ℝ) - σ (a p) i = _
    rw [← sub_add_sub_cancel _ (σ (m (p, q)) i : ℝ), (hn i).eq v₂, (hdk i).eq v₁,
      d₁, d₂, ← mul_assoc, ← mul_assoc (dk i _), ← add_mul]
  · dsimp only
    rw [sn k hk, zero_mul, zero_add]
    exact mul_ne_zero (ne _) hc.ne'
  · dsimp only
    rw [sn i (hk.trans hi), sk i hi, zero_mul, zero_mul, zero_add]

/-! ## Nested tubes -/

def tube (n : ℕ) (σ : Panel → Panel) (x : Panel) : Set Panel :=
  {y | ∃ z, cut n z = cut n x ∧ y = σ z}

theorem closed_tube (h : Continuous σ) : IsClosed {z : Pair | z.2 ∈ tube n σ z.1} :=
  closed_exists ((isClosed_eq (continuous_cut.comp continuous_snd)
    (continuous_cut.comp continuous_fst.fst)).inter
    (isClosed_eq continuous_fst.snd (h.comp continuous_snd)))

theorem cut_lt {x y : Panel} (e : cut (n + 1) x = cut (n + 1) y) :
    cut n x = cut n y :=
  cut_eq.mpr fun j hj => cut_eq.mp e j (Nat.lt_succ_of_lt hj)

def Refines (n : ℕ) (V : Set Pair) (σ τ : Panel → Panel) : Prop :=
  ∀ x, tube (n + 1) τ x ⊆ tube n σ x ∧
    ∀ y ∈ tube (n + 1) τ x, ∀ z ∈ tube (n + 1) τ x, (y, z) ∈ V

-- Combine the transverse polynomial, strip extension and new reading.
-- Impose diameter shrinkage (membership in V) at the same time.

theorem Stage.next (s : Stage f n σ)
    (hc : Continuous f) (hi : Immersed f)
    {V : Set Pair} (hv : IsOpen V) (diag : ∀ x, (x, x) ∈ V) :
    ∃ τ, Stage f (n + 1) τ ∧ Refines n V σ τ := by
  obtain ⟨H, D, t, P, hP⟩ := s.transverse hc hi
  let R := {z : Pair | 0 < D z ∧ (σ z.1, σ z.2) ∈ V}
  have hr : IsOpen R := (isOpen_lt continuous_const t.slope.cont).inter
    (hv.preimage ((s.cont.comp continuous_fst).prodMk (s.cont.comp continuous_snd)))
  obtain ⟨b, c, g, u, hc', ⟨Q, hQ⟩, w, cu, eq⟩ := t.strip hr
    (fun x => ⟨t.pos x, diag _⟩) (fun _ hz => hz.1) s.dense

  let a x := hole n b c x (u x)
  have ca : Continuous a := continuous_hole continuous_const continuous_const continuous_id cu
  have keep (x) : cut n (a x) = cut n x := cut_hole x _
  refine ⟨σ ∘ a, ⟨s.cont.comp ca, s.strap.extend t hc'
    (fun x v v' => (w x x v v' rfl).1) cu eq, ?_⟩, ?_⟩

  · intro j hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with lt | rfl
    · obtain ⟨p, hp⟩ := s.reads j lt
      refine ⟨p, fun x => (hp (a x)).trans ?_⟩
      exact congrArg Subtype.val (cut_eq.mp (keep x) j lt)

    -- Read new coordinate as (height minus approximated height) / scale.
    · refine ⟨MvPolynomial.C (c : ℝ)⁻¹ * (P - Q), fun x => ?_⟩
      rw [map_mul, MvPolynomial.eval_C, map_sub]
      change (c : ℝ)⁻¹ * (MvPolynomial.eval ((f ∘ σ) (a x)) P -
        MvPolynomial.eval ((f ∘ σ) (a x)) Q) = _
      rw [hP, hQ, comp_apply, keep, show H (a x) = _ from eq x]
      rw [target, add_sub_cancel_left, inv_mul_cancel_left₀ hc'.ne']

  · intro x
    constructor
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨a p, (keep p).trans (cut_lt hp), rfl⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact (w p q (u p) (u q) (cut_lt (hp.trans hq.symm))).2

theorem iterate {X : Type} (P : ℕ → X → Prop) (r : ℕ → X → X → Prop)
    {x : X} (init : P 0 x) (step : ∀ n y, P n y → ∃ z, P (n + 1) z ∧ r n y z) :
    ∃ s : ℕ → X, (∀ n, P n (s n)) ∧ ∀ n, r n (s n) (s (n + 1)) := by
  choose a ha hr using step
  let s : ∀ n, {y // P n y} := Nat.rec ⟨x, init⟩ fun n y => ⟨_, ha n y.val y.property⟩
  exact ⟨fun n => (s n).val, fun n => (s n).property, fun n => hr n _ (s n).property⟩

public theorem api : API where
  extract {I f} hc hi := by
    obtain ⟨V, openV, basis⟩ :=
      (uniformity_hasBasis_open (α := Panel)).exists_antitone_subbasis
    have base : Stage f 0 id := ⟨continuous_id, strap_id, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    obtain ⟨σ, stages, refines⟩ := iterate (Stage f) (fun n => Refines n (V n)) base
      (fun n _ s => s.next hc hi (openV n).2 (fun _ => refl_mem_uniformity (openV n).1))

    -- Intersect tubes pointwise to get a unique section.
    obtain ⟨g, cg, mem⟩ : ∃ g : Panel → Panel, Continuous g ∧
        ∀ x n, g x ∈ tube n (σ n) x := by
      apply solve (P := fun x y => ∀ n, y ∈ tube n (σ n) x)
      · rw [ofPred_forall]
        exact isClosed_iInter fun n => closed_tube (stages n).cont
      · intro x
        have cl (n) : IsClosed (tube n (σ n) x) :=
          (closed_tube (stages n).cont).preimage (continuous_const.prodMk continuous_id)
        obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          (fun n => tube n (σ n) x) (fun n => (refines n x).1)
          (fun n => ⟨σ n x, x, rfl, rfl⟩) (cl 0).isCompact cl
        exact ⟨y, mem_iInter.mp hy⟩
      · intro x y z hy hz
        exact (basis.toHasBasis.inseparable_iff_uniformity.mpr
          (fun n _ => (refines n x).2 y (hy _) z (hz _))).eq

    choose P hP using fun n => (stages (n + 1)).reads n n.lt_succ_self
    refine ⟨g, P, cg, fun x n => ?_⟩
    obtain ⟨z, hz, gz⟩ := mem x (n + 1)
    rw [gz, ← cut_eq.mp hz n n.lt_succ_self]
    exact hP n z

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Poly.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Poly
