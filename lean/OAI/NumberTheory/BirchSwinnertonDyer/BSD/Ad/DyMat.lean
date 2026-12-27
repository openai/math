module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.PadTiny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Bands
public import Mathlib.Topology.UniformSpace.Matrix

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad

/-!
# Dyadic matrices

`DyMat` entrywise dyadic. `StaggerIso` square invertible compatible with
some endpoints.
-/

open Filter Topology Set Matrix
variable {α β γ δ : Type*}

def DyMat (g : Matrix β α ℝ) : Prop := ∀ i j, ∃ k, g i j ∈ dyGrid k

lemma GridMap.dyMat {g : Matrix β α ℝ} {r s} (h : GridMap g r s) : DyMat g :=
  fun i j => ⟨_, h i j⟩

namespace DyMat
variable {g f : Matrix β α ℝ}

lemma zero : DyMat (0 : Matrix β α ℝ) := (GridMap.zero 0 0).dyMat

lemma one [DecidableEq α] : DyMat (1 : Matrix α α ℝ) := (GridMap.one 0).dyMat

lemma neg (h : DyMat g) : DyMat (-g) := fun i j => by
  obtain ⟨k,hk⟩ := h i j
  exact ⟨k, neg_mem hk⟩

lemma add (h : DyMat f) (h' : DyMat g) : DyMat (f+g) := fun i j => by
  obtain ⟨k,hk⟩ := h i j
  obtain ⟨l,hl⟩ := h' i j
  exact ⟨min k l, add_mem (dyGrid_anti (min_le_left k l) hk) (dyGrid_anti (min_le_right k l) hl)⟩

lemma sub (h : DyMat f) (h' : DyMat g) : DyMat (f-g) := sub_eq_add_neg f g ▸ h.add h'.neg

lemma reindex (h : DyMat f) (e : β ≃ δ) (e' : α ≃ γ) : DyMat (reindex e e' f) :=
  fun _ _ => h _ _

lemma block (h : DyMat f) {g : Matrix δ γ ℝ} (h' : DyMat g) : DyMat (blockSum f g) := by
  rintro (i|i) (j|j)
  · exact h _ _
  · exact zero (α:=γ) (β:=β) i j
  · exact zero (α:=α) (β:=δ) i j
  · exact h' _ _

lemma single [DecidableEq α] [DecidableEq β] (i : β) (j : α) {x k} (h : x ∈ dyGrid k) :
    DyMat (Matrix.single i j x) := by
  intro i' j'
  refine ⟨k, ?_⟩
  rw [Matrix.single]
  simp only [of_apply]
  split
  · exact h
  · exact zero_mem _

section
variable [Finite α] [Finite β]

lemma send (h : DyMat f) (r : α → ℤ) :
    ∀ᶠ k in atBot, GridMap f r (fun _ => k) := by
  apply eventually_all.mpr; intro i
  apply eventually_all.mpr; intro j
  obtain ⟨d,hd⟩ := h i j
  filter_upwards [eventually_le_atBot (d + r j)] with k hk
  exact dyGrid_anti (show k - r j ≤ d by omega) hd

lemma receive (h : DyMat f) (s : β → ℤ) :
    ∀ᶠ k in atTop, GridMap f (fun _ => k) s := by
  apply eventually_all.mpr; intro i
  apply eventually_all.mpr; intro j
  obtain ⟨d,hd⟩ := h i j
  filter_upwards [eventually_ge_atTop (s i - d)] with k hk
  exact dyGrid_anti (show s i - k ≤ d by omega) hd

end

lemma mul [Finite α] [Fintype β] [Finite γ] {g : Matrix γ β ℝ} (h : DyMat g) (h' : DyMat f) :
    DyMat (g*f) := by
  obtain ⟨k,hk⟩ := (h'.send 0).exists
  obtain ⟨_,hl⟩ := (h.send (fun _ => k)).exists
  exact (hl.mul hk).dyMat

lemma approx (f : Matrix β α ℝ) :
    ∃ s : ℕ → Matrix β α ℝ, (∀ n, DyMat (s n)) ∧ Tendsto s atTop (𝓝 f) := by
  refine ⟨fun n => f.map (dyFloor (-n)), fun n i j => ⟨_,dyFloor_mem _ _⟩, ?_⟩
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  intro n
  rw [dist_comm, Real.dist_eq, map_apply, abs_of_nonneg (sub_dyFloor ..).1]
  simpa using (sub_dyFloor (-n) (f i j)).2.le

lemma dense : Dense {f : Matrix β α ℝ | DyMat f} := by
  intro f
  obtain ⟨s,h,ht⟩ := approx f
  exact mem_closure_of_tendsto ht (.of_forall h)

end DyMat

variable [Fintype α] [DecidableEq α]

/-- Compatible with some pair of coordinate dyadic lattices. -/
def StaggerIso (g : Matrix α α ℝ) : Prop := ∃ r s, GridIso g r s

lemma GridIso.staggerIso {g : Matrix α α ℝ} {r s} (h : GridIso g r s) : StaggerIso g := ⟨_,_,h⟩
lemma FitsBands.staggerIso {g : Matrix α α ℝ} {b c} (h : FitsBands g b c) : StaggerIso g :=
  h.low.staggerIso

namespace StaggerIso
variable {g : Matrix α α ℝ}

lemma det (h : StaggerIso g) : g.det ≠ 0 := by
  obtain ⟨_,_,h⟩ := h
  exact h.det

lemma dyMat (h : StaggerIso g) : DyMat g := by
  obtain ⟨_,_,h⟩ := h
  exact h.fwd.dyMat

lemma inv (h : StaggerIso g) : StaggerIso g⁻¹ := by
  obtain ⟨_,_,h⟩ := h
  exact h.inv.staggerIso

lemma one : StaggerIso (1 : Matrix α α ℝ) := (GridIso.one 0).staggerIso

variable [Fintype β] [DecidableEq β]
lemma reindex (h : StaggerIso g) (e : α ≃ β) : StaggerIso (reindex e e g) := by
  obtain ⟨r,s,h⟩ := h
  refine ⟨r ∘ e.symm, s ∘ e.symm, GridIso.reindex _ ?_⟩
  simpa [Function.comp_def] using h

lemma block (h : StaggerIso g) {f : Matrix β β ℝ} (h' : StaggerIso f) :
    StaggerIso (blockSum g f) := by
  obtain ⟨r,s,h⟩ := h
  obtain ⟨r',s',h'⟩ := h'
  exact ⟨Sum.elim r r', Sum.elim s s', GridIso.block h h'⟩

end StaggerIso

section
variable [Fintype β] [DecidableEq β]
lemma DyMat.shear {f : Matrix β α ℝ} (h : DyMat f) : StaggerIso (shearMatrix f) := by
  obtain ⟨k,hk⟩ := (h.send 0).exists
  exact (GridIso.shear (r := Sum.elim 0 (fun _ => k)) hk).staggerIso

lemma DyMat.upper {f : Matrix α β ℝ} (h : DyMat f) : StaggerIso (upperMatrix f) := by
  obtain ⟨k,hk⟩ := (h.send 0).exists
  exact (GridIso.upper (r := Sum.elim (fun _ => k) 0) hk).staggerIso

end

end BSD.Ad


namespace BSD.Ad

/-!
# Routing linear maps

Digit label permutations implementing the value mapping modulo fixed
dyadic lattices up to o(1), by freezing both ends and routing exactly
on inner compatible bands.
-/

open Labels Filter Topology Matrix

variable {α : Type*}

lemma dyPi_anti {r s : α → ℤ} (h : r ≤ s) : dyPi s ≤ dyPi r :=
  fun _ hx i => dyGrid_anti (h i) (hx i)

lemma Labels.Split.decode_join {a b c : α → Band} (h : Split a b c)
    (x : Labels b × Labels c) :
    decode a (h.equiv.symm x) = decode b x.1 + decode c x.2 := by
  funext i
  exact (h i).decode_symm (x.1 i, x.2 i)

variable [Fintype α] {g : Matrix α α ℝ}

def Routes (g : Matrix α α ℝ)
    (p : ∀ n : ℕ, Equiv.Perm (Labels (window α n))) : Prop :=
  ∀ k : α → ℤ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ x, ∃ d : α → ℝ, ‖d‖ ≤ ε ∧
      decode _ (p n x) - g *ᵥ decode _ x - d ∈ dyPi k

namespace Routes

private lemma small (g : Matrix α α ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ ≤ δ → ‖g *ᵥ x‖ ≤ ε := by
  have h : Continuous (g *ᵥ ·) := by fun_prop
  obtain ⟨δ,hd,hh⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x:=0)) ε he
  refine ⟨δ/2, by positivity, fun x hx => ?_⟩
  simpa using (hh (x:=x) (by rw [dist_zero_right]; linarith)).le

lemma mul {f : Matrix α α ℝ} {p q}
    (hp : Routes g p) (hq : Routes f q) (hg : DyMat g) :
    Routes (g*f) (fun n => (q n).trans (p n)) := by
  intro k ε he
  obtain ⟨l,hl⟩ := (hg.receive k).exists
  obtain ⟨δ,hd,hs⟩ := small g (ε/2) (by positivity)
  filter_upwards [hp k (ε/2) (by positivity), hq (fun _ => l) δ hd] with n hn hn'
  intro x
  obtain ⟨d,hd',h⟩ := hn (q n x)
  obtain ⟨e,he',h'⟩ := hn' x
  refine ⟨d + g *ᵥ e, (norm_add_le ..).trans (by linarith [hs e he']), ?_⟩
  have hm := add_mem h (hl.mulVec h')
  rw [mulVec_sub, mulVec_sub, mulVec_mulVec] at hm
  rw [Equiv.trans_apply]
  convert hm using 1
  abel

variable [DecidableEq α]

/-- Act on middle band, leaving ends unchanged. -/
def inner {a b : α → Band} (h : FitsBands g a a) (p : Equiv.Perm (Labels b)) : Prop :=
  ∃ c d e, ∃ u : Split b c e, ∃ v : Split e a d, ∀ x y z,
    p (u.equiv.symm (x, v.equiv.symm (y, z))) =
      u.equiv.symm (x, v.equiv.symm (h.map y, z))

lemma inner_exists {a b : α → Band} (h : FitsBands g a a) (le : a ≤ b) :
    ∃ p : Equiv.Perm (Labels b), inner h p := by
  obtain ⟨c,d,e,u,v⟩ := split_inner le
  let q := v.equiv.trans ((h.map.toEquiv.prodCongr (.refl _)).trans v.equiv.symm)
  refine ⟨u.equiv.trans ((Equiv.prodCongr (.refl _) q).trans u.equiv.symm),
    c,d,e,u,v,fun x y z => ?_⟩
  simp [q]

lemma inner_approx {a b : α → Band} {h : FitsBands g a a}
    {p : Equiv.Perm (Labels b)} (hp : inner h p)
    {k : α → ℤ} {ε δ : ℝ} (hd : 0 ≤ δ)
    (hs : ∀ x : α → ℝ, ‖x‖ ≤ δ → ‖x - g *ᵥ x‖ ≤ ε)
    (hl : ∀ i, (2:ℝ)^lo a i ≤ δ) (hu : k ≤ hi a)
    (x) :
    ∃ d : α → ℝ, ‖d‖ ≤ ε ∧ decode b (p x) - g *ᵥ decode b x - d ∈ dyPi k := by
  obtain ⟨c,d,e,u,v,eq⟩ := hp
  obtain ⟨⟨x,w⟩,rfl⟩ := u.equiv.symm.surjective x
  obtain ⟨⟨y,z⟩,rfl⟩ := v.equiv.symm.surjective w
  have hc : hi c = lo a := u.seam.trans v.bottom
  have hx : ‖decode c x‖ ≤ δ := by
    refine (pi_norm_le_iff_of_nonneg hd).mpr (fun i => ?_)
    rw [← hc] at hl
    obtain ⟨h1,h2⟩ := (c i).decode_box (x i)
    change 0 ≤ decode c x i at h1
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2.le.trans (hl i)
  refine ⟨_,hs _ hx, dyPi_anti hu ?_⟩
  have hz : decode d z ∈ dyPi (hi a) := v.seam.symm ▸ low d z
  have hy : g *ᵥ decode a y - decode a (h.map y) ∈ dyPi (hi a) :=
    high a (h.low.fwd.mulVec (low a y))
  rw [eq, u.decode_join, u.decode_join, v.decode_join, v.decode_join,
    mulVec_add, mulVec_add]
  convert sub_mem (sub_mem hz (h.high.fwd.mulVec hz)) hy using 1
  abel

lemma inner_routes {p : ∀ n : ℕ, Equiv.Perm (Labels (window α n))}
    {a : ℕ → α → Band} (ha : Tendsto a atTop atTop)
    (hp : ∀ᶠ n in atTop, ∃ h : FitsBands g (a n) (a n), inner h (p n)) :
    Routes g p := by
  intro k ε he
  obtain ⟨δ,hd,hs⟩ := small (1-g) ε he
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop.eventually (ge_mem_nhds hd)).exists
  filter_upwards [hp, ha.eventually (eventually_ge_atTop (window α N)),
    ha.eventually (eventually_ge_atTop (Labels.nil k))] with n hn hn' hn''
  obtain ⟨h,hh⟩ := hn
  apply inner_approx hh hd.le
  · simpa [sub_mulVec] using hs
  · intro i
    have : lo (a n) i ≤ -(N:ℤ) := (hn' i).1
    refine (zpow_right_mono₀ (by norm_num : (1:ℝ) ≤ 2) this).trans ?_
    simpa using hN
  · exact (Labels.le_iff.mp hn'').2

theorem ofGrid {r} (hg : GridIso g r r) :
    ∃ (p : ∀ n : ℕ, Equiv.Perm (Labels (window α n))),
      Routes g p ∧ ∃ a : ℕ → α → Band, Tendsto a atTop atTop ∧
        ∀ᶠ n in atTop, ∃ h : FitsBands g (a n) (a n), inner h (p n) := by
  let a n := stagger r (n / 2)
  have ha : Tendsto a atTop atTop := (tendsto_stagger r).comp (by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    exact show k ≤ n / 2 by omega)
  have le : ∀ᶠ n in atTop, a n ≤ window α n := by
    apply eventually_all.mpr; intro i
    filter_upwards [eventually_ge_atTop (2 * (r i).natAbs)] with n hn
    change -(n:ℤ) ≤ r i + -(↑(n/2 : ℕ):ℤ) ∧ r i + ↑(n/2 : ℕ) ≤ n
    constructor <;> omega
  classical
  let p (n : ℕ) : Equiv.Perm (Labels (window α n)) :=
    if h : a n ≤ window α n then (inner_exists (hg.stagger (n/2)) h).choose else Equiv.refl _
  have hp : ∀ᶠ n in atTop, ∃ h : FitsBands g (a n) (a n), inner h (p n) := by
    filter_upwards [le] with n hn
    exact ⟨hg.stagger (n/2), by
      simpa [p,hn] using (inner_exists (hg.stagger (n/2)) hn).choose_spec⟩
  exact ⟨p, inner_routes ha hp, a, ha, hp⟩

end Routes
end BSD.Ad

namespace BSD.Ad

open Filter Topology Set

variable {α β X : Type*} [MetricSpace X]
open scoped Uniformity

lemma uniform_dy_orbit [Finite α] [Finite β] (p : Matrix β α ℝ → X → X)
    (hi : ∀ {g}, DyMat g → Isometry (p g))
    (ha : ∀ {g h}, DyMat g → DyMat h → ∀ x, p (g+h) x = p g (p h x))
    {s : Set X} (hs : Dense s)
    (hb : ∀ y ∈ s, ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧
      ∀ g, DyMat g → (∀ i j, |g i j| ≤ δ) → dist y (p g y) < ε)
    (x : X) :
    UniformContinuous (fun g : {g // DyMat g} => p g.val x) := by
  apply Metric.uniformity_basis_dist.tendsto_right_iff.mpr
  intro ε he
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hs x) (ε/3) (by positivity)
  obtain ⟨δ,hd,h⟩ := hb y hy (ε/3) (by positivity)

  let D := {g : Matrix β α ℝ // DyMat g}
  have ht : Tendsto (fun q : D × D => q.2.val - q.1.val) (𝓤 D) (𝓝 0) := by
    have ht : UniformContinuous (fun g : D => g.val) := uniformContinuous_subtype_val
    rw [UniformContinuous, uniformity_eq_comap_nhds_zero (Matrix β α ℝ),
      tendsto_comap_iff] at ht
    exact ht
  have hs' : ∀ᶠ q : D × D in 𝓤 D, ∀ i j, |(q.2.val - q.1.val) i j| ≤ δ := by
    apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    have := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j).abs
    exact this.eventually (ge_mem_nhds (show |(0:ℝ)| < δ by rw [abs_zero]; positivity))
  apply hs'.mono
  rintro ⟨a,b⟩ hq
  change dist (p a.val x) (p b.val x) < ε
  have hg : DyMat (b.val - a.val) := DyMat.sub b.prop a.prop
  have hsmall : dist (p a.val y) (p b.val y) < ε/3 := by
    have heq := ha a.prop hg y
    rw [add_sub_cancel] at heq
    rw [heq, (hi a.prop).dist_eq]
    exact h _ hg hq
  refine (dist_triangle4 _ (p a.val y) (p b.val y) _).trans_lt ?_
  rw [(hi a.prop).dist_eq, (hi b.prop).dist_eq, dist_comm y x]
  linarith

lemma exists_extend_dy [CompleteSpace X]
    (p : Matrix β α ℝ → X → X)
    (hi : ∀ {g}, DyMat g → Isometry (p g))
    (ha : ∀ {g h}, DyMat g → DyMat h → ∀ x, p (g+h) x = p g (p h x))
    (hu : ∀ x, UniformContinuous (fun g : {g // DyMat g} => p g.val x)) :
    ∃ q : Matrix β α ℝ → X → X, Continuous (Function.uncurry q) ∧
      (∀ g, Isometry (q g)) ∧ (∀ g, DyMat g → q g = p g) ∧
      ∀ g h x, q (g+h) x = q g (q h x) := by
  let q g x := DyMat.dense.extend (fun g => p g.val x) g
  have qc x : Continuous (fun g => q g x) :=
    (DyMat.dense.uniformContinuous_extend (hu x)).continuous
  have eq g (h : DyMat g) : q g = p g := by
    funext x
    exact DyMat.dense.extend_eq (hu x).continuous ⟨g,h⟩
  have iso g : Isometry (q g) := by
    apply Isometry.of_dist_eq
    intro x y
    induction g using Dense.induction DyMat.dense with
    | mem g hg => rw [eq g hg, (hi hg).dist_eq]
    | isClosed => exact isClosed_eq ((qc x).dist (qc y)) continuous_const
  have hc : Continuous (Function.uncurry q) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1 (fun g => (iso g).lipschitzWith) qc
  refine ⟨q,hc,iso,eq,?_⟩
  intro g h x
  induction g using Dense.induction DyMat.dense with
  | isClosed => exact isClosed_eq ((qc x).comp (continuous_id'.add continuous_const)) (qc _)
  | mem g hg =>
    induction h using Dense.induction DyMat.dense with
    | isClosed =>
      exact isClosed_eq ((qc x).comp (continuous_const.add continuous_id'))
        ((iso g).continuous.comp (qc x))
    | mem h hh => rw [eq _ (DyMat.add hg hh), eq g hg, eq h hh, ha hg hh]

end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
