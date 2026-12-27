module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Safe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock.Paint

/-!
# Laboratories

All word processing can be done at fixed tile with parameters here.
Constants in the cost inequalities can actually be absolute per primitive.
Given a recipe we need gates whenever lab settings suit the recipe —
an eventual statement in the `course` filter.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Cal Real Filter _root_.Topology Topology Common.TruncPath

variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}

def Stock.knobs (S : Stock B t) : Set S.Knob := insert none (some '' S.dyes)

lemma Stock.knobs_finite (S : Stock B t) : S.knobs.Finite :=
  (S.dyes_finite.image _).insert _

lemma Stock.none_mem_knobs (S : Stock B t) : none ∈ S.knobs := .inl rfl

lemma Stock.some_mem_knobs (S : Stock B t) {x} (h : x ∈ S.dyes) : some x ∈ S.knobs :=
  .inr ⟨_, h,rfl⟩

variable (b : Batch B t a) (T : Tile)

/-- Tile settings. We will arrange `L` on the order of k^β, `D` large fixed,
`fee α` polylogarithmic, `s` on the order of R k^(-β/2). -/
structure Lab where
  rig : Rig b T
  U : OpenSubgroup B.G
  K : Till
  α : Bill
  β : Bill
  L : ℝ
  D : ℝ
  s : ℝ
  rich : spike ≤ α
  paid : 0 ≤ β
  high : 0 < L
  one : 1 ≤ D
  pos : 0 < s

namespace Lab
variable {b T} (W : Lab b T) (j : ℕ)

abbrev S := W.rig.S

/-- Number of terms to take in base units. -/
@[expose] def N (i : ℕ) : ℕ := ⌈W.s / spine.lam i⌉₊

lemma tendsto_lam_N :
    Tendsto (fun i => spine.lam i * (W.N i : ℝ)) spine.u (𝓝 W.s) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g:=fun _ => W.s) (h:=fun i => W.s + spine.lam i)
    tendsto_const_nhds (by simpa using spine.tendsto.const_add W.s)
    (fun i => (div_le_iff₀' (spine.pos i)).mp (Nat.le_ceil _)) (fun i => ?_)
  rw [← le_div_iff₀' (spine.pos i), add_div, div_self (spine.pos i).ne']
  exact (Nat.ceil_lt_add_one (div_pos W.pos (spine.pos i)).le).le

/-- Arithmetic, geometric and combined expense units. -/
@[expose] def ink := fee W.α * (W.s + T.d j)
@[expose] def air := W.D * (T.k * T.d j)
@[expose] def wear := W.ink j + W.air j

/-- Accuracy gain. -/
@[expose] def gain := W.L * W.s

/-- Disk log cost. -/
@[expose] def heat := W.D * T.k
@[expose] def rad := exp (-W.heat)

lemma big : 0 < W.D := zero_lt_one.trans_le W.one
lemma gain_pos : 0 < W.gain := mul_pos W.high W.pos

lemma α_nonneg : 0 ≤ W.α := spike_nonneg.trans W.rich
lemma fee_one : 1 ≤ fee W.α := fee_spike ▸ fee_mono W.rich

lemma air_pos : 0 < W.air j := mul_pos W.big (mul_pos T.k_pos' (T.d_pos j))
lemma ink_pos : 0 < W.ink j := mul_pos (zero_lt_one.trans_le W.fee_one) (add_pos W.pos (T.d_pos j))
lemma wear_pos : 0 < W.wear j := add_pos (W.ink_pos j) (W.air_pos j)
lemma air_wear : W.air j ≤ W.wear j := le_add_of_nonneg_left (W.ink_pos j).le
lemma ink_wear : W.ink j ≤ W.wear j := le_add_of_nonneg_right (W.air_pos j).le

lemma heat_one : 1 ≤ W.heat := one_le_mul_of_one_le_of_one_le W.one T.k_one
lemma heat_d : W.heat * T.d j = W.air j := mul_assoc ..

lemma shrunk : W.rad ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos (zero_lt_one.trans_le W.heat_one))⟩

lemma rad_pos : 0 < W.rad := W.shrunk.1
lemma rad_le_one : W.rad ≤ 1 := W.shrunk.2.le

structure Serves (P : Pier B t) : Prop where
  still : ∀ g ∈ W.U, P.Still (signet g.1)
  safe : ∀ s ∈ W.S.knobs, W.S.Safe T.k W.L W.K W.α W.β P s

structure Ready (P Q : Pier B t) : Prop where
  left : W.Serves P
  right : W.Serves Q
  ferry : Ferry T.k W.L W.rad P Q

structure Ray where
  g : B.G
  mem : g ∈ W.U
  n : ℤ
  atLimit : ℂ
  phase : ℕ → ℂ
  high : 2 * π * atLimit.im = W.L
  plane (i) : 2 * π * (phase i).im = W.L
  tendsto : Tendsto phase spine.u (𝓝 atLimit)

namespace Ray
variable {W} (r : W.Ray)

@[expose] def z (i) := W.S.note (r.phase i) r.n
@[expose] def site (P : Pier B t) := P.loc T.k r.atLimit
@[expose] def sit (P : Pier B t) (i) := P.loc T.k (r.phase i)
@[expose] def pos (x : Desk b) : Position b := r.site ∘ x
@[expose] def toll := W.S.toll r.g r.n
/-- Label change from arithmetic to geometric at a desk. -/
@[expose] def tag (x : Desk b) := W.rig.send (r.toll ∘ x)

lemma tag_away (q) : r.tag (away b q) = (move b T r.n r.g).toEquiv :=
  W.rig.move ..

end Ray

lemma ray_of_circle (g) (hg : g ∈ W.U) (z : ℕ → ℂ)
    (h : ∀ i, ‖z i‖ = W.S.rim W.L) :
    ∃ r : W.Ray, r.g = g ∧ r.z = z ∧ r.atLimit.re ∈ Set.Icc 0 1 := by
  obtain ⟨τ,n,t,ht,hr,hL,he,hz⟩ := W.S.circle W.L spine.u h
  exact ⟨⟨g,hg,n,τ,t,hL,he,ht⟩,rfl,funext hz,hr⟩

end Lab

abbrev Labs := Σ T : Tile, Lab b T

variable {b T}

@[expose] def Lab.Prepared (W : Lab b T) (M : Set (Pier B t)) : Prop :=
  ∀ P ∈ M, ∀ Q ∈ M, ∀ c, Jump c P Q → W.Ready P Q

private lemma Lab.Prepared.mono {W : Lab b T} {M M' : Set (Pier B t)}
    (h : W.Prepared M') (le : M ⊆ M') :
    W.Prepared M :=
  fun P hp Q hq => h P (le hp) Q (le hq)

variable (b)

/-- The filter for finite menus and sufficiently small Galois windows. -/
def course : Filter (Labs b) where
  sets := {s | ∃ M : Set (Pier B t), M.Finite ∧ ∃ u ∈ 𝓝 (1:B.G),
    ∀ T (W : Lab b T), W.Prepared M → (↑W.U : Set B.G) ⊆ u → ⟨T,W⟩ ∈ s}
  univ_sets := ⟨∅,Set.finite_empty,_,univ_mem,fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨M,h,u,hu,f⟩ hsub
    exact ⟨M,h,u,hu,fun T W hp he => hsub (f T W hp he)⟩
  inter_sets := by
    rintro _ _ ⟨M,h,u,hu,f⟩ ⟨M',h',u',hu',f'⟩
    exact ⟨_,h.union h',_,inter_mem hu hu',fun T W hp he =>
      ⟨f T W (hp.mono Set.subset_union_left) (he.trans Set.inter_subset_left),
      f' T W (hp.mono Set.subset_union_right) (he.trans Set.inter_subset_right)⟩⟩

lemma course_iff {b : Batch B t a} {P : Labs b → Prop} :
    (∀ᶠ L in course b, P L) ↔
      ∃ M : Set (Pier B t), M.Finite ∧ ∃ u ∈ 𝓝 (1:B.G),
        ∀ T (W : Lab b T), W.Prepared M → (↑W.U : Set B.G) ⊆ u → P ⟨T,W⟩ := Iff.rfl

lemma course_jump {c} {P Q : Pier B t} (h : Jump c P Q) :
    ∀ᶠ L in course b, L.2.Ready P Q :=
  course_iff.mpr ⟨{P,Q},(Set.finite_singleton _).insert _,_,univ_mem,
    fun _ _ hp _ => hp P (by simp) Q (by simp) c h⟩

lemma course_window {P : B.G → Prop} (h : ∀ᶠ g in 𝓝 (1:B.G), P g) :
    ∀ᶠ L in course b, ∀ g ∈ L.2.U, P g :=
  course_iff.mpr ⟨∅,Set.finite_empty,_,h,fun _ _ _ he _ hg => he hg⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
