module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arch

/-!
# A fleet parameterized by the motion classes

Internal to Lag. This file builds the fleet, given the following pieces of
ambient theory (hypotheses to discharge):

* compactness in the idèle class group, product formula, Chebotarev;
* the ML/grid and gauge properties of periods.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period _root_.NumberField
open Matrix.GeneralLinearGroup

variable {ι κ J E : Type} [Field E] [NumberField E]


/-- The clock descends. -/
def ct (a : IdeleClass E) : ℝ := -(IdeleClass.time E a).toAdd

class ScalarAPI (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] : Prop where
  time (x : Idele E) : IdeleClass.time E (IdeleClass.mk E x) = Idele.time E x
  compact : ∃ K : Set (Idele E), IsCompact K ∧ ∀ a, ct a = 0 → a ∈ (IdeleClass.mk E) '' K
  cheb (S : Finset Nat.Primes) (σ : Gal(E/ℚ)) :
    ∃ (p : Nat.Primes) (_ : p ∉ S) (v : AbovePrime E p), v.val.arFrob ℚ = σ

lemma clocks_eq [IsGalois ℚ E] [ScalarAPI E] (x : J → Idele E) :
    clocks x = ct ∘ classes x := by
  funext
  rw [clocks, ← ScalarAPI.time]; rfl

lemma Quiet.one (S : Finset Nat.Primes) : Quiet S (1 : Idele E) :=
  ⟨one_mem _, fun _ _ => rfl⟩

section
variable [Fintype ι] [DecidableEq ι]

/-- The first two fleet bounds, with a common parameter. -/
def Grid (Λ : Period ι) (M : ℝ) : Prop :=
  Λ.Net M ∧ ∃ (n : ℕ) (g : Fin n → Λ.rat),
    AddSubgroup.closure (Set.range g) = ⊤ ∧ ∑ j, ‖Λ.phys (g j)‖ ≤ M

lemma enlarge_net {Λ : Period ι} {a b : ℝ} (h : Λ.Net a) (hab : a ≤ b) : Λ.Net b := by
  intro x
  obtain ⟨y,hy,he⟩ := h x
  exact ⟨y,hy,he.trans hab⟩

lemma Grid.mono {Λ : Period ι} {a b : ℝ} (h : Grid Λ a) (hab : a ≤ b) : Grid Λ b := by
  obtain ⟨net,n,g,hg,he⟩ := h
  exact ⟨enlarge_net net hab,n,g,hg,he.trans hab⟩

end

set_option backward.isDefEq.respectTransparency.types false in
class GridAPI (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  grid (Λ : Period ι) : ∃ (n : ℕ) (g : Fin n → ι → ℚ), ∀ Λ' : Period ι,
    Λ'.rat = Λ.rat → Grid Λ' (∑ i, ‖Λ'.phys (g i)‖)
  gauge {Λ Λ' : Period ι} (d : GL ι ℚ)
    (hf : ∀ p : Nat.Primes,
      Same (map (algebraMap _ _) d * Λ.fin p.val) (Λ'.fin p.val))
    (hr : Λ'.real * map (algebraMap _ _) d * Λ.real⁻¹ = 1)
    {M} (h : Λ.Net M) : Λ'.Net M

namespace BandData

variable [Fintype ι] [DecidableEq ι]
variable (D : BandData ι κ J E)

variable {D} in
lemma Warp.real {x y g} (h : D.Warp x y g 0) :
    (D.period y).real * map (algebraMap _ _) g * (D.period x).real⁻¹ = 1 := by
  apply Units.ext
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun z => ?_
  change Matrix.mulVec _ z = Matrix.mulVec (1 : Matrix ι ι ℝ) z
  rw [Matrix.one_mulVec]
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, lin_apply] using h.arch z


variable [Fintype κ] [Fintype J] [IsGalois ℚ E]

/-- Good collection of representatives (no continuity required). -/
structure Prints (r : (J → IdeleClass E) → J → Idele E) : Prop where
  rep (a) : classes (r a) = a
  fleet : Fleet ((fun a => D.scene (r a)) '' {a | 0 ≤ ct ∘ a})
  net (ε : ℝ) : 0 < ε → ∃ B, ∀ a, (∀ j, 0 ≤ ct (a j)) → (∃ j, B ≤ ct (a j)) →
    (D.period (r a)).Net ε

variable {D}

lemma Suited.net_congr [GridAPI ι] {S} (h : D.Suited S) {x y} (e : classes x = classes y)
    {M} (net : (D.period x).Net M) : (D.period y).Net M := by
  obtain ⟨g,hg⟩ := h.small_zero (u := 1) (fun _ => Quiet.one _) x y (by rw [map_div, e]; simp)
  exact GridAPI.gauge g hg.finite hg.real net


/-- Uniform grid cost on compacta with decay. -/
lemma Valid.grid [GridAPI ι] (h : D.Valid) {U : Set (J → Idele E)} (hU : IsCompact U) :
    ∃ M, ∀ y ∈ U, ∀ t, 0 ≤ t →
      Grid (D.period (run E t * y)) (Real.exp (M - ∑ j, t j)) := by
  classical
  let v : InfinitePlace E := Classical.arbitrary _
  obtain ⟨C,hC⟩ := h.contraction v hU
  let S := (fun y => (D.period y).rat) '' U
  have : Finite S := (D.finite_rat hU).to_subtype
  have localGrid (s : S) : ∃ (n : ℕ) (g : Fin n → ι → ℚ), ∀ Λ : Period ι,
      Λ.rat = s.val → Grid Λ (∑ i, ‖Λ.phys (g i)‖) := by
    obtain ⟨y,_,hy⟩ := s.property
    rw [← hy]
    exact GridAPI.grid _
  choose n g b using localGrid
  let m (s : S) := ∑ i, ‖D.readout v (g s i)‖
  obtain ⟨M,hM⟩ := (Set.finite_range m).bddAbove
  refine ⟨C+M, fun y hy t ht => ?_⟩
  let s : S := ⟨_, y, hy, rfl⟩
  refine (b s _ (h.rat_run ..)).mono ?_
  refine (Finset.sum_le_sum (fun _ _ => hC y hy t ht _)).trans ?_
  rw [← Finset.mul_sum, add_sub_right_comm, Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((hM (Set.mem_range_self s)).trans
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))) (Real.exp_pos _).le


variable [GridAPI ι] [ScalarAPI E]

omit [Fintype J] in
lemma compact_rep :
    ∃ K : Set (J → Idele E), IsCompact K ∧ ∀ a : J → IdeleClass E,
      ∃ y ∈ K, classes (run E (ct ∘ a) * y) = a := by
  obtain ⟨K,hK,h⟩ := ScalarAPI.compact (E := E)
  refine ⟨Set.univ.pi (fun _ => K), isCompact_univ_pi fun _ => hK, fun a => ?_⟩
  let x := run E (ct ∘ a)
  have hz : ct ∘ classes x = ct ∘ a := (clocks_eq x).symm.trans (clocks_run ..)
  have hc (j) : ct (a j / classes x j) = 0 := by
    have : ct (classes x j) = ct (a j) := congrFun hz j
    simp only [ct] at *
    rw [map_div]
    simp [neg_inj.mp this]
  choose y hy he using fun j => h _ (hc j)
  have he' : classes y = a / classes x := funext he
  exact ⟨y, fun j _ => hy j, by
    change classes (x*y) = a
    rw [map_mul, he']; exact mul_div_cancel ..⟩


variable {S : Finset Nat.Primes}

/-- Bounded clock boxes give bounded covering radius (including negative clocks). -/
lemma Suited.bounded (h : D.Suited S) (B : ℝ) :
    ∃ M, ∀ x, (∀ j, |clocks x j| ≤ B) → (D.period x).Net M := by
  obtain ⟨K,hK,rep⟩ := compact_rep (E := E) (J := J)
  let box : Set (J → ℝ) := Set.univ.pi (fun _ => Set.Icc (-B) B)
  have hb : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨M,g⟩ := h.toValid.grid <| (hb.prod hK).image
    (((continuous_run E).comp continuous_fst).mul continuous_snd)
  refine ⟨Real.exp M, fun x hx => ?_⟩
  obtain ⟨y,hy,e⟩ := rep (classes x)
  rw [← clocks_eq] at e
  apply h.net_congr e
  have := (g _ ⟨(clocks x, y), ⟨fun j _ => abs_le.mp (hx j), hy⟩, rfl⟩ 0 le_rfl).1
  simpa using this


variable [Nonempty J]

lemma Suited.monitor_uniform (h : D.Suited S) :
    ∃ M, ∀ M' ≥ M, ∀ x, 0 ≤ clocks x → ∀ σ g : Gal(E/ℚ),
      ∃ (p : Nat.Primes) (v : AbovePrime E p) (b : GL ι ℚ_[p.val]),
        (D.scene x).Good v ∧ v.val.arFrob ℚ = g ∧
        ((D.scene x).recolor σ).Large v b 1 ∧
        ((D.period x).atP b).Net M' := by
  classical
  choose p hp v hv using ScalarAPI.cheb (E := E) S
  choose B hB using fun σ g => h.monitor (hp g) (v g) σ
  obtain ⟨B',hB'⟩ := (Set.finite_range (Function.uncurry B)).bddAbove
  obtain ⟨M,hM⟩ := h.bounded B'
  refine ⟨M, fun M' ge x hx σ g => ?_⟩
  obtain ⟨y,hy,e,large⟩ := hB σ g x hx
  refine ⟨p g, v g, _, h.good_scene (hp g) _ _, hv g, large, enlarge_net ?_ ge⟩
  rw [e]
  exact hM y (fun j => (hy j).trans (hB' ⟨(σ,g),rfl⟩))


lemma Suited.prints (h : D.Suited S) : ∃ r, D.Prints r := by
  classical
  obtain ⟨K,hK,rep⟩ := compact_rep (E := E) (J := J)
  choose y hy e using rep
  let r := fun a => run E (ct ∘ a) * y a
  have hc (a) : clocks (r a) = ct ∘ a := by
    rw [clocks_eq, show classes (r a) = a from e a]
  obtain ⟨G,hG⟩ := h.toValid.grid hK
  refine ⟨r,e,⟨?_,?_⟩,?_⟩
  · refine ((D.finite_rat hK).image (fun s => (D.lines, s))).subset ?_
    rintro _ ⟨_,⟨a,_,rfl⟩,rfl⟩
    refine ⟨_, ⟨y a,hy a,rfl⟩, ?_⟩
    exact Prod.ext rfl (h.toValid.rat_run ..).symm
  · let v : InfinitePlace E := Classical.arbitrary _
    obtain ⟨C,hC⟩ := h.toValid.arch_bound v hK
    obtain ⟨M,hM⟩ := h.monitor_uniform
    let M' := max (max 1 (Real.exp G)) (max (C + D.bands.size) M)
    use M'
    rintro _ ⟨a,ha,rfl⟩
    have ge : M ≤ M' := le_trans (le_max_right ..) (le_max_right ..)
    have grid : Grid (D.period (r a)) M' := by
      refine (hG _ (hy a) (ct ∘ a) ha).mono ?_
      refine le_trans ?_ (le_trans (le_max_right ..) (le_max_left ..))
      rw [Real.exp_le_exp, sub_le_self_iff]
      exact Finset.sum_nonneg (fun j _ => ha j)

    refine ⟨le_trans (le_max_left ..) (le_max_left ..), grid.1, grid.2,
      ⟨v.embedding,_,hC (y a) (hy a) (ct ∘ a), fun i => ?_⟩,
      hM _ ge (r a) (by rw [hc]; exact ha)⟩
    change D.lines.avg _ i ≤ M' + D.lines.avg (D.bands.sheet (clocks (r a))).mass i
    rw [D.avg_weight, hc]
    refine le_trans ?_ (add_le_add
      (show C + D.bands.size ≤ M' from le_trans (le_max_left ..) (le_max_right ..)) le_rfl)
    rw [add_assoc]
    exact add_le_add le_rfl (D.weight_le _ _)
  · intro ε hε
    refine ⟨G - Real.log ε, ?_⟩
    rintro a ha ⟨j,hj⟩
    refine enlarge_net (hG _ (hy a) (ct ∘ a) ha).1 ?_
    rw [← Real.le_log_iff_exp_le hε, sub_le_comm]
    exact hj.trans (Finset.single_le_sum (f := ct ∘ a) (fun j _ => ha j) (Finset.mem_univ _))

end BandData
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
