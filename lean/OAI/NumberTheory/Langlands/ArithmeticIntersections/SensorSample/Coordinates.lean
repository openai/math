module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Compatible
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Residues
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Coordinates and changes of lattice

Write σ for the mixed embedding. We build frames on I in which
x(y) is the coordinate vector of mσ(y) in a basis of a fixed
reference fractional ideal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField mixedEmbedding Module Topology _root_.Filter
open scoped nonZeroDivisors

variable (F : Type) [Field F] [NumberField F]

abbrev Idx := Fin (finrank ℝ (mixedSpace F))
abbrev Vec := Idx F → ℝ
abbrev Arch := (mixedSpace F)ˣ
abbrev FI := (FractionalIdeal (𝓞 F)⁰ F)ˣ
abbrev mixedUnit := Units.map (mixedEmbedding F).toMonoidHom

variable {F}
local notation "σ" => mixedEmbedding F

lemma idx_nonempty : Nonempty (Idx F) := ⟨⟨0, finrank_pos⟩⟩

def flBasis (J : FI F) : Basis (Idx F) ℝ (mixedSpace F) :=
  let b := fractionalIdealLatticeBasis F J
  b.reindex (b.indexEquiv (finBasis ℝ _))

def coord (J : FI F) : mixedSpace F ≃L[ℝ] Vec F :=
  (flBasis J).equivFun.toContinuousLinearEquiv

lemma integer_coord (J : FI F) (x : mixedSpace F) :
    (∃ y ∈ J.val, σ y = x) ↔ ∃ k, coord J x = vec k := by
  have r : Set.range (flBasis J) = Set.range (fractionalIdealLatticeBasis F J) := by
    simp only [flBasis, Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  change x ∈ σ '' (J.val : Set F) ↔ _
  rw [← mem_span_fractionalIdealLatticeBasis, ← r, Basis.mem_span_iff_repr_mem]
  change (∀ i, ∃ k : ℤ, (k : ℝ) = coord J x i) ↔ _
  constructor
  · intro h
    choose k hk using h
    exact ⟨k, funext fun i => (hk i).symm⟩
  · rintro ⟨k,hk⟩ i
    exact ⟨k i, congrFun hk.symm i⟩

open FractionalIdeal in
lemma exists_frame {w : FinPlace F} {I : Ideal (𝓞 F)} (hi : IsCoprime I w.asIdeal)
    {J : FI F} {α : Fˣ}
    (he : spanSingleton (𝓞 F)⁰ α.val * J.val = (I * w.asIdeal : Ideal (𝓞 F))) :
    ∃ T : Frame (Idx F) w, T.I = I ∧
      ∀ y, T.x y = coord J (((mixedUnit F α)⁻¹).val * σ y) := by
  let g : 𝓞 F →+ Vec F :=
    { toFun := fun y => coord J (σ ((α : F)⁻¹ * y))
      map_zero' := by simp
      map_add' := by
        intro a b
        rw [RingOfIntegers.coe_eq_algebraMap, map_add, mul_add, map_add, map_add] }
  refine ⟨{
    I := I
    x := g
    inj := fun _ _ h => Subtype.ext
      (mul_left_cancel₀ (inv_ne_zero (Units.ne_zero α))
        (mixedEmbedding_injective _ ((coord J).injective h)))
    covers := exists_residue_lift hi
    integer := ?_
    lattice := ?_
  }, rfl, ?_⟩
  · intro y hy ry
    have : (y : F) ∈ spanSingleton (𝓞 F)⁰ α.val * J.val := by
      rw [he, mem_coeIdeal, Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hi)]
      exact ⟨y, ⟨hy, Ideal.Quotient.eq_zero_iff_mem.mp ry⟩, rfl⟩
    obtain ⟨x,hx,e⟩ := mem_singleton_mul.mp this
    change ∃ k, coord J (σ ((α : F)⁻¹ * y)) = vec k
    rw [e, inv_mul_cancel_left₀ (Units.ne_zero α), ← integer_coord]
    exact ⟨_,hx,rfl⟩
  · intro k
    obtain ⟨x,hx,ex⟩ := (integer_coord J _).mpr ⟨k,(coord J).apply_symm_apply _⟩
    have : α.val * x ∈ spanSingleton (𝓞 F)⁰ α.val * J.val :=
      mem_singleton_mul.mpr ⟨_, hx, rfl⟩
    rw [he, mem_coeIdeal] at this
    obtain ⟨y,hy,ey⟩ := this
    refine ⟨y, Ideal.mul_le_left hy, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right hy), ?_⟩
    change coord J (σ ((α : F)⁻¹ * (algebraMap _ F y))) = _
    rw [ey, inv_mul_cancel_left₀ (Units.ne_zero α), ex, (coord J).apply_symm_apply]
  · intro y
    change coord J (σ _) = _
    rw [map_mul, ← map_inv, ← Units.val_inv_eq_inv_val]; rfl

open scoped Classical

local notation "Lin" => Vec F →L[ℝ] Vec F

def through (J : FI F) (m : Arch F) : Lin :=
  (coord J).toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ _ m.val).comp (coord 1).symm.toContinuousLinearMap)

lemma through_apply (J : FI F) (m : Arch F) (x : Vec F) :
    through J m x = coord J (m.val * (coord 1).symm x) := rfl

lemma through_coord (J : FI F) (m : Arch F) (x : mixedSpace F) :
    through J m (coord 1 x) = coord J (m.val * x) := by
  rw [through_apply, (coord 1).symm_apply_apply]

lemma through_one : (through 1 1 : Lin) = .id ℝ _ :=
  ContinuousLinearMap.ext fun x => by simp [through_apply]

lemma through_continuous (J : FI F) : Continuous (through J) := by
  unfold through
  fun_prop

lemma through_transversal (J : FI F) (m : Arch F) (hm : m ∉ Set.range (mixedUnit F)) :
    Transversal (through J m) := by
  intro k l e
  obtain ⟨x,-,hx⟩ := (integer_coord (1 : FI F) _).mpr ⟨k,(coord 1).apply_symm_apply _⟩
  rw [through_apply, ← hx] at e
  obtain ⟨y,-,hy⟩ := (integer_coord J _).mpr ⟨l,e⟩
  rcases eq_or_ne x 0 with rfl | h
  · have hz : vec k = 0 := (coord 1).symm.injective (by rw [← hx, map_zero, map_zero])
    ext i; simpa [vec_apply] using congrFun hz i
  exfalso
  have hm' : σ (y * x⁻¹) = m.val := by
    rw [map_mul, hy, mul_assoc, ← map_mul, mul_inv_cancel₀ h, map_one, mul_one]
  have hn : y * x⁻¹ ≠ 0 := fun hz =>
    Units.ne_zero m (by rw [← hm', hz, map_zero])
  exact hm ⟨Units.mk0 _ hn, Units.ext hm'⟩

lemma through_near (N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in 𝓝 (1 : Arch F), ∀ x : mixedSpace F, ‖coord 1 x‖ ≤ N →
      ‖coord 1 (m.val * x) - coord 1 x‖ ≤ ε := by
  have h : ∀ᶠ m in 𝓝 (1 : Arch F), ‖through 1 m - through 1 1‖ * N ≤ ε := by
    have hc : ContinuousAt (fun m : Arch F => ‖through 1 m - through 1 1‖ * N) 1 :=
      ((through_continuous (1 : FI F)).continuousAt.sub continuousAt_const).norm.mul continuousAt_const
    exact hc.eventually (ge_mem_nhds (by simpa))
  filter_upwards [h] with m hm x hx
  have := ((through 1 m - through 1 1).le_opNorm (coord 1 x)).trans
    ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans hm)
  simpa [through_one, through_coord] using this

lemma house_bound (y : F) : house y ≤ ‖σ y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun f => ?_
  rw [norm_eq_sup'_normAtPlace]
  change (InfinitePlace.mk f) y ≤ _
  rw [← normAtPlace_apply]
  exact Finset.le_sup' (fun w => normAtPlace w (σ y)) (Finset.mem_univ _)

lemma coord_height (B N : ℝ) : ∃ C, ∀ (m : Arch F) (b : ℝ),
    ‖(m⁻¹).val‖ ≤ Real.exp b * B →
    ∀ y, ‖coord 1 (m.val * σ y)‖ ≤ N → house y ≤ Real.exp (b + C) := by
  let g := (coord (1 : FI F)).symm.toContinuousLinearMap
  obtain ⟨C,hC⟩ := (Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (|B| * (‖g‖ * N)))).exists
  refine ⟨C, fun m b hb y hy => (house_bound y).trans ?_⟩
  have hx : ‖m.val * σ y‖ ≤ ‖g‖ * N := by
    have h := (g.le_opNorm (coord 1 (m.val * σ y))).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    rwa [show g (coord 1 (m.val * σ y)) = _ from (coord 1).symm_apply_apply _] at h
  rw [Real.exp_add, ← m.inv_mul_cancel_left (σ y)]
  refine (norm_mul_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hC (Real.exp_pos b).le)
  rw [← mul_assoc]
  exact mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le))
    hx (norm_nonneg _) (by positivity)

/-! To find a transversal displacement, we'll use a generic point
in the compact subgroup closure. -/

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G]

private lemma finite_countable_compact [Countable G] : Finite G := by
  obtain ⟨x,y,hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : G => {x}) (fun _ => isClosed_singleton) (by ext; simp)
  obtain rfl : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
  have ho : IsOpen ({0} : Set G) := by
    have e : ({0} : Set G) = (· + y) ⁻¹' (interior {y}) := by
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro rfl
        simpa
      · have : z + y = y := Set.mem_singleton_iff.mp (interior_subset hz)
        simpa using this
    rw [e]
    exact isOpen_interior.preimage (by fun_prop)
  have := discreteTopology_of_isOpen_singleton_zero ho
  exact finite_of_compact_of_discrete

lemma generic_displacement {γ : G} (hγ : γ ≠ 0) {s : Set G} (hs : s.Countable)
    (ht : ∀ x ∈ s, ∀ n : ℕ, 0 < n → n • x = 0 → x = 0) :
    ∃ x : G, x ∉ s ∧ MapClusterPt x atTop (fun n : ℕ => n • γ) := by
  let H := (AddSubgroup.zmultiples γ).topologicalClosure
  suffices ¬(H : Set G) ⊆ s by
    obtain ⟨x,hx,h⟩ := Set.not_subset.mp this
    exact ⟨x,h,mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples.mpr hx⟩
  intro hh
  have : Countable H := (hs.mono hh).to_subtype
  have : CompactSpace H := isCompact_iff_compactSpace.mp
    (show IsClosed (H : Set G) from isClosed_closure).isCompact
  have : Finite H := finite_countable_compact
  have hg : γ ∈ H := subset_closure (AddSubgroup.mem_zmultiples γ)
  have h : Nat.card H • (⟨γ,hg⟩ : H) = 0 := card_nsmul_eq_zero'
  exact hγ (ht γ (hh hg) (Nat.card H) Nat.card_pos (congrArg Subtype.val h))

/-! ### Fractional ideal facts -/

open FractionalIdeal

lemma torsion_FI {J : FI F} {n : ℕ} (hn : 0 < n) (he : J ^ n = 1) : J = 1 := by
  cases n with
  | zero => simp at hn
  | succ n =>
    let x := J.val
    have h : x ^ (n+1) = 1 := by
      simpa only [x, Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val he
    have hs : ∑ i ∈ Finset.range (n+1), x ^ i ≠ 0 := by
      rw [Finset.sum_range_succ']
      simp
    apply Units.ext
    apply mul_right_cancel₀ hs
    change x * _ = 1 * _
    rw [one_mul]
    conv_lhs =>
      rw [Finset.sum_range_succ, mul_add, ← pow_succ', h, Finset.mul_sum]
    rw [Finset.sum_range_succ']
    simp only [pow_succ', pow_zero]

abbrev II (F : Type) [Field F] [NumberField F] := ↥(Ideal (𝓞 F))⁰
abbrev idealFI : II F →* FI F := FractionalIdeal.mk0 F
abbrev principal : Fˣ →* FI F := toPrincipalIdeal (𝓞 F) F

lemma exists_integral (J : FI F) : ∃ (a : Fˣ) (I : II F), J = principal a * idealFI I := by
  obtain ⟨x,I,hx,h⟩ := exists_eq_spanSingleton_mul J.val
  have hi : I ≠ 0 := by
    intro hz
    rw [show I = ⊥ from hz, coeIdeal_bot, mul_zero] at h
    exact Units.ne_zero J h
  have hn : algebraMap _ F x ≠ 0 := fun he => hx (Subtype.ext he)
  refine ⟨Units.mk0 _ (inv_ne_zero hn), ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩, Units.ext ?_⟩
  rw [Units.val_mul, principal, coe_toPrincipalIdeal]
  exact h

lemma countable_FI : Countable (FI F) := by
  have h : Countable (Ideal (𝓞 F)) :=
    Set.countable_univ_iff.mp <|
      (Set.countable_iUnion (fun n => (Ideal.finite_setOfPred_absNorm_le n).countable)).mono <|
        fun I _ => Set.mem_iUnion.mpr ⟨I.absNorm, le_refl I.absNorm⟩
  have hc := countable_numberField F
  have : Countable Fˣ := Units.val_injective.countable
  have hs : Function.Surjective (fun p : Fˣ × II F => principal p.1 * idealFI p.2) := by
    intro J
    obtain ⟨a,I,e⟩ := exists_integral J
    exact ⟨(a,I),e.symm⟩
  exact hs.countable

lemma unit_of_principal {a : Fˣ} (h : principal a = 1) :
    ∃ u : (𝓞 F)ˣ, (u.val : F) = a := by
  have f (x : Fˣ) (hx : principal x = 1) : ∃ y, algebraMap (𝓞 F) F y = x.val := by
    apply (mem_one_iff (𝓞 F)⁰).mp
    have e := toPrincipalIdeal_eq_iff.mp hx
    rw [Units.val_one] at e
    rw [← e]
    apply mem_spanSingleton_self
  obtain ⟨b,hb⟩ := f a h
  obtain ⟨c,hc⟩ := f a⁻¹ (by rw [map_inv,h,inv_one])
  have : b * c = 1 := IsFractionRing.injective (𝓞 F) F (by rw [map_mul, hb, hc]; simp)
  exact ⟨⟨b,c,this,(mul_comm ..).trans this⟩, hb⟩

/-- Choose witnesses satisfying a limiting constraint. -/
lemma select_tendsto {X Y : Type} {l : Filter X} {u : Filter Y} [u.IsCountablyGenerated]
    {n : X → ℕ} (hn : Tendsto n l atTop)
    {P : X → Y → Prop} (h : ∀ x, ∃ y, P x y)
    (hl : ∀ U ∈ u, ∀ᶠ x in l, ∃ y ∈ U, P x y) :
    ∃ f, (∀ x, P x (f x)) ∧ Tendsto f l u := by
  obtain ⟨B,hB⟩ := u.exists_antitone_basis
  let Q (x : X) (k : ℕ) := ∃ y ∈ B k, P x y
  have (x : X) : ∃ y, P x y ∧ ∀ k ≤ n x, Q x k → y ∈ B k := by
    by_cases e : Q x (Nat.findGreatest (Q x) (n x))
    · obtain ⟨y,hy,py⟩ := e
      exact ⟨y,py,fun _ hk hq => hB.antitone (Nat.le_findGreatest hk hq) hy⟩
    · obtain ⟨y,py⟩ := h x
      exact ⟨y,py,fun _ hk hq => (e (Nat.findGreatest_spec hk hq)).elim⟩
  choose f pf tf using this
  refine ⟨f,pf,hB.tendsto_right_iff.mpr (fun k _ => ?_)⟩
  filter_upwards [hn.eventually (eventually_ge_atTop k), hl _ (hB.mem k)] with x hx hq
  exact tf x k hx hq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
