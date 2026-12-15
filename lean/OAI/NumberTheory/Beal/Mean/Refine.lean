module

public import OAI.NumberTheory.Beal.Mean.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.Ring.Real
import OAI.NumberTheory.Beal.Mean.Solve
import Mathlib.Order.Filter.Curry

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Mean
open Filter Topology

section Barrier

variable {I : Type} (U : Ultrafilter I) {X : I → Type}

private abbrev Space (B : ∀ i, X i → ℝ) :=
  {x : ∀ i, X i // ∃ c, ∀ᶠ i in U, B i (x i) ≤ c}

private theorem barrier
    (m : ∀ i, Mean (X i)) (B : ∀ i, X i → ℝ) (hb : ∀ i, Bdd (B i))
    (hn : ∀ i x, 0 ≤ B i x)
    (h0 : Tendsto (fun i => m i (B i)) U (𝓝 0)) :
    ∃ M : Mean (Space U B),
      ∀ (f : ∀ i, X i → ℝ), (∀ i, Bdd (f i)) → (∀ i x, 0 ≤ f i x) →
      ∀ g : Space U B → ℝ, Bdd g →
      (∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, g z ≤ f i (z.val i) + ε) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, M g ≤ m i (f i) + ε := by
  let S : Set (Space U B → ℝ) :=
    {h | Bdd h ∧ ∃ (f : ∀ i, X i → ℝ) (c : ℝ),
      (∀ i, Bdd (f i)) ∧ (∀ i x, 0 ≤ f i x) ∧
      (∀ᶠ i in U, m i (f i) ≤ c) ∧
      (∀ z, ∀ᶠ i in U, c ≤ h z + f i (z.val i))}
  have hz : 0 ∈ S := by
    refine ⟨Bdd.const _, fun i => 0, 0, fun i => Bdd.const _, fun i x => le_rfl, ?_, ?_⟩
    · exact Eventually.of_forall (fun i => (map_zero _).le)
    · simp
  have ha : ∀ h ∈ S, ∀ h' ∈ S, h + h' ∈ S := by
    rintro h ⟨bh,f,c,b,n,l,r⟩ h' ⟨bh',f',c',b',n',l',r'⟩
    refine ⟨bh.add bh', fun i => f i + f' i, c+c', fun i => (b i).add (b' i),
      fun i x => add_nonneg (n i x) (n' i x), ?_, ?_⟩
    · filter_upwards [l,l'] with i hi hi'
      rw [map_add]
      exact add_le_add hi hi'
    · intro z
      filter_upwards [r z, r' z] with i hi hi'
      exact (add_le_add hi hi').trans (add_add_add_comm ..).le
  have hw : ∀ h ∈ S, ∀ ε : ℝ, 0 < ε → ∃ z, 0 ≤ h z + ε := by
    rintro h ⟨-,f,c,b,n,l,r⟩ ε hε
    have pick (i) : ∃ x, f i x + B i x < m i (f i) + m i (B i) + ε/2 := by
      by_contra! h
      have hle := (m i).const_le ((b i).add (hb i)) h
      rw [map_add] at hle
      linarith only [hle,hε]
    choose x hx using pick
    have bd : ∀ᶠ i in U, f i (x i) + B i (x i) ≤ c+ε := by
      filter_upwards [l, h0.eventually (ge_mem_nhds (half_pos hε))] with i hi hb
      linarith only [hx i, hi, show m i (B i) ≤ ε/2 from hb]
    let z : Space U B := ⟨x,c+ε,bd.mono fun i h =>
      (le_add_of_nonneg_left (n i _)).trans h⟩
    obtain ⟨i,hi,ri⟩ := (bd.and (r z)).exists
    refine ⟨z, ?_⟩
    change c ≤ h z + f i (x i) at ri
    linarith only [hi,ri,hn i (x i)]
  obtain ⟨M,hM⟩ := solve S hz
    (fun _ h _ h' => ⟨_,ha _ h _ h',fun _ => le_rfl⟩) hw (fun _ h => h.1)
  refine ⟨M, fun f b n g bg r ε hε => ?_⟩
  by_contra h
  have freq : ∃ᶠ i in U, ¬ M g ≤ m i (f i) + ε := not_eventually.mp h
  have low : ∀ᶠ i in U, m i (f i) ≤ M g - ε :=
    (Ultrafilter.frequently_iff_eventually.mp freq).mono fun i hi =>
      le_sub_iff_add_le.mpr (not_le.mp hi).le
  have hh : (fun z => (M g - ε/2) - g z) ∈ S := by
    refine ⟨(Bdd.const _).sub bg, f, M g - ε, b, n, low, ?_⟩
    intro z
    filter_upwards [r z _ (half_pos hε)] with i hi
    linarith only [hi]
  have hle := hM _ hh
  rw [M.sub, M.const] at hle
  linarith only [hle,hε]

end Barrier

variable {J P : Type} {Y : P → J → Type}

/-- A refinement of the index filter, sample sequences and means for a family of
mean spaces at each index. -/
public structure Refinement (F : Filter J) (m : ∀ p j, Mean (Y p j)) where
  I : Type
  U : Ultrafilter I
  index : I → J
  tendsto : Tendsto index U F
  Z : P → Type
  pr : ∀ {p}, Z p → ∀ i, Y p (index i)
  mean : ∀ p, Mean (Z p)
  calm {p} (z : Z p) (f : ∀ j, Y p j → ℝ)
      (hb : ∀ j, Bdd (f j))
      (hn : ∀ j y, 0 ≤ f j y)
      (h : Tendsto (fun j => m p j (f j)) F (𝓝 0)) :
    Tendsto (fun i => f _ (pr z i)) U (𝓝 0)
  fatou {p} (f : ∀ i, Y p (index i) → ℝ)
      (hb : ∀ i, Bdd (f i)) (hn : ∀ i y, 0 ≤ f i y)
      (g : Z p → ℝ) (hg : Bdd g)
      (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, g z ≤ f i (pr z i) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, mean p g ≤ m p _ (f i) + ε

public theorem curry_neBot (F : Filter J) (G : Filter P) [F.NeBot] [G.NeBot] :
    (F.curry G).NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have hf : ∀ᶠ _ in F.curry G, False := by rw [h]; simp
  obtain ⟨_,he⟩ := (eventually_curry_iff.mp hf).exists
  obtain ⟨_,hne⟩ := he.exists
  exact hne

public theorem exists_refinement (F : Filter J) (m : ∀ p j, Mean (Y p j)) [F.NeBot] :
    Nonempty (Refinement F m) := by
  classical
  let Q (p) := {f : ∀ j, Y p j → ℝ //
    (∀ j, Bdd (f j)) ∧ (∀ j y, 0 ≤ f j y) ∧ Tendsto (fun j => m p j (f j)) F (𝓝 0)}
  have qne (p) : Nonempty (Q p) :=
    ⟨fun j => 0, fun j => Bdd.const _, fun j y => le_rfl, by simp⟩
  have qdir (p) : IsDirectedOrder (Q p) := by
    constructor
    rintro ⟨f,b,n,h⟩ ⟨g,c,n',k⟩
    refine ⟨⟨f+g, fun j => (b j).add (c j),
      fun j y => add_nonneg (n j y) (n' j y), ?_⟩,
      fun j y => le_add_of_nonneg_right (n' j y), fun j y => le_add_of_nonneg_left (n j y)⟩
    simpa only [Pi.add_apply,map_add,add_zero] using h.add k
  have qd : IsDirectedOrder (∀ p, Q p) := by
    constructor
    intro x y
    choose z hx hy using fun p => exists_ge_ge (x p) (y p)
    exact ⟨z,hx,hy⟩
  let I := (∀ p, Q p) × J
  let G : Filter I := atTop.curry F
  have : G.NeBot := curry_neBot _ _
  let U := Ultrafilter.of G
  have hu : (U : Filter I) ≤ G := Ultrafilter.of_le _
  have t₁ : Tendsto Prod.fst (U : Filter ((∀ p, Q p) × J)) atTop :=
    tendsto_fst.mono_left (hu.trans curry_le_prod)
  have t₂ : Tendsto Prod.snd (U : Filter ((∀ p, Q p) × J)) F :=
    tendsto_snd.mono_left (hu.trans curry_le_prod)
  let B (p) (i : I) := (i.1 p).val i.2
  have hB (p) : Tendsto (fun i => m p _ (B p i)) U (𝓝 0) := by
    intro s hs
    apply hu
    apply mem_curry_iff.mpr
    exact Eventually.of_forall fun q => (q p).property.2.2 hs
  choose M hM using fun p => barrier U (fun i => m p _) (B p)
    (fun i => (i.1 p).property.1 i.2) (fun i => (i.1 p).property.2.1 i.2) (hB p)
  refine ⟨⟨I,U, Prod.snd, t₂, (fun p => Space U (B p)), (fun z => z.val), M, ?_, hM _⟩⟩
  rintro p ⟨z,c,hc⟩ f b n h
  change Tendsto (fun i => f _ (z i)) U (𝓝 0)
  refine tendsto_order.2 ⟨fun _ hn => Eventually.of_forall fun i => lt_of_lt_of_le hn (n _ _), ?_⟩
  intro ε hε
  obtain ⟨a,ha,hac⟩ : ∃ a : ℝ, 0 < a ∧ c < a * ε := by
    obtain ⟨a,ha⟩ := exists_gt (max 0 (c/ε))
    exact ⟨a,(max_lt_iff.mp ha).1, (div_lt_iff₀ hε).mp (max_lt_iff.mp ha).2⟩
  let g : Q p := ⟨fun j => a • f j, fun j => (b j).smul a,
    fun j y => mul_nonneg ha.le (n j y), by
      simpa only [map_smul,smul_eq_mul,mul_zero] using h.const_mul a⟩
  let q := Function.update (Classical.arbitrary (∀ p, Q p)) p g
  filter_upwards [t₁.eventually (eventually_ge_atTop q), hc] with i hi he
  have hgi := hi p
  rw [show q p = g from Function.update_self ..] at hgi
  exact lt_of_mul_lt_mul_left (((hgi i.2 (z i)).trans he).trans_lt hac) ha.le

end OAI.NumberTheory.Beal.Mean
