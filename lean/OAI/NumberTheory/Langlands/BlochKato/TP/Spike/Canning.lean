module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.CanAPI.Can
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingCarpet
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardLayout
import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Pages

/-!
# Passing seam bounds into the ultralimit

This establishes `CanAPI`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open Filter Topology
open Script ED Catalog
open scoped Ac

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable [Serre.Available.{0}] {U : UFrame I}
variable {D P V B : Type} [AddCommGroup P] [AddCommGroup B] [Lattice B]
variable {a : (i : I) → Raw (C i) (Bool → B)} {g : Grid (U.ranked C).cat (Bool → B)}
variable {r : Raw.Coding a g}
variable {c : Catalog D P} {j : P → B}

section
variable {W : (i : I) → (Bool → P) → Sb (a i).Y} {w : (Bool → P) → AddSubgroup g.Space}

private lemma sieve_pair (c : Catalog D P) (hw : ∀ p, r.Pair (fun i => W i p) (w p))
    (d p u) :
    r.Pair (fun i => c.sieve (W i) d p u) (c.sieve w d p u) := by
  classical
  unfold sieve
  generalize c.tests d u = s
  induction s using Finset.induction_on with
  | empty => simpa using hw p
  | @insert xy s _ ih =>
    simp_rw [Finset.inf_insert]
    simp_rw [inf_left_comm _ (wall _ p xy)]
    exact ((hw _).sup (hw _)).inf ih

variable {K : Type} [CommRing K] [Module K g.Space] {b : Carpet K g.Space}
variable {J : (i : I) → D → Sb (a i).Y} {Z : D → (Bool → P) → AddSubgroup g.Space}
variable (hw : ∀ p, r.Pair (fun i => W i p) (w p)) (hb : g.Physical b)
    (hz : ∀ d p, r.Pair (fun i => J i d ⊓ W i p) (Z d p)) (h : c.RawSharp U.f W J)
include hw hb hz h

private lemma arrives : c.Arrives b w Z := by
  have lo d (hd : c.Good d) p u : Z d p ≤ c.sieve w d p u := by
    rw [le_sieve]
    exact ⟨(hz d p).le (hw _) (.of_forall fun _ => inf_le_right),
      fun _ _ ht => (hz d p).le ((hw _).sup (hw _)) (h.test hd ht)⟩
  refine ⟨fun _ p => (hz _ p).nice hb, lo _, ?_⟩
  intro d hd p
  have hp := sieve_pair c hw d p
  have hn u := (hp u).nice hb
  rw [tendsto_order]
  refine ⟨fun _ ht => .of_forall fun u => ht.trans_le
    (((hz d p).nice hb).mono (hn u) (lo d hd p u)), ?_⟩
  intro t ht
  obtain ⟨ε, hε, he⟩ := exists_between (sub_pos.mpr ht)
  obtain ⟨s, h₁, h₂⟩ := h.approx (p:=p) hd hε
  have hs : b.size (c.sieve w d p s) - b.size (Z d p) ≤ ε := by
    apply le_of_tendsto (((hp s).size hb).sub ((hz d p).size hb))
    filter_upwards [h₂] with i hi
    have hgap : gap (c.sieve (W i) d p s) (J i d) ≤ ε := by
      rw [sieve, c.tests_eq h₁]
      exact hi
    exact le_trans (sub_le_sub_left (rk_mono
      (le_inf inf_le_right (inf_le_left.trans inf_le_left))) _) hgap
  filter_upwards [eventually_ge_atTop s] with u hu
  exact ((hn u).mono (hn s) (c.sieve_anti w d p hu)).trans_lt
    (sub_lt_sub_iff_right _ |>.mp (hs.trans_lt he))

private lemma sharp [Preorder P]
    (hm : ∀ {p q}, p ≤ q → ∀ᶠ i in U.f, W i p ≤ W i q) :
    c.Sharp w Z b.size 1 where
  pull _ hp := ((hw _).inf (hz _ _)).eq (hz _ _) (by
    filter_upwards [hm hp] with i hi
    rw [inf_left_comm, inf_of_le_left hi])
  lower hd hr hx hy := by
    rw [mul_one]
    exact ge_of_tendsto ((hz _ _).size hb) (h.lower hd hr hx hy)
  upper hd hr := by
    rw [mul_one]
    exact le_of_tendsto ((hz _ _).size hb) (h.upper hd hr)
  high hd hr hx hy := by
    rw [mul_one]
    exact tendsto_nhds_unique_of_eventuallyEq ((hz _ _).size hb) tendsto_const_nhds
      (h.high hd hr hx hy)
  guard g x y z p q := (hz _ _).le ((hz _ _).sup (hz _ _)) (h.guard g x y z p q)

end

private lemma within {K : Type} [CommRing K] [Module K g.Space] {b : Carpet K g.Space}
    {l e : Lens V} {m : Pattern l e} {x : ℝ}
    {Z : (i : I) → Set (El (a i).Y)} {z : Set g.Space}
    {P : (i : I) → Set (l.Index → El (a i).Y)} {p : Set (l.Index → g.Space)}
    {Q : (i : I) → Set (e.Index → El (a i).Y)} {q : Set (e.Index → g.Space)}
    (hb : g.Physical b)
    (hz : r.Rel (fun i => solo (Z i)) (solo z)) (hp : r.Rel P p) (hq : r.Rel Q q)
    (h : ∀ᶠ i in U.f, m.Within sbSize (Z i) (P i) (Q i) x) :
    m.Within b.rank z p q x := by
  have h₁ : r.Rel (fun i => {y | m.upTo (Z i) (P i) (Q i) y}) {y | m.upTo z p q y} := by
    simp_rw [Pages.upTo ℤ]
    apply Raw.Coding.Rel.image
    apply Raw.Coding.Rel.kernel
    apply Raw.Coding.bundle
    rintro ⟨_, _|_|_⟩
    · exact hz
    · exact hp
    · exact hq
  have h₂ : r.Rel (fun i => {y | ∀ t : Bool, y t ∈ Z i}) {y | ∀ t, y t ∈ z} := by
    simp_rw [pi_repr ℤ]
    apply Raw.Coding.Rel.image
    apply Raw.Coding.bundle
    exact fun _ => hz
  exact le_of_tendsto_of_tendsto (h₁.rank hb) ((h₂.rank hb).add_const x) h

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike
open Script ED Catalog

public theorem canAPI : CanAPI := by
  constructor
  intro D P V B _ _ _ _ _ _ I C _ _ _ U _ c μ j hj b a r γ lane J hs hm carpet hc
  choose Z hz using fun d p => r.exists_pair (j ∘ p) (fun i => J i d) hc
  have hw := fun p => r.wire_pair (j ∘ p)
  refine ⟨Z, arrives hw hc hz hs, sharp hw hc hz hs
    (fun h => r.wire_mono_ae (fun _ => hj (h _))), ?_⟩
  intro d p l e m neg L ht
  beta_reduce
  rw [mul_one, b.lineAt_plot, b.lineAt_plot, lane _ _ ht.left, lane _ _ ht.right]
  exact within hc (hz d p).rel (r.cols_rel ..) (r.cols_rel ..) (hm ht)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
