module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Stencil
import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Factoring a row from the one-grid principle

Suppose a row of arrows generates an object as seen by each test;
and we want to factor another row through it, with the factorization
known to exist in each test. The one-grid principle of P4 deals
with sequences exhausting in rank. We pass from a general family
to a sequence.

Given the object and the desired arrow out of it at each test,
consider all "pieces": arrows realizing those solutions after precomposition
along one arrow in. Direct the pieces by factorization. In the test
categories, length completeness then gives convergence of the images
of those incoming arrows, and joint generation identifies the limit.
Finally we diagonalize, with just countably many tests.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation

open _root_.CategoryTheory Filter Topology
open scoped Ac
open LatticeModifications Flight

/-- Diagonalize while increasing the index. -/
private lemma diagonal {I X : Type} [Nonempty I] [Preorder I] [IsDirectedOrder I]
    {f : I → X} {l : Filter X} [l.IsCountablyGenerated] (h : Tendsto f atTop l) :
    ∃ u : ℕ → I, (∀ n, u n ≤ u (n+1)) ∧ Tendsto (f ∘ u) atTop l := by
  obtain ⟨B, b⟩ := l.exists_antitone_basis
  have (n) (i : I) : ∃ j, i ≤ j ∧ f j ∈ B n :=
    ((eventually_ge_atTop i).and (h.eventually (b.mem n))).exists
  choose g ge hg using this
  let u (n : ℕ) : I := Nat.rec (g 0 (Classical.ofNonempty : I)) (fun k => g (k+1)) n
  exact ⟨u, fun _ => ge .., b.tendsto (by rintro (_ | _) <;> exact hg ..)⟩

variable {ι : Type} {D : TriCat.{0}} {E : Ac.{0}} {s : Sky ι D E} {T Z : D}

private structure Piece (s : Sky ι D E) {T Z : D}
    (p : ∀ x : Set.Ici (0 : ι → ℚ), Mor (s.val x T) (s.val x Z)) where
  B : D.ac
  lit : s.Lit 0 (D.unpack B)
  a : Mor B (D.pack T)
  b : Mor B (D.pack Z)
  comm x : (s.test x.val).map b = (s.test x.val).map a ≫ₐ p x

variable {p : ∀ x : Set.Ici (0 : ι → ℚ), Mor (s.val x T) (s.val x Z)}

private instance : Preorder (Piece s p) where
  le i j := ∃ u, u ≫ₐ j.a = i.a ∧ u ≫ₐ j.b = i.b
  le_refl i := ⟨aid _, Mor.aid_seq _, Mor.aid_seq _⟩
  le_trans _ _ _ := fun ⟨u, h, h'⟩ ⟨v, k, k'⟩ =>
    ⟨u ≫ₐ v, by rw [Mor.seq_assoc, k, h], by rw [Mor.seq_assoc, k', h']⟩

variable [Abel E] [Measured E]
    (path : s.Path (𝟭 D))
include path

private theorem directed : IsDirectedOrder (Piece s p) := by
  refine ⟨fun i j => ⟨⟨bip i.B j.B, ?_, bip.desc i.a j.a, bip.desc i.b j.b, ?_⟩,
    ⟨bip.inl, bip.inl_desc .., bip.inl_desc ..⟩,
    ⟨bip.inr, bip.inr_desc .., bip.inr_desc ..⟩⟩⟩
  · intro x hx k hk
    exact (path.cohom x).obs_zero_mid (D.biprod_tri ..).ext (i.lit hx hk) (j.lit hx hk)
  · intro x
    simp only [bip.desc, AF.map_add, AF.map_seq, Mor.add_seq, Mor.seq_assoc, i.comm, j.comm]

open scoped RankMetric

private noncomputable def image (i : Piece s p) (x : Set.Ici (0 : ι → ℚ)) :=
  ((s.test x.val).map i.a).range

variable [Finite ι] [LengthComplete E]

private theorem sequence [Nonempty (Piece s p)]
    (gen : ∀ x : Set.Ici (0 : ι → ℚ), (⨆ i : Piece s p, image i x) = (⊤ : Sb (s.val x T))) :
    ∃ u : ℕ → Piece s p, (∀ n, u n ≤ u (n+1)) ∧
      ∀ x, Tendsto (fun n => image (u n) x) atTop (𝓝 ⊤) := by
  have : IsDirectedOrder (Piece s p) := directed path
  have t : Tendsto (fun i : Piece s p => image i) atTop (𝓝 ⊤) := by
    refine tendsto_pi_nhds.mpr fun x => ?_
    rw [Pi.top_apply, ← gen x]
    refine tendsto_atTop_iSup (fun i j hij => ?_)
    obtain ⟨_, h, _⟩ := hij
    unfold image
    rw [← h, AF.map_seq]
    apply Mor.range_seq_le
  obtain ⟨u, m, c⟩ := diagonal t
  exact ⟨u, m, tendsto_pi_nhds.mp c⟩

private theorem realize
    (pos : s.Lit 0 T) (pos' : s.Lit 0 Z)
    (gen : ∀ x : Set.Ici (0 : ι → ℚ), (⨆ i : Piece s p, image i x) = (⊤ : Sb (s.val x T))) :
    ∃ h : T ⟶ Z, ∀ x : Set.Ici (0 : ι → ℚ), s.map x h = p x := by
  have : Nonempty (Piece s p) := ⟨⟨D.pack T, pos, 0, 0, fun x => by simp⟩⟩
  obtain ⟨u, step, t⟩ := sequence path gen
  let a : ∀ n, D.unpack (u n).B ⟶ T := fun n => (u n).a.untri
  let b : ∀ n, D.unpack (u n).B ⟶ Z := fun n => (u n).b.untri
  have ex : ∃! h, ∀ n, a n ≫ h = b n := by
    refine path.oneGrid a b ⟨fun n => (u n).lit, pos, ?_⟩ pos' step ?_
    · intro x hx
      have e := continuous_rk.continuousAt.tendsto.comp (t ⟨x, hx⟩)
      rw [Sb.rk_top] at e
      unfold Pair.Draft.Generates
      rw [← sub_self (len E (s.val x T))]
      exact tendsto_const_nhds.sub e
    · intro n x hx
      change _ ≤ ((s.test x).map (u n).b).ker
      rw [(u n).comm ⟨x, hx⟩]
      apply Mor.ker_le_seq
  obtain ⟨h, hh⟩ := ex.exists
  refine ⟨h, fun x => ?_⟩
  have top : ⊤ ≤ (s.map x h - p x).ker := by
    apply le_of_tendsto' (t x)
    intro n
    apply Mor.range_le_ker_iff.mpr
    rw [Mor.seq_sub, ← (u n).comm]
    apply sub_eq_zero.mpr
    exact ((s.test x).onTri_comp (a n) h).symm.trans (congrArg (s.map x) (hh n))
  rw [← sub_eq_zero, ← Mor.aid_seq (_ - _), ← Mor.range_le_ker_iff]
  exact le_top.trans top

/-- Testwise factorization implies factorization, if the row jointly
generates testwise and the objects have the indicated positivities. -/
public theorem row_grid {A : D}
    (pos : s.Bright A) (posT : s.Lit 0 T) (posZ : s.Lit 0 Z)
    {M : Type} (f : M → (A ⟶ T)) (g : M → (A ⟶ Z))
    (gen : ∀ x, 0 ≤ x → Tree.Generates (s.map x ∘ f))
    (fact : ∀ x, 0 ≤ x → Tree.Factors (s.map x ∘ f) (s.map x ∘ g)) :
    ∃ h : T ⟶ Z, ∀ m, f m ≫ h = g m := by
  have lit : s.Lit 0 A :=
    let ⟨_, left, a⟩ := pos
    fun _ hx => a ((show _ ≤ (0 : ι → ℚ) from fun i => (left i).le).trans hx)
  choose q comm using fun x : Set.Ici (0 : ι → ℚ) => fact x x.2
  let piece (m : M) : Piece s q :=
    ⟨D.pack A, lit, D.packMor (f m), D.packMor (g m), fun x => comm x m⟩
  have covers (x : Set.Ici (0 : ι → ℚ)) :
      (⨆ i : Piece s q, image i x) = (⊤ : Sb (s.val x T)) := by
    let R := ⨆ i : Piece s q, image i x
    have : R.proj = 0 := by
      apply gen x x.2
      intro m
      rw [Mor.seq_zero, ← Mor.range_le_ker_iff, Sb.ker_proj]
      exact le_iSup (fun i => image i x) (piece m)
    change R = ⊤
    rw [← R.ker_proj, this, Mor.ker_zero]
  obtain ⟨h, hh⟩ := realize path posT posZ covers
  refine ⟨h, fun m => path.faithfulTop pos posZ _ _ ?_⟩
  let x : Set.Ici (0 : ι → ℚ) := ⟨0, Set.self_mem_Ici⟩
  exact ((s.test 0).onTri_comp ..).trans
    ((congrArg (_ ≫ₐ ·) (hh x)).trans (comm x m).symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation
