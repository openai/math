module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Negative

/-!
# Develop photo demands into invoice payments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.Filter LatticeModifications Replay Anchor UV Origin
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {o : Origin l a} {Ω : Plaque S}
    {K : Ac.{0}} [Tensor K] {Store' : Store} {W : Stock K Store'} {x y : K}
    {A : Type} {G : Sweep.Grid}

def Rapid (o : Origin l a) (Ω : Plaque S) (schedule : ℕ → Set (Plaque S))
    (n : ℕ → ℕ) : Prop :=
  ∀ (D : Finset (Slide o Ω)) (b : Finset (Plaque S)) (d : ℕ),
    ∃ c : ℕ → Plaque S, (∀ t, c t ≤ Ω) ∧
      Tendsto (fun t => area (c t)) atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, ∃ B : Strip D (b ∪ schedule t) (c t),
        d * Fintype.card B.R ≤ 2 ^ bits (n t)

variable [W.Sound] {iv : Invoice G W x (Plaque S) A} (P : Photo o Ω iv)

private lemma epic_quot (u : Sb (W.F x)) :
    ∃ z, ∃ f : W.arr x z, f.Epic ∧ f.ker = u ∧ W.rank z ≤ len _ u.quot := by
  obtain ⟨z,⟨i⟩⟩ := W.essSurj u.quot
  exact ⟨z, u.proj ≫ₐ i.inv, u.proj_epic.seq i.inv_epic, by
    rw [Mor.ker_seq, i.inv_monic.ker, Mor.pull_bot, Sb.ker_proj],
    (W.len_eq _).symm.trans_le ((len _).iso i).le⟩

private lemma expose {s : Finset (Pixel G)} {D : Finset (Slide o Ω)}
    {b : Set (Plaque S)} {c : Plaque S} (B : Strip D b c)
    {ε k : ℝ} {d g : ℕ} (count : d * Fintype.card B.R ≤ 2 ^ bits g)
    (kx : (∑ t : D, P.X.price t.val.t.f) ≤ k)
    (ky : ∀ u ∈ s, (∑ t : D, (P.Y u).price t.val.t.g) ≤ k)
    (ready : ∀ u ∈ s, ∃ D₀ δ, Negative (iv.page u) P.X (P.Y u) D₀ ε δ ∧
      D₀ ⊆ D ∧ len _ ((iv.page u).cash c).ker.quot ≤ δ) :
    ∃ Sht : Shutter iv, Sht.Exposed s b ε k d g := by
  choose neg f epic ker cost using fun i => epic_quot (P.X.cut (B.f i))
  choose r h using fun j => P.right (B.vg j)
  choose paper h hy cy tag using fun u j => h j u
  let Sht : Shutter iv := {
    L := B.L
    J := B.R
    neg := neg
    paper := paper
    left := f
    right := h
    sel := B.sel
    req := r
  }
  refine ⟨Sht, ?_, ?_, count, tag, fun u hu p => ?_⟩
  · exact le_trans (Finset.sum_le_sum
      (fun i _ => (cost i).trans (P.left (B.vf i)))) ((B.cost_f P.X).trans kx)
  · exact fun u hu => le_trans (Finset.sum_le_sum (fun j _ => cy u j))
      ((B.cost_g (P.Y u)).trans (ky u hu))
  · obtain ⟨_,_,q,sub,low⟩ := ready u hu
    refine q sub B low (fun k => W.join p (f k.1) (h u k.2)) fun i j => ?_
    rw [join_ker W _ _ _ (epic i), ker, hy]
    · rw [ker]
      exact P.X.free (B.vf i)
    · rw [hy]
      exact (P.Y u).free (B.vg j)

include P in
theorem Photo.pays [LengthComplete W.C]
    {schedule : ℕ → Set (Plaque S)} {n : ℕ → ℕ}
    (rapid : Rapid o Ω schedule n) : iv.Pays schedule n where
  generates u := (P.bill u).generates
  issue s b ε d pos := by
    classical
    choose D δ hδ neg using fun u => negative (P.bill u) (P.backed u) pos
    let d₀ := s.biUnion D
    let kx := ∑ t : d₀, P.X.price t.val.t.f
    let ky u := ∑ t : d₀, (P.Y u).price t.val.t.g
    obtain ⟨k,hk⟩ := (s.finite_toSet.image ky).bddAbove
    obtain ⟨c,sub,tiny,r⟩ := rapid d₀ b d
    have low : ∀ᶠ t in atTop, ∀ u ∈ s, len _ ((iv.page u).cash (c t)).ker.quot ≤ δ u :=
      (eventually_all_finset s).mpr fun u _ =>
        ((P.bill u).tiny _ sub tiny).eventually (ge_mem_nhds (hδ u))
    refine ⟨max kx k,?_⟩
    filter_upwards [low,r] with t lo ⟨B,count⟩
    refine expose P B count (le_max_left ..) (fun u hu => le_max_of_le_right (hk ⟨u,hu,rfl⟩))
      fun u hu => ⟨_,_, neg u, Finset.subset_biUnion_of_mem D hu, lo u hu⟩
