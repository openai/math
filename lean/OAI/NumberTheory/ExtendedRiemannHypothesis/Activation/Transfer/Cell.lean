module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Gap
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Compactness

/-!
# Localizing in cut arrangements

Each signal of interest at a stage will be *resolved*: a sum of pieces localized to
cells of the given cut arrangement. Localization is witnessed by a high-sided convex
profile tapped on the piece.

We prove the approximate product axiom for resolved signals by picking a piece of
each factor, then

* counting tags at these two pieces, with extra control for a noncentral piece;
* locating these pieces along a momentum splitting, using the infimal convolution
  tapped on the product.

This is the finite part of §"Recovering multiplication at the same momenta".
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set Bose

variable {C : Finset Cut} {s t : Set C} {P Q : Momentum}

open scoped Classical in
/-- Strict membership in the sign cell, encoded by which cuts we're to the right of. -/
def Fits (s : Set C) (P : Momentum) : Prop :=
  ∀ c : C, if c ∈ s then c.val.b < P.coord c.val.u else P.coord c.val.u < c.val.b

lemma Fits.unique (hs : Fits s P) (ht : Fits t P) : s = t := by
  ext c
  specialize hs c
  specialize ht c
  split_ifs at hs ht <;> grind

lemma fits_zero : Fits (∅ : Set C) 0 := by
  intro c
  simpa using c.val.pos

lemma Fits.close (hs : Fits s P) (ht : Fits s Q) : Close C P Q := by
  intro c hc
  specialize hs ⟨c, hc⟩
  specialize ht ⟨c, hc⟩
  split_ifs at hs ht
  · exact Or.inr ⟨hs.le, ht.le⟩
  · exact Or.inl ⟨hs.le, ht.le⟩

lemma conv_bound {f g : PL} (hf : 0 ≤ f) (hg : 0 ≤ g) (P : Momentum) :
    ∃ X Y : Momentum, X.SumsTo Y P ∧
      f.eval X ≤ (f.conv g).eval P ∧ g.eval Y ≤ (f.conv g).eval P := by
  let S := {p : Momentum × Momentum × Momentum |
    p.1.SumsTo p.2.1 p.2.2 ∧
    f.eval p.1 ≤ (f.conv g).eval p.2.2 ∧ g.eval p.2.1 ≤ (f.conv g).eval p.2.2}
  have hc : IsClosed S := by
    unfold S
    rw [ofPred_and, ofPred_and]
    exact Momentum.isClosed_sumsTo.inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop)))
  have mem : P ∈ (fun p => p.2.2) '' S := by
    refine Momentum.denseRange_of.induction_on P
      (hc.isCompact.image (continuous_snd.comp continuous_snd)).isClosed ?_
    intro p
    obtain ⟨x, y, rfl, hxy⟩ := (PL.finiteConv_of_nonneg hf hg).attain p
    refine ⟨(Momentum.of x, Momentum.of y, Momentum.of (x + y)),
      ⟨Momentum.sumsTo_of x y, ?_⟩, rfl⟩
    simp only [PL.eval_of, hxy, EReal.coe_le_coe_iff]
    exact ⟨le_add_of_nonneg_right (hg y), le_add_of_nonneg_left (hf x)⟩
  obtain ⟨⟨X, Y, Z⟩, h, rfl⟩ := mem
  exact ⟨X, Y, h⟩

variable {R k L X Y : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {m i : ℕ}
  {g : Gap π m T} {H : ℝ}
  {x y : Signal R L X}

/-- Localized via a nonnegative, high-sided convex profile. Off center we also have
vanishing of the polynomial constant term, for using the two-tag product rule. -/
structure Localized (T : Bose R L X) (H : ℝ) (s : Set C) (x : Signal R L X) : Prop where
  witness : ∃ f, T.Tapped x f ∧ 0 ≤ f ∧ ∀ P, f.eval P ≤ H → Fits s P
  vanishes : s ≠ ∅ → ∀ l, MvPolynomial.constantCoeff (x l) = 0

namespace Localized

lemma embeds (hx : Localized T H s x) (he : T.Embeds U e) :
    Localized U H s (Signal.rename e x) where
  witness := by
    obtain ⟨f, hf, h⟩ := hx.witness
    exact ⟨f, he.tapped hf, h⟩
  vanishes hs l := by rw [Signal.rename_apply, MvPolynomial.constantCoeff_rename, hx.vanishes hs]

lemma taps (hx : Localized T H s x) : T.Taps x 0 := by
  obtain ⟨f, hf, h0, -⟩ := hx.witness
  exact hf.2 0 (by rwa [Pair.pl_zero])

lemma fits (hx : Localized T H s x) (hg : g.G ≤ H) (hp : P ∈ g.spec i x) :
    Fits s P := by
  obtain ⟨f, hf, -, hf'⟩ := hx.witness
  exact hf' P ((hp f (.read hf.read)).trans (EReal.coe_le_coe_iff.mpr hg))

lemma high_tap (hx : Localized T H s x) (hs : s ≠ ∅) (hg : g.G ≤ H) :
    ∃ u : Pair, T.Taps x u ∧ g.G < u.b := by
  obtain ⟨f, hf, -, hf'⟩ := hx.witness
  obtain ⟨a, ha, e⟩ := hf.1.exists_pair_le 0
  refine ⟨a, hf.2 a ha, hg.trans_lt ?_⟩
  by_contra! hle
  apply hs
  exact (hf' 0 (by simpa [PL.eval_origin, ← e] using hle)).unique fits_zero

lemma locate (hx : Localized T H s x) (hy : Localized T H t y)
    (hg : g.G ≤ H) (hp : P ∈ g.spec i (x * y)) :
    ∃ X Y : Momentum, X.SumsTo Y P ∧ Fits s X ∧ Fits t Y := by
  obtain ⟨f, hf, hf0, hf'⟩ := hx.witness
  obtain ⟨w, hw, hw0, hw'⟩ := hy.witness
  have hconv := hf.mul hw (PL.finiteConv_of_nonneg hf0 hw0)
  have h := (hp _ (.read hconv.read)).trans (EReal.coe_le_coe_iff.mpr hg)
  obtain ⟨X, Y, hp, hx, hy⟩ := conv_bound hf0 hw0 P
  exact ⟨X, Y, hp, hf' X (hx.trans h), hw' Y (hy.trans h)⟩

end Localized

/-- A decomposition into localized pieces. -/
structure Resolution (T : Bose R L X) (H : ℝ) (x : Signal R L X)
    (u : Set C → Signal R L X) : Prop where
  sum : ∑ s, u s = x
  loc (s : Set C) : Localized T H s (u s)

namespace Resolution

variable {u v : Set C → Signal R L X}

lemma embeds (hx : Resolution T H x u) (he : T.Embeds U e) :
    Resolution U H (Signal.rename e x) (fun s => Signal.rename e (u s)) where
  sum := by rw [← map_sum, hx.sum]
  loc s := (hx.loc s).embeds he

lemma split (hx : Resolution T H x u) {pool : Set (Signal R L X)}
    (parts : ∀ S : Finset (Set C), ∑ s ∈ S, u s ∈ pool)
    (hg : g.G ≤ H) (c : Cut) (hc : c ∈ C) :
    ∃ y ∈ pool, ∃ z ∈ pool,
      y + z = x ∧ g.spec m y ⊆ {X | X.coord c.u < c.b} ∧
      g.spec m z ⊆ {X | c.b < X.coord c.u} := by
  classical
  let d : C := ⟨c, hc⟩
  refine ⟨_, parts _, _, parts _,
    (add_comm ..).trans ((Finset.sum_filter_add_sum_filter_not _
      (fun s : Set C => d ∈ s) u).trans hx.sum), ?_, ?_⟩
  · intro X hX
    obtain ⟨s, hs, hX⟩ := g.spectra.spec_sum _ _ u hX
    simpa only [ite_eq_right (Finset.mem_filter.mp hs).2] using! (hx.loc s).fits hg hX d
  · intro X hX
    obtain ⟨s, hs, hX⟩ := g.spectra.spec_sum _ _ u hX
    simpa only [ite_eq_left (Finset.mem_filter.mp hs).2] using! (hx.loc s).fits hg hX d

lemma spectrum (hx : Resolution T H x u) (hg : g.G ≤ H) :
    g.spec i (u s) ⊆ g.spec i x := by
  classical
  rw [← hx.sum, ← Finset.add_sum_erase _ u (Finset.mem_univ s)]
  apply g.spectra.subset_sum_of_disjoint
  refine Set.disjoint_left.mpr fun P hs hp => ?_
  obtain ⟨t, ht, hpt⟩ := g.spectra.spec_sum _ _ _ hp
  exact (Finset.mem_erase.mp ht).1 (((hx.loc t).fits hg hpt).unique ((hx.loc s).fits hg hs))

/-- Approximate product axiom on resolved signals. -/
lemma product (hx : Resolution T H x u) (hy : Resolution T H y v)
    (hg : g.G ≤ H) (hp : P ∈ g.spec i (x * y)) :
    ∃ (X Y X' Y' : Momentum) (a b : ℕ),
      Close C X X' ∧ Close C Y Y' ∧ X'.SumsTo Y' P ∧
      X ∈ g.spec (a + 1) x ∧ Y ∈ g.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (a + b < i ∨ (Close C X 0 ∧ Close C Y 0)) := by
  rw [← hx.sum, Finset.sum_mul] at hp
  obtain ⟨s, -, hp⟩ := g.spectra.spec_sum _ _ _ hp
  rw [← hy.sum, Finset.mul_sum] at hp
  obtain ⟨t, -, hp⟩ := g.spectra.spec_sum _ _ _ hp
  have hu := hx.loc s
  have hv := hy.loc t
  have hp' : P ∈ g.spec i (v t * u s) := by rw [mul_comm]; exact hp
  obtain ⟨X', Y', hsum, hx', hy'⟩ := hu.locate hv hg hp
  obtain ⟨a, ha, he, X, hX⟩ := g.first_tag hv.taps hp
  obtain ⟨b, hb, he', Y, hY⟩ := g.first_tag hu.taps hp'
  have hx0 := hu.fits hg hX
  have hy0 := hv.fits hg hY
  refine ⟨X, Y, X', Y', a, b, hx0.close hx', hy0.close hy', hsum,
    hx.spectrum hg hX, hy.spectrum hg hY, ha, hb, ?_⟩
  rcases ne_or_eq s ∅ with hs | rfl
  · exact Or.inl (g.count hu.taps hv.taps (hu.vanishes hs) (hu.high_tap hs hg) hp he he')
  rcases ne_or_eq t ∅ with ht | rfl
  · left
    rw [add_comm]
    exact g.count hv.taps hu.taps (hv.vanishes ht) (hv.high_tap ht hg) hp' he' he
  exact Or.inr ⟨hx0.close fits_zero, hy0.close fits_zero⟩

end Resolution

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
