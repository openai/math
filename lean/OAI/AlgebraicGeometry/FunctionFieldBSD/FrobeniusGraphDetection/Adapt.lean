module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Coord
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Simultaneous adaptation

We want a basis simultaneously adapted to two spaces P,Q and a filtration.
The compatibility condition needed is that P and Q meet no more in each
filtered quotient than already predicted by their intersection.

We also want certain prescribed vectors as actual basis elements.
The key to the proof here is to work with vectors together with duals. We
look for vectors `x` separable: the dual can be chosen to kill each
constraint (P, Q or filtration step) not containing `x`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module Function

variable {k M ι : Type} [Field k] [AddCommGroup M] [Module k M]

/-- A basis adapted to a collection of subspaces. -/
structure Adapt (W : Submodule k M → Prop) where
  Idx : Type
  [fin : Fintype Idx]
  b : Basis Idx k M
  ok : ∀ P, W P → Coord b P (fun i => b i ∈ P)

attribute [instance] Adapt.fin

namespace Adapt

variable (W : Submodule k M → Prop)

/-- A partial adapted basis: vectors and duals, with each rank one
projection respecting all the constraints. -/
structure Frame where
  Idx : Type
  [fin : Fintype Idx]
  v : Idx → M
  f : Idx → M →ₗ[k] k
  diag : ∀ i, f i (v i) = 1
  orth : ∀ i j, i ≠ j → f i (v j) = 0
  safe : ∀ P, W P → ∀ i, v i ∉ P → P ≤ LinearMap.ker (f i)

attribute [instance] Frame.fin

variable {W} (s : Frame W)

namespace Frame

lemma f_v [DecidableEq s.Idx] (i j) :
    s.f i (s.v j) = if i = j then 1 else 0 := by
  split
  · subst j; exact s.diag i
  · exact s.orth _ _ ‹_›

lemma independent : LinearIndependent k s.v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simpa [f_v] using congrArg (s.f i) hg

/-- Projection to the remainder. -/
def remnant : M →ₗ[k] M :=
  LinearMap.id - ∑ i, (s.f i).smulRight (s.v i)

lemma remnant_apply (x : M) : s.remnant x = x - ∑ i, s.f i x • s.v i := by
  simp [remnant, LinearMap.sum_apply]

lemma remnant_v (j) : s.remnant (s.v j) = 0 := by
  classical
  simp [remnant_apply, f_v]

lemma f_remnant (i) (x : M) : s.f i (s.remnant x) = 0 := by
  classical
  simp [remnant_apply, f_v]

lemma remnant_idem (x : M) : s.remnant (s.remnant x) = s.remnant x := by
  rw [remnant_apply]
  simp [f_remnant]

lemma remnant_pres (P) (hP : W P) (x) (hx : x ∈ P) : s.remnant x ∈ P := by
  rw [remnant_apply]
  refine P.sub_mem hx (P.sum_mem fun i _ => ?_)
  by_cases h : s.v i ∈ P
  · exact P.smul_mem _ h
  · rw [show s.f i x = 0 from s.safe P hP i h hx, zero_smul]
    exact P.zero_mem

lemma complete (hz : s.remnant = 0) :
    ∃ a : Adapt W, Set.range s.v ⊆ Set.range a.b := by
  classical
  have sp : ⊤ ≤ Submodule.span k (Set.range s.v) := by
    intro x _
    have hr : s.remnant x = 0 := by simp [hz]
    rw [remnant_apply, sub_eq_zero] at hr
    rw [hr]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  let b := Basis.mk s.independent sp
  have eb (i) : b i = s.v i := Basis.mk_apply ..
  have ec (i) : b.coord i = s.f i := by
    apply b.ext
    intro j
    rw [coord_basis, eb, f_v, eq_comm (a := j)]
  have ok : ∀ P, W P → Coord b P (fun i => b i ∈ P) := by
    refine fun P hP => ⟨fun h => h, ?_⟩
    intro x i hx hn
    rw [ec] at hn
    rw [eb]
    by_contra h
    exact hn (s.safe P hP i h hx)
  exact ⟨⟨s.Idx, b, ok⟩, fun _ ⟨i, he⟩ => ⟨i, (eb i).trans he⟩⟩

end Frame

def Rich (W : Submodule k M → Prop) : Prop :=
  ∀ r : M →ₗ[k] M, r ≠ 0 → (∀ x, r (r x) = r x) →
    (∀ P, W P → ∀ x ∈ P, r x ∈ P) →
    ∃ (x : M) (f : M →ₗ[k] k), r x = x ∧ f x = 1 ∧
      ∀ P, W P → x ∉ P → P ≤ LinearMap.ker f

lemma Frame.step (hw : Rich W) (hz : s.remnant ≠ 0) :
    ∃ t : Frame W, Set.range s.v ⊆ Set.range t.v ∧
      Fintype.card t.Idx = Fintype.card s.Idx + 1 := by
  obtain ⟨x, f, hx, hf, hs⟩ := hw _ hz s.remnant_idem s.remnant_pres
  let t : Frame W := {
    Idx := Option s.Idx
    v := fun i => Option.elim i x s.v
    f := fun i => Option.elim i (f.comp s.remnant) s.f
    diag := by
      rintro (_ | i)
      · change f (s.remnant x) = 1
        rw [hx, hf]
      · exact s.diag i
    orth := by
      rintro (_ | i) (_ | j) h
      · contradiction
      · change f (s.remnant (s.v j)) = 0
        rw [s.remnant_v, map_zero]
      · change s.f i x = 0
        rw [← hx, s.f_remnant]
      · exact s.orth i j (fun e => h (congrArg some e))
    safe := by
      rintro P hP (_ | i)
      · exact fun h y hy => hs P hP h (s.remnant_pres P hP y hy)
      · exact s.safe P hP i
  }
  exact ⟨t, fun _ ⟨i, he⟩ => ⟨some i, he⟩, Fintype.card_option⟩

lemma Frame.extend [FiniteDimensional k M] (hw : Rich W) :
    ∃ a : Adapt W, Set.range s.v ⊆ Set.range a.b := by
  suffices ∀ n, finrank k M < Fintype.card s.Idx + n →
      ∃ a : Adapt W, Set.range s.v ⊆ Set.range a.b from this (finrank k M + 1) (by omega)
  intro n
  induction n generalizing s with
  | zero =>
    intro h
    exact (Nat.not_lt_of_ge s.independent.fintype_card_le_finrank (by simpa using h)).elim
  | succ n ih =>
    intro h
    by_cases hz : s.remnant = 0
    · exact s.complete hz
    obtain ⟨t, ht, hcard⟩ := s.step hw hz
    obtain ⟨a, ha⟩ := ih t (by omega)
    exact ⟨a, ht.trans ha⟩

lemma Rich.adapt [FiniteDimensional k M] (hw : Rich W) : Nonempty (Adapt W) :=
  let s : Frame W := ⟨Empty, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim,
    fun _ _ i => i.elim⟩
  (s.extend hw).nonempty

/-! ## Linear functional helpers -/

lemma sep (P : Submodule k M) {x : M} (hx : x ∉ P) :
    ∃ f : M →ₗ[k] k, f x = 1 ∧ P ≤ LinearMap.ker f := by
  have hne : P.mkQ x ≠ 0 := by simpa using hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hne
  refine ⟨f.comp P.mkQ, hf, fun y hy => ?_⟩
  have he : P.mkQ y = 0 := by simpa using hy
  exact (congrArg f he).trans (map_zero f)

lemma sep_family [Fintype ι] [DecidableEq ι]
    (P : Submodule k M) (v : ι → M) (i : ι)
    (h : ∀ c : ι → k, ∑ j, c j • v j ∈ P → c i = 0) :
    ∃ f : M →ₗ[k] k, (∀ j, f (v j) = if i = j then 1 else 0) ∧ P ≤ LinearMap.ker f := by
  let l : (ι → k) →ₗ[k] M := ∑ j, (LinearMap.proj j).smulRight (v j)
  have la (c) : l c = ∑ j, c j • v j := by simp [l, LinearMap.sum_apply]
  have ls (j : ι) : l (Pi.single j 1) = v j := by simp [la, Pi.single_apply]
  let Q := (LinearMap.ker (LinearMap.proj i)).map l
  have hn : v i ∉ P ⊔ Q := by
    intro he
    obtain ⟨x, hx, _, ⟨c, hc, rfl⟩, heq⟩ := Submodule.mem_sup.mp he
    have he' : l (Pi.single i 1 - c) ∈ P := by
      rwa [map_sub, ls, ← heq, add_sub_cancel_right]
    rw [la] at he'
    change c i = 0 at hc
    simpa [hc] using h _ he'
  obtain ⟨f, hf, hf'⟩ := sep _ hn
  refine ⟨f, ?_, le_trans le_sup_left hf'⟩
  intro j
  split
  · subst j; exact hf
  · have hm : v j ∈ Q := by
      refine ⟨Pi.single j 1, ?_, ls _⟩
      simp [LinearMap.mem_ker, ‹¬ i = j›]
    exact hf' (Submodule.mem_sup_right hm)

/-! ## Richness for a compatible pair -/

variable (F : ℕ → Submodule k M) (P Q : Submodule k M)

/-- Two spaces and a filtration. -/
def constraints (S : Submodule k M) : Prop :=
  S = P ∨ S = Q ∨ ∃ n, S = F n

lemma rich_pair {N : ℕ} (h0 : F 0 = ⊤) (hN : F N = ⊥) (ha : Antitone F)
    (h : ∀ n, 1 ≤ n → n ≤ N → (P ⊔ F n) ⊓ (Q ⊔ F n) ≤ P ⊓ Q ⊔ F n) :
    Rich (constraints F P Q) := by
  intro r ne idem pr
  have pP := pr P (.inl rfl)
  have pQ := pr Q (.inr (.inl rfl))
  have pF n := pr (F n) (.inr (.inr ⟨n, rfl⟩))
  let K := LinearMap.ker r
  by_contra none
  -- For a "cell" L (intersection of either, both or neither)
  -- and its "debt" D (sum of the others).
  have cell (L D : Submodule k M)
      (pl : ∀ x ∈ L, r x ∈ L) (dp : L ≤ P ∨ P ≤ D) (dq : L ≤ Q ∨ Q ≤ D)
      (step : ∀ n, 1 ≤ n → n ≤ N → F n ⊓ L ≤ K → (D ⊔ F n) ⊓ L ≤ K) : L ≤ K := by
    suffices ∀ n, n ≤ N → F n ⊓ L ≤ K by simpa [h0] using this 0 (Nat.zero_le _)
    intro n hn
    induction hn using Nat.decreasingInduction with
    | self => simp [hN]
    | of_succ n hn ih =>
      intro x hx
      have hl := pl x hx.2
      by_cases hc : r x ∈ D ⊔ F (n+1)
      · have hk : r (r x) = 0 := step _ (Nat.succ_pos _) hn ih ⟨hc, hl⟩
        exact (idem x).symm.trans hk
      obtain ⟨f, hf, hk⟩ := sep _ hc
      exfalso
      apply none
      refine ⟨r x, f, idem x, hf, ?_⟩
      rintro S (rfl | rfl | ⟨m, rfl⟩) hs
      · exact le_trans (le_trans (dp.resolve_left (fun he => hs (he hl))) le_sup_left) hk
      · exact le_trans (le_trans (dq.resolve_left (fun he => hs (he hl))) le_sup_left) hk
      · have hlt : n < m := lt_of_not_ge fun he => hs (ha he (pF _ x hx.1))
        exact le_trans (le_trans (ha hlt) le_sup_right) hk
  have hb : P ⊓ Q ≤ K :=
    cell (P ⊓ Q) ⊥ (fun x hx => ⟨pP x hx.1, pQ x hx.2⟩)
      (.inl inf_le_left) (.inl inf_le_right) (fun _ _ _ hh => by simpa using hh)
  have hp : P ≤ K := by
    apply cell P Q pP (.inl le_rfl) (.inr le_rfl)
    intro n hn hn' hi
    calc
      _ ≤ (P ⊓ Q ⊔ F n) ⊓ P := le_inf (le_trans
        (le_inf (le_trans inf_le_right le_sup_left) inf_le_left) (h n hn hn')) inf_le_right
      _ = P ⊓ Q ⊔ F n ⊓ P := sup_inf_assoc_of_le _ inf_le_left
      _ ≤ _ := sup_le hb hi
  have hq : Q ≤ K := by
    apply cell Q P pQ (.inr le_rfl) (.inl le_rfl)
    intro n hn hn' hi
    calc
      _ ≤ (P ⊓ Q ⊔ F n) ⊓ Q := le_inf (le_trans
        (le_inf inf_le_left (le_trans inf_le_right le_sup_left)) (h n hn hn')) inf_le_right
      _ = P ⊓ Q ⊔ F n ⊓ Q := sup_inf_assoc_of_le _ inf_le_right
      _ ≤ _ := sup_le hb hi
  have ht : ⊤ ≤ K := by
    apply cell ⊤ (P ⊔ Q) (fun _ _ => trivial) (.inr le_sup_left) (.inr le_sup_right)
    intro n _ _
    simp only [inf_top_eq]
    exact sup_le (sup_le hp hq)
  exact ne (LinearMap.ker_eq_top.mp (top_unique ht))


/-- Weight for a filtration, on a nonzero vector. -/
def weight (x : M) : ℕ := sSup {n | x ∈ F n}

lemma le_weight {N n : ℕ} (h0 : F 0 = ⊤) (hN : F N = ⊥) (ha : Antitone F)
    {x : M} (hx : x ≠ 0) : n ≤ weight F x ↔ x ∈ F n := by
  have hb : BddAbove {m | x ∈ F m} := by
    refine ⟨N, fun _ hm => le_of_not_gt (fun h => hx ?_)⟩
    simpa [hN] using ha h.le hm
  have hn : {m | x ∈ F m}.Nonempty := ⟨0, by simp [h0]⟩
  exact ⟨fun h => ha h (Nat.sSup_mem hn hb), fun h => le_csSup hb h⟩

end Adapt
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
