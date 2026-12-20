module
public import OAI.NumberTheory.HeckeWeil.T.Extract.Fair
public import OAI.NumberTheory.HeckeWeil.T.Core.Continuous

/-!
# Candidates for arithmetic laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

section

variable {K X : Type} [Field K] [Finite X]

lemma Tariff.mass_push (C : Tariff K) {Y : Type} [Finite Y] {f : X → Y}
    (hf : Function.Injective f) (T : X → K) :
    C.mass (View.push f T) = C.mass T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [mass_eq, mass_eq]
  apply le_antisymm
  · refine soft_inj C.c_nonneg (fun y x => f x = y) ?_ (fun _ _ _ e d => e.symm.trans d)
    intro y hy
    have : y ∈ Set.range f := by
      by_contra e
      rw [View.push_of_notMem _ _ e, scalar_zero] at hy
      exact hy rfl
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, rfl, by rw [View.push_injective _ hf]⟩
  · exact soft_inj C.c_nonneg (fun x y => f x = y)
      (fun _ _ => ⟨_, rfl, by rw [View.push_injective _ hf]⟩)
      (fun _ _ _ e d => hf (e.trans d.symm))

end

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)
local notation "C" => k.tariff ht

/-- Provisional price: GHZ rates and direct sums still to certify;
compact, translation-stable constraints. -/
structure Candidate (p : Book E k.F) : Prop where
  rules : Rules C p
  fair : Fair H k ht p
  fold {s : Finset E} (hs : s.Nonempty) : Fold p s ((C).pad s)

variable {H k ht} {p : Book E k.F}

lemma Fair.vupper (h : Fair H k ht p) {X : Type} [Finite X] {V : View E X} (hv : V.Separates)
    (T : X → K) :
    p.vval V (k.emb ∘ T) ≤ H.vval V T + (C).mass (k.emb ∘ T) := by
  rw [← (C).mass_push hv.injective, ← View.expand, Book.vval, V.expand_hom]
  exact h.upper _ _

lemma Fair.rate (h : Fair H k ht p) (r : Rules C p) {s : Finset E} (hs : s.Nonempty) :
    p.rate s ≤ width s + (C).c := by
  let X := Fin 2
  have u := h.vupper (ghz_sep hs) (1 : X → K)
  rw [show k.emb ∘ (1 : X → K) = 1 by ext; simp, Tariff.mass_eq] at u
  change p.ghz s X ≤ H.book.ghz s X + _ at u
  rw [r.ghz_eq hs, H.rules.ghz_eq hs, (H.split hs).rate H.rules] at u
  apply (mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
  rw [add_mul]
  simpa [X, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, ← WithBot.coe_add, -WithBot.coe_mul] using u

lemma candidate (r : Rules C p) (h : Fair H k ht p)
    (c : ∀ s : Finset E, s.Nonempty → ∃ w, Crude p s w) :
    Candidate H k ht p :=
  ⟨r, h, fun {s} hs => by
    obtain ⟨w, hw⟩ := c s hs
    exact (r.endogenous_fold hs hw).mono (add_le_add (h.rate r hs) le_rfl)⟩

lemma Fair.shift (h : Fair H k ht p) (e : E) : Fair H k ht (p.shift e) where
  upper L T := by rw [← H.transl L T e]; exact h.upper _ T
  inherit_bound g T := h.inherit_bound (H.cost_shift g e) T
  scalar L := h.scalar _
  burst f hf inj _ _ eq := h.burst f (fun i => (hf i).map _) inj eq

lemma Candidate.shift (h : Candidate H k ht p) (e : E) : Candidate H k ht (p.shift e) :=
  candidate (h.rules.shift e) (h.fair.shift e)
    (fun _ hs => ⟨_, (h.fold (hs.image (· + e))).map.crude⟩)

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis

lemma Candidate.of_limit {A : Type*} {f : A → Book E k.F} {l : Filter A} [l.NeBot]
    (hf : Tendsto f l (𝓝 p)) (h : ∀ᶠ a in l, Candidate H k ht (f a)) :
    Candidate H k ht p where
  rules := Rules.of_limit C hf (h.mono fun _ g => g.rules)
  fair := {
    upper L T := le_of_tendsto (Book.tendsto_val hf _ _) (h.mono fun _ g => g.fair.upper L T)
    inherit_bound b T := le_of_tendsto_of_tendsto (Book.tendsto_val hf _ _)
      ((Book.tendsto_val hf _ _).add tendsto_const_nhds)
      (h.mono fun _ g => g.fair.inherit_bound b T)
    scalar L a T := le_of_tendsto_of_tendsto (Book.tendsto_val hf _ _)
      ((Book.tendsto_val hf _ _).add tendsto_const_nhds)
      (h.mono fun _ g => g.fair.scalar L a T)
    burst b hb inj _ _ eq := le_of_tendsto_of_tendsto
      ((Book.tendsto_val hf _ _).add tendsto_const_nhds) (Book.tendsto_val hf _ _)
      (h.mono fun _ g => g.fair.burst b hb inj eq) }
  fold hs := by
    obtain ⟨a, ha⟩ := h.exists
    have nn := (ha.fold hs).nonneg
    exact ⟨nn, fun hv T => le_of_tendsto_of_tendsto (Book.tendsto_val hf _ _)
      (((OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_soft nn).tendsto _).comp
        (tendsto_pi_nhds.mpr fun _ => Book.tendsto_val hf _ _))
      (h.mono fun _ g => (g.fold hs).bound hv T)⟩

variable (H k ht)

lemma Candidate.compact : IsCompact {p | Candidate H k ht p} := by
  apply (compact_rules C).of_isClosed_subset _ (fun _ h => Candidate.rules h)
  refine isClosed_iff_clusterPt.mpr fun p hp => ?_
  let l := 𝓝 p ⊓ 𝓟 {x | Candidate H k ht x}
  have : l.NeBot := hp
  exact Candidate.of_limit (l := l) (tendsto_id.mono_left inf_le_left)
    (mem_inf_of_right (mem_principal_self _))

/-- Space of candidates. -/
abbrev Candidates := {p // Candidate H k ht p}

instance : CompactSpace (Candidates H k ht) :=
  isCompact_iff_compactSpace.mp (Candidate.compact H k ht)

end OAI.NumberTheory.HeckeWeil.T
