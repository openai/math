module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Syntax
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Basic

/-!
# Behind is insensitive to when ties are substituted

Companion to Paper 1's Literal syntax (`measurements:def:states`,
`measurements:def:desk`). Recall: holdings require identity of
placement formulas, and there are two versions of `File.Back` (may
the witness depend on the realization?). Perhaps even the holdings
test for a given realization should be made *after* identifying the
tied variables?

`Generated.back_iff` resolves both choices for this test: at every
vertical record and for every submultiset of allowed witness records,
either version of `File.Back` (`rigid` true or false) is equivalent
to requiring `File.BackAt` (after-ties test) for each realization.
We consider files generated as in K (all initial frames total) and
always allow that an empty family of records determines a constant.
See also `tendsto_atTop_iff_first` in `Kinematics`
for the sign criterion equivalent to `Tendsto ... through atTop`
for any linear placement formula after tying.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk Filter Function

set_option autoImplicit false

/-! ## Gaps in rankings -/

variable {lens : Unit} [Observer lens]

lemma renumber_aux {C : Type} (ρ κ : C → ℕ)
    (same : ∀ i j, ρ i < ρ j ↔ κ i < κ j)
    (S : Finset C) (P : (C → ℝ) → Prop)
    (uses : ∀ s t, (∀ i ∈ S, s i = t i) → P s = P t) :
    (∀ᶠ σ in through, P (σ ∘ ρ)) ↔ ∀ᶠ σ in through, P (σ ∘ κ) := by
  classical
  induction S using Finset.strongInductionOn generalizing P with | _ S ih
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact eventually_congr (Eventually.of_forall fun _ => (uses _ _ (by simp)).to_iff)
  obtain ⟨j, hj, last⟩ := S.exists_max_image ρ ne
  -- Freeze the last rank at x.
  let Q (x : ℝ) (s : C → ℝ) := P fun i => if ρ i < ρ j then s i else x
  have qUses (x) (s t) (e : ∀ i ∈ S, ρ i < ρ j → s i = t i) : Q x s = Q x t := by
    refine uses _ _ fun i hi => ?_
    split
    · exact e i hi ‹_›
    · rfl
  have step (r : C → ℕ) (ord : ∀ i k, ρ i < ρ k ↔ r i < r k) :
      (∀ᶠ σ in through, P (σ ∘ r)) ↔
        ∀ᶠ x : ℕ in (Scale.free : Filter ℕ), ∀ᶠ σ in through, Q x (σ ∘ r) := by
    have early : Scale.Uses (r j) fun σ x => Q x (σ ∘ r) :=
      fun _ _ e => funext fun x => qUses x _ _ fun _ _ h => e _ ((ord _ _).mp h)
    rw [← Scale.eventually_fresh _ early]
    refine eventually_congr (Eventually.of_forall fun σ => eq_iff_iff.mp (uses _ _ fun i hi => ?_))
    split
    · rfl
    · exact congrArg σ (le_antisymm
        (not_lt.mp ((ord j i).not.mp (last i hi).not_gt))
        (not_lt.mp ((ord i j).not.mp ‹_›)))
  rw [step ρ (fun _ _ => .rfl), step κ same]
  refine eventually_congr (Eventually.of_forall fun x =>
    ih (S.erase j) (Finset.erase_ssubset hj) (Q x) fun s t e =>
      qUses x s t fun i hi h => e i (Finset.mem_erase.mpr ⟨ne_of_apply_ne _ h.ne, hi⟩))

/-- For finitely many scales numbered in `ℕ`, the ultrafilter for
successive limits depends only on the weak order. Gaps don't matter. -/
public lemma renumber {C : Type} [Finite C] (ρ κ : C → ℕ)
    (same : ∀ i j, ρ i < ρ j ↔ κ i < κ j) (P : (C → ℝ) → Prop) :
    (∀ᶠ σ in through, P (σ ∘ ρ)) ↔ ∀ᶠ σ in through, P (σ ∘ κ) := by
  cases nonempty_fintype C
  exact renumber_aux ρ κ same Finset.univ P
    (fun _ _ e => congrArg P (funext fun i => e i (Finset.mem_univ _)))

lemma Frame.Total.ord {B : Frame} (t : B.Total)
    {ρ} (h : B.Realizes ρ) (i j) : ρ i < ρ j ↔ B.lt i j := by
  refine ⟨fun l => ?_, h i j⟩
  exact (t i j (ne_of_apply_ne _ l.ne)).resolve_right fun r => l.not_gt (h _ _ r)

/-- Successive-limit test on a function depending only on scales in a chain:
all realizations equivalent. -/
lemma Frame.Total.transfer_limit {A B : Frame} (t : B.Total)
    {j : B.C → A.C} (mono : ∀ c d, B.lt c d → A.lt (j c) (j d))
    {f : (A.C → ℝ) → ℝ} (g : (B.C → ℝ) → ℝ) (dep : ∀ τ, f τ = g (τ ∘ j))
    {ρ κ} (hr : A.Realizes ρ) (hk : A.Realizes κ)
    (h : Tendsto (fun σ => f (σ ∘ ρ)) through atTop) :
    Tendsto (fun σ => f (σ ∘ κ)) through atTop := by
  simp only [dep, Function.comp_assoc] at h ⊢
  have rb : B.Realizes (ρ ∘ j) := fun _ _ lt => hr _ _ (mono _ _ lt)
  have kb : B.Realizes (κ ∘ j) := fun _ _ lt => hk _ _ (mono _ _ lt)
  intro s hs
  exact (renumber _ _ (fun i j => (t.ord rb i j).trans (t.ord kb i j).symm)
    (fun τ => g τ ∈ s)).mp (h hs)

/-! ## Untied realizations -/

public lemma Frame.exists_injective (A : Frame) : ∃ ρ, A.Realizes ρ ∧ Injective ρ := by
  obtain ⟨n, ⟨i⟩⟩ := Finite.exists_equiv_fin A.C
  let ρ x := n * A.pick x + (i x).val
  refine ⟨ρ, ?_, ?_⟩
  · intro x y h
    calc
      ρ x < n * (A.pick x + 1) := by
        rw [Nat.mul_succ]
        exact Nat.add_lt_add_left (i x).isLt _
      _ ≤ n * A.pick y := Nat.mul_le_mul_left n (A.realizes_pick _ _ h)
      _ ≤ ρ y := Nat.le_add_right _ _
  · have mod (x) : ρ x % n = (i x).val := by
      rw [show ρ x = (i x).val + n * A.pick x from Nat.add_comm ..,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (i x).isLt]
    intro x y e
    apply i.injective
    exact Fin.ext (by rw [← mod, ← mod, e])

public lemma Dial.wire_injective {C D : Type} {f : C → D} (h : Injective f) :
    Injective (Dial.wire f) := by
  intro x y e
  apply LinearMap.ext
  intro τ
  have hτ : τ = extend f τ (fun _ => 0) ∘ f := funext fun _ => (h.extend_apply ..).symm
  rw [hτ]
  exact LinearMap.congr_fun e _

/-! ## After-tie test -/

variable [VerticalSystem] {V : Venue}

@[expose] public section

/-- `Holds`, but testing the placement identities after tying. -/
def Quiver.HoldsAfterTies {C L : Type} (q : Quiver V C L)
    (ρ : C → ℕ) (y : Dial C) (x : Code L) : Prop :=
  ∀ a b : L, (∀ r ∈ q,
    Dial.wire ρ r.x = 0 → Dial.wire ρ r.y = Dial.wire ρ y → r.code.rel a b) → x.rel a b

/-- Test (for a vertical record):
for the given realization there is a vertical holding strictly behind.
The placement identities in the holding need only hold after tying.
(`y` is written as a placement formula; on identified scales every
linear homogeneous formula can be written this way using representatives.) -/
def File.BackAt (F : File V) (W : Quiver V F.A.C F.L)
    (r : Rod V F.A.C F.L) (o : Pole) (ρ : F.A.C → ℕ) : Prop :=
  ∃ y : Dial F.A.C, W.HoldsAfterTies ρ y r.code ∧
    Tendsto (fun σ => (r.y (σ ∘ ρ) - y (σ ∘ ρ)) * o.sign) through atTop

end

/-! ## Connectivity -/

/-- Labels are linked if, up to common translation, every record
changing between them has vertical coordinate depending only on
a *common chain* of scales. -/
def File.Linked (F : File V) (a b : F.L) : Prop :=
  ∃ (B : Frame) (j : B.C → F.A.C), B.Total ∧
    (∀ c d, B.lt c d → F.A.lt (j c) (j d)) ∧
    ∃ offset : Dial F.A.C, ∀ r ∈ F.q, ¬ r.code.rel a b →
      ∃ f : (B.C → ℝ) → ℝ, ∀ τ, r.y τ - offset τ = f (τ ∘ j)

/-- The label set is connected via links: equivalently, any signal
constant on links is constant. -/
def File.LinkConnected (F : File V) : Prop :=
  ∀ x : Code F.L, (∀ a b, F.Linked a b → x.rel a b) → ∀ a b, x.rel a b

lemma File.LinkConnected.of_total {F : File V} (t : F.A.Total) : F.LinkConnected :=
  fun _ h a b => h a b
    ⟨F.A, id, t, fun _ _ => id, 0, fun r _ _ => ⟨r.y, fun τ => sub_zero (r.y τ)⟩⟩

namespace Step

variable {I : Type} [Finite I] {u : I → Bundle V} (s : Step u)

/-- Link one coordinate at a time. Append the fresh scales to the chain.
For any changing *added* record, even the input port symbol must change.
Then the port's vertical position before translation is covered by the link;
we can therefore use one offset for all changing records. -/
lemma linked (i : I) (a b : s.L)
    (h : (u i).file.Linked (s.pr i a) (s.pr i b))
    (other : ∀ k, k ≠ i → s.pr k a = s.pr k b) : s.file.Linked a b := by
  obtain ⟨B, j, t, mono, d, dep⟩ := h
  refine ⟨B.before s.tail, Sum.elim (s.slot i ∘ j) s.extra, t.before s.total,
    ?_, Dial.wire (s.slot i) d + s.offset i, ?_⟩
  · rintro (c | c) (c' | c') h
    · exact Frame.Parallel.earlier i (mono _ _ h)
    · exact True.intro
    · cases h
    · exact h
  intro w mem ch
  rcases Multiset.mem_add.mp mem with old | new
  · obtain ⟨k, hk⟩ := Quiver.mem_finsum.mp old
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
    change ¬ r.code.rel (s.pr k a) (s.pr k b) at ch
    have e : k = i := by
      by_contra ne
      apply ch; rw [other _ ne]
    subst k
    obtain ⟨f, hf⟩ := dep r hr ch
    refine ⟨fun τ => f (τ ∘ Sum.inl), fun τ => ?_⟩
    change r.y (τ ∘ s.slot i) + s.offset i τ - (d (τ ∘ s.slot i) + s.offset i τ)
      = f ((τ ∘ s.slot i) ∘ j)
    rw [add_sub_add_right_eq_sub, hf]
  · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp new
    have port : ¬ (u i).port.code.rel (s.pr i a) (s.pr i b) := by
      intro rel
      apply ch
      apply s.reads r hr
      refine (code_iSup_rel _ _ _).mpr fun k => ?_
      change (u k).port.code.rel (s.pr k a) (s.pr k b)
      by_cases e : k = i
      · subst k; exact rel
      · rw [other _ e]
    obtain ⟨f, hf⟩ := dep (u i).port (u i).mem port
    refine ⟨fun τ => r.y (τ ∘ Sum.inr) - s.pos i (τ ∘ Sum.inr) + f (τ ∘ Sum.inl),
      fun τ => ?_⟩
    change r.y (τ ∘ s.extra) + 0 -
      (d (τ ∘ s.slot i) + (s.pos i (τ ∘ s.extra) - (u i).port.y (τ ∘ s.slot i))) =
      r.y (τ ∘ s.extra) - s.pos i (τ ∘ s.extra) + f ((τ ∘ s.slot i) ∘ j)
    rw [← hf]
    abel

lemma linkConnected (h : ∀ i, (u i).file.LinkConnected) : s.file.LinkConnected := by
  classical
  intro x edge a b
  -- Free to change one coordinate at a time by input connectedness.
  have move (v : ∀ i, (u i).file.L) (i) (y : (u i).file.L) :
      x.rel (s.proj.symm v) (s.proj.symm (update v i y)) := by
    conv_lhs => rw [← update_eq_self i v] -- also write v as an update
    refine h i (x.pull (s.proj.symm ∘ update v i)) ?_ (v i) y
    intro c d cd
    refine edge (s.proj.symm _) (s.proj.symm _) (s.linked i _ _ ?_ ?_)
    · simpa only [pr, Equiv.apply_symm_apply, update_self]
    · intro k ne
      simp only [pr, Equiv.apply_symm_apply, update_of_ne ne]
  have path (S : Finset I) : x.rel a (s.proj.symm (S.piecewise (s.proj b) (s.proj a))) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.piecewise_empty, Equiv.symm_apply_apply]
    | @insert i S _ ih =>
      refine x.trans ih ?_
      rw [Finset.piecewise_insert]
      exact move _ i _
  let := Fintype.ofFinite I
  simpa only [Finset.piecewise_univ, Equiv.symm_apply_apply] using path Finset.univ

end Step

variable {special : File V → Prop} {F : File V}

lemma Generated.linkConnected (g : Generated special F)
    (total : ∀ F, special F → F.A.Total) : F.LinkConnected := by
  induction g with
  | ordinary _ t => exact .of_total t
  | special _ s => exact .of_total (total _ s)
  | step _ s _ ih => exact s.linkConnected ih

/-! ## Eliminating ties -/

variable {W : Quiver V F.A.C F.L} {r : Rod V F.A.C F.L} {o : Pole}

/-- Any vertical holding (before tying) of a nonconstant record symbol
has *relative* vertical placement depending only on a chain of scales. -/
lemma File.LinkConnected.chain (h : F.LinkConnected) (mem : r ∈ F.q)
    {y} (held : F.q.Holds y r.code) (nc : ¬ ∀ a b, r.code.rel a b) :
    ∃ (B : Frame) (j : B.C → F.A.C), B.Total ∧
      (∀ c d, B.lt c d → F.A.lt (j c) (j d)) ∧
      ∃ f : (B.C → ℝ) → ℝ, ∀ τ, r.y τ - y τ = f (τ ∘ j) := by
  -- On some link, the record changes and thus also a record in the holding.
  have bad := mt (h r.code) nc
  push Not at bad
  obtain ⟨a, b, ⟨B, j, t, mono, d, dep⟩, ch⟩ := bad
  have also := mt (held a b) ch
  push Not at also
  obtain ⟨s, smem, _, rfl, ch'⟩ := also
  obtain ⟨fr, hr⟩ := dep r mem ch
  obtain ⟨fs, hs⟩ := dep s smem ch'
  refine ⟨B, j, t, mono, fr - fs, fun τ => ?_⟩
  rw [Pi.sub_apply, ← hr, ← hs, sub_sub_sub_cancel_right]

lemma File.BackAt.uniform {ρ} (hb : F.BackAt W r o ρ) (hr : F.A.Realizes ρ) (hi : Injective ρ)
    (links : F.LinkConnected) (mem : r ∈ F.q) (sub : W ≤ F.q) :
    ∃ y, W.Holds y r.code ∧ ∀ κ, F.A.Realizes κ →
      Tendsto (fun σ => (r.y (σ ∘ κ) - y (σ ∘ κ)) * o.sign) through atTop := by
  obtain ⟨y, hold, h⟩ := hb
  have held : W.Holds y r.code :=
    fun a b eq => hold a b fun s mem hx hy => eq s mem
      (Dial.wire_injective hi hx) (Dial.wire_injective hi hy)
  by_cases nc : ¬ ∀ a b, r.code.rel a b
  · obtain ⟨B, j, t, mono, f, dep⟩ := links.chain mem (held.mono sub) nc
    exact ⟨y, held, fun κ hk => t.transfer_limit mono (f := fun τ => (r.y τ - y τ) * o.sign)
      (fun τ => f τ * o.sign) (fun τ => by rw [dep]) hr hk h⟩
  · -- Constant record, not necessarily chain placement to a given holding.
    rcases isEmpty_or_nonempty F.A.C with _ | ⟨⟨c⟩⟩
    · exact ⟨y, held, fun κ _ => Subsingleton.elim ρ κ ▸ h⟩
    refine ⟨r.y - o.sign • Dial.tick c, fun a b _ => not_not.mp nc a b, fun κ _ => ?_⟩
    simp only [LinearMap.sub_apply, sub_sub_cancel, LinearMap.smul_apply, smul_eq_mul,
      mul_comm o.sign, mul_assoc, Pole.sign_mul_sign, mul_one]
    exact Scale.tendsto_coord (κ c)

public theorem Generated.back_of_untied (g : Generated special F)
    (total : ∀ F, special F → F.A.Total)
    (mem : r ∈ F.q) (sub : W ≤ F.q) (rigid : Bool)
    {ρ} (h : F.BackAt W r o ρ) (hr : F.A.Realizes ρ) (hi : Injective ρ) :
    F.Back rigid W r o := by
  obtain ⟨y, held, t⟩ := h.uniform hr hi (g.linkConnected total) mem sub
  exact ⟨fun κ hk => ⟨y, held, t κ hk⟩, fun _ => ⟨y, fun κ hk => ⟨held, t κ hk⟩⟩⟩

/-- In any file generated from totally ordered starters,
"has a vertical holding strictly behind using W" is unambiguous:
one can use pre-tie holding identities or test after tying, and
one can always use a fixed holding for all realizations. -/
public theorem Generated.back_iff (g : Generated special F)
    (total : ∀ F, special F → F.A.Total)
    (mem : r ∈ F.q) (sub : W ≤ F.q) (rigid : Bool) :
    F.Back rigid W r o ↔ ∀ ρ, F.A.Realizes ρ → F.BackAt W r o ρ := by
  constructor
  · intro h ρ hr
    obtain ⟨y, held, t⟩ := h.1 ρ hr
    refine ⟨y, fun a b test => held a b fun s smem hx hy => test s smem ?_ ?_, t⟩
    · rw [hx]; rfl
    · rw [hy]
  · intro h
    obtain ⟨ρ, hr, hi⟩ := F.A.exists_injective
    exact g.back_of_untied total mem sub rigid (h ρ hr) hr hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
