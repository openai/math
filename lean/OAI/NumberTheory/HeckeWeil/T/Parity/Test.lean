module
public import OAI.NumberTheory.HeckeWeil.T.Parity.Grid

/-!
# The parity-check tensor test and its disjoint aliases
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

namespace Parity

variable {I : Type} [Fintype I] {n : ℕ}

/-- Grids with zero checks. -/
abbrev Board (I : Type) [Fintype I] (n : ℕ) := {g : Grid I n // checks g = 0}

section
variable {E : Type} [AddCommGroup E] (x : I → E)

/-- Layout of one origin's bits before offset. -/
def oneRow : Layout E (I → Bit) := Layout.pi (fun i => Layout.atom (x i) Bit)

/-- All origins. -/
def raw (n : ℕ) : Layout E (Grid I n) :=
  Layout.pi (fun o => (oneRow x).map (· + loc x o))

lemma rel_raw (a : E) (g h : Grid I n) :
    (raw x n).rel a g h ↔ ∀ o i, x i + loc x o = a → g o i = h o i := by
  simp [raw, oneRow]
  simp only [eq_comm]

/-- Restrict to the board, still rectangular since checks are local. -/
def test (n : ℕ) : Layout E (Board I n) where
  rel a g h := (raw x n).rel a g h
  equivalence a := ((raw x n).equivalence a).comap _
  separate h := Subtype.ext ((raw x n).separate h)
  glue d f := by
    obtain ⟨g, h⟩ := (raw x n).glue d (fun a => (f a).val)
    refine ⟨⟨g, ?_⟩, h⟩
    funext y
    have e := (rel_raw ..).mp (h (checkLoc x y))
    refine Eq.trans ?_ (congrFun (f (checkLoc x y)).property y)
    exact Finset.sum_congr rfl fun i _ => e _ i (loc_touch x i y)

variable {K : Type} [Field K]

/-- Equality tensor. -/
def delta (g : I → Bit) : K := if ∀ i j, g i = g j then 1 else 0

/-- Repeat at all origins. -/
def sync (g : Grid I n) : K := if ∀ o i j, g o i = g o j then 1 else 0

lemma sync_as : sync = (tpi (fun _ => delta) : Grid I n → K) := by
  ext g
  simp [sync, delta, Finset.prod_ite_zero]

/-- Synchronization on the board: our arithmetic probe. -/
def probe (g : Board I n) : K := sync g.val

lemma probe_ne : (probe : Board I n → K) ≠ 0 := by
  intro h
  simpa [probe, sync] using congrFun h ⟨0, checks_zero⟩

lemma probe_int (g : Board I n) : IsIntegral ℤ (probe g : K) := by
  unfold probe sync; split
  · exact isIntegral_one
  · exact isIntegral_zero

variable [Nonempty I]

/-- Translate from zero syndrome; embeds probe as subtensor of sync. -/
def mask (s : Syndrome I n) (g : Board I n) : Grid I n :=
  g.val + repeatBit (parity_surj s).choose

lemma mask_local (s : Syndrome I n) : (test x n).Local (raw x n) (mask s) := by
  intro a g h r
  refine (rel_raw ..).mpr fun o i hi => ?_
  simp [mask, (rel_raw ..).mp r o i hi]

lemma checks_mask (s : Syndrome I n) (g : Board I n) : checks (mask s g) = s := by
  rw [mask, checks_add, g.property, zero_add]
  exact (parity_surj s).choose_spec

lemma mask_inj : Function.Injective (Function.uncurry (mask (I := I) (n := n))) := by
  rintro ⟨s, g⟩ ⟨t, h⟩ (e : mask s g = mask t h)
  have st : s = t := by rw [← checks_mask s g, e, checks_mask]
  subst t
  exact Prod.ext rfl (Subtype.ext (add_right_cancel e))

lemma mask_sync (s : Syndrome I n) (g : Board I n) :
    (sync (mask s g) : K) = probe g := by simp [mask, sync, probe, repeatBit]

/-- From codewords to grid indices. -/
def writeCode (b : Code I n) : Board I n := ⟨repeatBit b.val, b.property⟩

lemma write_inj : Function.Injective (writeCode (I := I) (n := n)) :=
  fun _ _ h => Subtype.ext (funext fun o =>
    congrFun (congrFun (congrArg Subtype.val h) o) Classical.ofNonempty)

lemma probe_push : View.push writeCode 1 = (probe : Board I n → K) := by
  ext g
  by_cases h : g ∈ Set.range writeCode
  · obtain ⟨b, rfl⟩ := h
    rw [View.push_injective _ write_inj]
    simp [probe, sync, writeCode, repeatBit]
  · rw [View.push_of_notMem _ _ h, probe, sync, ite_eq_right]
    intro e
    let b : Word I n := fun o => g.val o Classical.ofNonempty
    have eq : repeatBit b = g.val := funext fun o => funext fun i => e o _ i
    exact h ⟨⟨b, by rw [parity, eq]; exact g.property⟩, Subtype.ext eq⟩

end

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

lemma exact_probe [Nonempty I] [DecidableEq E] {H : ExactPrice E K} (ha : Anchor H)
    (x : I → E) (n : ℕ) :
    Nat.card (Cell I (n + 1)) * (width (Finset.univ.image x) * Real.log 2) ≤
      H.real (test x n) probe := by
  let y (i : I) (o : Free n i) := x i + loc x o.val
  have h := wired_bound H free ha x y _ _ (sum_free x)
  rw [show (Nat.card Bit : ℝ) = 2 by simp [Bit, Nat.card_eq_fintype_card, ZMod.card]] at h
  rw [← WithBot.coe_le_coe, ← Price.book_real, H.rules.coe_real _ probe_ne]
  rw [← H.rules.vval_view, ← probe_push, ← H.rules.vval_comap]
  refine h.trans (H.rules.vmono (by simp [Tariff.cold]) ?_ 1)
  intro a b c hr
  refine (rel_wired ..).mpr fun i o hi => ?_
  change (raw x n).rel a (repeatBit b.val) (repeatBit c.val) at hr
  exact (rel_raw ..).mp hr o.val i hi

end Parity

end OAI.NumberTheory.HeckeWeil.T
