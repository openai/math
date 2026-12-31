module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Tail.Wiring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Plain
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Ones

/-!
# Scoring operator prices: extract with catalyst

Starting with plain prices on tables over the given algebra, we score
them based on box extractions: mask to a box, add a score threshold
valid throughout the box. On scalars the extractions are dominated by
scored price (the table's "quote") by its box formula.

To readily compare prices under tensoring with scalar arrays, we actually
allow extractions after tensoring with such auxiliary arrays – catalysts –
and debit their scored price. Write `raw` for supremum over these catalytic
extractions. Our goal in this file is to show that wires are respected,
and that upon tensoring with a scalar table the change in `raw` is
bracketed: at least any box extraction from the scalar table itself,
at most the scored price. This will let us use `asym_squeeze`.

Some details adapt `../../Peak/Raw` (the older
method with an *infimum* over catalysts rather than a supremum!).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Tail

open Analysis.Langlands
open Tensor Peak Price.ScoreProof

variable {X I J A R : Type} [Ring A] [Algebra ℚ A] [Finite I] [Finite J]
  {p : Price X ℚ} {x y : X} {F : Table X I} {G : Table X J}
  {f : I → A} {g : J → A} {δ : ℝ}
  (u : Plain x y p A) (hp : p.Law .trivial)

/-- Supremum over extractions. -/
private def base (F : Table X I) (f : I → A) : EReal :=
  ⨆ W : Window F.fmt F.s, wExtend (u.eval F (W.set.indicator f) + W.value)

public def raw (F : Table X I) (f : I → A) : EReal :=
  ⨆ (J : Type) (_ : Finite J) (G : Table X J) (t : J → ℚ),
    base u (F.prod G) (times f t) - wExtend (G.quote p t)

private theorem sup_add_le {ι : Sort*} {a : ι → EReal} {b : EReal} {d : WithBot ℝ}
    (h : ∀ i, a i + wExtend d ≤ b) : iSup a + wExtend d ≤ b := by
  cases d with
  | bot => simp
  | coe d =>
    exact EReal.add_le_of_le_sub (iSup_le fun i =>
      (EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp))).mpr (h i))

private theorem raw_add_le {b : EReal} {d : WithBot ℝ}
    (h : ∀ {J : Type} [Finite J] (G : Table X J) (t : J → ℚ),
      base u (F.prod G) (times f t) + wExtend d ≤ b + wExtend (G.quote p t)) :
    raw u F f + wExtend d ≤ b := by
  refine sup_add_le fun J => sup_add_le fun _ => sup_add_le fun G => sup_add_le fun t => ?_
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
  exact EReal.sub_le_of_le_add (h G t)

private theorem raw_le {b : EReal}
    (h : ∀ {J : Type} [Finite J] (G : Table X J) (t : J → ℚ),
      base u (F.prod G) (times f t) ≤ b + wExtend (G.quote p t)) :
    raw u F f ≤ b :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun G => iSup_le fun t =>
    EReal.sub_le_of_le_add (h G t)

private theorem le_base (F : Table X I) (f : I → A) (W : Window F.fmt F.s) :
    wExtend (u.eval F (W.set.indicator f) + W.value) ≤ base u F f :=
  le_iSup_of_le W le_rfl

private theorem tensor_window (G : Table X J) (t : J → ℚ) (V : Window G.fmt G.s) :
    base u F f + wExtend (cost p t V) ≤ base u (F.prod G) (times f t) := by
  refine sup_add_le fun W => ?_
  let H : Window (F.prod G).fmt (F.prod G).s :=
    ⟨W.set ×ˢ V.set, W.value + V.value, by
      rintro ⟨i, j⟩ h
      refine ⟨W.box i ?_, V.box j ?_⟩ <;>
        intro z <;> obtain ⟨⟨_, _⟩, h', e⟩ := h z
      · exact ⟨_, h'.1, e.1⟩
      · exact ⟨_, h'.2, e.2⟩, fun ij h => add_le_add (W.le _ h.1) (V.le _ h.2)⟩
  have eq : H.set.indicator (times f t) = times (W.set.indicator f) (V.set.indicator t) := by
    funext ⟨i, j⟩
    by_cases hi : i ∈ W.set <;> by_cases hj : j ∈ V.set <;>
      simp [H, times, Set.indicator, hi, hj]
  refine le_trans (le_of_eq ?_) (le_base u _ _ H)
  rw [eq, u.product, ← wExtend_add, cost, add_add_add_comm]
  rw [← WithBot.coe_add]

include hp

private theorem scalar_base (F : Table X I) (t : I → ℚ) :
    Brackets p F t 0 (base u F (scalar A t)) := by
  unfold Brackets base
  have e (W : Window F.fmt F.s) :
      u.eval F (W.set.indicator (scalar A t)) + W.value = cost p t W := by
    have : W.set.indicator (scalar A t) = scalar A (W.set.indicator t) := by
      funext i; by_cases h : i ∈ W.set <;> simp [h, scalar]
    rw [this, u.scalar_eq]
    rfl
  simp only [e, zero_add]
  exact ⟨iSup_le fun W => wExtend_mono (lower_base hp t W), fun W =>
    le_iSup (fun W => wExtend (cost p t W)) W⟩

private theorem mask {P} (h : F.fmt.IsBox P) :
    u.eval F (P.indicator f) ≤ u.eval F f := by
  let t := P.indicator (fun _ => (1:ℚ))
  have low : p.eval (blank F).fmt t ≤ 0 :=
    (hp.mask h _).trans (price_ones_le hp.toWeakLaw F.full)
  have eq i : P.indicator f i = t i • f i := by by_cases hi : i ∈ P <;> simp [t, hi]
  calc
    _ ≤ u.eval (F.prod (blank F)) (times f t) := u.wire (maskWire eq)
    _ ≤ _ := by rw [u.product]; exact add_le_of_nonpos_right low

private theorem wire_base [Finite R] (w : Wire x y F f G g δ R) :
    base u G g ≤ base u F f + δ := by
  refine iSup_le fun W => ?_
  obtain ⟨V, v, e, h, ⟨w'⟩⟩ := pull w W
  rw [h, show W.value = V.value + δ from (sub_eq_iff_eq_add.mp e.symm),
    WithBot.coe_add, ← add_assoc, wExtend_add, wExtend_coe]
  exact add_le_add ((wExtend_mono (add_le_add
    ((mask u hp W.box).trans (u.wire w')) le_rfl)).trans (le_base u _ _ V)) le_rfl

private theorem copy_base (e : J → I)
    (h : ∀ z j k, G.fmt.eqAt z j k → F.fmt.eqAt z (e j) (e k))
    (hs : ∀ j, G.s j ≤ F.s (e j)) (hg : ∀ j, g j = f (e j)) :
    base u G g ≤ base u F f := by
  simpa using wire_base u hp (.deterministic x y e h hs hg)

variable [ScoreAPI]

private theorem pay (G : Table X J) (t : J → ℚ) :
    base u (F.prod G) (times f t) ≤ raw u F f + wExtend (G.quote p t) := by
  rcases eq_or_ne (G.quote p t) ⊥ with e | e
  · obtain rfl := hp.score.bot_iff.mp e
    rw [show times f 0 = scalar A 0 by funext i; simp [times, scalar]]
    refine (scalar_base u hp _ _).1.trans ?_
    rw [Table.quote, hp.score.bot_iff.mpr rfl, wExtend_bot, EReal.add_bot]
    exact bot_le
  apply (EReal.sub_le_iff_le_add (.inl (mt wExtend_eq_bot.mp e))
    (.inl (wExtend_ne_top _))).mp
  exact le_iSup_of_le J (le_iSup_of_le _ (le_iSup_of_le G (le_iSup_of_le t le_rfl)))

private theorem base_le_raw (F : Table X I) (f : I → A) :
    base u F f ≤ raw u F f := by
  let G := Table.single x (fun _ : Unit => 0)
  let t (_ : Unit) : ℚ := 1
  have low : wExtend (G.quote p t) ≤ 0 := by
    have e : G.quote p t = p.eval G.fmt t := by simpa using hp.score.const G.fmt t 0
    rw [e]
    exact wExtend_mono (price_ones_le hp.toWeakLaw G.full)
  calc
    _ ≤ base u (F.prod G) (times f t) :=
      copy_base u hp (fun i => (i, ())) (fun _ _ _ h => ⟨h, G.fmt.eqAt_refl _ _⟩)
        (fun i => (add_zero _).ge) (fun i => (one_smul ℚ _).symm)
    _ ≤ _ := (pay u hp G t).trans (add_le_of_nonpos_right low)

public theorem raw_wire [Finite R] (w : Wire x y F f G g δ R) :
    raw u G g ≤ raw u F f + δ := by
  refine raw_le u fun H t => ?_
  rw [add_right_comm]
  exact (wire_base u hp (spectator w H t)).trans (add_le_add (pay u hp H t) le_rfl)

public theorem raw_copy (e : J → I)
    (h : ∀ z j k, G.fmt.eqAt z j k → F.fmt.eqAt z (e j) (e k))
    (hs : ∀ j, G.s j ≤ F.s (e j)) (hg : ∀ j, g j = f (e j)) :
    raw u G g ≤ raw u F f := by
  simpa using raw_wire u hp (.deterministic x y e h hs hg)

public theorem raw_scalar (F : Table X I) (t : I → ℚ) :
    Brackets p F t 0 (raw u F (scalar A t)) := by
  refine ⟨raw_le u fun G v => ?_, fun W =>
    ((scalar_base u hp F t).2 W).trans (base_le_raw u hp _ _)⟩
  rw [show times (scalar A t) v = scalar A (fun i => t i.1 * v i.2) by
    funext i; dsimp [times, scalar]; rw [mul_comm, mul_smul]]
  rw [add_assoc, ← wExtend_add, ← show (F.prod G).quote p _ = F.quote p t + G.quote p v from
    hp.score.prod t v F.valid G.valid]
  exact (scalar_base u hp _ _).1

public theorem raw_product (F : Table X I) (f : I → A) (G : Table X J) (t : J → ℚ) :
    Brackets p G t (raw u F f) (raw u (F.prod G) (times f t)) := by
  constructor
  · refine raw_le u fun H v => ?_
    rw [add_assoc, ← wExtend_add, ← show (G.prod H).quote p _ = G.quote p t + H.quote p v from
      hp.score.prod t v G.valid H.valid]
    refine le_trans ?_ (pay u hp _ _)
    exact copy_base u hp (fun z => (z.1.1, z.1.2, z.2))
      (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
      (fun z => (add_assoc ..).le)
      (fun z => by dsimp only [times]; rw [mul_comm, mul_smul])
  · intro V
    refine raw_add_le u fun H v => ?_
    refine (tensor_window u G t V).trans (le_trans ?_ (pay u hp H v))
    exact copy_base u hp (fun z => ((z.1.1, z.2), z.1.2))
      (fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)
      (fun z => (add_right_comm ..).le)
      (fun z => smul_comm ..)

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Tail
