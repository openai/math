module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press.Cut

/-!
# What the score gives access to

The score satisfies the laws. Further, suppose we can access the
band state by an arrow for a prescribed column/row test. Then an
estimate of lighting up a tail (resp. dimming below a tail) on the
other side of that arrow yields `Hot` (resp. `Cold`) on middle score.

This is all on band. In applications, arrows will arise by
restriction from full.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
open Ad Macro Obj Cal Rank _root_.Filter Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (p : Press) (t : Split ι)

/-- Wire on labels from testing against a column. -/
def probe (x : ℕ → Rank.L t.V) :
    Wire (p.Letters (ι × Fin 2)) (p.Letters (Fin 2)) :=
  fun i => sendRead (p.depth i.1) (t.embed (x i.1))

/-- Wire on labels writing a row. -/
def draw (x : ℕ → Rank.L t.V) :
    Wire (p.Letters (Fin 2)) (p.Letters (ι × Fin 2)) :=
  fun i => sendWrite (p.depth i.1) (t.embed (x i.1))


omit [Fintype ι] in
lemma packed_sup (H K) :
    p.packed t (H ⊔ K) = p.packed t H ⊔ p.packed t K :=
  funext fun _ => pack_sup ..

omit [Fintype ι] in
lemma packed_mono {H K}
    (h : ∀ᶠ n in p.e.filter, H n ≤ K n) :
    ∀ᶠ i in p.e.full.filter, p.packed t H i ≤ p.packed t K i :=
  (p.e.eventually_fst.mpr h).mono fun _ hn => pack_mono _ _ hn

omit [Fintype ι] in
lemma packed_ray (x a) :
    p.packed t (ray x a) = p.packed t ⊥ ⊔ (p.fringe a).map (p.draw t x) :=
  funext fun _ => pack_cycle ..

variable {p} (Z : p.Book ι)

lemma score_bot : score t Z ⊥ = 0 := by simp [score]

lemma bite_score (H K) :
    bite Z (p.packed t K) - bite Z (p.packed t H)
      = p.d (2 * (score t Z K - score t Z H)) := by
  unfold score
  dlinarith [bite_real Z (p.packed t K), bite_real Z (p.packed t H)]


/-- Reach a target interval by unlocking via an arrow. -/
lemma reach {α β : Type} [Finite α] [Finite β]
    {x : p.e.full.Obj (p.Letters α)} {y : p.e.full.Obj (p.Letters β)}
    {f : Wire (p.Letters α) (p.Letters β)}
    (arrow : x.Arrow f y)
    (hx : x.Caps Span.core.lo Span.core.hi) (hy : y.Caps Span.core.lo Span.core.hi)
    {H K : p.Test α} {S T : p.Test β}
    (le : ∀ᶠ i in p.e.full.filter, H i ≤ K i)
    (h : ∀ᶠ i in p.e.full.filter, (H.map f) i ≤ S i)
    (k : ∀ᶠ i in p.e.full.filter, T i ≤ S i ⊔ (K.map f) i) :
    y.rank Span.core.lo Span.core.hi T - y.rank Span.core.lo Span.core.hi S ≤
      x.rank Span.core.lo Span.core.hi K - x.rank Span.core.lo Span.core.hi H :=
  (sub_le_sub (hy.rank_mono_ev (k.mono fun _ hi => hi.trans_eq (sup_comm ..))) le_rfl).trans
    (arrow.rank_over hx S le h)


/-- Writing a row gives a bound on a cyclic increment. -/
lemma score_draw {y : p.e.full.Obj (p.Letters (Fin 2))}
    (hy : y.Caps Span.core.lo Span.core.hi)
    {x} (arrow : y.Arrow (p.draw t x) (banded Z))
    {a b : ℕ → ℕ} (h : ∀ᶠ n in p.e.filter, a n ≤ b n) :
    p.d (2 * (score t Z (ray x a) - score t Z (ray x b))) ≤
      y.rank Span.core.lo Span.core.hi (p.fringe a) -
      y.rank Span.core.lo Span.core.hi (p.fringe b) := by
  rw [← bite_score,packed_ray,packed_ray]
  exact reach arrow hy (caps Z) (fringe_anti h)
    (Eventually.of_forall fun _ => le_sup_right)
    (Eventually.of_forall fun _ => sup_le_sup le_sup_left le_rfl)

lemma score_law : Law p.s p.breadth (score t Z) where
  bot := score_bot ..
  mono {H K} h := by
    dlinarith [bite_mono Z (packed_mono p t h), bite_score t Z H K]
  submod {H U} K h := by
    suffices p.d (2 * (score t Z (U ⊔ K) - score t Z U)) ≤
        p.d (2 * (score t Z (H ⊔ K) - score t Z H)) by dlinarith [this]
    rw [← bite_score, ← bite_score,packed_sup,packed_sup]
    apply reach (arrow_of_le le_rfl) (caps Z) (caps Z)
    · exact Eventually.of_forall fun _ => le_sup_left
    · filter_upwards [packed_mono p t h] with i hi
      simpa [Subwire.map,Wire.id]
    · refine Eventually.of_forall fun _ => ?_
      simpa [Subwire.map,Wire.id] using sup_le_sup le_rfl le_sup_right
  cutoff x := by
    unfold score
    have em : (⊥ : p.Test (Fin 2)).map (p.draw t x) = ⊥ :=
      funext fun _ => AddSubgroup.map_bot _
    rw [packed_ray,fringe_end,em,sup_bot_eq, sub_self,zero_div]
  width x {a b u v} ra rb h := by
    have hab := h.mono fun _ => And.left
    have hb : p.FitsBits b :=
      h.mono fun n hn => (p.depth_eq n).symm ▸ hn.2
    have ha : p.FitsBits a :=
      (hab.and hb).mono fun _ hn => hn.1.trans hn.2
    have arrow := (anchor_arrow p.e.full (p.draw t x) le_rfl).mono le_rfl (caps Z).hi
    have lim := score_draw t Z ⟨temp.le,anchor_mono temp.le,le_rfl⟩ arrow hab
    rw [rank_anchor _ temp, rank_anchor _ temp, fringe_span ha ra, fringe_span hb rb] at lim
    dlinarith [lim]


variable {y : p.Sheet} {m : ℕ} {δ : ℝ}

/-- Writing a row: dimmed tail on source yields cold row. -/
lemma score_cold {x} (arrow : (banded y).Arrow (p.draw t x) (banded Z))
    (dim : Dimmed y m δ) :
    Cold p.s (score t Z) x m δ := by
  have lim := score_draw t Z (caps y) arrow (a := 0) (b := step p.s m)
    (Eventually.of_forall fun _ => Nat.zero_le _)
  rw [fringe_zero] at lim
  unfold Dimmed at dim
  unfold Cold
  dlinarith [lim,dim]

/-- Probing with a column: reaching an interval of tails. -/
lemma score_probe {x} (arrow : (banded Z).Arrow (p.probe t x) (banded y))
    {H K : ℕ → Cell t.V} {a b : ℕ → ℕ}
    (h : ∀ᶠ n in p.e.filter, H n ≤ K n ∧
      (∀ e ∈ H n, 2 ^ b n ∣ e ⬝ᵥ x n) ∧ ∃ e ∈ K n, e ⬝ᵥ x n ∣ 2 ^ a n) :
    bite y (p.fringe a) - bite y (p.fringe b) ≤
      p.d (2 * (score t Z K - score t Z H)) := by
  rw [← bite_score]
  apply reach arrow (caps Z) (caps y) (packed_mono p t (h.mono fun _ => And.left))
  · filter_upwards [p.e.eventually_fst.mpr h] with i hi using read_pack_le_tail _ _ hi.2.1
  · filter_upwards [p.e.eventually_fst.mpr h] with i hi
    exact (tail_le_read_pack _ _ hi.2.2).trans le_sup_right


lemma score_hot {x} (arrow : (banded Z).Arrow (p.probe t x) (banded y))
    (lit : Lit y m δ) :
    Hot p.s p.breadth (score t Z) x m δ := by
  intro H K a b u v ra rb h
  have hb : p.FitsBits b :=
    h.mono fun n hn => (p.depth_eq n).symm ▸ hn.2.2.1
  have ha : p.FitsBits a :=
    (h.and hb).mono fun _ hn => hn.1.2.1.trans hn.2
  have gain := lit.gain ra rb ha hb (h.mono fun _ => And.left)
  have lim := score_probe t Z arrow (h.mono fun _ hn => hn.2.2.2)
  dlinarith [gain,lim]

lemma score_one {j : t.V}
    (arrow : (banded Z).Arrow (p.probe t (fun _ => Pi.single j 1)) (banded y)) :
    bite y ⊤ ≤ p.d (2 * score t Z (ray (fun _ => Pi.single j 1) 0)) := by
  let x : Rank.L t.V := Pi.single j 1
  let K := ray (fun _ => x) 0
  have hx n : x ∈ K n := by
    simpa [K,ray] using cycle_mem x 0
  have lim := score_probe t Z arrow (H := ⊥) (K := K)
    (a := 0) (b := step p.s p.breadth)
    (Eventually.of_forall fun n => ⟨bot_le, by simp, x,hx n, by simp [x]⟩)
  rw [fringe_zero,fringe_end,bite,bite,Obj.rank_bot,sub_zero,
    score_bot,sub_zero] at lim
  exact lim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
