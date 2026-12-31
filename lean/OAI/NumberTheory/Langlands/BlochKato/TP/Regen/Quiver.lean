module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LongBlocks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Vault

/-!
# Assigning the Q-pin chips to rows

For the regeneration step of CX, we need to use up all of Q.
So the chip cut from Q varies across all rows (`oneBlock`),
though its prime label varies only between blocks in the finer partition.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Filter Scale Studio
open scoped Studio.Slices Studio.RowGrowth

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {π : I.Blocks}

section

variable (I K)

private lemma stock : PoleFit (fun n (_ : I n) => Pole.pin K (vault n)) :=
  PoleFit.of_nonneg (.of_forall fun _ _ => (Pole.pin_nonneg _).mpr (vault_nonneg _))
    (by simpa using RowQP.uniform (I := I) qp_vault)

/-- The Q pin. -/
@[no_expose] def spool : HP I K := .mk _ (stock K I)

variable {I K}

lemma draw_spool : Draw (spool K I) (fun n _ => Pole.pin K (vault n)) := by
  unfold spool; rfl

lemma spool_nonneg : 0 ≤ spool K I := by
  rw [draw_zero.le draw_spool]
  exact .of_forall fun n _ => (Pole.pin_nonneg _).mpr (vault_nonneg n)

lemma spool_laid : Laid I.all (spool K I) := by
  rw [draw_spool.laid]
  exact .of_forall fun _ _ _ _ => rfl

lemma spool_wealth : HB.wide ≪ₚ (spool K I).width := by
  have h : HB.natScale ^ 12 * HB.logScale ^ 90 ≤ (spool K I).width := by
    rw [show spool K I = reel draw_spool from rfl]
    ultra
    simpa [time, l] using ae_width_vault
  refine pico_via_mul fun n => ?_
  row_growth [h]

end

/-- q-chip assignments. -/
structure Splinters (π : I.Blocks) (q : RowSeq I Nat.Primes) (d : HB I) : Prop where
  layout : ∀ᶠ n in uf.f, Layout n (π.pick n) (q n) (reps d n)

namespace Splinters

variable {q : RowSeq I Nat.Primes} {d : HB I}

lemma duration_le_one {n : ℕ} {f : I n → ℝ}
    (h : Layout n (π.pick n) (q n) f) (h1 : ∀ q ∈ basket n, duration n q ≤ 1) (i) :
    f i ≤ 1 := by
  rcases h.size i with h0|he
  · exact h0.le.trans zero_le_one
  · exact he.le.trans (h1 _ (h.mem i))

lemma exists_of_many (h : ManyBlocks π) :
    ∃ q d, Splinters π q d := by
  classical
  have h1 : ∀ᶠ n in uf.f, ∃ q t, Layout n (π.pick n) q t := by
    filter_upwards [h,basket_card,ae_basket] with n hn hq he
    apply Layout.exists_of_card _ _ _ he
    refine le_trans (Nat.cast_le.mp (hq.trans hn)) ?_
    let f : {i // i = π.pick n i} → Set.range (π.pick n) :=
      fun i => ⟨i, i, i.prop.symm⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f fun _ _ h =>
      Subtype.ext (congrArg (Subtype.val (p := Set.range (π.pick n))) h)
  obtain ⟨q,hq⟩ := uf.eventually_exists.mp h1
  obtain ⟨g,hg⟩ := uf.eventually_exists.mp hq
  have qp : RowQP g := by
    apply RowQP.one.of_abs_le
    filter_upwards [hg,ae_duration] with n hn h1 i
    rw [abs_of_nonneg (hn.nonneg i)]
    exact duration_le_one hn h1 i
  refine ⟨q,HB.mk g qp,⟨?_⟩⟩
  filter_upwards [hg,(HB.draw_mk g qp).eventually] with n hn he
  rw [show reps (HB.mk g qp) n = g n from funext he]
  exact hn

lemma nonneg (h : Splinters π q d) : 0 ≤ d := by
  ultra
  exact h.layout.mono fun _ hn => hn.nonneg

lemma small (h : Splinters π q d) : d ≤ 1 := by
  ultra
  filter_upwards [h.layout,ae_duration] with n hn h1 i
  exact duration_le_one hn h1 i


lemma chop (h : Splinters π q d) :
    Chop I.oneBlock (spool K I) (HP.tagPrime q d) := by
  have hd : Draw (HP.tagPrime q d) (fun n i => Pole.pin K (tag (q n i) (reps d n i))) :=
    (draw d).tagPrime q
  apply Chop.make hd draw_spool
  filter_upwards [h.layout] with n hn
  refine ⟨fun i => (Pole.pin_nonneg _).mpr (tag_nonneg _ (hn.nonneg i)), ?_, ?_⟩
  · intro i
    simp [Batch.oneBlock, ← map_sum, hn.total]
  · intro i j hne _
    rw [← Pole.pin_inf,hn.apart hne,map_zero]

lemma reef (h : Splinters π q d) : Reef π q where
  flat := by
    rw [Batch.flat_cls]
    exact h.layout.mono fun _ hn _ _ hij => hn.flat (by simpa using hij)
  band := h.layout.mono fun _ hn i =>
    ⟨(log_mem_basket (hn.mem i)).1.le,(log_mem_basket (hn.mem i)).2⟩

lemma spring (h : Splinters π q d) : Spring d q := by
  have aux : ∀ᶠ n in uf.f, ∀ p ∈ basket n, duration n p ≤ (n:ℝ)^13/p.val := by
    rw [uf.eventually_forall]
    intro p
    rw [Ultrafilter.eventually_imp]
    intro hp
    have hp1 : ∀ᶠ n in uf.f, Real.log (p n).val ≤ 2*win n :=
      hp.mono fun _ hn => (log_mem_basket hn).2
    change ∀ᶠ n in uf.f, _
    growth unfold [duration, time, win, l] [huge_N,hp1]
  filter_upwards [h.layout,aux] with n hn haux i
  refine ⟨hn.nonneg i,?_⟩
  rcases hn.size i with he|he
  · rw [he]; positivity
  · exact he.le.trans (haux _ (hn.mem i))


lemma good (h : Splinters π q d) {P : Nat.Primes → Prop}
    (hp : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ n in uf.f, ∀ i, P (q n i) := by
  filter_upwards [h.layout, basket_eventually hp] with n hn hp i
  exact hp _ (hn.mem i)

lemma dvs (h : Splinters π q d) :
    ∀ᶠ n in uf.f, ∀ i, (q n i).val ∣ dg n := by
  filter_upwards [h.layout,ae_mem_dvd] with n hn hd i
  exact hd _ (hn.mem i)

lemma qp (h : Splinters π q d) :
    RowQP (fun n i => (q n i).val) := by
  refine ⟨fun n => Real.exp (2*win n), by growth unfold [win, l] [huge_N], ?_⟩
  filter_upwards [h.layout] with n hn i
  rw [abs_of_nonneg (by positivity)]
  exact bound_mem_basket (hn.mem i)

end Splinters
end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
