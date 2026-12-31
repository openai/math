module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HBar

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

variable {I : ℕ → Type}

lemma Draw.mapRange {X A Y B J : Type}
    [AddCommGroup X] [AddCommGroup A] [Reel X I A] [ReelAdd X I A]
    [AddCommGroup Y] [AddCommGroup B] [Reel Y I B] [ReelAdd Y I B]
    (v : X →+ Y) (u : A →+ B)
    (hf : ∀ x f, Draw x f → Draw (v x) (fun n i => u (f n i)))
    {x : J →₀ X} {f} (h : Draw x f) :
    Draw (Finsupp.mapRange.addMonoidHom v x)
      (fun n i => Finsupp.mapRange.addMonoidHom u (f n i)) := by
  refine draw_fin x.support ?_ fun j => hf _ _ (h.get j)
  filter_upwards [h.support] with n hn i
  change (Finsupp.mapRange u (map_zero u) (f n i)).support ⊆ _
  exact Finsupp.support_mapRange.trans (hn i)

lemma Draw.total {σ : Bills (HB I)} {σ'} (h : Draw σ σ') :
    Draw (Bills.total σ) (fun n i => Bills.total (σ' n i)) := by
  refine h.transfer _ _ ?_
  intro r a f ha
  simp only [Bills.total_single]
  exact (ha.fst.single _).add (ha.snd.single _)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (P : Packets K) (b : ℕ → ℝ)

local notation "t" => P.hbed I b
local notation "t'" => P.bed b

variable {d : HD I K} {f : RowSeq I (Paint K)}

namespace Draw

lemma charges {s : HS I K} {s'} (h : Draw s s') :
    Draw ((t).charges s) (fun n i => (t').charges (s' n i)) :=
  h.mass.pair h.turn.mass

lemma shift (h : Draw d f) :
    Draw ((t).shift d) (fun n i => (t').shift (f n i)) :=
  (h.fst.mapRange (t).pole (t').pole (fun _ _ k => k.width)).add
    (h.snd.mapRange (t).charges (t').charges (fun _ _ k => k.charges P b)).total

lemma w (h : Draw d f) (j : ℕ) :
    Draw ((t).w d j) (fun n i => (t').w (f n i) j) :=
  (HB.draw_const (b j)).add ((h.shift P b).get j)

lemma due {σ : Bills (HB I)} {σ'} (h : Draw σ σ') (j : ℕ) :
    Draw ((t).due σ j) (fun n i => (t').due (σ' n i) j) :=
  draw_zero.add (h.total.get j)

lemma bar_null (h : Draw d f) :
    (P.hbar I b).Null d ↔ ∀ᶠ n in uf.f, ∀ i, P.Null (f n i) := by
  have e : (P.hbar I b).Null d ↔
      ∀ r, ∀ᶠ n in uf.f, ∀ i, (f n i).2 r ∈ P.null :=
    forall_congr' fun r => (h.snd.get r).hnull P
  refine e.trans (uniform_ae d.2.support (fun _ => True) ?_)
  filter_upwards [h.snd.support] with n hn i r hr
  rw [Finsupp.notMem_support_iff.mp (fun e => hr (hn i e))]
  simp

lemma high (h : Draw d f) :
    (P.hbar I b).High d ↔ ∀ᶠ n in uf.f, ∀ i, (P.bar b).High (f n i) := by
  have e : (∀ j, 0 ≤ (t).w d j) ↔ ∀ᶠ n in uf.f, ∀ i j, 0 ≤ (t').w (f n i) j := by
    refine (forall_congr' fun j => draw_zero.le (h.w P b j)).trans
      (uniform_ae ((t).shift d).support (fun j => 0 ≤ b j) ?_)
    filter_upwards [(h.shift P b).support] with n hn i j hj
    rw [Bed.w, Finsupp.notMem_support_iff.mp (fun e => hj (hn i e)), add_zero]
    exact Iff.rfl
  simp only [Bar.High, h.bar_null P b, P.hbar_bed, P.bar_null,
    P.bar_bed, e, ← eventually_and, ← forall_and]

end Draw

namespace Slices

@[scoped ultra_rule] lemma reel_total {σ : Bills (HB I)} {σ'} (h : Draw σ σ') :
    Bills.total (reel h) = reel h.total := rfl

@[scoped ultra_rule] lemma reel_charges {s : HS I K} {s'} (h : Draw s s') :
    (t).charges (reel h) = reel (h.charges P b) := rfl

@[scoped ultra_rule] lemma reel_shift (h : Draw d f) :
    (t).shift (reel h) = reel (h.shift P b) := rfl

@[scoped ultra_rule] lemma reel_w (h : Draw d f) (j : ℕ) :
    (t).w (reel h) j = reel (h.w P b j) := rfl

@[scoped ultra_rule] lemma reel_due {σ : Bills (HB I)} {σ'} (h : Draw σ σ') (j : ℕ) :
    (t).due (reel h) j = reel (h.due P b j) := rfl

@[scoped ultra_rule] lemma reel_null (h : Draw d f) :
    (P.hbar I b).Null (reel h) ↔ ∀ᶠ n in uf.f, ∀ i, P.Null (f n i) := h.bar_null P b

@[scoped ultra_rule] lemma reel_high (h : Draw d f) :
    (P.hbar I b).High (reel h) ↔ ∀ᶠ n in uf.f, ∀ i, (P.bar b).High (f n i) := h.high P b

end Slices

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
