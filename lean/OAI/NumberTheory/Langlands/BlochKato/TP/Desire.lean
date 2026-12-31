module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeDeck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Large
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Indexing an exhaustion by Lie tapes with finite masters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Filter

variable {B : Base}

/-- A request for one finite stage of the exhaustion. -/
structure Desire (T : Tower B) where
  N : ℕ
  pos : 0 < N
  q : LieQuotient T.K
  F : GField
  artin : LieQuotient.artin T.K F ≤ q
  M : Pole T.K
  large : Pole.pin T.K Pin.H ≤ M
  fits : Pole.Fits q M
  through : M.1.Through F

variable {T : Tower B}

namespace Desire

variable (d : Desire T)

/-- Marker master. -/
abbrev pin : Pin := d.M.1

/-- Bring a context to the finite stage. -/
def trunc : BigPole T.K →ₗ[ℝ] Pole T.K :=
  BigPole.trunc d.N

@[simp] lemma trunc_large (p) : d.trunc (Pole.large p) = p := BigPole.trunc_large ..

@[simp] lemma width_trunc (p) : Pole.width (d.trunc p) = Poles.width p := BigPole.width_trunc ..

lemma M_nn : 0 ≤ d.M :=
  le_trans ((Pole.pin_nonneg _).mpr Pin.H_nonneg) d.large

lemma pin_nn : 0 ≤ d.pin := d.M_nn.1

lemma width_pos : 0 < Pole.width d.M := lt_of_lt_of_le (by simp)
  (Pole.width_mono d.large)

lemma pin_width_pos : 0 < Pin.width d.pin := lt_of_lt_of_le (by simp)
  (Pin.width_mono d.large.1)

/-- Context is visible at this stage. -/
structure Takes (p : BigPole T.K) : Prop where
  le : d.trunc p ≤ d.M
  fits : Pole.Fits d.q (d.trunc p)
  through : (d.trunc p).1.Through d.F

variable {ι : Type*}

/-- A cofinal exhaustion. -/
structure Rises (l : Filter ι) (d : ι → Desire T) : Prop where
  N : Tendsto (fun i ↦ (d i).N) l atTop
  q : Tendsto (fun i ↦ (d i).q) l atTop
  F : Tendsto (fun i ↦ (d i).F) l atTop
  takes (p : BigPole T.K) : ∀ᶠ i in l, (d i).Takes p

namespace Rises

variable {l : Filter ι} {s : ι → Desire T} (h : Rises l s)

lemma comp {ι' : Type*} {l' : Filter ι'} {f : ι' → ι}
    (h : Rises l s) (hf : Tendsto f l' l) : Rises l' (fun i ↦ s (f i)) where
  N := h.N.comp hf
  q := h.q.comp hf
  F := h.F.comp hf
  takes p := hf.eventually (h.takes p)

include h

lemma trunc_sup (p r : BigPole T.K) :
    ∀ᶠ i in l, (s i).trunc (p ⊔ r) = (s i).trunc p ⊔ (s i).trunc r :=
  h.N.eventually (BigPole.eventually_trunc_sup p r)

lemma trunc_inf (p r : BigPole T.K) :
    ∀ᶠ i in l, (s i).trunc (p ⊓ r) = (s i).trunc p ⊓ (s i).trunc r := by
  filter_upwards [h.trunc_sup (-p) (-r)] with i hi
  apply neg_injective
  rwa [← map_neg, neg_inf, neg_inf, ← map_neg, ← map_neg]

lemma trunc_le {p r : BigPole T.K} (hpr : p ≤ r) :
    ∀ᶠ i in l, (s i).trunc p ≤ (s i).trunc r := by
  filter_upwards [h.trunc_sup p r] with i hi
  rw [sup_eq_right.mpr hpr] at hi
  exact sup_eq_right.mp hi.symm

lemma above (p : Pole T.K) : ∀ᶠ i in l, p ≤ (s i).M := by
  filter_upwards [h.takes (Pole.large p)] with i hi
  simpa using hi.le

lemma above_pin (p : Pin) : ∀ᶠ i in l, p ≤ (s i).pin :=
  (h.above (Pole.pin T.K p)).mono fun _ h ↦ h.1

lemma trunc_le_sub (p : BigPole T.K) (p' : Pole T.K) :
    ∀ᶠ i in l, (s i).trunc p ≤ (s i).M - p' := by
  filter_upwards [h.takes (p + Pole.large p')] with i hi
  exact le_sub_iff_add_le.mpr (by simpa using hi.le)

lemma pin_width : Tendsto (fun i ↦ Pin.width (s i).pin) l atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [h.above_pin (r • Pin.H)] with i hi
  simpa using Pin.width_mono hi

lemma width : Tendsto (fun i ↦ Pole.width (s i).M) l atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [h.above (Pole.pin T.K (r • Pin.H))] with i hi
  simpa using Pole.width_mono hi

end Rises

private lemma satisfies (qmin : LieQuotient T.K) (k : ℕ) (r : LieQuotient T.K)
    (E : GField) (P : Finset (BigPole T.K)) :
    ∃ d : Desire T, qmin ≤ d.q ∧ k ≤ d.N ∧ r ≤ d.q ∧ E ≤ d.F ∧ ∀ p ∈ P, d.Takes p := by
  let y := BigPole.trunc (K := T.K) (k+1)
  obtain ⟨M,hM⟩ := (((P.finite_toSet).image y).insert (Pole.pin T.K Pin.H)).bddAbove
  have pack : ∀ᶠ F : GField in atTop, ∀ p ∈ P, (y p).1.Through F :=
    (eventually_all_finset _).mpr fun _ _ ↦ Pin.eventually_galois _
  obtain ⟨F, hE, hpin, hall⟩ := ((eventually_ge_atTop E).and (M.1.eventually_galois.and pack)).exists
  have pack' : ∀ᶠ q in atTop, ∀ p ∈ P, OnLevel q (y p).2 :=
    (eventually_all_finset _).mpr fun _ _ ↦ (Anchor.cylindrical _).eventually
  obtain ⟨q, hq, hr, ha, hm, hall'⟩ := ((eventually_ge_atTop qmin).and
    ((eventually_ge_atTop r).and
      ((eventually_ge_atTop (LieQuotient.artin _ F)).and
        (M.2.cylindrical.eventually.and pack')))).exists
  exact ⟨⟨_, Nat.succ_pos _, q,F,ha, M,hM (.inl rfl), ⟨⟨F,ha,hpin⟩,hm⟩,hpin⟩, hq,k.le_succ,
    hr,hE, fun p h ↦ ⟨hM (.inr ⟨_,h,rfl⟩), ⟨⟨_,ha,hall p h⟩,hall' p h⟩, hall p h⟩⟩

theorem exists_rises (qmin : LieQuotient T.K) :
    ∃ (ι : Type) (U : UFrame ι) (d : ι → Desire T),
      U.CI ∧ Rises U.f d ∧ ∀ i, qmin ≤ (d i).q := by
  classical
  let ι := ℕ × LieQuotient T.K × GField × Finset (BigPole T.K)
  let d (i : ι) := (satisfies qmin i.1 i.2.1 i.2.2.1 i.2.2.2).choose
  have hd i : qmin ≤ (d i).q ∧ i.1 ≤ (d i).N ∧ i.2.1 ≤ (d i).q ∧ i.2.2.1 ≤ (d i).F ∧
      ∀ p ∈ i.2.2.2, (d i).Takes p := (satisfies ..).choose_spec
  let U : UFrame ι := ⟨Ultrafilter.of atTop⟩
  have high (i : ι) : ∀ᶠ j in U.f, i ≤ j :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  obtain ⟨E⟩ : Nonempty GField := inferInstance
  have h : Rises U.f d := {
    N := tendsto_atTop.2 fun k ↦
      (high (k,qmin,E,∅)).mono fun i h ↦ h.1.trans (hd i).2.1
    q := tendsto_atTop.2 fun q ↦
      (high (0,q,E,∅)).mono fun i h ↦ h.2.1.trans (hd i).2.2.1
    F := tendsto_atTop.2 fun F ↦
      (high (0,qmin,F,∅)).mono fun i h ↦ h.2.2.1.trans (hd i).2.2.2.1
    takes p := (high (0,qmin,E,{p})).mono fun i h ↦
      (hd i).2.2.2.2 p (h.2.2.2 (Finset.mem_singleton_self p))
  }
  exact ⟨_, U, d, ⟨_, h.N⟩, h, fun i ↦ (hd i).1⟩

end Desire
end OAI.NumberTheory.Langlands.BlochKato.TP
