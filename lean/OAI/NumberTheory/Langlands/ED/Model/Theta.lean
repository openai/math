module

public import OAI.NumberTheory.Langlands.ED.Model.Basic
public import OAI.NumberTheory.Langlands.AG.Section
import OAI.NumberTheory.Langlands.AG.QIdeal.Ops
import OAI.NumberTheory.Langlands.AG.QC.LocalTest

/-! # Line of the origin -/

namespace OAI.NumberTheory.Langlands.ED.Model

open _root_.CategoryTheory AG QC Line Space

noncomputable section

variable {A : CommAlgCat.{0} K0}

def oIdeal := L.secIdeal ts ⊔ (L.mul L).secIdeal ys

lemma o_fg : oIdeal.FG := QIdeal.FG.sup (L.secStamp ts).fg ((L.mul L).secStamp ys).fg

lemma o_val {p : C A} {x t y : A} (h : Rep p x t y) :
    oIdeal.val p = Ideal.span {t} ⊔ Ideal.span {y} := by
  obtain ⟨e, _, rfl, rfl⟩ := h
  rw [oIdeal, QIdeal.val_sup, val_secIdeal _ _ e, val_secIdeal _ _ (e.mul e)]

lemma o_zero [Basic] (p : C A) : oIdeal.zeros.mem p ↔ p = origin A := by
  constructor
  · intro h
    apply ZariskiSep.eq_of_locEq
    apply (rep_local p).mono
    rintro B φ ⟨x, t, y, hp⟩
    have hp' : oIdeal.val (C.map φ p) = ⊥ := oIdeal.zeros.map φ h
    rw [o_val hp, sup_eq_bot_iff, Ideal.span_singleton_eq_bot, Ideal.span_singleton_eq_bot] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    obtain ⟨u, rfl⟩ := show IsUnit x from isCoprime_zero_right.mp hp.coprime
    rw [map_origin]
    exact hp.eq (by simpa using (rep_origin (A := B)).scale u)
  · rintro rfl
    rw [QIdeal.mem_zeros, o_val rep_origin]
    simp

open IsLocalRing

lemma dvd_t [IsLocalRing A] {p : C A} {x t y : A} (h : Rep p x t y)
    (ht : ¬ IsUnit t) : y ∣ t := by
  obtain ⟨a, b, e⟩ := h.coprime.map (residue A)
  rw [← residue_ne_zero_iff_isUnit, not_not] at ht
  have hx : (residue A) x ≠ 0 := fun he => by simp [he, ht] at e
  have hd : IsUnit (x*(x*x-t*t)) := by
    rw [← residue_ne_zero_iff_isUnit]
    simp [ht, hx]
  apply (hd.dvd_mul_right).mp
  rw [← mul_assoc, mul_comm t x,
    ← branch, ← h.eqn]
  exact dvd_pow_self _ (by decide)

lemma o_principal : oIdeal.Principal := by
  intro A _ p
  obtain ⟨x, t, y, h⟩ := has_rep p
  rw [o_val h]
  by_cases ht : IsUnit t
  · rw [Ideal.span_singleton_eq_top.mpr ht, top_sup_eq]
    exact ⟨1, (Ideal.span_singleton_eq_top.mpr isUnit_one).symm⟩
  rw [sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr (dvd_t h ht))]
  exact ⟨_, rfl⟩

lemma dense_off_origin : Dense ((fun p : C BaseAlg => point p ⊥) '' {origin BaseAlg}ᶜ) :=
  dense (Set.finite_singleton _).infinite_compl

lemma o_dense [Basic] : Dense oIdeal.good := by
  apply dense_off_origin.mono
  rintro _ ⟨p, h, rfl⟩
  exact (oIdeal.mem_good ..).mpr fun e => h ((o_zero p).mp (bot_unique e))

lemma theta_exists [Basic] [SectionCartierAPI K0] :
    ∃ (M : Line C) (s : M.sheaf.Sec), ∀ {A} (p : C A), s.eval p = 0 ↔ p = origin _ := by
  obtain ⟨b, hb⟩ := SectionCartierAPI.exists_stamp reduced oIdeal o_fg o_principal o_dense
  exact ⟨_, b.sec, fun p => by rw [← b.zeros_mem_iff, hb, o_zero]⟩

namespace ZeroTest

variable {X : Space K0} {M N : QC X} {s : M.Sec} {t : N.Sec}

lemma implies (h : ∀ (A) [IsLocalRing (A : CommAlgCat.{0} K0)] (x : X A),
    s.eval x = 0 → t.eval x = 0) : s.zeros ≤ t.zeros := by
  intro A x hx
  apply eq_of_map_local
  intro B _ φ
  rw [t.naturality, N.map_zero']
  exact h B _ (s.zeros.map φ hx)

public lemma iff (h : ∀ (A) [IsLocalRing (A : CommAlgCat.{0} K0)] (x : X A),
    s.eval x = 0 ↔ t.eval x = 0) : s.zeros = t.zeros :=
  le_antisymm (implies fun A _ x => (h A x).mp) (implies fun A _ x => (h A x).mpr)

public lemma coeff {M : Line X} (s : M.sheaf.Sec) {x : X A} (e : M.Frame x) :
    e.coeff (s.eval x) = 0 ↔ s.eval x = 0 := by
  rw [← e.coeff_zero, e.coeff_injective.eq_iff]

public lemma closed (M : Line X) (s : M.sheaf.Sec) (x : X BaseAlg) :
    point x ⊥ ∈ s.nonvanishing ↔ s.eval x ≠ 0 := by
  obtain ⟨e⟩ := Frame.nonempty M x
  rw [s.point_mem_nonvanishing_frame e]
  exact not_congr (coeff s e)

end ZeroTest

variable {M : Line C} (s : M.sheaf.Sec)
  (hz : ∀ {A} (p : C A), s.eval p = 0 ↔ p = origin _)

include hz in
lemma sq_zeros : (s.tensor s).zeros = ts.zeros := by
  apply ZeroTest.iff
  intro A _ p
  obtain ⟨e⟩ := Frame.nonempty M p
  have d : Defines (e.coeff (s.eval p)) p (origin A) := by
    intro B φ
    rw [← e.coeff_eval_map s φ rfl, ZeroTest.coeff, hz, map_origin]
  obtain ⟨b⟩ := Frame.nonempty L p
  have dd := Defines.diag d d ⟨b, rfl, rfl, rfl⟩ rep_origin (by rw [neg_zero]; exact rep_origin)
  rw [← ZeroTest.coeff (M := M.mul M) _ (e.mul e), ← ZeroTest.coeff _ b,
    s.eval_tensor, Frame.coeff_mul, dd]
  simp

include hz in
lemma sq_dense : Dense (s.tensor s).nonvanishing := by
  apply dense_off_origin.mono
  rintro _ ⟨p, h, rfl⟩
  obtain ⟨e⟩ := Frame.nonempty M p
  rw [ZeroTest.closed (M.mul M), ne_eq, ← ZeroTest.coeff _ (e.mul e),
    s.eval_tensor, Frame.coeff_mul, mul_self_eq_zero, ZeroTest.coeff, hz]
  exact h

/-- Root of the branch coordinate. -/
public structure Root where
  M : Line C
  s : M.sheaf.Sec
  zero {A : _} (p : C A) : s.eval p = 0 ↔ p = origin _
  iso : (M.mul M).sheaf ≅ L.sheaf
  law : (s.tensor s).map iso.hom = ts

public lemma exists_root [Basic] [SectionCartierAPI K0] : Nonempty Root := by
  obtain ⟨M, s, hz⟩ := theta_exists
  obtain ⟨e, he⟩ := (M.mul M).iso_of_zeros (s.tensor s) L ts reduced
    (sq_dense s hz) (sq_zeros s hz)
  exact ⟨⟨M, s, hz, e, he⟩⟩

public lemma Root.dense (r : Root) : Dense r.s.nonvanishing :=
  dense_off_origin.mono (by rintro _ ⟨p, h, rfl⟩; rwa [ZeroTest.closed r.M, ne_eq, r.zero])

end

end OAI.NumberTheory.Langlands.ED.Model
