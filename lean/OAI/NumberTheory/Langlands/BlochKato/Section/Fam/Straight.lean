module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicAPI

/-!
# Unary families

The length convention keeps axis `i`; axis `!i` is a frozen spectator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

variable {D : DivSys} (F : Fam D)

/-- An effective unary denominator. -/
structure Pole (i : Bool) (p : D.pr) : Prop where
  nonneg : 0 ≤ p
  off : D.deg p (!i) = 0

/-- A family with unary upper bound. -/
def Narrow (i : Bool) (x : F) := ∃ p, Pole i p ∧ x ≤ (F.line p.val).val

/-- A family with unary lower bound. -/
def Broad (i : Bool) (x : F) := ∃ p, Pole i p ∧ F.scalar p.val ≤ x

/-- Literal unary length gap. -/
abbrev len (i : Bool) (a : ℝ) : Gap F := F.ell (wp i a 1)

/-- Unary families in the tagged packet formulation. -/
structure Straight (i : Bool) (x : F) : Prop where
  narrow : F.Narrow i x
  scale (a b : ℝ) : F.ell (wp i a b) x ⊥ = ofReal b * F.len i a x ⊥

variable {F} {i : Bool} {p q : D.pr} {x y : F}

namespace Pole

lemma zero (i) : Pole i (0 : D.pr) := ⟨le_rfl, by simp⟩

lemma add (h : Pole i p) (k : Pole i q) : Pole i (p+q) :=
  ⟨add_nonneg h.nonneg k.nonneg, by simp [h.off, k.off]⟩

lemma directed (h : Pole i p) (k : Pole i q) : ∃ r, Pole i r ∧ p ≤ r ∧ q ≤ r :=
  ⟨_, h.add k, le_add_of_nonneg_right k.nonneg, le_add_of_nonneg_left h.nonneg⟩

lemma large (h : Pole i p) (t : ℝ) : ∃ q, Pole i q ∧ p ≤ q ∧ t ≤ D.deg q i := by
  obtain ⟨r, n, d⟩ := D.axis i (le_max_left 0 t)
  have k : Pole i r := ⟨n, by rw [d, wp_not]⟩
  obtain ⟨q, hq, hp, hr⟩ := h.directed k
  exact ⟨_, hq, hp, le_trans (by rw [d, wp_self]; exact le_max_right ..) (D.deg_mono hr i)⟩

lemma broad (h : Pole i p) : F.Broad i (F.scalar p.val) := ⟨_, h, le_rfl⟩

lemma narrow (h : Pole i p) : F.Narrow i (F.line p.val).val := ⟨_, h, le_rfl⟩

lemma scalar_le_free (h : Pole i p) : F.scalar p.val ≤ F.free.val :=
  F.val_free.symm ▸ F.scalar_anti h.nonneg

lemma free_le_line (h : Pole i p) : F.free.val ≤ (F.line p.val).val :=
  F.line_mono h.nonneg

end Pole

lemma Broad.large : F.Broad i x → F.Large x := by
  rintro ⟨p,-,h⟩
  exact ⟨_, h⟩

lemma Narrow.small : F.Narrow i x → F.Small x := by
  rintro ⟨p,-,h⟩
  exact ⟨-p,h⟩

lemma Broad.mono (h : F.Broad i x) (k : x ≤ y) : F.Broad i y := by
  obtain ⟨p, a, b⟩ := h
  exact ⟨_, a, b.trans k⟩

lemma Narrow.mono (h : F.Narrow i y) (k : x ≤ y) : F.Narrow i x := by
  obtain ⟨p, a, b⟩ := h
  exact ⟨_, a, k.trans b⟩

lemma Broad.inf (h : F.Broad i x) (k : F.Broad i y) : F.Broad i (x ⊓ y) := by
  obtain ⟨p, a, b⟩ := h
  obtain ⟨q, c, d⟩ := k
  obtain ⟨r, e, f, g⟩ := a.directed c
  exact ⟨_, e, le_inf ((F.scalar_anti f).trans b) ((F.scalar_anti g).trans d)⟩

lemma Narrow.sup (h : F.Narrow i x) (k : F.Narrow i y) : F.Narrow i (x ⊔ y) := by
  obtain ⟨p, a, b⟩ := h
  obtain ⟨q, c, d⟩ := k
  obtain ⟨r, e, f, g⟩ := a.directed c
  exact ⟨_, e, sup_le (b.trans (F.line_mono f)) (d.trans (F.line_mono g))⟩

lemma Narrow.cut_neg (h : F.Narrow i x) (k : Pole i p) : F.Narrow i (F.cut (-p) x) := by
  obtain ⟨q, a, b⟩ := h
  refine ⟨_, a.add k, ((F.cut (-p)).monotone b).trans ?_⟩
  simp

lemma Broad.cut (h : F.Broad i x) (k : Pole i p) : F.Broad i (F.cut p x) := by
  obtain ⟨q, a, b⟩ := h
  refine ⟨_, k.add a, ?_⟩
  exact (F.cut_scalar ..).symm.trans_le ((F.cut p).monotone b)

lemma Narrow.bd (h : F.Narrow i x) : F.Narrow i (F.bd x) := by
  obtain ⟨p, a, b⟩ := h
  exact ⟨_, a, Model.bd_le_iff.mpr b⟩

lemma len_cut (n : D.deg p (!i) = 0) (a : ℝ) (x y : F) :
    F.len i a (F.cut p x) (F.cut p y) = F.len i (a - D.deg p i) x y := by
  unfold len
  rw [F.ell_cut, show wp i a 1 - D.deg p = wp i (a-D.deg p i) 1 from
    width_ext i (by simp) (by simp [n])]

lemma broad_free (F : Fam D) (i) : F.Broad i F.free.val :=
  ⟨0, Pole.zero _, F.val_free.symm.le⟩

lemma straight_free (F : Fam D) (i) : F.Straight i F.free.val := by
  refine ⟨(Pole.zero i).narrow, fun a b => ?_⟩
  rw [len, val_free, free_rank, free_rank, vol_wp, vol_wp, max_eq_left (show (0:ℝ) ≤ 1 by simp),
    mul_one, ENNReal.ofReal_mul (le_max_right ..), ENNReal.ofReal_max, ENNReal.ofReal_max]
  simp [mul_comm]

lemma straight_bot (F : Fam D) (i) : F.Straight i ⊥ :=
  ⟨(F.straight_free i).narrow.mono bot_le, fun _ _ => by simp⟩

lemma Straight.cut' (h : F.Straight i x) (n : D.deg p (!i) = 0)
    (k : F.Narrow i (F.cut p x)) : F.Straight i (F.cut p x) := by
  refine ⟨k, fun a b => ?_⟩
  rw [← (F.cut p).map_bot, F.len_cut n, F.ell_cut,
    show wp i a b - D.deg p = wp i (a-D.deg p i) b from
      width_ext i (by simp) (by simp [n])]
  exact h.scale ..

lemma Straight.cut (h : F.Straight i x) (k : Pole i p) : F.Straight i (F.cut p x) :=
  h.cut' k.off (h.narrow.mono (F.cut_le k.nonneg _))

lemma Straight.cut_neg (h : F.Straight i x) (k : Pole i p) : F.Straight i (F.cut (-p) x) :=
  h.cut' (by simp [k.off]) (h.narrow.cut_neg k)

lemma Pole.straight (h : Pole i p) : F.Straight i (F.line p.val).val := by
  simpa using (F.straight_free i).cut_neg h

lemma Pole.straight_scalar (h : Pole i p) : F.Straight i (F.scalar p.val) := by
  simpa using (F.straight_free i).cut h

variable [F.Sound] [BasicAPI]

lemma Narrow.le_band (h : F.Narrow i x) (a b) :
    F.ell (wp i a b) x ⊥ ≤ ofReal b * F.band i a x ⊥ := by
  rw [← ENNReal.toReal_le_toReal (h.small.finite ..).ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (F.basic.band_finite i a h.small _).ne),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  obtain ⟨p,k,u⟩ := h
  have v : F.cut p x ≤ F.scalar 0 := ((F.cut p).monotone u).trans (by simp)
  have q := F.basic.ell_le_band i (wp i a b + D.deg p) v
  rw [← (F.cut p).map_bot, F.ell_cut_add, F.basic.band_cut] at q
  simpa [k.off] using q

lemma Straight.band (h : F.Straight i x) (a) :
    F.band i a x ⊥ = F.len i a x ⊥ := by
  rw [← ENNReal.toReal_eq_toReal_iff'
      (F.basic.band_finite _ _ h.narrow.small _).ne (h.narrow.small.finite ..).ne]
  apply tendsto_nhds_unique (F.basic.tendsto_band _ _ h.narrow.small ⊥)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b bh
  rw [h.scale a b, ENNReal.toReal_mul, ENNReal.toReal_ofReal bh.le,
    mul_div_cancel_left₀ _ bh.ne']

lemma Straight.exact (h : F.Straight i x) (a b) :
    F.ell (wp i a b) x ⊥ = ofReal b * F.band i a x ⊥ :=
  (h.scale a b).trans (by rw [h.band])

omit [F.Sound] [BasicAPI] in
lemma Narrow.straight (h : F.Narrow i x)
    (e : ∀ a b, F.ell (wp i a b) x ⊥ = ofReal b * F.band i a x ⊥) : F.Straight i x :=
  ⟨h, fun a b => by rw [len, e a b, e a 1, ENNReal.ofReal_one, one_mul]⟩

namespace Straight

omit [F.Sound] [BasicAPI] in
private lemma lengths (g : Gap F) (x y : F) :
    g (x ⊔ y) ⊥ + g (x ⊓ y) ⊥ = g x ⊥ + g y ⊥ := by
  rw [g.split x (bot_le (a := y)), add_right_comm (g x y),
    ← g.add le_sup_right bot_le, g.sup]

private lemma exact_pair (h : F.Straight i x) (k : F.Straight i y) (a b) :
    F.ell (wp i a b) (x ⊔ y) ⊥ = ofReal b * F.band i a (x ⊔ y) ⊥ ∧
    F.ell (wp i a b) (x ⊓ y) ⊥ = ofReal b * F.band i a (x ⊓ y) ⊥ := by
  have s := h.narrow.sup k.narrow
  have t : F.Narrow i (x ⊓ y) := h.narrow.mono inf_le_left
  have es := s.le_band a b
  have et := t.le_band a b
  have e : F.ell (wp i a b) (x ⊔ y) ⊥ + F.ell (wp i a b) (x ⊓ y) ⊥ =
      ofReal b * F.band i a (x ⊔ y) ⊥ + ofReal b * F.band i a (x ⊓ y) ⊥ := by
    rw [lengths, ← mul_add, lengths, h.exact, k.exact, mul_add]
  exact ⟨es.antisymm ((ENNReal.add_le_add_iff_right (t.small.finite _ ⊥).ne).mp
      ((add_le_add le_rfl et).trans_eq e.symm)),
    et.antisymm ((ENNReal.add_le_add_iff_left (s.small.finite _ ⊥).ne).mp
      ((add_le_add es le_rfl).trans_eq e.symm))⟩

lemma sup (h : F.Straight i x) (k : F.Straight i y) : F.Straight i (x ⊔ y) :=
  (h.narrow.sup k.narrow).straight fun a b => (h.exact_pair k a b).1

lemma inf (h : F.Straight i x) (k : F.Straight i y) : F.Straight i (x ⊓ y) :=
  (h.narrow.mono inf_le_left).straight fun a b => (h.exact_pair k a b).2

end Straight

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
