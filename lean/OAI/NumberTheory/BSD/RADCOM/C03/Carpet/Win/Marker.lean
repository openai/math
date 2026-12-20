module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Spectator
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-!
# Markers and steps

Markers on a tilted symbol of a ballot: optimum cuts at
specified strikes. Ordered by increasing cut and decreasing strike.
Steps are short (mesh ≤ 1) intervals of markers with positive
length in cut space. In a winner we have a ballot from the lens of
each step, with tolerance its mesh.

Local-to-global: inequality for a potential on markers, checked
locally on steps. This is used both for the discrepancy argument
and for upper convolution.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet.Ballot

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {σ : Setup P} (W : Ballot σ)
variable {H : S.Obj}

structure Mark (s : Tint (W.Q.Cut H)) where
  t : ℝ
  x : W.Q.Cut H
  opt : (W.Q.dyed s).Opt t x

variable {W} {s : Tint (W.Q.Cut H)}

namespace Mark

lemma reg (p : W.Mark s) : W.Q.Reg p.x := p.opt.1

instance : Preorder (W.Mark s) where
  le p q := p.x ≤ q.x ∧ q.t ≤ p.t
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, g.2.trans h.2⟩

lemma le_iff {p q : W.Mark s} : p ≤ q ↔ p.x ≤ q.x ∧ q.t ≤ p.t := Iff.rfl

lemma le_of_gt {p q : W.Mark s} (h : q.t < p.t) : p ≤ q :=
  ⟨(W.Q.full_dyed _).opt_le q.opt p.opt h, h.le⟩

lemma exists_t (W : Ballot σ) (s : Tint (W.Q.Cut H)) (t : ℝ) :
    ∃ p : W.Mark s, p.t = t :=
  ⟨⟨_, _, (W.Q.full_dyed s).hi_opt t⟩, rfl⟩

lemma opt_bot {c} (b : W.Q.Band H c) {t} (ht : c + 2*s.w ≤ t) :
    (W.Q.dyed s).Opt t ⊥ := by
  refine (W.Q.full_dyed s).opt_iff.mpr ⟨(W.Q.full_dyed s).bot, fun x hx => ?_⟩
  rw [W.Q.dyed_score, W.Q.dyed_score, W.Q.deg_bot, Tint.val_bot, len_bot_eq]
  linarith only [b.upper hx, s.val_le x, mul_le_mul_of_nonneg_right ht (len_nonneg x)]

lemma opt_top {c} (b : W.Q.Band H c) {t} (ht : t ≤ -c) :
    (W.Q.dyed s).Opt t ⊤ := by
  refine (W.Q.full_dyed s).opt_iff.mpr ⟨(W.Q.full_dyed s).top, fun x hx => ?_⟩
  rw [W.Q.dyed_score, W.Q.dyed_score]
  linarith only [b.lower hx, s.monotone (show x ≤ ⊤ from le_top),
    mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (W.Q.len_le_rk x))]

lemma bracket (p : W.Mark s) :
    ∃ l r : W.Mark s, l.x = ⊥ ∧ r.x = ⊤ ∧ l ≤ p ∧ p ≤ r := by
  obtain ⟨c, _, h⟩ := σ.uniform H
  exact ⟨⟨max _ p.t, _, opt_bot (h W.toTrial) (le_max_left ..)⟩,
    ⟨min _ p.t, _, opt_top (h W.toTrial) (min_le_left ..)⟩, rfl, rfl,
    ⟨bot_le, le_max_right ..⟩, ⟨le_top, min_le_right ..⟩⟩

lemma extremes (W : Ballot σ) (s : Tint (W.Q.Cut H)) :
    ∃ l r : W.Mark s, l.x = ⊥ ∧ r.x = ⊤ ∧ l ≤ r := by
  obtain ⟨p, _⟩ := exists_t W s 0
  obtain ⟨l, r, hl, hr, h₁, h₂⟩ := p.bracket
  exact ⟨l, r, hl, hr, h₁.trans h₂⟩

end Mark

structure Step (W : Ballot σ) (s : Tint (W.Q.Cut H)) where
  p : W.Mark s
  q : W.Mark s
  le : p ≤ q
  lt : len p.x < len q.x
  small : p.t - q.t ≤ 1

namespace Step

variable (m : W.Step s)

def width := len m.q.x - len m.p.x
def mesh := m.p.t - m.q.t

lemma pos : 0 < m.width := sub_pos.mpr m.lt

variable (hw : W.Winner)

@[instance_reducible] def lens : Lens W.toTrial H where
  s := s
  a := m.p.x
  b := m.q.x
  sha := hw.cylinders.sharp m.p.reg
  shb := hw.cylinders.sharp m.q.reg
  le := m.le.1
  lt := m.lt

lemma allowed : (m.lens hw).Allowed m.mesh :=
  (m.lens hw).allowed_of_opt m.p.opt m.q.opt hw m.small

@[instance_reducible] def ballot := (m.lens hw).ballot (m.allowed hw)

lemma tolerance : (m.ballot hw).tol = m.mesh := rfl

lemma lower : m.q.t ≤ (m.lens hw).price :=
  (m.lens hw).price_lower m.q.opt

lemma upper : (m.lens hw).price ≤ m.p.t :=
  (m.lens hw).price_upper m.p.opt

lemma lens_width : (m.lens hw).width = m.width := rfl

end Step

namespace Mark

/-- Local-to-global along markers, by inserting intermediate
markers. The desired inequality is an increment bound on a potential F.
For every ε>0 it's enough to prove it with bound constant worsened
by ε, on arbitrary steps of sufficiently small mesh within [l,r].
We also need F to be nonincreasing when length doesn't change. -/
lemma global (F : W.Mark s → ℝ) (M : ℝ) {l r : W.Mark s} (h : l ≤ r)
    (empty : ∀ p q, p ≤ q → p.x = q.x → F q ≤ F p)
    (small : ∀ ε : ℝ, 0 < ε → ∃ δ, 0 < δ ∧ ∀ m : W.Step s,
      l ≤ m.p → m.q ≤ r → m.mesh ≤ δ →
      F m.q - F m.p ≤ m.width * (M + ε)) :
    F r - F l ≤ (len r.x - len l.x) * M := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, he⟩ := exists_pos_mul_lt hη (len r.x - len l.x)
  obtain ⟨δ₀, hδ₀, bound⟩ := small ε hε
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  have step (p q) (hl : l ≤ p) (pq : p ≤ q) (hr : q ≤ r) (d : p.t - q.t ≤ δ) :
      F q - F p ≤ (len q.x - len p.x) * (M + ε) := by
    rcases (len_mono pq.1).eq_or_lt with e|e
    · rw [e, sub_self, zero_mul]
      exact sub_nonpos.mpr (empty p q pq (eq_of_len_eq pq.1 e))
    · exact bound ⟨p, q, pq, e, (le_min_iff.mp d).2⟩ hl hr (le_min_iff.mp d).1
  have chain (n : ℕ) : ∀ p, l ≤ p → p ≤ r → p.t - r.t ≤ n * δ →
      F r - F p ≤ (len r.x - len p.x) * (M + ε) := by
    induction n with
    | zero =>
      intro p hl hr d
      rw [Nat.cast_zero, zero_mul] at d
      exact step p r hl hr le_rfl (d.trans hδ.le)
    | succ n ih =>
      intro p hl hr d
      by_cases hd : p.t - r.t ≤ δ
      · exact step p r hl hr le_rfl hd
      obtain ⟨q, e⟩ := exists_t W s (p.t - δ)
      have pq : p ≤ q := le_of_gt (by linarith only [e, hδ])
      have qr : q ≤ r := le_of_gt (by linarith only [e, hd])
      have h₁ := step p q hl pq qr (by rw [e, sub_sub_cancel])
      rw [Nat.cast_succ] at d
      have h₂ := ih q (hl.trans pq) qr (by linarith only [d, e])
      linarith only [h₁, h₂]
  obtain ⟨n, hn⟩ := exists_nat_gt ((l.t - r.t) / δ)
  linarith only [chain n l le_rfl h ((div_lt_iff₀ hδ).mp hn).le, he]

end Mark
end OAI.NumberTheory.BSD.RADCOM.Carpet.Ballot
