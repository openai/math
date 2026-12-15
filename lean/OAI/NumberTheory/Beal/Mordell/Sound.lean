module

public import OAI.NumberTheory.Beal.Mordell.Checker
public import OAI.NumberTheory.Beal.Mordell.Key
import OAI.NumberTheory.Beal.Mordell.Bounds
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Coprime.Lemmas

/-!
Soundness of the checker.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell.Check

/-! ## Arithmetic -/

private def Vec.val (p : Vec) : ℤ × ℤ := (p.x, p.y.val)

private def Form.val (f : Form) : Cubic ℤ :=
  ⟨f.a, f.b, f.c.val, f.d.val, f.B.val⟩

variable (f : Form) (p q : Vec)

@[local simp] private theorem val_det : (p.det q).val = det p.val q.val := by
  simp [Vec.det, Vec.val, det, mul_comm]

@[local simp] private theorem val_A : f.A.val = f.val.A := by
  simp [Form.A, Form.val, Cubic.A]

@[local simp] private theorem val_B : f.B.val = f.val.B := rfl

@[local simp] private theorem val_C : f.C.val = f.val.C := by
  simp [Form.C, Form.val, Cubic.C, -val_B]

@[local simp] private theorem val_disc : f.disc.val = f.val.disc := by
  simp [Form.disc, Cubic.disc]

@[local simp] private theorem val_D : (f.D : ℤ) = |f.val.disc| := by
  simp [Form.D]

@[local simp] private theorem val_weight :
    (f.weight : ℤ) = f.val.disc + |f.val.disc| := by
  simp only [Form.weight, Z.toNat_val, val_disc]
  rcases le_total f.val.disc 0 with h|h
  · rw [abs_of_nonpos h]; omega
  · rw [abs_of_nonneg h]; omega

@[local simp] private theorem val_F : (f.F p).val = f.val.F p.val := by
  simp [Form.F, Cubic.F, Vec.val]
  dsimp only [Form.val]
  grobner

@[local simp] private theorem val_H : (f.H p).val = f.val.H p.val := by
  simp [Form.H, Cubic.H, Cubic.h, Vec.val]
  grobner

@[local simp] private theorem val_dot : (f.dot p q).val = f.val.h p.val q.val := by
  simp [Form.dot, Cubic.h, Vec.val]
  grobner

variable {f p q} {m : ℕ} {t : ℤ × ℤ}

private theorem val_score (h : f.val.Valid) :
    (f.score p : ℤ) = f.val.score p.val := by
  have := h.score_nonneg (p := p.val)
  simp [Form.score, Cubic.score, pow_succ _ 2] at *
  exact this

private theorem val_T (h : Case f.val m t) :
    (f.T m : ℤ) = f.val.F t := by simp [Form.T, h.value]

private theorem abs_T (h : Case f.val m t) :
    f.T m = (f.val.F t).natAbs := by rw [← val_T h]; rfl

/-! ## Witnesses -/

private def Aligned (f : Form) (t : ℤ × ℤ) (r : Vec) :=
  f.D % 3 = 0 → Line t r.val

variable {r : Vec} {L U : ℕ}

private theorem mod3 (x : Z) : x.abs % 3 = 0 ↔ 3 ∣ x.val := by
  rw [Z.abs_val, ← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd]; rfl

private theorem factor_ok (hr : Aligned f t r) :
    (3:ℤ) ∣ f.factor r p * det p.val t := by
  rw [Form.factor, branch_eq, branch_eq]
  split
  · rename_i hz
    split
    · simpa using (hr hz).det_dvd (p := p.val) (by rwa [← val_det, ← mod3])
    · exact dvd_mul_right _ _
  · exact dvd_mul_right _ _

private theorem distance_ok (h : Case f.val m t) (hr : Aligned f t r)
    (g : f.good m p = 0) :
    f.distance m r p ≤ (det p.val t).natAbs := by
  simp [Form.good, abs_T h] at g
  simpa [Form.distance, abs_T h] using
    h.det_lower (p := p.val) (Int.isCoprime_iff_gcd_eq_one.mpr g.1) g.2 (factor_ok hr)

private theorem radial_ok (h : Case f.val m t) (hr : Aligned f t r)
    (g : f.radial m r L p = 0) :
    L < f.val.H t := by
  simp [Form.radial] at g
  apply h.valid.radial (distance_ok h hr g.1)
  simpa [val_T h, val_score h.valid] using Int.ofNat_lt.mpr g.2

private theorem angular_ok (h : Case f.val m t) (hr : Aligned f t r)
    (lo : L < f.val.H t) (hi : f.val.H t ≤ U)
    (g : f.angular m r L U p = 0) :
    f.val.Far t p.val := by
  simp [Form.angular] at g
  apply h.valid.angular (Int.natCast_nonneg _) lo hi (distance_ok h hr g.1)
  rw [mul_pow (_ * _)]
  simpa [val_T h, val_score h.valid] using Int.ofNat_lt.mpr g.2

private theorem pass_vector {k : Vec → Test} (h : Pass (vector k)) :
    ∃ p, Pass (k p) := by
  unfold vector at h
  obtain ⟨_, h⟩ := h.field
  obtain ⟨_, h⟩ := h.field
  obtain ⟨_, h⟩ := h.field
  exact ⟨_, h⟩

private theorem pass_bound {k : ℕ → Test} (h : Pass (bound k)) :
    ∃ L, Pass (k L) := by
  unfold bound at h
  obtain ⟨_, h⟩ := h.field
  exact ⟨_, h⟩

private theorem angle_ok (h : Case f.val m t) (hr : Aligned f t r)
    (lo : L < f.val.H t) (hp : Pass (angle f m r L U)) :
    U < f.val.H t := by
  by_contra! hi
  unfold angle at hp
  obtain ⟨p, hp⟩ := pass_vector hp
  obtain ⟨cp, hp⟩ := hp.need
  have fp := angular_ok h hr lo hi cp
  obtain ⟨q, hp⟩ := pass_vector (hp.ifNeeded (by simpa using fp.neg))
  obtain ⟨s, hp⟩ := pass_vector hp
  have c := hp.need.1
  rw [Nat.add_eq_zero_iff, Nat.add_eq_zero_iff] at c
  have hpos := fp.triple (angular_ok h hr lo hi c.1.1)
    (angular_ok h hr lo hi c.1.2) (by omega)
  exact hpos.not_ge (by simpa [Form.spread] using c.2)

private theorem rec_succ {motive : ℕ → Type} (z : motive 0) (s : ∀ n, motive n → motive (n + 1))
    (n : ℕ) :
    Folds.natRec z s (n + 1) = s n (Folds.natRec z s n) := rfl

-- Abstracting the band loop keeps definitional equality work cheap.
private theorem no_bands {test : ℕ → ℕ → Test} {x : ℤ}
    (step : ∀ {L U : ℕ}, L < x → Pass (test L U) → U < x)
    (upper : x ≤ 2 ^ 64) (lo : L < x) {n : ℕ} :
    ¬Pass (bands test n L) := by
  induction n generalizing L with
  | zero => exact noPass
  | succ n ih =>
    intro hp
    rw [bands, rec_succ] at hp
    obtain ⟨U, hp⟩ := pass_bound (hp.ifNeeded (by rw [lt_ok]; omega))
    exact ih (step lo hp.both.1) hp.both.2

private theorem no_solve (h : Case f.val m t) (hr : Aligned f t r) :
    ¬Pass (solve angle f m r) := by
  intro hp
  unfold solve at hp
  obtain ⟨L, hp⟩ := pass_bound hp
  obtain ⟨p, hp⟩ := pass_vector hp
  obtain ⟨cp, hp⟩ := hp.need
  exact no_bands (angle_ok h hr) h.upper (radial_ok h hr cp) hp

/-! ## Sieve -/

/-- One visit was aligned mod 3, so any property established then
and preserved on joining holds at the root. -/
private theorem four_ok (h : Case f.val m t) {α : Type}
    {join : α → α → α} {visit : Vec → Z → Z → α}
    (P : α → Prop)
    (join_ok : ∀ {a b}, P a ∨ P b → P (join a b))
    (visit_ok : ∀ {r F H}, Line t r.val →
      F.val = f.val.F r.val → H.val = f.val.H r.val → P (visit r F H)) :
    P (f.four join visit) := by
  unfold Form.four
  refine join_ok (h.lines.imp ?_ (fun h => join_ok (h.imp ?_ (fun h => join_ok (h.imp ?_ ?_)))))
  all_goals
    intro l
    refine visit_ok l ?_ ?_ <;>
      simp [Vec.val, Cubic.F, Cubic.H, Cubic.h] <;>
      dsimp only [Form.val] <;> grobner

private theorem match9_ok (h : Case f.val m t) {F : Z}
    (hl : Line t r.val) (hF : F.val = f.val.F r.val) :
    match9 (f.T m) F = 0 := by
  simpa [match9, hF, abs_T h] using hl.mod9 (f := f.val)

private theorem no_sieve (h : Case f.val m t) :
    ¬Pass (sieve (solve angle) f m) := by
  rw [sieve, branch_eq]
  split
  · rename_i hz
    apply four_ok h (fun test => ¬Pass test)
    · intro a b hor hp
      exact hor.elim (· hp.both.1) (· hp.both.2)
    · intro r F H hl hF hH hp
      apply no_solve h (r := r) (fun _ => hl)
      apply hp.ifNeeded
      rw [match9_ok h hl hF, zero_add, neg_ok, Ne, mod3, hH]
      apply h.mod3 hl
      rwa [← val_disc, ← mod3]
  · rename_i hz
    intro hp
    apply no_solve h (r := ⟨0, 0⟩) (fun hd => False.elim (hz hd))
    apply hp.ifNeeded
    exact four_ok h (· = 0) (fun hor => mul_eq_zero.mpr hor)
      (fun hl hF _ => match9_ok h hl hF)

/-! ## Per form -/

private theorem no_exponents (h : Case f.val m t)
    {test : ℕ → Test} (bad : ¬Pass (test m))
    {n i : ℕ} (hi : i ≤ m) :
    ¬Pass (exponents f.D test n i) := by
  induction n generalizing i with
  | zero => exact noPass
  | succ n ih =>
    rw [exponents, rec_succ, branch_eq]
    split
    · intro hp
      rcases hi.eq_or_lt with rfl|lt
      · exact bad hp.both.1
      · exact ih lt hp.both.2
    · rename_i hn
      rcases hi.eq_or_lt with rfl|lt
      · exact bad
      · exfalso
        apply hn
        rw [le_ok, ← Int.ofNat_le]
        simp only [Nat.cast_pow, val_D, Nat.cast_ofNat]
        exact le_trans (pow_le_pow_right₀ (by have := h.two; omega) (by omega)) h.small

private theorem necessary_ok (h : Case f.val m t) :
    f.necessary = 0 := by
  simp [Form.necessary, h.content]
  simp only [← Int.ofNat_le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Z.sq_val, val_A, val_D]
  exact ⟨⟨h.two, h.normal.shortH⟩, h.normal.shortF⟩

private theorem no_form (h : Case f.val m t) (he : f.B2.even = 0) :
    ¬Pass (form (sieve (solve angle)) f) := by
  intro hp
  unfold form at hp
  exact no_exponents h (no_sieve h) h.five
    ((hp.ifNeeded he).ifNeeded (necessary_ok h))

/-! ## Enumeration -/

private theorem pass_endpoint {k : Z → Test} (h : Pass (endpoint k)) :
    ∃ x, Pass (k x) := by
  unfold endpoint at h
  obtain ⟨_, h⟩ := h.field
  exact ⟨_, h⟩

private theorem no_digit {lo hi : Z} {w limit : ℕ} {digit : Z → Z}
    {body : Z → Z → Z → Test}
    {W B : ℤ} {d : ℤ → ℤ} {x s t : ℤ}
    (step : Enumeration.Step W B d x s t)
    (inside : lo.val ≤ s ∧ s < hi.val)
    (weight : (w : ℤ) = W)
    (bound : (limit : ℤ) = B)
    (read : ∀ y, (digit y).val = d y.val)
    (bad : ∀ v lo hi : Z, v.val = x → lo.val ≤ t ∧ t < hi.val → ¬Pass (body v lo hi)) :
    ¬Pass (digitLoop lo hi w limit digit body) := by
  intro h
  unfold digitLoop at h
  obtain ⟨l, h⟩ := pass_endpoint h
  obtain ⟨r, h⟩ := pass_endpoint h
  obtain ⟨ok, h⟩ := h.need
  simp [read, weight, bound] at ok
  obtain ⟨⟨xl, xr⟩, hx⟩ := step.clip inside ok.1 ok.2
  let i := (r.val - x - 1).toNat
  have hi' := h.loop i (by simp; unfold i; omega)
  have eq : (r - Z.nat (i + 1)).val = x := by simp; unfold i; omega
  refine bad _ _ _ eq ?_ hi'
  simpa only [Z.val_sub, Z.val_scale, read, weight, eq] using hx

@[local simp] private theorem val_limitB (a : ℕ) :
    (limitB a : ℤ) = Enumeration.limitB a := by
  simp [limitB, branch_eq, Enumeration.limitB]

@[local simp] private theorem val_limitC (a b : ℕ) :
    (limitC a b : ℤ) = Enumeration.limitC a b := by
  simp [limitC, branch_eq, Enumeration.limitC]

@[local simp] private theorem val_digitB (a : ℕ) (b : Z) :
    (digitB a b).val = Enumeration.digitB a b.val := by
  simp [digitB, branch_eq, Enumeration.digitB, apply_ite Z.val]

@[local simp] private theorem val_digitC (a b : ℕ) (c : Z) :
    (digitC a b c).val = Enumeration.digitC a b c.val := by
  simp [digitC, branch_eq, Enumeration.digitC, apply_ite Z.val]

@[local simp] private theorem val_offset (a b : ℕ) :
    (offset a b : ℤ) = Enumeration.offset a b := by
  simp [offset, branch_eq, Enumeration.offset]
  have := Nat.cast_pow (α := ℤ) b 2
  omega

@[local simp] private theorem val_limitD (a b : ℕ) :
    (limitD a b : ℤ) = Enumeration.limitD a b := by
  simp [limitD, Enumeration.limitD]

@[local simp] private theorem val_digitD (a b : ℕ) (c d : Z) :
    (digitD a b c d).val = Enumeration.digitD a b c.val d.val := by
  simp [digitD, branch_eq, Form.B2, Form.A, Form.C,
    Enumeration.digitD, Enumeration.slope, Enumeration.raw, Enumeration.twiceB]
  split <;> omega

private theorem lift_form {g : Cubic ℤ} (h : Case g m t)
    (ha : (f.a : ℤ) = g.a) (hb : (f.b : ℤ) = g.b)
    (hc : f.c.val = g.c) (hd : f.d.val = g.d) :
    ¬Pass (form (sieve (solve angle)) f) := by
  have he : 2 * g.B = f.B2.val := by
    simpa [Cubic.Valid, Form.B2, ha, hb, hc, hd] using h.valid
  obtain ⟨he, hB⟩ := f.B2.even_ok he
  have eq : f.val = g := by rw [Form.val, Form.B, hB, ha, hb, hc, hd]
  exact no_form (eq.symm ▸ h) he

public theorem sound {l r : ℕ} (hp : Pass (checker l r)) : Chunk l r := by
  intro g m t h inside
  obtain ⟨sa, sb, sc, sd⟩ := h.steps
  have shear := h.normal.shear
  revert hp
  change ¬Pass _
  unfold checker search
  refine no_digit sa (by simpa using inside) rfl rfl (fun _ => rfl) ?_
  intro a _ _ ha inside
  have ha' : (a.toNat : ℤ) = g.a := by rw [Z.toNat_val, ha]; omega
  refine no_digit sb inside rfl (by rw [val_limitB, ha']) (fun _ => by rw [val_digitB, ha']) ?_
  intro b _ _ hb inside
  have hb' : (b.toNat : ℤ) = g.b := by rw [Z.toNat_val, hb]; omega
  refine no_digit sc inside rfl (by rw [val_limitC, ha', hb'])
    (fun _ => by rw [val_digitC, ha', hb']) ?_
  intro c _ _ hc inside
  refine no_digit sd inside rfl (by rw [val_limitD, ha', hb'])
    (fun _ => by rw [val_digitD, ha', hb', hc]) ?_
  intro d _ _ hd _
  exact lift_form h ha' hb' hc hd

end OAI.NumberTheory.Beal.Mordell.Check
