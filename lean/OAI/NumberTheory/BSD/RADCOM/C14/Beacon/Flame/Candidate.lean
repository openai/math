module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Family
import OAI.NumberTheory.HeckeWeil.Information.Law

/-!
# Stability candidates

The optimization variable is a pad with two families. One (`x`) serves
as a reference for ensuring movement; the other (`z`) is the target for
stabilization. A guard controls the distance between them after adding
any fresh scaled reading and applying a corresponding shear on the
reference side.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Pad
open Sheet NFlag Beacon OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.Information

variable {W : Coh} [W.Metric] {G σ : Type} {D : ℕ}
  (S : Pad W G)

/-- Append a factor on the right. -/
abbrev grow (B : W.C.Ob) : Pad W G where
  book := S.book
  u := S.u
  aux := S.aux * B

theorem sep_grow (B : W.C.Ob) : (S.grow B).sep = S.sep * B :=
  (mul_assoc ..).symm

def extend (x : σ → Fl W) (B : W.C.Ob) (v : σ) : Fl W :=
  (x v).rr (W.H B)

variable [AddCommGroup G]

/-- Reference vs. update, within tolerance after any test shift on the reference. -/
def Guard (q : Param) (x z : σ → Fl W) (δ : ℝ) : Prop :=
  ∀ {α γ : Type} [AddCommGroup γ] (a : S.book.Enc α) {s : α → γ}, Uniform s →
  ∀ (f : γ → G) (v : σ),
    (a.scaled q s * z v).d₂ ((S.shift a (f ∘ s)).act (a.scaled q s * x v)) ≤ δ

/-- A candidate at a given pad. -/
structure Candidate (q : Param) (P : Polar W G D σ)
    (x z : σ → Fl W) : Prop where
  reference : Family W S.sep x
  moves : ∃ (b : S.book.Enc (ZMod (B q))) (t : G), 1e-18 ≤ S.movement P x b t
  plain : S.Plain z
  shines {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 1 ≤ c)
    {α : Type} (a : S.book.Enc α) (w : α → Fin d → ℤ)
    (hw : ∀ r i, |(w r i : ℝ)| ≤ c) :
    P.Glows q (a.box * S.sep) c Set.univ (S.aimed z a w)
  guard : ∃ δ < 1e-21, S.Guard q x z δ

variable {S} {q : Param} {P : Polar W G D σ} {x z : σ → Fl W}

theorem initial (bright : S.Bright q P x 1e-18) (calm : S.Calm q 1e-23 x) :
    S.Candidate q P x x where
  reference := bright.toFamily
  moves := bright.moves
  plain := bright.toPlain
  shines hd _ hc _ a w hw := bright.shines hd hc a w hw
  guard := ⟨_, by norm_num, calm⟩

variable (S) {α : Type} [BackAPI] [W.Strict]

theorem shift_grow (B : W.C.Ob) (a : S.book.Enc α) (f : α → G) :
    (S.grow B).shift a f = S.shift a f * (W.H B).id := by
  unfold shift move
  rw [show (S.grow B).aux = S.aux * B from rfl, Ob.back_mul, Ob.id_mul, ← mul_assoc, W.Harr_mul,
    W.Harr_id]

variable [W.TensorCompat] [Coh.Book.EncAPI]

/-- Package extension identity after a fresh shift. -/
theorem acted_grow (B : W.C.Ob) (a : S.book.Enc α) (f : α → G)
    {u y : Fl W} (hu : u.host = W.H S.sep) (hy : y.host = W.H a.box) :
    ((S.grow B).shift a f).act (y * u.rr (W.H B)) =
      ((S.shift a f).act (y * u)).rr (W.H B) := by
  rwₒ [shift_grow, rr_eq, ← mul_assoc, act_mul, Arr.act_id, rr_eq]

variable {S}

theorem Candidate.close (h : S.Candidate q P x z) (v : σ) :
    (z v).d₂ (x v) ≤ 1e-21 := by
  obtain ⟨δ, hd, hg⟩ := h.guard
  have c := (hg S.book.unit (uniform_id Unit) (fun _ => 0) v).trans hd.le
  have hx := (h.reference.test v).host
  rw [Function.comp_def, shift_zero, Arr.act_id (by wt),
    S.book.unit.scaled_subsingleton, ← ll_eq, ← ll_eq, S.book.box_unit, W.H_one,
    ll_one, ll_one] at c
  exact c

theorem Candidate.bright (h : S.Candidate q P x z) (valid : P.P.Valid) :
    S.Bright q P z 1e-19 where
  toPlain := h.plain
  shines hd _ hc _ a w hw := h.shines hd hc a w hw
  moves := by
    obtain ⟨b,t,hm⟩ := h.moves
    refine ⟨b,t, ?_⟩
    have hx := valid.host h.reference
    have hz := valid.host h.plain.toFamily
    have bound := valid.d₁ h.plain.toFamily h.reference
      (fun v => (d₁_le_d₂ ..).trans (h.close v))
    have test : 1e-18 ≤ S.movement P z b t + 2 * 1e-21 := by
      unfold movement at *
      dsimp only at *
      refine hm.trans ((d₁_disp (by wt) (by wt) (by wt)
        (y := (P.P S.sep z).ll (W.H b.box)) (by wt)).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))))
      rwa [d₁_comm (by wt), (push_ll_one b.box_rk_pos _).d₁ hz hx]
    linarith only [test]

theorem movement_extend (valid : P.P.Valid)
    (hx : Family W S.sep x) {A} (ha : W.Register A)
    {n : ℕ} (b : S.book.Enc (ZMod n)) (t : G) :
    (S.grow A).movement P (extend x A) b t = S.movement P x b t := by
  have hx' := valid.host hx
  unfold movement extend
  rw [sep_grow, valid.rr hx ha]
  dsimp only
  rw [ll_eq (W.H b.box), acted_grow _ _ _ _ hx' (host_anchor ..)]
  rw [rr_eq, ← mul_assoc, ← ll_eq, ← rr_eq]
  exact (push_rr_one (W.H b.box * W.H S.sep) (posH ha)).d₁ (by wt) (by wt)

end OAI.NumberTheory.BSD.RADCOM.C14.Pad
