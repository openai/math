module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Approx
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom.Tight
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Hrank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Backward estimates for vertical descent. An intermediate 'read' bound applies to a triangle
from residual to cell to the object we want to read.
This makes crossing the penultimate step like any earlier step. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open CategoryTheory

section

variable {C : TriCat.{0}} {P : Price C} {t : Loom P} {d : Depth} {k : ℕ} {X : C}

lemma Loom.Tight.shift (x : t.Tight d k X) (n : ℕ) :
    t.Tight d (k + n) (C.shift X n) := by
  induction n with
  | zero => simpa using x
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.susp (C.susp_shift X n)

public lemma charge_shift {y : C → ℝ} (hy : IsCharge y) (X : C) (n : ℤ) :
    |y (C.shift X n)| = |y X| := by
  revert n
  refine TriCat.shift_ind ?_ ?_
  · simp
  · intro i
    rw [hy.susp (C.susp_shift X i), abs_neg]

end

open LatticeModifications.Sweep Filter

variable {p : Plan} {n : ℕ} {A Z B : Shelf} {H : ℝ}

namespace Back

def peak (n : ℕ) : ℝ := n - 2 + 3 / 5 + sway n

/-- Residual estimate at gap `n`. The work channel `h` may be arbitrarily
large; hence the `ε h` term. -/
def Bound (p : Plan) (n : ℕ) (A : Shelf) (H : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 0 < k →
    ∀ᶠ j in p.mesh.along,
      ∀ R e h, OnTrack p.G A.port n 0 e h R → A.loom.Tight (p.mesh.d j) k R →
        A.P.Low (peak n) R →
        |A.y R| ≤ H * e + ε * (h + p.mesh.d j)

def Reads (s : Step p n A Z B) (H : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 0 < k →
    ∀ᶠ j in p.mesh.along,
      ∀ R e h, OnTrack p.G B.port n 0 e h R → B.loom.Tight (p.mesh.d j) k R →
        ∀ M, s.accepts j M → ∀ Y, B.Act.ext R (s.L.obj M) Y → B.P.Low (peak n + 1) Y →
        |B.y Y| ≤ H * e + ε * (h + B.P.mass Y + p.mesh.d j)

public lemma tiny {ε : ℝ} (h : 0 < ε) (c : ℝ) : ∃ η : ℝ, 0 < η ∧ η * c ≤ ε := by
  refine ⟨ε / max 1 c, by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) h.le
lemma via {x y z : ℝ} (d : |y - x| ≤ z) : |x| ≤ |y| + z := by
  have a := abs_sub_le x y 0
  rw [sub_zero, sub_zero, abs_sub_comm] at a
  linarith

end Back

lemma Splits.hits {C : TriCat.{0}} {Q : Price C} {M Y : C} {f : M ⟶ Y}
    (h : Splits Q f) : Hits Q 0 f := by
  constructor
  · simpa using h.pure
  · rw [Int.cast_zero, neg_zero, zero_sub, ← neg_div, ← Price.sine_rk_Hmap,
      (Q.sine _).rk_epic h.iso.epic, Price.sine_H]

namespace Step

abbrev F (s : Step p n A Z B) : A.Act ⥤ B.Act := s.θ ⋙ s.S

namespace Ready

variable {s : Step p n A Z B} {η : ℝ} {k : ℕ}

lemma exact (g : s.Ready η k) : TriCat.Exact s.F :=
  g.widen.display.exact.comp g.transfer.exact

lemma passes (g : s.Ready η k) : A.loom.Passes B.loom s.F :=
  g.widen.passes.comp g.transfer.passes

lemma low_F (g : s.Ready η k) {a : ℝ} {X : A.Act} (x : A.P.Low a X) :
    B.P.Low (a + (sway n - sway (n + 1))) (s.F.obj X) :=
  g.transfer.sends.low (g.widen.display.low x)

/-- Bounding the input reading by the transferred reading plus drift. -/
lemma drift (g : s.Ready η k) (X : A.Act) :
    |A.y X| ≤ |B.y (s.F.obj X)| + η * A.P.mass X := by
  have d := g.transfer.drift (s.θ.obj X)
  rw [g.widen.preserves, g.widen.display.mass] at d
  exact Back.via d

end Ready
end Step

namespace Back

/-! Reading through the last step by the cut of a single last differential. -/

lemma tail_read {W V Y : A.Act} {e h M : ℝ}
    (m₀ : 0 ≤ M) (m : ∀ X, |A.y X| ≤ M * A.P.mass X)
    (w : OnTrack p.G A.port 0 (-1) e h W)
    (splice : A.Act.ext W V Y) (yl : A.P.Low (67 / 100) Y)
    {b : ℝ} (lo : 67 / 100 ≤ b) (hi : b ≤ 99 / 100) :
    |A.y (A.P.lower b V) - A.y Y| ≤ M * e := by
  have c := A.P.cut b W
  obtain ⟨U, u, v⟩ := c.ext.assoc splice
  have c' : A.P.IsCut b (A.P.upper b W) V U :=
    ⟨c.high, A.P.low_ext v c.low (A.P.low_mono yl lo), u⟩
  obtain ⟨i⟩ := c'.lower
  rw [A.charge.iso i, A.charge v, add_sub_cancel_right]
  refine (m _).trans (mul_le_mul_of_nonneg_left ?_ m₀)
  have bnd : b ≤ cutoff (-1) := hi.trans (by norm_num [cutoff])
  exact (A.P.monotone_mass_lower W bnd).trans w.tail

/-- Naturality turns the projected second attachment into the record
differential. All attachments made in degree zero, so no assumption
on β and shifts. -/
lemma project {t : Step p n A Z B} (ex : TriCat.Exact t.F) {R X Y : A.Act}
    (splice : A.Act.ext R X Y) {M : Z.X.Coef}
    (q : M ⟶ (Z.X.Γ (p.G.label n)).obj (t.θ.obj R))
    {W : B.Act} {w : t.S.obj (t.θ.obj R) ⟶ W}
    (cone : B.Act.tri (t.L.map q ≫ t.β.app _) w) :
    ∃ (q' : M ⟶ (Z.X.Γ (p.G.label n)).obj (t.θ.obj X)) (V : B.Act)
      (f : t.S.obj (t.θ.obj X) ⟶ V),
      B.Act.tri (t.L.map q' ≫ t.β.app _) f ∧ B.Act.ext W V (t.F.obj Y) := by
  obtain ⟨a, b, h⟩ := splice
  obtain ⟨V, f, tf⟩ := B.Act.cone ((t.L.map q ≫ t.β.app _) ≫ t.F.map a)
  refine ⟨q ≫ (Z.X.Γ _).map (t.θ.map a), V, f, ?_, cone.oct_ext (ex h) tf⟩
  have sq := t.β.naturality (t.θ.map a)
  rw [Functor.comp_map] at sq
  erw [t.L.map_comp, Category.assoc, sq, ← Category.assoc]
  exact tf

lemma signs {x a b s t : ℝ}
    (ap : a ≤ s) (bn : -s ≤ b) (da : |a - x| ≤ t) (db : |b - x| ≤ t) :
    |x| ≤ t + s := by
  rw [abs_le] at *
  constructor <;> linarith

lemma last_reads (s : Step p 1 A Z B)
    (last : ∀ η : ℝ, 0 < η → ∀ k : ℕ, 0 < k →
      ∃ Z' B', ∃ t : Step p 0 B Z' B', t.Ready η k ∧ Late s t ∧
        (∀ X, |B'.y X| ≤ p.M * B'.P.mass X)) :
    Reads s (p.M * p.C 0) := by
  intro ε εpos k kpos
  have mc : 1 ≤ p.M * p.C 0 := one_le_mul_of_one_le_of_one_le p.M_one (p.C_one 0)
  obtain ⟨η, ηpos, ηle⟩ := tiny εpos (p.M * p.C 0)
  have ηle' : η ≤ ε := (le_mul_of_one_le_right ηpos.le mc).trans ηle
  obtain ⟨Z', B', t, ok, late, m⟩ := last η ηpos k kpos
  filter_upwards [ok.cover, late ε εpos] with j cover small
  intro R e h track tight M hm Y splice yl
  obtain ⟨N, hn, q, qh⟩ := cover _ tight
  obtain ⟨W, w, cone⟩ := B'.Act.cone (t.L.map q ≫ t.β.app _)
  have tail := ok.advance (ok.widen.track track) q qh.hits cone
  obtain ⟨q', V, g, tg, v⟩ := project (t := t) ok.exact splice q cone
  obtain ⟨⟨a, al, ah, ap⟩, ⟨b, bl, bh, bn⟩⟩ := small M hm N hn q' tg
  have low := B'.P.low_mono (ok.low_F yl)
    (show peak 1 + 1 + (sway 0 - sway 1) ≤ 67 / 100 by norm_num [peak, sway])
  have m₀ : 0 ≤ p.M := zero_le_one.trans p.M_one
  have est := signs ap bn (tail_read m₀ m tail v low al ah)
    (tail_read m₀ m tail v low bl bh)
  calc
    _ ≤ _ := ok.drift Y
    _ ≤ p.M * (p.C 0 * (e + η * h)) + ε * p.mesh.d j + ε * B.P.mass Y :=
      add_le_add est (mul_le_mul_of_nonneg_right ηle' (B.P.mass_nonneg Y))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right ηle track.h_nonneg]

/-! Backward induction on sweep estimates. -/

/-- Use a later bound after a quiet step. -/
lemma quiet_reads {s : Step p n A Z B} {η : ℝ} {k : ℕ}
    (n2 : 2 ≤ n) (ok : s.Ready η k) (quiet : s.Quiet) (ih : Bound p n B H) :
    Reads s H := by
  intro ε εpos k' kpos
  filter_upwards [ih ε εpos k' kpos] with j bound
  intro R e h track tight M hm Y sp yl
  have cell_low : B.P.Low (peak n) (s.L.obj M) := by
    refine B.P.low_mono (ok.low j M hm) ?_
    have n2' : (2 : ℝ) ≤ n := by exact_mod_cast n2
    have sw : 0 ≤ sway n := by unfold sway; positivity
    unfold peak
    linarith
  have rl := B.P.low_left sp cell_low yl le_rfl
  have charge := B.charge sp
  rw [quiet j M hm] at charge
  rw [show B.y Y = - B.y R by linarith only [charge], abs_neg]
  exact (bound R e h track tight rl).trans (by
    linarith only [mul_nonneg εpos.le (B.P.mass_nonneg Y)])

/-- Absorb next work and mass factors. -/
lemma absorb {ε : ℝ} (εpos : 0 < ε) (D c r : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ ⦃h m x d : ℝ⦄, 0 ≤ h → 0 ≤ m → 0 ≤ d →
      m ≤ c * d → x ≤ r * d →
      σ * (D * (h + m) + x + d) ≤ ε * (h + d) := by
  let L := max D 0
  have l : 0 ≤ L := le_max_right _ _
  obtain ⟨σ, σpos, σle⟩ := tiny εpos (max L (L * c + r + 1))
  refine ⟨σ, σpos, ?_⟩
  intro h m x d h0 m0 d0 me xe
  calc
    _ ≤ σ * (L * (h + c * d) + r * d + d) := by
      have : D * (h + m) ≤ L * (h + c * d) :=
        mul_le_mul (le_max_left _ _) (by linarith) (add_nonneg h0 m0) l
      exact mul_le_mul_of_nonneg_left (by linarith) σpos.le
    _ = σ * L * h + σ * (L * c + r + 1) * d := by ring
    _ ≤ ε * h + ε * d := by
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ h0) (mul_le_mul_of_nonneg_right ?_ d0)
      · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) σpos.le).trans σle
      · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) σpos.le).trans σle
    _ = _ := (mul_add _ _ _).symm

lemma regress
    (go : ∀ η : ℝ, 0 < η → ∀ k : ℕ, 0 < k →
      ∃ Z B, ∃ s : Step p n A Z B, s.Ready η k ∧ Reads s H) :
    Bound p (n + 1) A (H * p.C n) := by
  intro ε εpos k kpos
  obtain ⟨η, ηpos, ηle⟩ := tiny (half_pos εpos) (H * p.C n + 1)
  obtain ⟨Z, B, s, ok, read⟩ := go η ηpos k kpos
  obtain ⟨c, mass⟩ := ok.mass
  obtain ⟨l, pass⟩ := ok.passes k
  obtain ⟨r, cell⟩ := ok.tight
  obtain ⟨σ, σpos, σle⟩ := absorb (half_pos εpos) s.D c ((l : ℝ) ^ 2)
  filter_upwards [mass, cell, ok.cover, read σ σpos (l + 1 + r) (by omega)]
    with j m cell cover rd
  intro R e h track tight low
  obtain ⟨N, hn, q, qh⟩ := cover _ tight
  obtain ⟨W, w, cone⟩ := B.Act.cone (s.L.map q ≫ s.β.app _)
  have tail := (ok.advance (ok.widen.track track) q qh.hits cone).shift B.roll (-1)
  obtain ⟨_, splice⟩ := cone.rot' (B.Act.shift_neg_one W)
  have y := pass tight
  have yl := B.P.low_mono (ok.low_F low)
    (show peak (n + 1) + (sway n - sway (n + 1)) ≤ peak n + 1 by
      unfold peak; push_cast; linarith)
  have est := rd _ _ _ tail ((cell N hn).fst y splice.ext) N hn _ splice.ext yl
  have work := σle track.h_nonneg (Z.X.Q.mass_nonneg _) (p.mesh.d j).property.le
    (m N hn) y.mass
  calc
    _ ≤ _ := ok.drift R
    _ ≤ H * (p.C n * (e + η * h)) + (ε / 2) * (h + p.mesh.d j) + η * h :=
      add_le_add (est.trans (add_le_add le_rfl work))
        (mul_le_mul_of_nonneg_left track.mass_le ηpos.le)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right ηle track.h_nonneg,
        mul_nonneg εpos.le (p.mesh.d j).property.le]

lemma bound (p : Plan) (n : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ A, CanRun p n A → Bound p (n + 2) A H := by
  induction n with
  | zero =>
    refine ⟨_, one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le p.M_one (p.C_one 0)) (p.C_one 1), ?_⟩
    intro A run
    refine regress (n := 1) ?_
    intro η ηpos k kpos
    rw [CanRun] at run
    obtain ⟨Z, B, s, ok, late⟩ := run η ηpos k kpos
    exact ⟨Z, B, s, ok, last_reads s late⟩
  | succ n ih =>
    obtain ⟨H, one, ih⟩ := ih
    refine ⟨_, one_le_mul_of_one_le_of_one_le one (p.C_one (n + 2)), ?_⟩
    intro A run
    refine regress (n := n + 2) ?_
    intro η ηpos k kpos
    rw [CanRun] at run
    obtain ⟨Z, B, s, ok, quiet, run⟩ := run η ηpos k kpos
    exact ⟨Z, B, s, ok, quiet_reads (by omega) ok quiet (ih B run)⟩

/-! Estimate before sweeping: the discrepancy is bounded by the missed rank. -/

/-- The coefficient `J` here can be fixed before the preparation is chosen.
Afterwards we may ask for this estimate at *any* tightness bound. -/
@[expose] public def Initial (r : Prep A B) (m : Mesh) (η J : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∀ᶠ j in m.along,
    ∀ X, A.loom.Tight (m.d j) k X →
      ∀ φ : ℝ, |φ| ≤ 1 / 2 → A.P.Icc (φ - 1 / 16) (φ + 1 / 16) X →
      |A.y X| ≤ J * miss A.P (φ - 1 / 2) (r.a.β.app X) + 2 * η * A.P.mass X + ε * m.d j

lemma initial {r : Prep A B} {η : ℝ} {k : ℕ} (ηpos : 0 < η)
    (ok : r.Approx p η k) (bound : Bound p p.N B H) :
    Initial r p.mesh η (H * p.C p.N) := by
  intro ε εpos l
  obtain ⟨t, tx⟩ := ok.transfer.passes l
  obtain ⟨σ, σpos, σle⟩ := tiny (lt_min εpos ηpos) (max 1 r.D)
  have se : σ ≤ ε :=
    (le_mul_of_one_le_right σpos.le (le_max_left _ _)).trans (le_min_iff.mp σle).1
  have sd : σ * r.D ≤ η :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) σpos.le).trans (le_min_iff.mp σle).2
  filter_upwards [bound σ σpos (t + (p.G.d + 3)) (by omega)] with j ih
  intro X x φ ph px
  have track := (ok.launch X (by linarith) px
    (f := φ - 1 / 2) (by linarith) (by linarith)).shift B.roll p.G.start
  rw [sub_self, show p.G.start = ((p.G.d + 3 : ℕ) : ℤ) by simp [Grid.start]] at track
  have low := (low_shift _ _ _ (((p.G.d + 3 : ℕ)) : ℤ)).mpr
    (ok.transfer.sends.low px.2)
  have est := ih _ _ _ track ((tx x).shift _) (B.P.low_mono low (by
    have : 0 ≤ sway (p.N + 1) := by unfold sway; positivity
    unfold peak
    unfold Plan.N at *
    push_cast
    linarith [(abs_le.mp ph).2]))
  rw [charge_shift B.charge] at est
  linarith only [est, via (ok.transfer.drift X),
    mul_le_mul_of_nonneg_right sd (A.P.mass_nonneg X),
    mul_le_mul_of_nonneg_right se (p.mesh.d j).property.le]

public lemma initialEstimate (h : ApproxCalendar p A) :
    ∃ J : ℝ, 1 ≤ J ∧
      ∀ η : ℝ, 0 < η → ∀ k : ℕ, 0 < k →
        ∃ B, ∃ r : Prep A B, r.Approx p η k ∧ Initial r p.mesh η J := by
  obtain ⟨H, H1, ih⟩ := bound p (p.G.d + 3)
  refine ⟨H * p.C p.N, one_le_mul_of_one_le_of_one_le H1 (p.C_one _), ?_⟩
  intro η ηpos k kpos
  obtain ⟨B, r, ok, run⟩ := h η ηpos k kpos
  exact ⟨B, r, ok, initial ηpos ok (ih B run)⟩

end Back

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
