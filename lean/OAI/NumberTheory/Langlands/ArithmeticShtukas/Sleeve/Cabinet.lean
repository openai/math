module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.API
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Prototype
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom.Tight
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-! # Redemption from prototype budgets for resolution steps -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open CategoryTheory Filter

section
variable {C D : TriCat.{0}} {Q : Price C} {P : Price D}
  {m : Mesh} {N : ℕ → C}

/-- The calibration extends to bounded charges after a narrow realization.
Add enough real part to make the charge nonnegative on the narrow band. -/
lemma SingleRate.rate (c : SingleRate Q)
    {y : D → ℝ} (f : IsCharge y) (b : MassBounded P y)
    {L : C ⥤ D} (e : TriCat.Exact L) {d} (l : SendsNarrow Q P L d) (hd : d ≤ 1 / 4) :
    ∃ r : ℝ, ∀ v, Q.Icc 0 0 v → y (L.obj v) = r * Q.mass v := by
  obtain ⟨M, b⟩ := b
  let z v := |M| * (4 * turnIm (-1 / 2) (P.Z (L.obj v)))
  have hz : IsCharge z := by
    intro _ _ _ t
    unfold z
    rw [P.add (t.map e), turnIm_add, mul_add, mul_add]
  have a v (h : Q.Icc 0 0 v) : |y (L.obj v)| ≤ z v := by
    refine (b _).trans (mul_le_mul (le_abs_self _) ?_ (P.mass_nonneg _) (abs_nonneg _))
    linarith only [P.margin_mass_le (p := -1 / 2) (δ := 1 / 4) (by norm_num) (by norm_num)
      ((l h).widen (by linarith) (by linarith))]
  obtain ⟨r, g⟩ := c z hz (fun v h => (abs_nonneg _).trans (a v h))
  have hz' : IsCharge fun v => z v - y (L.obj v) := by
    intro _ _ _ t
    dsimp only
    rw [hz t, f (t.map e)]
    abel
  obtain ⟨s, g'⟩ := c _ hz'
    (fun v h => sub_nonneg.mpr ((le_abs_self _).trans (a v h)))
  exact ⟨r - s, fun v h => by linarith only [g v h, g' v h]⟩

lemma Prototype.silent (p : Prototype m Q N)
    {y : D → ℝ} (f : IsCharge y) (b : MassBounded P y)
    {L : C ⥤ D} (e : TriCat.Exact L) {δ} (l : SendsNarrow Q P L δ) (hd : δ ≤ 1 / 4)
    (read : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in m.along, |y (L.obj (N j))| ≤ ε * (m.d j : ℝ))
    {v} (h : Q.Icc 0 0 v) :
    y (L.obj v) = 0 := by
  obtain ⟨r, u⟩ := p.calibrate.rate f b e l hd
  rw [u v h]
  suffices r = 0 by simp [this]
  by_contra nz
  obtain ⟨B, pos, rate⟩ := p.rate
  have := m.neBot
  have a : 0 < |r| * B := by positivity
  obtain ⟨j, c, w⟩ := (rate.and (read _ (half_pos a))).exists
  have d := (m.d j).2
  rw [u _ (p.pure j), c, abs_mul, abs_of_pos (mul_pos pos d), ← mul_assoc] at w
  exact (half_lt_self a).not_ge ((mul_le_mul_iff_left₀ d).mp w)

lemma Wraps.mass {u v : C} (h : Wraps Q u v) (s : Q.Icc 0 0 u) :
    Q.mass v ≤ Q.mass u := by
  obtain ⟨a, q, t⟩ := h.quotient
  have e := congrArg Complex.re (Q.add t)
  rw [Q.pure_Z s, Q.pure_Z q, Q.pure_Z h.pure] at e
  simp at e
  linarith only [e, Q.mass_nonneg a]

/-- Regain period control using two copies of the prototype.
The wrapped cell is the image of an endomorphism; this is the
cone-and-cut control of an image with both endpoints tight. -/
lemma Wraps.tight {T : Loom P} {L : C ⥤ D} (e : TriCat.Exact L)
    (l : SendsNarrow Q P L (1 / 128)) {u v} (h : Wraps Q u v)
    {d k} (g : T.Tight d k (L.obj u)) :
    T.Tight d (3 * k + 3) (L.obj v) := by
  obtain ⟨a, pa, qa⟩ := h.quotient
  obtain ⟨b, pb, qb⟩ := h.subobject
  have i := qb.map e
  obtain ⟨x, s⟩ := D.exists_susp (L.obj a)
  obtain ⟨z, r, t⟩ := ((qa.map e).rot s).assoc i
  have c : P.IsCut (1 / 2) x z (L.obj b) :=
    ⟨P.high_shift (p := -1 / 2) s ((l pa).1 (by norm_num)) (by norm_num),
      P.low_mono (l pb).2 (by norm_num), t⟩
  exact (g.fst ((g.thd g r).cut c).2 i).mono (by omega)

end
namespace Step

variable {p : Plan} {n : ℕ} {A Z B : Shelf}

structure Backing (s : Step p n A Z B) (N : ℕ → Z.X.Coef) : Prop where
  proto : Prototype p.mesh Z.X.Q N
  narrow : SendsNarrow Z.X.Q B.P s.L (1 / 128)
  exact : TriCat.Exact s.L
  fits {j M} : s.accepts j M → Wraps Z.X.Q (N j) M

namespace Backing

variable {s : Step p n A Z B} {N : ℕ → Z.X.Coef} (h : s.Backing N)
include h

lemma mass : ∃ D : ℝ, ∀ᶠ j in p.mesh.along, ∀ M, s.accepts j M →
    Z.X.Q.mass M ≤ D * (p.mesh.d j : ℝ) := by
  obtain ⟨b, _, g⟩ := h.proto.rate
  exact ⟨b, g.mono (fun j q _ x => ((h.fits x).mass (h.proto.pure j)).trans q.le)⟩

lemma tight (a : ∃ l, ∀ᶠ j in p.mesh.along,
    B.loom.Tight (p.mesh.d j) l (s.L.obj (N j))) :
    ∃ l, ∀ᶠ j in p.mesh.along, ∀ M, s.accepts j M →
      B.loom.Tight (p.mesh.d j) l (s.L.obj M) := by
  obtain ⟨_, b⟩ := a
  exact ⟨_, b.mono (fun _ q _ x => (h.fits x).tight h.exact h.narrow q)⟩

lemma low (j M) (x : s.accepts j M) : B.P.Low (3 / 5) (s.L.obj M) :=
  B.P.low_mono (h.narrow (h.fits x).pure).2 (by norm_num)

lemma quiet
    (a : MassBounded B.P B.y ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in p.mesh.along,
      |B.y (s.L.obj (N j))| ≤ ε * (p.mesh.d j : ℝ)) :
    s.Quiet := by
  intro j M x
  exact h.proto.silent B.charge a.1 h.exact h.narrow (by norm_num) a.2 (h.fits x).pure
