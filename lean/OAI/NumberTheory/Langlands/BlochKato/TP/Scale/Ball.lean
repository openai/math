module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Params

/-!
# Abstract scale algebra

`Ball`: a system of nonarchimedean "balls", meaningful for radii r ≥ 1 (modulo factors
quasipolynomial in N), with good behavior of the operation of dividing by d, for d a
denominator.

`Window`: the R-module X of interest is identified with one macroscopic window of scale:
the quotient between the `topCut` ball and the smallest ball. Though this quotient is
fixed, our representative calculus permits "shifted representatives" too: for any
denominator d, X is equally the quotient between the balls at `d * topCut` and `d`, with
multiplication by d connecting representatives.

`Ball.Map`: a bound on an operator, along with commutation. For denominator d, such
an operator of bound d induces, by division by d, a linear map between windows.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

/-- System of scale submodules (we only use radii `≥ 1`). -/
structure Ball (R V : Type) [Ring R] [AddCommGroup V] [Module R V] where
  hz : HZ →+* Module.End R V
  b : HR → Submodule R V
  small {r s c : HR} {a : HZ} {v : V} (hr : 1 ≤ r) (hs : 1 ≤ s) (hc : QP c)
    (h : |a.intReal| * r ≤ c * s) : v ∈ b r → hz a v ∈ b s
  reflect {d : HZ} (hd : Den d) {r : HR} (hr : 1 ≤ r) {v : V} :
    hz d v ∈ b (d.intReal * r) → v ∈ b r
  cover {d : HZ} (hd : Den d) (v : V) : ∃ w : V, v - hz d w ∈ b d.intReal

variable {R : Type} [Ring R]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {V' : Type} [AddCommGroup V'] [Module R V']

/-- The estimate giving a map on X. -/
structure Ball.Map (B : Ball R V) (B' : Ball R V') (d : HZ) (f : V →ₗ[R] V') : Prop where
  den : Den d
  bound {r : HR} (hr : 1 ≤ r) {v : V} (hv : v ∈ B.b r) : f v ∈ B'.b (d.intReal * r)
  comm (a : HZ) (v : V) : f (B.hz a v) = B'.hz a (f v)

/-- Window realization. -/
structure Window (B : Ball R V) (X : Type) [AddCommGroup X] [Module R X] where
  π : B.b topCut →ₗ[R] X
  surj : Function.Surjective π
  eq_zero (v : B.b topCut) : π v = 0 ↔ (v : V) ∈ B.b 1

variable {X : Type} [AddCommGroup X] [Module R X]
variable {X' : Type} [AddCommGroup X'] [Module R X']
variable {B : Ball R V} {B' : Ball R V'}

/-- `v` represents `x` with denominator `d`. -/
def Window.Rep (W : Window B X) (d : HZ) (v : V) (x : X) : Prop :=
  ∃ y, W.π y = x ∧ v - B.hz d y ∈ B.b d.intReal

variable {d e : HZ} {W : Window B X}

lemma intReal_mul (a b : HZ) : (a*b).intReal = a.intReal * b.intReal := by
  ultra; simp

lemma intReal_one : (1 : HZ).intReal = 1 := by ultra; simp

lemma Den.raise (hd : Den d) {r : HR} (hr : 1 ≤ r) : 1 ≤ d.intReal * r := one_le_mul_of_one_le_of_one_le hd.one_le hr

namespace Ball

lemma mono (B : Ball R V) {r s : HR} (hr : 1 ≤ r) (h : r ≤ s) : B.b r ≤ B.b s := by
  intro v hv
  simpa using B.small (a := 1) hr (hr.trans h) qp_one (by simpa [intReal_one]) hv

lemma hz_mem_iff (B : Ball R V) (hd : Den d) {r : HR} (hr : 1 ≤ r) {v : V} :
    B.hz d v ∈ B.b (d.intReal * r) ↔ v ∈ B.b r := by
  refine ⟨B.reflect hd hr, B.small hr (hd.raise hr) qp_one ?_⟩
  rw [one_mul, abs_of_nonneg (zero_le_one.trans hd.one_le)]

lemma hz_min_iff (B : Ball R V) (hd : Den d) {v : V} :
    B.hz d v ∈ B.b d.intReal ↔ v ∈ B.b 1 := by
  simpa using B.hz_mem_iff hd le_rfl (v := v)

lemma shifted_le (B : Ball R V) (hd : Den d) : B.b d.intReal ≤ B.b (d.intReal * topCut) :=
  B.mono hd.one_le (le_mul_of_one_le_right (zero_le_one.trans hd.one_le) topCut_ge)

end Ball

namespace Window

lemma rep_π (W : Window B X) (d : HZ) (v : B.b topCut) :
    W.Rep d (B.hz d v) (W.π v) := ⟨v, rfl, by simp⟩

lemma rep_one (W : Window B X) (v : B.b topCut) :
    W.Rep 1 v (W.π v) := by simpa using W.rep_π 1 v

lemma exists_rep (W : Window B X) (d : HZ) (x : X) : ∃ v, W.Rep d v x := by
  obtain ⟨v, rfl⟩ := W.surj x
  exact ⟨_, W.rep_π d v⟩

variable {v w : V} {x y : X}

lemma Rep.mem (h : W.Rep d v x) (hd : Den d) : v ∈ B.b (d.intReal * topCut) := by
  obtain ⟨y, -, h⟩ := h
  simpa using Submodule.add_mem _ (B.shifted_le hd h) ((B.hz_mem_iff hd topCut_ge).2 y.property)

lemma rep_of_mem (W : Window B X) (hd : Den d) (h : v ∈ B.b (d.intReal * topCut)) :
    ∃ x, W.Rep d v x := by
  obtain ⟨y, hy⟩ := B.cover hd v
  have hx : y ∈ B.b topCut := (B.hz_mem_iff hd topCut_ge).1 (by
    simpa using Submodule.sub_mem _ h (B.shifted_le hd hy))
  exact ⟨W.π ⟨y, hx⟩, ⟨y, hx⟩, rfl, hy⟩

lemma Rep.sub (h : W.Rep d v x) (h' : W.Rep d w y) : W.Rep d (v - w) (x - y) := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb⟩ := h'
  refine ⟨a - b, W.π.map_sub _ _, ?_⟩
  rw [Submodule.coe_sub, map_sub, sub_sub_sub_comm]
  exact Submodule.sub_mem _ ha hb

lemma Rep.smul (c : R) (h : W.Rep d v x) : W.Rep d (c • v) (c • x) := by
  obtain ⟨a, rfl, ha⟩ := h
  refine ⟨c • a, W.π.map_smul _ _, ?_⟩
  simpa [smul_sub] using Submodule.smul_mem _ c ha

lemma rep_zero (W : Window B X) (d : HZ) : W.Rep d 0 0 := by simpa using W.rep_π d 0

lemma Rep.add (h : W.Rep d v x) (h' : W.Rep d w y) : W.Rep d (v + w) (x + y) := by
  simpa using h.sub ((W.rep_zero _).sub h')

lemma Rep.zero_iff (h : W.Rep d v x) (hd : Den d) : x = 0 ↔ v ∈ B.b d.intReal := by
  obtain ⟨y, rfl, hy⟩ := h
  rw [W.eq_zero, ← B.hz_min_iff hd]
  exact ⟨fun h => by simpa using Submodule.add_mem _ hy h,
    fun h => by simpa using Submodule.sub_mem _ h hy⟩

lemma Rep.eq_iff (h : W.Rep d v x) (h' : W.Rep d w y) (hd : Den d) :
    x = y ↔ v - w ∈ B.b d.intReal := by
  rw [← (h.sub h').zero_iff hd, sub_eq_zero]

lemma Rep.unique (h : W.Rep d v x) (h' : W.Rep d v y) (hd : Den d) : x = y :=
  (h.eq_iff h' hd).2 (by simp)

lemma Rep.change (h : W.Rep d v x) (hw : w - v ∈ B.b d.intReal) : W.Rep d w x := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, by simpa using Submodule.add_mem _ hw h⟩

lemma Rep.mul_left (h : W.Rep d v x) (he : Den e) (hd : Den d) :
    W.Rep (e * d) (B.hz e v) x := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, ?_⟩
  rw [map_mul, Module.End.mul_apply, ← map_sub, intReal_mul]
  exact (B.hz_mem_iff he hd.one_le).2 h

end Window

namespace Ball.Map

variable {f : V →ₗ[R] V'} (h : B.Map B' d f) (W : Window B X) (W' : Window B' X')

include h in
lemma bound_min {v : V} (hv : v ∈ B.b 1) : f v ∈ B'.b d.intReal := by
  simpa using h.bound le_rfl hv

include h in
lemma induces : ∃ g : X →ₗ[R] X', ∀ (e : HZ), Den e → ∀ {v x}, W.Rep e v x →
    W'.Rep (d * e) (f v) (g x) := by
  have make (x : X) : ∃ y : X', ∀ (e : HZ), Den e → ∀ v, W.Rep e v x →
      W'.Rep (d * e) (f v) y := by
    obtain ⟨a, rfl⟩ := W.surj x
    obtain ⟨y, hy⟩ := W'.rep_of_mem h.den (h.bound topCut_ge a.property)
    refine ⟨y, fun e he v hv => ?_⟩
    have hve := (hv.eq_iff (W.rep_π _ a) he).mp rfl
    have hye := hy.mul_left he h.den
    rw [mul_comm e, ← h.comm] at hye
    refine hye.change ?_
    rw [← map_sub, intReal_mul]
    exact h.bound he.one_le hve
  choose g hg using make
  have hg' {x : X} {v : V} (hv : W.Rep 1 v x) : W'.Rep d (f v) (g x) := by
    simpa using hg x 1 Den.one v hv
  refine ⟨⟨⟨g, ?_⟩, ?_⟩, fun e he v x => hg x e he v⟩
  · intro x y
    obtain ⟨v, hv⟩ := W.exists_rep 1 x
    obtain ⟨w, hw⟩ := W.exists_rep 1 y
    have ha := hg' (hv.add hw)
    rw [map_add] at ha
    exact ha.unique ((hg' hv).add (hg' hw)) h.den
  · intro c x
    obtain ⟨v, hv⟩ := W.exists_rep 1 x
    have ha := hg' (hv.smul c)
    rw [map_smul] at ha
    exact ha.unique ((hg' hv).smul c) h.den

/-- Map on windows, divided by the denominator. -/
def scaled (h : B.Map B' d f) (W : Window B X) (W' : Window B' X') : X →ₗ[R] X' :=
  (h.induces W W').choose

variable {W}

lemma scaled_rep (he : Den e) {v : V} {x : X} (hv : W.Rep e v x) :
    W'.Rep (d * e) (f v) (h.scaled W W' x) :=
  (h.induces W W').choose_spec e he hv

lemma scaled_one {v : V} {x : X} (hv : W.Rep 1 v x) :
    W'.Rep d (f v) (h.scaled W W' x) := by
  simpa using h.scaled_rep W' Den.one hv

variable (W)

lemma scaled_π (v : B.b topCut) :
    W'.Rep d (f v) (h.scaled W W' (W.π v)) :=
  h.scaled_one W' (W.rep_one v)

end Ball.Map

namespace Ball

abbrev Quotient (B : Ball R V) := B.b topCut ⧸ (B.b 1).comap (B.b topCut).subtype

def quotientWindow (B : Ball R V) : Window B B.Quotient where
  π := Submodule.mkQ _
  surj := Submodule.mkQ_surjective _
  eq_zero _ := Submodule.Quotient.mk_eq_zero _

end Ball

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
