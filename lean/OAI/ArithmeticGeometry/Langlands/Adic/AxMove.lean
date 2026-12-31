module

public import OAI.ArithmeticGeometry.Langlands.Adic.AxTransport
public import OAI.ArithmeticGeometry.Langlands.Adic.GaussDepth
public import OAI.ArithmeticGeometry.Langlands.Adic.SmallField
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates

/-!
# Comparing a pair of actions

Towards Ax transport. A duo consists of two isometric tilt maps. Its
`Agree` means their actions agree to some depth on one FF element
(on the unit circle), and `Tracks` means agreement to depth 1 on
tilt elements whose sharps are defined over a given small field.

From `Tracks` we get agreement on Teichmüller lifts of elements
with a high sharp level in the field, by powering. We also give
calculations transferring agreements along a decomposition step, as
well as the abstract induction.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

open FF FF.B

variable [Theory] {p : ℕ} [Fact p.Prime] {I : Region}
local notation "B₀" => Bt p (Cp p) I
local notation "C♭" => Tilt p (Cp p)

/-- Two motions, simultaneously. -/
structure Duo (p : ℕ) [Fact p.Prime] where
  left : Tilt p (Cp p) →+* Tilt p (Cp p)
  left_iso (x) : ‖left x‖ = ‖x‖
  right : Tilt p (Cp p) →+* Tilt p (Cp p)
  right_iso (x) : ‖right x‖ = ‖x‖

namespace Duo

variable (P : Duo p)

def Tracks (M : IntermediateField ℚ_[p] (QpBar p)) : Prop :=
  ∀ a : C♭, ‖a‖ ≤ 1 → Defined M a.sharp → Deep p (P.left a - P.right a) 1

def L : B₀ →ₐ[ℚ_[p]] B₀ := B.map p I P.left (fun x => (P.left_iso x).le)
def R : B₀ →ₐ[ℚ_[p]] B₀ := B.map p I P.right (fun x => (P.right_iso x).le)

def Agree (x : B₀) (d : ℝ) : Prop := High 1 (P.L x - P.R x) d

variable {P} {x y : Bt p (Cp p) I} {d e : ℝ}

lemma Agree.mono (h : P.Agree x d) (hle : e ≤ d) : P.Agree x e := High.mono h hle

lemma agree_trivial (h1 : (1 : ℝ) ∈ I) (hx : High 1 x d) : P.Agree x d :=
  (hx.map h1 _ _).sub (hx.map h1 _ _)

lemma agree_p : P.Agree (p : B₀) d := by
  rw [Agree, map_natCast, map_natCast, sub_self]
  exact high_zero

lemma Agree.add (hx : P.Agree x d) (hy : P.Agree y d) : P.Agree (x + y) d := by
  rw [Agree, map_add, map_add, add_sub_add_comm]
  exact High.add hx hy

lemma Agree.sub (hx : P.Agree x d) (hy : P.Agree y d) : P.Agree (x - y) d := by
  rw [Agree, map_sub, map_sub, sub_sub_sub_comm]
  exact High.sub hx hy

lemma Agree.add_iff (hx : P.Agree x d) :
    P.Agree (y + x) d ↔ P.Agree y d :=
  ⟨fun h => by simpa using h.sub hx, (·.add hx)⟩

lemma Agree.mul_iff (h1 : (1 : ℝ) ∈ I) (hx : P.Agree x d)
    {a b : ℝ} (ha : Level 1 x a) (hb : High 1 y b)
    (hle : e ≤ d + b) :
    P.Agree (x * y) e ↔ P.Agree y (e - a) := by
  have hL : Level 1 (P.L x) a := by rw [Level, L, gauss_map P.left_iso h1]; exact ha
  have hR : High 1 (P.R y) b := hb.map h1 _ _
  have hh := (High.mul hx hR).mono hle
  rw [Agree, map_mul, map_mul, Agree, ← hL.high_mul_iff, mul_sub]
  rw [sub_mul] at hh
  exact ⟨fun h => h.trans hh.symm, fun h => h.trans hh⟩

private lemma agree_teich_base [Estimates] (h1 : (1 : ℝ) ∈ I)
    {a b : C♭} (hb : ‖b‖ ≤ 1) (h : Deep p (a - b) 1) :
    High 1 (teich p I a - teich p I b) 1 := by
  have h0 : ‖a - b‖ ≤ 1 := deep_zero_iff.mp (h.mono zero_le_one)
  have he := gauss_sub_teich_add_le (p := p) h1 b (a - b) (fun _ => hb) (fun _ => h0)
  rw [add_sub_cancel, ← sub_sub, Real.rpow_one, Real.rpow_one, ← pRad_one] at he
  have ht := high_teich h1 (fun _ => h0) h
  rw [one_mul] at ht
  simpa using High.add (x := (teich p I a - teich p I b) - teich p I (a - b))
    (he.trans (mul_le_of_le_one_right (pRad_nonneg ..) (max_le hb h0))) ht

variable {M : IntermediateField ℚ_[p] (QpBar p)}

lemma Tracks.agree_teich [Estimates] (h : P.Tracks M) (h1 : (1 : ℝ) ∈ I)
    {n : ℕ} {a : C♭} (ha : Early M n a) : P.Agree (teich p I a) n := by
  obtain ⟨b, hb, rfl, hd⟩ := ha
  rw [Agree, teich_pow _ (fun _ => hb), map_pow, map_pow, L, R,
    map_teich _ (fun _ => hb), map_teich _ (fun _ => hb)]
  have hR : ‖P.right b‖ ≤ 1 := (P.right_iso b).trans_le hb
  exact ((agree_teich_base h1 hR (h b hb hd)).pow_congr h1
    (high_teich_zero h1 hR) n).mono (le_add_of_nonneg_right zero_le_one)

def checkMotion (y : C♭ →+* C♭) (hy : ∀ a, ‖y a‖ = ‖a‖) (g : Gp p) : Duo p :=
  ⟨y, hy, Tilt.galois g, Tilt.norm_smul_galois g⟩

def checkFixed (g : Gp p) : Duo p :=
  ⟨Tilt.galois g, Tilt.norm_smul_galois g, RingHom.id _, fun _ => rfl⟩

omit [Theory] in
lemma tracks_motion {y : C♭ →+* C♭} {hy : ∀ a, ‖y a‖ = ‖a‖} {g D}
    (hc : SharpClose y g D) {m} (hM : Size M m) (hD : (m : ℝ) + 2 ≤ D) :
    (checkMotion y hy g).Tracks M :=
  fun _ ha hd => tilt_deep ((hy _).trans_le ha) ((Tilt.norm_smul_galois g _).trans_le ha)
    ((hc.defined ha hM hd).mono (by linarith))

omit [Theory] in
lemma tracks_fixed {g : Gp p} (hg : g ∈ M.fixingSubgroup) : (checkFixed g).Tracks M :=
  fun a ha hd => tilt_deep ((Tilt.norm_smul_galois g _).trans_le ha) ha
    (by
      change Deep p ((g • a).sharp - a.sharp) 1
      rw [Tilt.sharp_smul, hd.fixed hg, sub_self]
      exact deep_zero)

lemma fixed_iff {g : Gp p} : (checkFixed g).Agree x d ↔ High 1 (g • x - x) d := by
  have hR : (checkFixed g).R x = x := map_eq_id (fun _ => rfl) _
  rw [Agree, hR]
  rfl

end Duo

namespace Transport

structure Edges (I : Region) (δ : ℝ) : Prop where
  pos : 0 < δ
  lo : 1 - δ ∈ I
  hi : 1 + δ ∈ I

variable {δ : ℝ}
omit [Theory] in
lemma Edges.center (h : Edges I δ) : (1 : ℝ) ∈ I :=
  I.ordConnected.out h.lo h.hi ⟨by linarith [h.pos], by linarith [h.pos]⟩

omit [Theory] in
lemma Edges.lt (h : Edges I δ) : δ < 1 := sub_pos.mp (I.pos h.lo)

def bump (b : Bool) (t : ℝ) := if b then t else 0

/-- Normalize at the edges. At the lower edge alternate between a bound of zero
and the better bound of δ, enabling gain towards center precision at every
other iteration. -/
structure Bounds (δ : ℝ) (b : Bool) (x : B₀) : Prop where
  lo : High (1 - δ) x (bump b δ)
  hi : High (1 + δ) x 0

lemma Bounds.center {b x} (hx : Bounds δ b (x : B₀)) (h : Edges I δ) :
    High 1 x (bump b δ / 2) := by
  simpa using hx.lo.mirror hx.hi h.lo h.hi (z := 1) (by ring)

def Quiet (M : IntermediateField ℚ_[p] (QpBar p)) (x : B₀) (d : ℝ) : Prop :=
  ∀ i ∈ M.fixingSubgroup, High 1 (i • x - x) d

/-- One decomposition step, simultaneous in all duos tracking at the
enlarged field. We will apply both to the motion-Galois duo, to move
agreements back from z to x, and to Galois-identity duos, to move
invariance forward from x to z. -/
def Steps (p : ℕ) [Fact p.Prime] (δ ε : ℝ) (cost : ℕ) : Prop :=
  ∀ {I : Region}, Edges I δ →
  ∀ {n : ℕ}, 0 < n →
  ∀ {M : IntermediateField ℚ_[p] (QpBar p)} {m}, Size M m →
  ∀ {b} {x : Bt p (Cp p) I}, Bounds δ b x → Quiet M x (4 * n) →
    ∃ N z, M ≤ N ∧ Size N (m + cost * n) ∧ Bounds δ (!b) z ∧
      ∀ (P : Duo p), P.Tracks N → ∀ d : ℝ, d ≤ 4 * n - 2 →
        (P.Agree x d ↔ P.Agree (z : Bt p (Cp p) I) (d - bump b (2 * ε)))

open Duo

private lemma iterate {ε : ℝ} {cost : ℕ} (he' : 2 * ε ≤ δ)
    (s : Steps p δ ε cost) (h : Edges I δ)
    {D} {y : C♭ →+* C♭} (hy : ∀ a, ‖y a‖ = ‖a‖) {g} (hc : SharpClose y g D)
    (n : ℕ) {m : ℕ} (hn : m + (cost + 2 : ℝ) * n ^ 2 ≤ D)
    {M : IntermediateField ℚ_[p] (QpBar p)} (hM : Size M m)
    {b} {x : B₀} (hx : Bounds δ b x) (hi : Quiet M x (4 * n)) :
    (checkMotion y hy g).Agree x (ε * n + bump b ε) := by
  induction n generalizing m M b x with
  | zero =>
    apply agree_trivial h.center
    exact (hx.center h).mono (by cases b <;> simp [bump]; linarith)
  | succ n ih =>
    have he1 : ε ≤ 1 := by linarith [h.lt]
    obtain ⟨N, z, hle, hN, hz, r⟩ := s h n.succ_pos hM hx hi
    have hd : ((m + cost * n.succ : ℕ) : ℝ) + ((cost + 2 : ℝ) * n ^ 2 + 2) ≤ D := by
      push_cast at hn ⊢
      linarith only [hn, show (0:ℝ) ≤ (cost + 4 : ℝ) * n by positivity]
    have hzi : Quiet N z (4 * n) := by
      intro i hi'
      have h' := (r (checkFixed i) (tracks_fixed hi') _ le_rfl).mp
        (fixed_iff.mpr ((hi i (IntermediateField.fixingSubgroup_le hle hi')).mono
          (sub_le_self _ (by norm_num))))
      exact fixed_iff.mp (h'.mono (by rw [Nat.cast_succ]; cases b <;> simp [bump] <;> linarith))
    rw [r _ (tracks_motion hc hN (by linarith [show 0 ≤ (cost + 2 : ℝ) * n ^ 2 by positivity]))]
    · refine (ih ?_ hN hz hzi).mono ?_
      · linarith
      · rw [Nat.cast_succ]; cases b <;> simp [bump] <;> linarith
    · have hh : ε * n ≤ n := mul_le_of_le_one_left (by positivity) he1
      rw [Nat.cast_succ]
      cases b <;> simp [bump] <;> linarith

lemma of_steps
    (s : ∀ (p : ℕ) [Fact p.Prime], ∀ δ : ℝ, 0 < δ →
      ∃ ε cost, 0 < ε ∧ 2 * ε ≤ δ ∧ Steps p δ ε cost) :
    AxTransport where
  compare p _ δ hδ := by
    obtain ⟨ε, cost, he, he', st⟩ := s p δ hδ
    obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
    refine ⟨4 * q + (cost + 2) * q ^ 2, ?_⟩
    intro H m D hD y hy g hc M _ hM I hL hR x hxl hxr hquiet
    have hx : Bounds δ false x := ⟨high_zero_iff.mpr hxl, high_zero_iff.mpr hxr⟩
    change (checkMotion y hy g).Agree x H
    refine (iterate he' st ⟨hδ, hL, hR⟩ hy hc (q * H) ?_ ⟨inferInstance, hM⟩ hx ?_).mono ?_
    · push_cast at hD ⊢
      refine le_trans ?_ hD
      rw [mul_pow, ← mul_assoc]
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    · intro i hi
      refine High.mono (hquiet i hi) ?_
      push_cast
      rw [← mul_assoc]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · have : 1 ≤ (q : ℝ) * ε := ((div_lt_iff₀ he).mp hq).le
      simp only [bump, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_mul, ← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by rwa [mul_comm])

end Transport

end OAI.ArithmeticGeometry.Langlands.Adic
