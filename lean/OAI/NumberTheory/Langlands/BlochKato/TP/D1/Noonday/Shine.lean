module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Coffee
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Aglow
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Seated
public import OAI.NumberTheory.Langlands.BlochKato.TP.Orchestra
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday.Assemble
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday.Wire
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday.Cake
import OAI.NumberTheory.Langlands.BlochKato.TP.Leg
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ChordMerit
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Reprice
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Braid
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Crew.RaiseLace

/-!
# Noon from the seated Tate day

Derive the cap ascent/return laws and apply positive-cutoff assembly.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday

open Local Studio Function ENV
open scoped DC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K]
  [SecondCountableTopology K] [HasContact K]
  {p : ℕ} [Fact p.Prime]

section
variable {q : Floor K} {E : Point} {X : Warp E.R (Paint K)}

local notation "time" x:arg => timer p (tack K x)

private lemma leg_inj {x y : ℕ} (g : Gleam p X (tack K)) (clad : Clad p q 0 X)
    (f : Flint K) (ne : x ≠ y) (m d) {c b : ℝ} (le : c ≤ b) :
    Injective (action g (Fabric.capGuard_one (X.F m) (time x) {f.mark x y}) d (leg p c b)).f := by
  have reg : ∀ t : ℝ, 0 ≤ t →
      (X.F m).RadReg (time x) (panes [] {f.mark x y} t) :=
    fun _ _ => radial p (clad.woven m) (tree ne f.sash.nonneg f.sash.compact) x
  refine ((g.clock m).speed x).red_injective reg _ (fast_leg p le).ne
    (clad.flat.cap_kills (RingHom.id _))

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma guard {x y : ℕ} {F : Fabric E.R (Paint K)} (ch : F.Chord) (f : Flint K)
    (ne : x ≠ y) :
    F.CapGuard (time y) [time x] {f.mark x y} := by
  intro t ht
  obtain ⟨u, hu, cov⟩ := ch.coTimerP p ne f.sash.nonneg f.sash.compact t ht
  exact ⟨u, hu, Fabric.Covers.singleton cov⟩

open Real (exp)

variable {L : Shader p Unit} {T : ENV.Staff X Unit} {O : Coat L T}
  {k : ℝ} {s : Finset (Place ℚ)}

private lemma flip_price (day : Dawn (today p T) q k)
    (cost : 0 ≤ O.c) (n : L.n = 0)
    (f : Flint K) {x y : ℕ} (ne : x ≠ y)
    (ch : ∀ t : ℝ, 0 ≤ t → ∀ m, ((T.patch y t 0).F m).Chord)
    (c : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ u : Pin,
      O.Price s y x f.e.flip t 0 c 0 (-f.h) (-f.l) (exp f.h * f.b)
        (tack K x u) := by
  obtain ⟨t, ht⟩ := exists_gt (max (c / exp (-f.h)) (exp f.h * f.b))
  obtain ⟨ht, bt⟩ := max_lt_iff.mp ht
  have pos := mul_pos (Real.exp_pos f.h) f.pos
  have nn := (pos.trans bt).le
  refine ⟨t, nn, Pixel.stamp s (Fabric.transferFee s O.c * (exp (-f.l) * (exp f.h * f.b))),
    ne.symm, f.sash.flip, pos, Or.inr (Or.inl ⟨n, bt,
    (div_lt_iff₀' (Real.exp_pos _)).mp ht⟩), Oars.right, fun m => ?_⟩
  exact (ch t nn m).grantsStampY ((day.bulb y nn).woven m).toLoom ne.symm f.sash.flip s cost le_rfl

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma both (x : ℕ) {d₁ d : Paint K} {v : Pin}
    (pay : d₁ + tack K x v = d) (u : Pin) :
    ∃ (P : Pin) (d₂ : Paint K), d₂ ≤ d ∧ d ≤ d₂ + tack K x P ∧ d₂ + tack K x u ≤ d₁ := by
  let P := (u + v) ⊔ 0
  have nn : 0 ≤ P := le_sup_right
  refine ⟨P, d - tack K x P, sub_le_self _ (by simpa using (tack K x).monotone' nn),
    (sub_add_cancel ..).ge, ?_⟩
  apply le_of_add_le_add_right (a := tack K x v)
  rw [pay, add_assoc, ← map_add]
  exact (add_le_add_right ((tack K x).monotone' le_sup_left) _).trans (sub_add_cancel ..).le

variable {g : Gleam p X (tack K)}
  (day : Coffee O q s k)
  (seat : O.Seated (Shader.square ℚ p 1) s g)
  (o : Orchestra X (Shader.square ℚ p 1) s)
  (formula : ∀ {a b : ℝ}, a ≤ b → L.rise a 0 b 0 = leg p a b • 1)

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]
variable {m x : ℕ} {N : List (ℝ →+o Paint K)} {J : Set (Paint K)}
include seat

include formula in
private lemma up {a c : ℝ} (h : a ≤ c) (qx : (X.F m).CapGuard (time x) N J) (d) :
    LegCut g O a c qx d := by
  intro v
  have H := seat.raise_cap x (shift_plus h) m qx d v
  rw [formula h, glide_smul, glide_one] at H
  exact congrFun H ()

private lemma lit (qx : (X.F m).CapGuard (time x) N J) (d) :
    Gleaming g O qx d := by
  refine ⟨L.steep (Shader.square ℚ p 1) 0 m () (), fun v => ?_⟩
  rw [lamp_eq]
  have H := congrFun (seat.light_cap x m qx d
    ((((X.F m).powSpokes Unit).capInl N J d ()).f v)) ()
  simp only [glide, DC.matVec, Fintype.sum_unique, Matrix.map_apply] at H
  refine H.trans ?_
  have h : (((X.F m).powSpokes Unit).capCol N J d
      ((((X.F m).powSpokes Unit).capInl N J d ()).f v)) default = v :=
    (((X.F m).powSpokes Unit).capPr_inl N J d () () v).trans (ite_eq_left rfl)
  rw [h]

private lemma crosses {y z : ℕ} {e : Seam K} {c t l h b : ℝ} {r d₁ d : Paint K}
    (price : O.Price s x y e c 0 t 0 l h b r) (pay : d₁ + r ≤ d)
    (qy : (X.F m).CapGuard (time y) [time x] {seam x y e})
    (qz : (X.F m).CapGuard (time z) [time x] {seam x y e}) (hz : z = x ∨ z = y) :
    PassLaw g O c t pay qy qz := by
  intro u v w hw
  have H := seat.commute price pay m (Set.Subset.refl _) (Or.inl rfl)
    (Fabric.capGuard_one _ _ _) qy hz qz u (z := w) (z' := v) (by funext ⟨⟩; exact hw)
  rw [Fabric.Op.cut, Fabric.Op.restrict_refl] at H
  exact congrFun H ()

end

include day seat o formula

private lemma laws : Laws g O s k where
  ascent f x y ne a c a0 ac m d := by
    have reg (b : ℝ) (hb : 0 ≤ b) :
        ((T.patch x b 0).F m).RadReg (time x) {f.mark x y} :=
      radial p ((day.bulb x hb).woven m) (tree ne f.sash.nonneg f.sash.compact) x
    exact ascent_of_lace g O ((seat.ok ..).good m) ((seat.ok ..).good m)
      (day.crew.raise_lace x (shift_plus ac.le) m (reg _ a0.le) (reg _ (a0.trans ac).le) d)
      (up seat formula ac.le _ _)
  ticket f x y ne c ok d₁ d pay := by
    obtain ⟨t, ht, u, fee⟩ := flip_price (s := s) day.toDawn seat.pos.le day.budget.neg f ne
      (fun _ hn => day.silk y hn) c
    obtain ⟨b, hb⟩ := exists_gt (max c (t / exp f.l))
    obtain ⟨hb, lt⟩ := max_lt_iff.mp hb
    have more := day.budget.price s f ne ht (ok.trans hb)
      ((div_lt_iff₀' (Real.exp_pos _)).mp lt) le_rfl
    have go := day.budget.price s f ne le_rfl ok
      (mul_pos (Real.exp_pos _) (f.pos.trans ok)) le_rfl
    obtain ⟨P, d₂, le, paid, budget⟩ := both x pay u
    refine ⟨P, t, ht, d₂, le, paid, fun m => ?_⟩
    have qy := guard (p := p) (day.chord m) f ne
    have patch := guard (p := p) (day.silk y le_rfl m) f ne
    exact return_of_matches g O pay.le le budget _
      (day.crew.reverse' o more fee (shift_plus hb.le) m)
      (day.crew.move_raise o go more (shift_plus hb.le) (shift_plus ht) m)
      ((seat.ok ..).good m) ((seat.ok ..).good m) qy patch (lit seat _ _)
      (lamp_surj (bun day.crew y _ m).2 _)
      (crosses seat go pay.le qy _ (Or.inl rfl))
      (crosses seat more pay.le qy qy (Or.inr rfl))
      (up seat formula hb.le _ _) (up seat formula ht _ _)
      (leg_inj g day.base f ne m d hb.le)

end

variable {Z : Stage K}
  {L : Shader p Unit}
  {T : ENV.Staff (Z.spools.warp p) Unit}
  {g : Gleam p (Z.spools.warp p) (tack K)}
  {O : Coat L T} {s : Finset (Place ℚ)} {k : ℝ}

public theorem noon
    (day : Coffee O ⟨Z.P, Z.b⟩ s k)
    (seat : O.Seated (Shader.square ℚ p 1) s g)
    (o : Orchestra (Z.spools.warp p) (Shader.square ℚ p 1) s)
    (formula : ∀ {a b : ℝ}, a ≤ b → L.rise a 0 b 0 = leg p a b • 1)
    (plateau : Aglow.Plateau Z g) :
    Noon ⟨p, Z.spools.warp p, T⟩ ⟨Z.P, Z.b⟩ s k := by
  exact assemble day.toDawn day.budget.prime plateau (laws day seat o formula)

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday
