module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Archive
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fee.Stamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fort
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Ward
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Sound.Rest

/-!
# P-side roll: row availability and transport
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Scale Filter CX Fabric

section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type} {S : Stage K} {p : ℕ} [Fact p.Prime]
    {D : Finset (Place ℚ)}
variable {J : Type} [Fintype J] [DecidableEq J] {ρ : AbsGal ℚ → Matrix J J ℤ_[p]}
variable {x y : ℕ} {E : HS I K} {e : RowSeq I (Seam K)}
    {r : HD I K} {r' : RowSeq I (Paint K)}

private lemma late (a : ℝ) : ∀ᶠ n : ℕ in uf.f, a ≤ (n : ℝ) :=
  ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left uf_le).eventually (eventually_ge_atTop a)

private lemma lateSq (p : ℕ) [Fact p.Prime] (C : ℝ) :
    ∀ᶠ n in uf.f, C*((height p n : ℝ)+1) ≤ (n:ℝ)^2 := by
  filter_upwards [late 2, late (2*C)] with n h h'
  have h₁ : (height p n : ℝ) ≤ n + 1 := by
    exact_mod_cast height_le (Fact.out : p.Prime).one_lt n
  calc
    _ ≤ (n:ℝ)/2 * (2*n) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

private lemma envelope (hs : Safe p D) (C : ℝ) (h : Eastward D x E r)
    (he : Draw E e) (hr : Draw r r') :
    ∀ᶠ n in uf.f, ∀ i, ∃ l h b g,
      (e n i).Sash l h b ∧ r' n i = tack K x g ∧ Fee p (height p n) D C (e n i) b g := by
  obtain ⟨c,u,b,d,hd,hpay,rfl⟩ := h
  filter_upwards [hd, lateSq p C, (he.eq (draw E)).mp rfl,
    (((HB.draw_natScale.pow 2).mul (draw b)).le (draw d)).mp hpay,
    (hr.eq (((draw d).stamp D).mark x)).mp rfl] with n hd hn he hp hr i
  rw [he i]
  refine ⟨_, _, _, Pixel.stamp D (reps d n i), hd i, hr i, Fee.stamp hs ?_ ?_⟩
  · exact (mul_nonneg (sq_nonneg _) (hd i).thick).trans (hp i)
  · rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hn (hd i).thick).trans (hp i)

variable (S ρ)

open Classical in
/-- Canonical row: tinted when possible, zero otherwise. -/
@[no_expose] def daub (n : ℕ) (U : Coef) (x y : ℕ) (e : Seam K) (d : Paint K) :
    Matrix J J ((S.F U).Op (S.F U) {seam x y e} d) :=
  if h : ∃ f, Tinted (height p n) ρ
    (f : Matrix J J ((S.F U).Op (S.F U) {seam x y e} d)) then h.choose else 0

def brush (n : ℕ) (x y : ℕ) (e : Seam K) (d : Paint K) :
    Matrix J J ((pairCell S p n).Op (pairCell S p n) {seam x y e} d) :=
  daub S ρ n _ x y e d

variable {S ρ}

omit [Fintype J] [DecidableEq J] in
private lemma daub_ok {n U} {e : Seam K} {d : Paint K}
    (h : ∃ f, Tinted (height p n) ρ
      (f : Matrix J J ((S.F U).Op (S.F U) {seam x y e} d))) :
    Tinted (height p n) ρ (daub S ρ n U x y e d) := by
  rw [daub, dite_eq_left h]; exact h.choose_spec

/-- Our hypothesis for A2 laws (one rep). -/
structure Gird (S : Stage K) (ρ : AbsGal ℚ → Matrix J J ℤ_[p])
    (D : Finset (Place ℚ)) : Prop where
  fort : Fort S
  safe : Safe p D
  sound : Sound ρ D
  duty : ∃ C, sound.Duty C

lemma gird [LocalContactSum] (hf : Fort S) (hs : Safe p D) (h : Sound ρ D) :
    Gird S ρ D := ⟨hf, hs, h, (h.duty hs).exists⟩

/-- Authorization gives availability, since the required tariff O(height × m)
stays under height × scale². -/
lemma Gird.envoy (hw : Gird S ρ D) (h : Envoy D x y E r) (he : Draw E e) (hr : Draw r r') :
    ∀ᶠ n in uf.f, ∀ i, Neat (e n i) ∧
      Tinted (height p n) ρ (brush S ρ n x y (e n i) (r' n i)) := by
  obtain ⟨C, hd⟩ := hw.duty
  rcases h with ⟨hne, h|h⟩
  · filter_upwards [envelope hw.safe C h he hr] with n hn i
    obtain ⟨l, u, b, g, hs, hg, hf⟩ := hn i
    rw [hg]
    exact ⟨neat hs, daub_ok (ward hd (hw.fort.prism _) (clips_digits S p _ Bool) hne hs hf)⟩
  · filter_upwards [envelope hw.safe C h he.turn hr] with n hn i
    obtain ⟨l, u, b, g, hs, hg, hf⟩ := hn i
    change (e n i).flip.Sash _ _ _ at hs
    rw [hg]
    exact ⟨by simpa using (neat hs).flip,
      daub_ok (ward_right hd (hw.fort.prism _) (clips_digits S p _ Bool) hne hs hf)⟩

lemma Gird.deliver (hw : Gird S ρ D) (hne : x ≠ y) {e : Seam K} (he : Postcard e) :
    ∀ᶠ n in uf.f,
      Tinted (height p n) ρ (brush S ρ n x y e (dime K D x n)) ∧
      Tinted (height p n) ρ (daub S ρ n (digit p (height p n)) x y e (dime K D x n)) := by
  obtain ⟨C, hd⟩ := hw.duty
  obtain ⟨l, b, hs⟩ := he
  filter_upwards [late 1, lateSq p (C*b)] with n hn he
  have hf : Fee p (height p n) D C e b (Pixel.stamp D ((n:ℝ)^4)) :=
    Fee.stamp hw.safe (by positivity) (he.trans (pow_le_pow_right₀ hn (by decide)))
  exact ⟨daub_ok (ward hd (hw.fort.prism _) (clips_digits S p _ Bool) hne hs hf),
    daub_ok (ward hd (hw.fort.prism _) (clips_digit S p _) hne hs hf)⟩

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type} {S : Stage K} {p : ℕ} [Fact p.Prime]
    (T : Zoom S.E) {D : Finset (Place ℚ)}
variable {J : Type} {ρ : AbsGal ℚ → Matrix J J ℤ_[p]}
variable {x y : ℕ} {E : HS I K} {e : RowSeq I (Seam K)}
    {r : HD I K} {r' : RowSeq I (Paint K)}

abbrev Hull (I : ℕ → Type) (p : ℕ) [Fact p.Prime] := T.fleet (vaults S p I)

lemma cart_edge (x y : ℕ) (hE : 0 ≤ E) (he : Draw E e) :
    Cart {seam x y E} (fun n i => {seam x y (e n i)}) :=
  .singleton (he.seam x y) (seam_nonneg hE)

variable (ρ)

open Classical in
/-- Move using canonical rows on any nonnegative seam (junk off authorization). -/
@[no_expose] def fly : Roll (Hull T I p) J where
  move x y E r :=
    if h : 0 ≤ E then Matrix.of fun j k =>
      T.writeOp _ _ (cart_edge x y h (draw E)) (draw r)
        (fun n i => brush S ρ n x y (reps E n i) (reps r n i) j k)
    else 0

/-- Redraw slot then fee: arbitrary reps; no repeated choice of the tint. -/
lemma fly_inks (x y : ℕ) (hE : 0 ≤ E) (he : Draw E e) (hr : Draw r r') (j k) :
    T.InksOp (vaults S p I) (vaults S p I) (cart_edge x y hE he) hr
      ((fly T ρ).move x y E r j k)
      (fun n i => brush S ρ n x y (e n i) (r' n i) j k) := by
  let f := (fly T ρ).move x y E r j k
  have h₀ : T.InksOp (vaults S p I) (vaults S p I)
      (cart_edge x y hE (draw E)) (draw r) f
      (fun n i => brush S ρ n x y (reps E n i) (reps r n i) j k) := by
    simp only [f, fly, dite_eq_left hE, Matrix.of_apply]
    exact T.inks_writeOp _ _ _ _ _
  have h₁ : T.InksOp (vaults S p I) (vaults S p I)
      (cart_edge x y hE he) (draw r) f
      (fun n i => brush S ρ n x y (e n i) (reps r n i) j k) := by
    rw [← Op.restrict_refl f (.refl _ _)]
    apply h₀.restrict
    filter_upwards [he.eventually] with n h i
    rw [h i]
    exact ⟨.refl _ _, by rw [Op.restrict_refl]⟩
  refine h₁.pay hr le_rfl ?_
  filter_upwards [hr.eventually] with n h i
  rw [h i]
  exact ⟨le_rfl, rfl⟩

variable {ρ} [Fintype J] [DecidableEq J]

lemma Gird.archive (hw : Gird S ρ D) :
    Archive S T D ρ (fly (I := I) T ρ) := by
  intro x y hne e he
  have hr : Draw (charge D x : HD I K) (fun n _ => dime K D x n) :=
    ((HB.draw_natScale.pow 4).stamp D).mark x
  have hd := HS.draw_const (I := I) e
  have hn : 0 ≤ HS.const I e :=
    (draw_zero.le hd).mpr (.of_forall fun _ _ => he.nonneg)
  exact ⟨_,_,_,_,fly_inks T ρ x y hn hd hr, hw.deliver hne he⟩
