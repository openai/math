module
public import OAI.NumberTheory.HeckeWeil.EN.IntegralAPI
import OAI.NumberTheory.HeckeWeil.EN.Tensor
import OAI.NumberTheory.HeckeWeil.AR.Height
import OAI.NumberTheory.HeckeWeil.AR.Ind

/-!
# Separation at a positive place and indicator detection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent

variable {P : Type} {ν : P → ℝ}

section

variable {X : Type*} [AxialCone X] {Y : P → Type*} [∀ i, Axial (Y i)]
  {R : ∀ i, X → Y i} {h : X → WithTop ℝ} {v : P} {x y : X}

private lemma two_dist (x y z : X) :
    dist x y ^ 2 ≤ 2 * (dist z x ^ 2 + dist z y ^ 2) := by
  have h := dist_triangle x z y
  rw [dist_comm x z] at h
  linarith [pow_le_pow_left₀ dist_nonneg h 2, sq_nonneg (dist z x - dist z y)]

private lemma sep_step (H : GoodHeight ν R h) (hv : 0 < ν v)
    {a b : ℝ} (hx : h x ≤ a) (hy : h y ≤ b) (he : R v x = R v y) :
    ν v * dist x y ^ 2 ≤ 4 * (a+b) := by
  have e₁ := H.hn_recover {v} x hx
  have e₂ := H.hn_recover {v} y hy
  simp only [Finset.sum_singleton] at e₁ e₂
  have aug_eq : aug ν R h {v} (fun i => R i x) 0 = aug ν R h {v} (fun i => R i y) 0 := by
    funext z; simp [aug, reward, he]
  rw [aug_eq] at e₁
  have e := (two_dist _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add e₁ e₂) (by norm_num))
  rw [dist_dil hv.le] at e
  exact le_of_mul_le_mul_left (by linarith) hv

/-- Specialization rays separate finite-height points. -/
lemma solar_sep (H : GoodHeight ν R h) (hv : 0 < ν v)
    (hx : h x ≠ ⊤) (hy : h y ≠ ⊤)
    (he : ∀ t, 0 < t → R v (dil t x) = R v (dil t y)) :
    x = y := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hy
  by_contra ne
  have pos : 0 < ν v * dist x y ^ 2 := mul_pos hv (sq_pos_of_pos (dist_pos.mpr ne))
  obtain ⟨t,h⟩ := exists_gt (max (0 : ℝ) (4 * (a+b) / (ν v * dist x y ^ 2)))
  obtain ⟨ht,big⟩ := max_lt_iff.mp h
  rw [div_lt_iff₀ pos] at big
  have e := sep_step H hv (a := t * a) (b := t * b)
    (by rw [H.homog ht.le, ← ha, WithTop.coe_mul])
    (by rw [H.homog ht.le, ← hb, WithTop.coe_mul]) (he t ht)
  rw [dist_dil ht.le] at e
  linarith [mul_lt_mul_of_pos_left big ht]

end

lemma cut_sep {a : Arith ν} {x y : a.L} {v : P} (hv : 0 < ν v)
    (hx : a.ht x ≠ ⊤) (hy : a.ht y ≠ ⊤)
    (he : ∀ t, 0 < t → a.spec v x t = a.spec v y t) :
    x = y :=
  ind_inj.mp (solar_sep a.arith.toGoodHeight hv hx hy he)

variable {s : Scale} {A B : Reg s} (S : Sys s ν) {v : P}

lemma emit_detect (hv : 0 < ν v)
    {x : S.G A} {y : S.G B} {f : Value A B}
    (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤)
    (he : ∀ t, 0 < t → Emit (S.R v (dil t x)) f (S.R v (dil t y))) :
    Emit x f y := by
  apply solar_sep (S.good _) hv
  · simp [hx,hy]
  · simp [hx,hy]
  intro t ht
  rw [← Gate.act_dil, Mor.act, dil_tensor, Mor.tensor]
  exact he t ht

section
variable [SysAPI] [RecognitionAPI.{1}]

abbrev token (x : (S.arith A).L) : S.G A := ((ind x : Em S.G A)).val

lemma token_size (x : (S.arith A).L) : size (token S x) ^ 2 = len x := by
  rw [token, Em.size_val]
  exact ind_size_sq _

lemma val_spec (x : (S.arith A).L) (v t) :
    ((S.arith A).spec v x t : Em _ _).val = S.R v (dil t (token S x)) := by
  rw [token, ← Em.val_dil]
  rfl

lemma detect_token (hv : 0 < ν v) {x : S.G A} {m : ℝ}
    (hx : S.h x ≠ ⊤) (hs : size x ^ 2 = m)
    (he : ∀ t, 0 < t → ∃ y : Em (S.L v) A,
      S.R v (dil t x) = y.val ∧ 0 ≤ y ∧ y ≤ anchor t ∧ len y = t * m) :
    ∃ X : (S.arith A).L, token S X = x ∧ len X = m := by
  have sol := (S.good A).solar v
  have ha (t : ℝ) : S.h (anchor t : S.G A) ≠ ⊤ := by rw [(S.good A).anchor]; simp
  have self : Emit x (Value.id _) x := by
    apply emit_detect S hv hx hx
    intro t ht
    obtain ⟨y,e,_⟩ := he t ht
    rw [e, Em.emit_iff]
  have lo : Lower x 0 := by
    apply emit_detect S hv hx (ha 0)
    intro t ht
    obtain ⟨y,e,h,_⟩ := he t ht
    rw [e, dil_anchor ht.le, mul_zero]
    change Emit y.val _ ((S.solar v).apply _)
    rw [sol.anchor, ← Em.val_anchor, Em.emit_iff]
    simpa using h
  have hi : Upper x 1 := by
    apply emit_detect S hv (ha 1) hx
    intro t ht
    obtain ⟨y,e,_,h,_⟩ := he t ht
    rw [e, dil_anchor ht.le, mul_one]
    change Emit ((S.solar v).apply _) _ y.val
    rwa [sol.anchor, ← Em.val_anchor, Em.emit_iff]
  let u : Em S.G A := IsEmitter.em ⟨self,0,1,lo,hi⟩
  have l : len u = m := by
    obtain ⟨y,e,_,_,h⟩ := he 1 zero_lt_one
    rw [dil_one] at e
    rw [← Em.len_val, ← sol.len]
    change len (S.R v x) = _
    rw [e, Em.len_val, h, one_mul]
  have good : IsInd u := by
    refine ⟨?_, (u.upper_iff _).mp hi, ?_⟩
    · simpa using (u.lower_iff _).mp lo
    · rw [l, ← Em.size_val]
      exact hs
  exact ⟨⟨u,good⟩, rfl, (ind_len _).symm.trans l⟩

end

lemma spec_len (a : Arith ν) (v) (x : a.L) {t : ℝ} (ht : 0 ≤ t) :
    len (a.spec v x t) = t * len x := by
  rw [Arith.spec, specialize, (a.arith.solar v).len, len_dil ht, ind_len]

lemma spec_zero (a : Arith ν) (v) (x : a.L) : a.spec v x 0 = 0 := by
  rw [Arith.spec, specialize, dil_nonpos le_rfl, (a.arith.solar v).zero]

end OAI.NumberTheory.BSD.RADCOM.Tape
