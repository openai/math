module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistWidth
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Cardinality


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open Finset Twist
open scoped Classical

variable {I P S : Type*} [Finite I]
  [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
  [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
variable {s t : Finset I} {D E E' : Twist I P S} {i j : I}
variable {f g : Twist I P S → ℝ}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

/-- Same up to varying the indicated unary components. -/
structure Band (s : Finset I) (D E : T) : Prop where
  seam : E.seam = D.seam
  pole : ∀ i ∉ s, E.pole i = D.pole i

namespace Band

theorem refl {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s : Finset I} {D : Twist I P S}
    : Band s D D := ⟨rfl,fun _ _ => rfl⟩

theorem symm {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s : Finset I} {D E : Twist I P S}
    (h : Band s D E) : Band s E D :=
  ⟨h.seam.symm,fun i hi => (h.pole i hi).symm⟩

theorem trans {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s : Finset I} {D E E' : Twist I P S}
    (h : Band s D E) (h' : Band s E E') : Band s D E' :=
  ⟨h'.seam.trans h.seam,fun i hi => (h'.pole i hi).trans (h.pole i hi)⟩

theorem mono {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s t : Finset I} {D E : Twist I P S}
    (h : Band s D E) (hst : s ⊆ t) : Band t D E :=
  ⟨h.seam,fun i hi => h.pole i (mt (@hst i) hi)⟩

theorem add {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s : Finset I} {D E : Twist I P S} {i : I}
    (h : Band s D E) (hi : i ∈ s) (x : P) :
    Band s D (E + unary i x) where
  seam := by simpa using h.seam
  pole j hj := by simp [(ne_of_mem_of_not_mem hi hj).symm,h.pole j hj]

theorem sub (h : Band s D E) (hi : i ∈ s) (x : P) :
    Band s D (E - unary i x) := by simpa [sub_eq_add_neg] using h.add hi (-x)

/-- Erase a name if already matching there. -/
theorem erase {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s : Finset I} {D E : Twist I P S} {i : I}
    (h : Band s D E) (he : E.pole i = D.pole i) :
    Band (s.erase i) D E := by
  refine ⟨h.seam,fun j hj => ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · exact he
  · exact h.pole j (by simpa [hji] using hj)

theorem eq {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s : Finset I} {D E : Twist I P S}
    (h : Band s D E) (he : ∀ i ∈ s, E.pole i = D.pole i) :
    E = D :=
  Twist.ext (funext fun i => by by_cases hi : i ∈ s; exact he i hi; exact h.pole i hi) h.seam

theorem width_of_pole {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s : Finset I} {D E : Twist I P S} {i : I}
    (h : Band s D E) (he : E.pole i = D.pole i) :
    E.width i = D.width i := by simp [width,h.seam,he]

theorem width (h : Band s D E) (hi : i ∉ s) : E.width i = D.width i :=
  h.width_of_pole (h.pole i hi)

theorem support {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s : Finset I} {D E : Twist I P S}
    (h : Band s D E) : (E-D).support ⊆ (s : Set I) := by
  intro i hi
  contrapose hi
  simp [Twist.support,h.seam,h.pole i hi]

theorem exists_widths (hm : ∀ w, ∃ x : P, mass x = w) (D : T)
    (s : Finset I) (w : I → ℝ) :
    ∃ E, Band s D E ∧ ∀ i ∈ s, E.width i = w i := by
  choose x hx using hm
  let e (i : I) := if i ∈ s then x (w i - D.width i) else 0
  exact ⟨D + rectangle e,⟨by simp,fun i hi => by simp [e,hi]⟩,
    fun i hi => by simp [e,hi,hx]⟩

end Band

/-- Width product. -/
def volume (s : Finset I) (D : T) : ℝ := ∏ i ∈ s, D.width i

theorem volume_insert {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s : Finset I} {D : Twist I P S} {i : I}
    (hi : i ∉ s) :
    volume (insert i s) D = D.width i * volume s D := prod_insert hi

theorem volume_erase {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s : Finset I} {D : Twist I P S} {i : I}
    (hi : i ∈ s) :
    volume s D = D.width i * volume (s.erase i) D := (mul_prod_erase _ _ hi).symm

theorem volume_band (h : Band t D E) (hst : Disjoint s t) :
    volume s E = volume s D :=
  prod_congr rfl fun _ hi => h.width (disjoint_left.mp hst hi)

lemma volume_add (hi : i ∉ s) (D : T) (x : P) :
    volume s (D + unary i x) = volume s D :=
  prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]

lemma volume_add_in (hi : i ∈ s) (D : T) (x : P) :
    volume s (D + unary i x) = (D.width i + mass x) * volume (s.erase i) D := by
  rw [volume_erase hi, volume_add (by simp)]
  simp

lemma volume_sub (hi : i ∉ s) (D : T) (x : P) :
    volume s (D - unary i x) = volume s D := by
  simpa [sub_eq_add_neg] using volume_add hi D (-x)

lemma volume_sub_in (hi : i ∈ s) (D : T) (x : P) :
    volume s (D - unary i x) = (D.width i - mass x) * volume (s.erase i) D := by
  simpa [sub_eq_add_neg] using volume_add_in hi D (-x)

/-! ### Linearity -/

private lemma real_slope (f : ℝ →+ ℝ) (hf : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (x : ℝ) :
    f x = f 1 * x := by
  have hu (y) : f y ≤ f 1 * y := by
    by_contra! hy
    obtain ⟨n,hn⟩ := Archimedean.arch (f 1 + 1) (sub_pos.mpr hy)
    let z := n • y
    have he := hf (⌈z⌉ • (1:ℝ) - z) (by simpa using Int.le_ceil z)
    rw [map_sub,map_zsmul, show f z = n • f y by exact map_nsmul _ _ _] at he
    have hl := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one z).le (hf 1 zero_le_one)
    simp only [zsmul_eq_mul,nsmul_eq_mul,z] at hl he hn
    linarith
  exact le_antisymm (hu x) (by simpa using hu (-x))

/-- One-axis argument. -/
lemma line_of_sign {X : Type*} (g W : X → ℝ)
    (hw : ∀ t, ∃ x, W x = t) (hs : ∀ x, 0 ≤ g x * W x)
    (hd : ∀ x y t, ∃ a b, W a = W x + t ∧ W b = W y + t ∧
      g a - g b = g x - g y) :
    ∃ m, ∀ x, g x = m * W x := by
  have hm (x y) (h : W x < W y) : g x ≤ g y := by
    obtain ⟨t,hxt,hty⟩ := exists_between h
    obtain ⟨a,b,ha,hb,he⟩ := hd x y (-t)
    have ha' : g a ≤ 0 :=
      nonpos_of_mul_nonneg_left (hs a) (by rw [ha]; linarith)
    have hb' : 0 ≤ g b :=
      nonneg_of_mul_nonneg_left (hs b) (by rw [hb]; linarith)
    linarith
  have hle (x y) (h : W x = W y) : g x ≤ g y := by
    by_contra! hlt
    choose a b ha hb he using hd x y
    choose q hq hq' using fun t => exists_rat_btwn
      (show g (b t) < g (a t) by rw [← sub_pos,he]; exact sub_pos.mpr hlt)
    have hqmono : StrictMono q := by
      intro r t hrt
      exact_mod_cast (hq' r).trans ((hm _ (b t) (by rw [ha,hb,h]; gcongr)).trans_lt (hq t))
    exact not_countable hqmono.injective.countable
  choose x hx using hw
  have he (y t) (h : W y = t) : g y = g (x t) :=
    let h' := h.trans (hx t).symm
    le_antisymm (hle _ _ h') (hle _ _ h'.symm)
  let G := AddMonoidHom.mk' (fun t => g (x t) - g (x 0)) (by
    intro r t
    obtain ⟨a,b,ha,hb,h⟩ := hd (x r) (x 0) t
    rw [hx] at ha
    rw [hx,zero_add] at hb
    rw [he a _ ha,he b _ hb] at h
    linarith)
  have hG (t) (ht : 0 ≤ t) : 0 ≤ G t := by
    rcases ht.eq_or_lt with h|h
    · simp [← h]
    exact sub_nonneg.mpr (hm _ _ (by rwa [hx,hx]))
  have form (t) : g (x t) - g (x 0) = G 1 * t := real_slope G hG t
  have hz : g (x 0) = 0 := by
    let t := -(g (x 0)) / (G 1 + 1)
    have ht : t * (G 1 + 1) = -g (x 0) :=
      div_mul_cancel₀ _ (by linarith [hG 1 zero_le_one])
    have h := hs (x t)
    rw [hx,show g (x t) = -t by linarith [form t]] at h
    have hz' : t = 0 := by nlinarith
    simpa [hz'] using ht.symm
  exact ⟨G 1,fun y => (he y _ rfl).trans (by rw [← form,hz,sub_zero])⟩

/-- Any difference on a single axis can be preserved in a simultaneous
translation by any given amount of width on that axis. -/
def Flexible (f : T → ℝ) : Prop :=
  ∀ E i (a b : P) w, ∃ x, mass x = w ∧
    f (E + unary i (a+x)) - f (E + unary i (b+x)) =
    f (E + unary i a) - f (E + unary i b)

section

variable (hm : ∀ w, ∃ x : P, mass x = w) (hf : Flexible f)
variable (hs : ∀ E : Twist I P S, Band s D E → 0 ≤ f E * volume s E)
include hm hf hs

private lemma axis_line (he : Band s D E) (hi : i ∈ s) (hv : volume (s.erase i) E ≠ 0) :
    ∃ m, ∀ x : P, f (E + unary i x) = m * volume s (E + unary i x) := by
  let r := volume (s.erase i) E
  apply line_of_sign (fun x => f (E + unary i x)) (fun x => volume s (E + unary i x))
  · intro t
    obtain ⟨x,hx⟩ := hm (t/r - E.width i)
    exact ⟨x,by rw [volume_add_in hi,hx,add_sub_cancel,div_mul_cancel₀ _ hv]⟩
  · exact fun x => hs _ (he.add hi x)
  · intro a b t
    obtain ⟨x,hx,h⟩ := hf E i a b (t/r)
    have eq (y) : volume s (E + unary i (y+x)) = volume s (E + unary i y) + t := by
      rw [volume_add_in hi,volume_add_in hi,map_add,← add_assoc,add_mul,hx,div_mul_cancel₀ _ hv]
    exact ⟨_,_,eq a,eq b,h⟩

private lemma ratio (he : Band s D E) (he' : Band s D E')
    (hv : volume s E ≠ 0) (hv' : volume s E' ≠ 0) :
    f E / volume s E = f E' / volume s E' := by
  suffices ∀ t ⊆ s, Band t E E' → f E / volume s E = f E' / volume s E' from
    this s Subset.rfl (he.symm.trans he')
  intro t
  induction t using Finset.induction_on generalizing E with
  | empty => intro _ h; rw [h.eq (by simp)]
  | @insert i t hi ih =>
    intro ht h
    obtain ⟨hi',ht'⟩ := insert_subset_iff.mp ht
    let x := E'.pole i - E.pole i
    let E'' := E + unary i x
    have h' : Band (insert i t) E' E'' := h.symm.add (by simp) x
    have hex : E''.pole i = E'.pole i := by simp [E'',x]
    have hv₁ : volume (s.erase i) E ≠ 0 :=
      right_ne_zero_of_mul (by rwa [volume_erase hi'] at hv)
    have hv₂ : E'.width i ≠ 0 :=
      left_ne_zero_of_mul (by rwa [volume_erase hi'] at hv')
    have hv'' : volume s E'' ≠ 0 := by
      rw [volume_erase hi', h'.width_of_pole hex,volume_add (by simp)]
      exact mul_ne_zero hv₂ hv₁
    have hb : Band t E'' E' := by simpa [hi] using (h'.erase hex).symm
    rw [← ih (he.add hi' x) hv'' ht' hb]
    obtain ⟨m,hl⟩ := axis_line hm hf hs he hi' hv₁
    rw [hl,show f E = m * volume s E by simpa using hl 0,
      mul_div_cancel_right₀ _ hv,mul_div_cancel_right₀ _ hv'']

/-- Signs force a single width-product term along the band. The sign
hypothesis is automatic when any width product factor is zero. -/
theorem linearity :
    ∃ c, 0 ≤ c ∧ ∀ E, Band s D E → f E = c * volume s E := by
  obtain ⟨Z,hz,hzw⟩ := Band.exists_widths hm D s (fun _ => 1)
  have hzv : volume s Z = 1 := prod_eq_one hzw
  refine ⟨f Z,by simpa [hzv] using hs Z hz, fun E he => ?_⟩
  suffices ∀ t ⊆ s, (∀ i ∈ s, i ∉ t → E.width i ≠ 0) →
      f E = f Z * volume s E from this s Subset.rfl (fun _ hi hn => (hn hi).elim)
  intro t
  induction t using Finset.induction_on generalizing E with
  | empty =>
    intro _ h
    have hv : volume s E ≠ 0 := prod_ne_zero_iff.mpr fun _ hi => h _ hi (by simp)
    have hr := ratio hm hf hs he hz hv (by simp [hzv])
    rwa [hzv,div_one,div_eq_iff hv] at hr
  | @insert i t _ ih =>
    intro ht h
    obtain ⟨hi,ht⟩ := insert_subset_iff.mp ht
    have shifted (x : P) (hx : E.width i + mass x ≠ 0) :
        f (E + unary i x) = f Z * ((E.width i + mass x) * volume (s.erase i) E) := by
      rw [ih _ (he.add hi x) ht ?_,volume_add_in hi]
      intro j hj hj'
      rcases eq_or_ne j i with rfl | ne
      · simpa
      · simpa [ne] using h j hj (by simp [ne,hj'])
    rw [volume_erase hi]
    by_cases h0 : E.width i = 0
    · obtain ⟨x,hx⟩ := hm 1
      obtain ⟨y,hy,hxy⟩ := hf E i 0 x 1
      rw [zero_add, unary_zero, add_zero, shifted x, shifted y, shifted (x+y),
        map_add] at hxy
      · linarith
      all_goals simp [hx,hy,h0]
    · simpa using shifted 0 (by simpa)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
