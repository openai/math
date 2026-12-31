module

public import OAI.NumberTheory.Langlands.Layout

/-!
# Subsidizing axes

Small subsidies from a range in the D band. Only crude PNT bounds needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit

open Set MeasureTheory

variable {P : Type} {i : Input P} (u : Kit i)

def grant (p : P) := u.e^2 * (1+u.r p)

def subsidyClip (b : Bar) (p : P) : Clip Tag Bar where
  move := .subsidy .D b .D
  region := Ico 2 3 ∩ u.s.core ∩ (fun x => x+u.q p) ⁻¹' u.s.core
  ask := ⟨-(2*u.grant p), u.grant p, -(2*u.grant p), 0⟩

def subsidyRun (b : Bar) : Run P Tag Bar Unit :=
  ⟨u.ν, fun p _ => u.subsidyClip b p⟩

def subsidyPay (r : Tag) (_ : ℝ) :=
  if r = .D then -(80*u.e^2) else 0

def subsidyAxis (b c : Bar) (p : P) :=
  if b = c then u.ν p * (u.grant p / 2) else 0

namespace Good

variable {u} (h : u.Good)
include h

lemma grant_pos (p : P) : 0 < u.grant p := by
  have := h.ep
  have := h.r_nonneg p
  unfold grant; positivity

private lemma τ_bar (b : Bar) (p : P) :
    (u.bar b p).τ ≤ 1+u.e := by
  cases b <;> dsimp [bar,Bar.tag,τ] <;> linarith only [h.ep]

private lemma local_grant (b : Bar) {p : P} (hp : p ∈ u.D) {x U V}
    (uv : u.g.Valid .D true x U) (vv : u.g.Valid .D true (x + u.q p) V) :
    ∃ s M a, SubsidyAt (u.subsidyClip b p).ask (u.d₁ p)
      (u.s.S x) (u.s.S (x+u.q p)) U (u.bar b p) V s M a := by
  let s := u.s.S x/2
  have s1 : 1 ≤ s := by dsimp [s]; linarith only [h.S_big (x:=x) uv.span.1]
  have sl : s < u.s.S x := half_lt_self (u.s.S_pos _)
  have xv : x < x+u.q p := by linarith only [(h.q_mem p hp).1]
  have a := mul_pos (h.grant_pos p) (h.d₁p p)
  have cap : 2 * (u.grant p * u.d₁ p) ≤ u.m p := by
    unfold grant
    rw [← mul_assoc, ← mul_assoc]
    have := h.d₁p p
    have := h.r_nonneg p
    refine le_trans ?_ (h.capacity p)
    gcongr
    exact (pow_le_one₀ h.ep.le h.eo.le).trans (by linarith only [h.F])
  have cap1 : u.grant p * u.d₁ p ≤ u.m p := le_trans (by linarith only [a]) cap
  have ug := h.room uv x xv.le (show _ ≤ s from le_rfl)
  have vg := h.room (p:=p) vv x le_rfl (show _ ≤ s from le_rfl)
  have slope : u.e/2 ≤ u.τ .D - (1+3*u.e/2) := by dsimp [τ]; linarith only
  refine ⟨s, 1+3*u.e/2, _, one_pos.trans_le s1, sl, sl.trans (h.hs.S_mono xv),
    by linarith only [h.ep], a, cap.trans (h.safe ug ?_),
    cap1.trans (h.safe (h.axis_room _ _ s1) ?_), cap.trans (h.safe vg ?_), ?_, ?_, ?_⟩
  · rwa [plateau uv]
  · linarith only [h.τ_bar b p]
  · rwa [plateau vv]
  all_goals exact le_of_eq (by dsimp only [subsidyClip]; ring)

private lemma ok (b : Bar) : (u.subsidyRun b).Good u.g u.e := by
  refine ⟨h.ep, fun p _ => h.νp p, ?_, ?_⟩
  · intro p hp _
    have core := u.s.measurableSet_core
    refine ⟨(measurableSet_Ico.inter core).inter (core.preimage ?_), ?_, ?_⟩
    · fun_prop
    · intro x hx
      have xl : 2 ≤ x := hx.1.1.1
      have xh : x < 3 := hx.1.1.2
      refine ⟨⟨?_, fun _ => hx.1.2⟩, ?_, fun _ => hx.2⟩
      · change x ∈ Ico 1 16
        constructor <;> linarith
      · change x+u.q p ∈ Ico 1 16
        constructor <;> linarith only [xl,xh,(h.q_mem p hp).1,(h.q_mem p hp).2]
    · intro _
      dsimp only [subsidyRun]
      rw [h.demand]
      exact ⟨h.hw, rfl, rfl, le_rfl, fun _ _ _ => h.local_grant b hp⟩
  · intro p hp j x hx k y hy
    refine ⟨?_, fun _ => Subsingleton.elim _ _⟩
    change |-x - -y| < u.q p
    obtain ⟨xl,xh⟩ := hx.1.1
    obtain ⟨yl,yh⟩ := hy.1.1
    rw [abs_lt]
    constructor <;> linarith only [xl,xh,yl,yh,(h.q_mem p hp).1]

private lemma erase {f : ℝ → ℝ} (hf : Scale.Expands f)
    (hm : Measurable f) {E : Set ℝ} (fin : volume E ≠ ⊤)
    (range : ∀ x ∈ E, f x ∈ Icc 1 20) :
    volume.real E - 88*u.s.φ ≤ volume.real (E ∩ f ⁻¹' u.s.core) := by
  have ht := measureReal_inter_add_sdiff (u.s.measurableSet_core.preimage hm) fin
  have hl : volume.real (E \ (f ⁻¹' u.s.core)) ≤ 88*u.s.φ :=
    Scale.volume_le h.hs hf (fun x hx => ⟨range _ hx.1, hx.2⟩)
  linarith only [ht,hl]

private lemma len (b : Bar) {p} (hp : p ∈ u.D) :
    1/2 ≤ (u.subsidyClip b p).length := by
  have ε : u.e^4 ≤ 1 := pow_le_one₀ h.ep.le h.eo.le
  have len : volume.real (Ico (2:ℝ) 3) = 1 := by norm_num [Real.volume_real_Ico]
  have fin : volume (Ico (2:ℝ) 3) ≠ ⊤ := by simp
  have hl : volume.real (Ico (2:ℝ) 3) - 88*u.s.φ ≤
      volume.real (Ico (2:ℝ) 3 ∩ u.s.core) := by
    refine h.erase (fun _ _ => le_rfl) measurable_id fin (fun x hx => ?_)
    constructor <;> linarith only [hx.1,hx.2]
  trans volume.real (Ico (2:ℝ) 3 ∩ u.s.core) - 88*u.s.φ
  · linarith only [ε,len,hl,h.taper]
  · refine h.erase (f:=fun x => x+u.q p) ?_ (by fun_prop)
      (measure_ne_top_of_subset inter_subset_left fin) ?_
    · intro x y
      rw [add_sub_add_right_eq_sub]
    · intro x hx
      constructor <;> linarith only [hx.1.1,hx.1.2,(h.q_mem p hp).1,(h.q_mem p hp).2]

private lemma total {w} (cl : Clean u.D u.q w u.s 1 (u.e^4)) :
    (∑ p ∈ u.D, w p) ≤ 10 := by
  trans mass u.D u.q w (Icc 1 10)
  · refine Finset.sum_le_sum fun p hp => ?_
    rw [ite_eq_left (h.q_mem p hp)]
  refine (cl.upper _ _ _ (by norm_num) Subset.rfl).trans ?_
  have : u.e^4 ≤ 1 := pow_le_one₀ h.ep.le h.eo.le
  linarith only [this]

private lemma debt_total :
    ∑ p ∈ u.D, u.ν p * (4*u.grant p) ≤ 80*u.e^2 := by
  trans 4*u.e^2 * ((∑ p ∈ u.D, u.ν p) + ∑ p ∈ u.D, u.ν p*u.r p)
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl (fun p _ => by unfold grant; ring))
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.total h.one) (h.total h.move)) (by positivity)) ?_
  exact le_of_eq (by ring)

set_option backward.isDefEq.respectTransparency.types false in
lemma subsidy (b : Bar) :
    Earn u.g u.e 0 u.subsidyPay (u.subsidyAxis b) := by
  refine (Earn.run (h.ok b)).relax ?_ ?_ ?_
  · simp [Run.charge, subsidyRun, Clip.charge, subsidyClip]
  · intro r x _
    by_cases e : r = .D
    · subst r
      simp only [subsidyPay, ↓reduceIte]
      refine (neg_le_neg h.debt_total).trans ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      dsimp only [subsidyRun]
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (h.νp _).le
      simp [subsidyClip, Clip.band, Clip.part, indicator]
      split_ifs <;> linarith only [h.grant_pos p]
    · simp [subsidyPay, Run.band, subsidyRun, subsidyClip, Clip.band, Clip.part, e]
  · intro c p hp
    rw [Run.axis, Fintype.sum_unique]
    change (if b = c then u.ν p * (u.grant p / 2) else 0) ≤
      u.ν p * Clip.same c b (u.grant p * (u.subsidyClip b p).length)
    split
    · rename_i e; subst c
      rw [Clip.same_self, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h.len b hp) (h.grant_pos _).le) (h.νp _).le
    · rename_i e
      rw [Clip.same_ne (Ne.symm e), mul_zero]

end Good

end OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit
