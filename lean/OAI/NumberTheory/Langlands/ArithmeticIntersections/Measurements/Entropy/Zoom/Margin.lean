module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCut

/-!
# Half-space spectral bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Zoom

open Set Filter
open scoped RealInnerProductSpace

/-- A real nonzero cutoff. -/
structure Bar where
  r : ℝ
  ne : r ≠ 0

namespace Bar

instance : Coe Bar ℝ := ⟨Bar.r⟩

instance : Neg Bar := ⟨fun a => ⟨-a,neg_ne_zero.mpr a.ne⟩⟩
@[simp] lemma neg_val (a : Bar) : ((-a : Bar) : ℝ) = -a := rfl

lemma between {a b : ℝ} (h : a < b) : ∃ c : Bar, a < c ∧ (c : ℝ) < b := by
  obtain ⟨x,hx,x'⟩ := exists_between h
  by_cases he : x = 0
  · obtain ⟨y,hy,y'⟩ := exists_between x'
    exact ⟨⟨y,he ▸ hy.ne'⟩,hx.trans hy,y'⟩
  · exact ⟨⟨x,he⟩,hx,x'⟩

end Bar

/-- Cut-along-v cells. -/
def low (v : Plane) (a : Bar) := Cell.halfCell v a a.ne
def high (v : Plane) (a : Bar) := low (-v) (-a)
def band (v : Plane) (a b : Bar) := high v a ⊓ low v b

@[simp] lemma mem_low {v a q} : q ∈ low v a ↔ ⟪v,q⟫ < a := Iff.rfl

@[simp] lemma mem_high {v a q} : q ∈ high v a ↔ (a : ℝ) < ⟪v,q⟫ := by
  simp [high,inner_neg_left]

@[simp] lemma mem_band {v a b q} :
    q ∈ band v a b ↔ (a : ℝ) < ⟪v,q⟫ ∧ ⟪v,q⟫ < b := by simp [band]

variable {R : Type*} [CommRing R] (P : CellCuts Plane R)

lemma split (v a) (x : R) :
    P.proj (low v a) x + P.proj (high v a) x = x := by
  simpa [high,low] using P.sum_proj
    (Cell.subdivision_inf_halfCell (c := ⊤) (v := v) a.ne) x

lemma inside (v a) (x) :
    P.On (low v a) x ↔ P.proj (high v a) x = 0 := by
  have h := split P v a x
  rw [CellCuts.On]
  constructor
  · intro e; simpa [e] using h
  · intro e; simpa [e] using h

lemma prod_cut {c d e : Cell Plane} {x y} (hx : P.On c x) (hy : P.On d y)
    (h : ∀ u ∈ c, ∀ v ∈ d, (u : Plane) + v ∉ e) :
    P.proj e (x*y) = 0 := by
  simpa using P.prod_disjoint Finset.univ
    (c := fun i : Bool => cond i c d) (x := fun i => cond i x y) (d := e)
    (by rintro (_|_) _; exact hy; exact hx)
    (fun z hz => by simpa using h _ (hz true (by simp)) _ (hz false (by simp)))


/-- Spectral support at or below b along v. -/
def Margin (v : Plane) (b : ℝ) (x : R) : Prop :=
  ∀ c : Bar, b < c → P.On (low v c) x

/-- Boundary tightness, a form of the local cell criterion. -/
def Tight : Prop :=
  ∀ ⦃v b x⦄, Margin P v b x →
  ∀ d : Cell Plane, ¬ d.IsCentral →
    (∀ q ∈ d, b < ⟪v,q⟫) → P.proj d x = 0

variable {P} {v w : Plane} {a b : ℝ} {x y : R}

namespace Margin

lemma zero : Margin P v b 0 := fun _ _ => P.on_zero _

lemma add (hx : Margin P v b x) (hy : Margin P v b y) : Margin P v b (x+y) :=
  fun c hc => (hx c hc).add (hy c hc)

lemma neg (hx : Margin P v b x) : Margin P v b (-x) := fun c hc => (hx c hc).neg

lemma mono (hx : Margin P v a x) (h : a ≤ b) : Margin P v b x :=
  fun c hc => hx c (h.trans_lt hc)

lemma proj (hx : Margin P v b x) (d) : Margin P v b (P.proj d x) :=
  fun c hc => (hx c hc).proj _

lemma of_on {d} (hx : P.On d x) (h : ∀ q ∈ d, ⟪v,q⟫ ≤ b) : Margin P v b x :=
  fun _ hc => hx.mono (fun q hq => mem_low.mpr ((h q hq).trans_lt hc))


lemma tight (h : Tight P) (hx : Margin P v b x) (d : Cell Plane)
    (hd : ∀ q ∈ d, b < ⟪v,q⟫) : P.proj d x = 0 := by
  by_cases he : d.IsCentral
  · obtain ⟨a,h₁,h₂⟩ := Bar.between (hd _ he)
    rw [← (hx a h₁).proj_eq, P.proj_proj]
    exact h hx _ (fun hh => h₂.not_gt hh.2) (fun q hq => hd q hq.1)
  · exact h hx d he hd

lemma sharp (h : Tight P) {c : Bar} : Margin P v c x ↔ P.On (low v c) x := by
  constructor
  · intro hx
    exact (inside ..).mpr (hx.tight h _ fun q => mem_high.mp)
  · intro hx; exact of_on hx fun _ h => (mem_low.mp h).le

lemma witness (hx : Margin P v b x) (h : b < a) :
    ∃ c, P.On c x ∧ ∀ q ∈ c, ⟪v,q⟫ ≤ a := by
  obtain ⟨c,h₁,h₂⟩ := Bar.between h
  exact ⟨_,hx c h₁,fun q hq => (mem_low.mp hq).le.trans h₂.le⟩

lemma mul (hx : Margin P v a x) (hy : Margin P v b y) :
    Margin P v (a+b) (x*y) := by
  intro c hc
  obtain ⟨d,hd,ad⟩ := hx.witness (show a < (a-b+c)/2 by linarith)
  obtain ⟨e,he,be⟩ := hy.witness (show b < (b-a+c)/2 by linarith)
  rw [inside]
  refine prod_cut P hd he fun u hu v hv => ?_
  rw [mem_high,inner_add_right]
  linarith [ad u hu, be v hv]

lemma one : Margin P v 0 1 := by
  intro c hc; rw [inside]; apply P.proj_one
  simp [Cell.IsCentral,hc.le]

lemma trivial : Margin P 0 0 x :=
  of_on (P.on_top x) fun q _ => by simp

lemma sum (hx : Margin P v a x) (hw : Margin P w b x) :
    Margin P (v+w) (a+b) x := by
  intro c hc
  obtain ⟨d,hd,ad⟩ := hx.witness (show a < a+(c-(a+b))/3 by linarith)
  obtain ⟨e,he,be⟩ := hw.witness (show b < b+(c-(a+b))/3 by linarith)
  refine (hd.inf he).mono (fun q hq => ?_)
  rw [mem_low,inner_add_left]
  linarith [ad q hq.1,be q hq.2]

lemma smul (hx : Margin P v a x) {k : ℝ} (hk : 0 ≤ k) :
    Margin P (k • v) (k*a) x := by
  rcases hk.eq_or_lt with he|hp
  · rw [←he,zero_smul,zero_mul]; exact trivial
  intro c hc
  obtain ⟨b,h₁,h₂⟩ := Bar.between ((lt_div_iff₀' hp).mpr hc)
  refine (hx b h₁).mono (fun q hq => ?_)
  rw [mem_low,real_inner_smul_left]
  exact (lt_div_iff₀' hp).mp ((mem_low.mp hq).trans h₂)

lemma eq_zero (hx : Margin P 0 a x) (ha : a < 0) : x = 0 := by
  obtain ⟨b,h₁,h₂⟩ := Bar.between ha
  have e : low 0 b = ⊥ := by ext; simp [h₂.le]
  have := hx b h₁
  simpa [e,CellCuts.On,eq_comm] using this

end Margin

end Zoom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
