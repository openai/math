module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Fill

/-!
# Splitting off jet vanishing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

namespace Plank

variable {P : Plank a} {x y : K} {ys : List K} {z : Raw μ u}
variable {s t : ℝ}

def carve (P : Plank a) (x : K) (s : ℝ) (ys : List K) (t : ℝ)
    (z : Raw μ u) : Raw μ u :=
  ↑(fun n => fill P.i P.m x (ticks n s) ys (ticks n t) (film z n))

theorem carve_here : z - P.carve x s ys t z ∈ P.wood u x s := by
  unfold carve
  nth_rw 1 [← film_ok z]
  rw [← Germ.coe_sub]
  exact mem_wood.mpr (Eventually.of_forall fun _ => fill_here _ P.many)

theorem carve_there (ne : x ≠ y) (hy : y ∈ ys) :
    P.carve x s ys t z ∈ P.wood u y t :=
  mem_wood.mpr (Eventually.of_forall fun _ => fill_there _ P.many ne hy)

structure Intent (P : Plank a) (F : GField) (x : K) (s : ℝ)
    (ys : List K) (t : ℝ) : Prop where
  near : x ∈ F.subfield
  far : ∀ y ∈ ys, y ∈ F.subfield
  left : 0 ≤ s
  right : 0 ≤ t
  fits : s + ys.length*t ≤ P.η

private theorem sum_le (g : P.Intent F x s ys t) (n : ℕ) :
    ticks n s + (ys.length:ℝ)*ticks n t ≤ n.factorial * (s+ys.length*t) :=
  (add_le_add (ticks_le n g.left)
    (mul_le_mul_of_nonneg_left (ticks_le n g.right) (Nat.cast_nonneg ys.length))).trans_eq
      (by ring)

private theorem tick_le (g : P.Intent F x s ys t) {n} (h : P.Late n) :
    ticks n s + ys.length*ticks n t ≤ P.d n := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_add,Nat.cast_mul,h.eq]
  exact (sum_le g n).trans (mul_le_mul_of_nonneg_left g.fits (fac_pos n).le)

variable (hu : (u : Filter ℕ) ≤ atTop)
include hu

theorem carve_over (g : P.Intent F x s ys t) (hz : z ∈ deck u F p a) :
    P.carve x s ys t z ∈ over u F := by
  refine mem_over.mpr ?_
  filter_upwards [mem_over_film.mp (deck_over hz), mem_rect_film.mp (deck_rect hz),
    P.eventually_late.filter_mono hu] with n hf hr hn
  change (desk F).MBound _ 0 at hf
  exact hf.fill_bound P.i P.many (hn.deg hr) (tick_le g hn)
    g.near le_rfl le_rfl
    (fun y hy => F.subfield.inv_mem (F.subfield.sub_mem g.near (g.far y hy)))

theorem carve_rect (g : P.Intent F x s ys t) (hz : z ∈ deck u F p a) :
    P.carve x s ys t z ∈ rect u 0 a := by
  refine mem_rect.mpr ?_
  filter_upwards [mem_rect_film.mp (deck_rect hz),
    P.eventually_late.filter_mono hu] with n hr hn
  refine (degree_iff_rect P.pos).mp (fun j => ?_)
  rcases eq_or_ne j P.i with rfl|he
  · rw [← hn.thick]
    exact Nat.cast_lt.mpr (fill_degree _ P.many hn.pos (tick_le g hn))
  · exact lt_of_le_of_lt (Nat.cast_le.mpr (fill_other _ P.many he))
      ((degree_iff_rect P.pos).mpr hr j)

def Charge (P : Plank a) (x : K) (ys : List K) (A : ℝ) (v : PinPoint) (p q : Pin) :=
  ∃ b h : ℝ, 0 ≤ b ∧ 0 ≤ h ∧
    v.abv x ≤ Real.exp b ∧ (∀ y ∈ ys, v.abv (x-y)⁻¹ ≤ Real.exp h) ∧
    p v + A*h + P.η*(2*b+4*Pin.H v) ≤ q v

omit hu in
private theorem through (g : P.Intent F x s ys t) {n ε v A} (h : P.Late n)
    (ha : s+ys.length*t ≤ A) (cost : P.Charge x ys A v p q)
    {f : Poly μ} (hr : rectAt n 0 a f) (hf : boundAt n p ε f) :
    (ink v).MBound (fill P.i P.m x (ticks n s) ys (ticks n t) f)
      (n.factorial * (q v + ε * speck v)) := by
  obtain ⟨b,r,hb,hr',hx,hys,le⟩ := cost
  refine ((bound_iff.mp hf v).fill_bound _ P.many (h.deg hr) (tick_le g h)
    hx hb hr' hys).mono ?_
  rw [ink_w,h.eq]
  have c := (sum_le g n).trans (mul_le_mul_of_nonneg_left ha (fac_pos n).le)
  linarith only [mul_le_mul_of_nonneg_right c hr',mul_le_mul_of_nonneg_left le (fac_pos n).le]

theorem carve_deck (g : P.Intent F x s ys t) (hz : z ∈ deck u F p a) {A}
    (ha : s+ys.length*t ≤ A) (cost : ∀ v, P.Charge x ys A v p q) :
    P.carve x s ys t z ∈ deck u F q a := by
  refine mem_deck.mpr ⟨carve_over hu g hz,(mem_bound hu).mpr ?_,carve_rect hu g hz⟩
  intro ε he
  filter_upwards [(mem_bound_film hu).mp (deck_bound hz) ε he, mem_rect_film.mp (deck_rect hz),
    P.eventually_late.filter_mono hu] with n hf hr hn
  exact bound_iff.mpr fun v => through g hn ha (cost v) hr hf

/-- Hermite splitting. -/
theorem split (g : P.Intent F x s ys t) (ne : x ∉ ys) (le : p ≤ q) {A}
    (ha : s+ys.length*t ≤ A) (cost : ∀ v, P.Charge x ys A v p q) :
    deck u F p a ≤ (deck u F q a ⊓ P.wood u x s) ⊔
      (deck u F q a ⊓ ⨅ y ∈ ys, P.wood u y t) := by
  intro z hz
  have h := carve_deck hu g hz ha cost
  exact AddSubgroup.mem_sup.mpr
    ⟨_,⟨(deck u F q a).sub_mem (deck_mono le hz) h, carve_here⟩,
      _,⟨h,AddSubgroup.mem_iInf.mpr fun y => AddSubgroup.mem_iInf.mpr fun hy =>
        carve_there (by rintro rfl; contradiction) hy⟩, sub_add_cancel _ _⟩

def Credit (P : Plank a) (x y : K) (B : ℝ) (v : PinPoint) (p q : Pin) :=
  ∃ b h : ℝ, 0 ≤ b ∧ 0 ≤ h ∧
    v.abv x ≤ Real.exp b ∧ v.abv (x-y) ≤ Real.exp (-h) ∧
    p v + P.η*(2*b+6*Pin.H v) - B*h ≤ q v

theorem carve_save (g : P.Intent F x s [] 0) (hz : z ∈ deck u F p a)
    (hy : z ∈ P.wood u y t) (ht : 0 ≤ t) (rt : Ruler t) {B} (bg : B ≤ t-s)
    (cost : ∀ v, P.Charge x [] s v p q ∨ P.Credit x y B v p q) :
    P.carve x s [] 0 z ∈ deck u F q a := by
  refine mem_deck.mpr ⟨carve_over hu g hz,(mem_bound hu).mpr ?_,carve_rect hu g hz⟩
  intro ε he
  rw [← film_ok z] at hy
  filter_upwards [(mem_bound_film hu).mp (deck_bound hz) ε he, mem_rect_film.mp (deck_rect hz),
    P.eventually_late.filter_mono hu, mem_wood.mp hy, (rt.ticks ht).filter_mono hu]
    with n hf hr hn hy' ht'
  refine bound_iff.mpr fun v => ?_
  rcases cost v with c|c
  · exact through g hn (by simp) c hr hf
  obtain ⟨b,r,hb,hr',hx,hxy,le⟩ := c
  rw [show ticks n 0 = 0 by simp [ticks]]
  refine ((bound_iff.mp hf v).fill_save _ P.many (hn.deg hr) (by simpa using tick_le g hn)
    hy' hx hb hxy hr').mono ?_
  rw [ink_w,hn.eq,ht']
  have c : n.factorial * B ≤ n.factorial * t - (ticks n s : ℝ) := by
    linarith [ticks_le n g.left,mul_le_mul_of_nonneg_left bg (fac_pos n).le]
  linarith only [mul_le_mul_of_nonneg_right c hr',mul_le_mul_of_nonneg_left le (fac_pos n).le]

/-- Proximity split. -/
theorem save (g : P.Intent F x s [] 0) (le : p ≤ q)
    (ht : 0 ≤ t) (rt : Ruler t) {B} (bg : B ≤ t-s)
    (cost : ∀ v, P.Charge x [] s v p q) {r}
    (bonus : ∀ v, P.Charge x [] s v p r ∨ P.Credit x y B v p r) :
    deck u F p a ⊓ P.wood u y t ≤ (deck u F q a ⊓ P.wood u x s) ⊔ deck u F r a := by
  rintro z ⟨hz,hy⟩
  have h := carve_deck hu g hz (by simp) cost
  exact AddSubgroup.mem_sup.mpr
    ⟨_,⟨(deck u F q a).sub_mem (deck_mono le hz) h, carve_here⟩,
      _,carve_save hu g hz hy ht rt bg bonus, sub_add_cancel _ _⟩

end Plank

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
