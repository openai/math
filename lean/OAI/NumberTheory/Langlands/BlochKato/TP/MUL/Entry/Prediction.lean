module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Manifest
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Stencil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Album
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Read
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Accuracy

/-!
# Predictions

To build a raw writer, we will predict the required output after further
restriction to each pair of buoys. For each trimmed tooth we know its label
`z`; assign labels to cell pairs making them agree at every incidence with
teeth. The prediction is the corresponding stencil operator, further cut
by the edge and paying the fee.

These predictions will be realized by stitching on high taps; they'll be
compatible on the whole edge slot by operator assembly. Here we collect
the predicates and provide focused incidence and fill calculations, in
particular showing that when rounding a legible packet we can fill compatibly
with the rounding of the labels on cell pairs.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale

open Filter

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}

namespace Entry

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

variable (p : Entry I K) (d : Duo I K)

/-- The chart after marking and cutting. -/
def cut : Set (HD I K) := insert p.wall d.cuts

theorem cuts_subset : d.cuts ⊆ p.cut d := Set.subset_insert ..

theorem wall_subset : {p.wall} ⊆ p.cut d :=
  Set.singleton_subset_iff.mpr (Set.mem_insert _ _)

def Aligned : Prop := d.x = p.x ∧ d.y = p.y

def Clear : Prop :=
  ∀ᶠ n in uf.f, ∀ i, Focused (p.brush.c n i) (d.a.lace d.u n i) (d.b.lace d.u n i)

def Fills (z : Zrows p.brush.teeth) (w : Zrows d.cells) : Prop :=
  ∀ᶠ n in uf.f, ∀ i j k t,
    Light.Spots ((d.a.lace d.u n i).cell j) ((d.b.lace d.u n i).cell k)
      ((p.brush.c n i).F t) →
    w n ⟨i,j,k⟩ = z n ⟨i,t⟩

variable {p d} {r : Rates K}

private def Clear.crosswalk (h : p.Clear d) : Crosswalk p.brush.teeth d.cells where
  sees n x y :=
    ∃ i j k t, x = ⟨i,j,k⟩ ∧ y = ⟨i,t⟩ ∧
      Light.Spots ((d.a.lace d.u n i).cell j) ((d.b.lace d.u n i).cell k)
        ((p.brush.c n i).F t)
  unique := by
    filter_upwards [show _ from h] with n hn
    rintro _ _ _ ⟨i,j,k,t,rfl,rfl,s⟩ ⟨i',j',k',t',e,rfl,s'⟩
    cases e
    have e' : t = t' := hn i j k s s'
    cases e'
    rfl

private lemma Clear.of_extends (h : p.Clear d) {z w} (g : h.crosswalk.Extends z w) :
    p.Fills d z w :=
  g.mono fun _ f _ _ _ _ s => f _ _ ⟨_,_,_,_,rfl,rfl,s⟩

theorem Clear.small (h : p.Clear d) {z : Zrows p.brush.teeth} (t : HR)
    (k : ∀ a : Selector p.brush.teeth, QP ((a.eval z).intReal * t)) :
    ∃ w, p.Fills d z w ∧ ∀ a : Selector d.cells, QP ((a.eval w).intReal * t) := by
  obtain ⟨_,e,s⟩ := h.crosswalk.small t k
  exact ⟨_,h.of_extends e,s⟩

theorem Clear.round (h : p.Clear d) {z : Zrows p.brush.teeth} {D v}
    (k : Round D z v) :
    ∃ w y, p.Fills d z w ∧ Round D w y := by
  obtain ⟨w,e,b⟩ := h.small (z := z) D.intReal⁻¹ fun a => by
    rw [← div_eq_mul_inv]; exact k.bound a
  let f : ∀ n, d.cells n → ℝ := fun n j => (w n j : ℝ) / (D.rep n : ℝ)
  have hf (a : Selector d.cells) : (a.eval w).intReal / D.intReal = a.eval f := by
    ultra [a.large,a.eval_eq w,a.eval_eq f] with n hn hw hf
    rw [hw hn,hf hn]
  have hqp : f ∈ Aqp d.cells := mem_Aqp.mpr fun a => by
    rw [← hf a, div_eq_mul_inv]
    exact b a
  refine ⟨w,⟨f,hqp⟩,e,k.den,fun a => ?_⟩
  rw [hf a]
  change QP (Q.intReal * (a.eval f - a.eval f))
  rw [sub_self,mul_zero]
  exact qp_zero

theorem Clear.fills (h : p.Clear d) (z : Zrows p.brush.teeth) :
    ∃ w, p.Fills d z w := by
  obtain ⟨w,e,-⟩ := h.small (z := z) 0 fun _ => by rw [mul_zero]; exact qp_zero
  exact ⟨w,e⟩

end
variable {p : Entry I K} {d : Duo I K} {r : Rates K}

theorem Valid.eventually_clear [∀ n, Finite (I n)] (h : p.Valid r) (a : FocusAPI K) :
    ∀ᶠ u in atTop, ∀ d : Duo I K, d.u = u → p.Clear d := by
  filter_upwards [a.eventually_focused h.2] with u hu
  rintro d rfl
  exact hu.mono fun _ k i => k i d.a d.b

private lemma blur : ∀ᶠ n in uf.f, (q n:ℝ) * Pixel.blur n ≤ 1 := by
  have e := Pixel.blur_space' (x := fun _ => 1) qp_one 1
  filter_upwards [e] with n h
  rw [abs_one, one_mul, pow_one, ← one_div] at h
  exact (le_div_iff₀' (by unfold q; positivity)).mp h

theorem Valid.eventually_fills [∀ n, Finite (I n)] (h : p.Valid r) (a : FocusAPI K)
    {D z v} (hd : Q.intReal ≤ D.intReal) (g : Round D z v)
    {f} (t : p.Exhibits v f) :
    ∀ᶠ u in atTop, ∀ d : Duo I K, d.u = u → ∀ y, d.Labels f y →
      ∃ w, p.Fills d z w ∧ Round D w y := by
  filter_upwards [h.eventually_clear a, a.eventually_legible h.2 t.1] with u clear legible
  rintro d rfl y hy
  have c := clear d rfl
  have near : ∀ᶠ n in uf.f, ∀ j i, c.crosswalk.sees n j i →
      q n * |y.val n j - v.val n i| ≤ 1 := by
    unfold Duo.Labels at hy
    filter_upwards [hy, t.2, legible, blur] with n yy vv L b
    rintro _ _ ⟨i,j,k,m,rfl,rfl,s⟩
    rw [yy,vv]
    have e := L i d.a d.b _ _ _ s
    rw [div_eq_mul_inv] at e
    exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans b
  obtain ⟨_,e,r⟩ := c.crosswalk.fills hd g near
  exact ⟨_,c.of_extends e,r⟩

variable (p)

/-- The raw prediction at one cell arrangement. -/
def expect (h : 0 ≤ p.fee) (S : Stencil F)
    (d : Duo I K) (w : Zrows d.cells) : F.Op F (p.cut d) p.fee :=
  ((S.ink d w).cut (p.cuts_subset d)).pay h

/-- Cases of the album. -/
inductive Page (h : 0 ≤ p.fee) (S : Stencil F) (z : Zrows p.brush.teeth) :
    {L : Set (HD I K)} → F.Op F L p.fee → Prop where
  | showPage (d : Duo I K) (e : p.Aligned d)
      (w : Zrows d.cells) (k : p.Fills d z w) :
      Page h S z (p.expect h S d w)

def predictions (h : 0 ≤ p.fee) (S : Stencil F) (z : Zrows p.brush.teeth) :
    Fabric.Op.Album F F p.fee :=
  ⟨p.Page h S z⟩

/-- Correct prediction behavior of the raw writer for these labels. -/
def Predicts (h : 0 ≤ p.fee) (S : Stencil F)
    (z : Zrows p.brush.teeth) (o : F.Op F {p.wall} p.fee) : Prop :=
  ∀ d, p.Aligned d → ∀ w, p.Fills d z w →
    o.cut (p.wall_subset d) = p.expect h S d w

end Entry
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
