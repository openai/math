module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Stencil

/-! # Slanted readings

On an auxiliary plane, a remainder can be taken along each line X−sY=c
through depth r (slanted reading). The corresponding order condition
implies the grid total order there.

Slanted readings preserve a box skinny in the transverse direction.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker

variable {p : Nat.Primes}

namespace Plane
open FM

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C} (P : Plane W) {f : El W.room}
    {a b : Center p} {r : ℝ}

lemma tayY_of_point (h : f ∈ P.point a b r) (d) :
    P.padY.tay b.val d ❯ f ∈ P.padX.van a.val (r-d) := by
  let c := P.rect (.root a) (.root b)
  exact (c.vanX _).get (mem_top _)
    ((c.tayY (mem_top _) ((c.point r).gives h) d).and
     ((c.degY d).gives (P.padY.apply_tay ..)))
    (fun _ _ h => by linarith [h.1,h.2])

def line (s c : Center p) : Bow p := .graph 1 1 s c

lemma line_d (s c : Center p) (n) : (line s c).d n = 1 := rfl

lemma line_apply (s c : Center p) (n x y) :
    (line s c).apply n x y = x - s.val n * y - c.val n := by
  change x ^ 1 - (_ + _ * y ^ 1) = _
  ring

structure Cool : Prop where
  x (n : ℕ) : P.x.σ p n = cool p n
  y (n : ℕ) : P.y.σ p n = cool p n

namespace Cool

variable {P} (h : P.Cool)
include h

lemma swap : P.swap.Cool := ⟨h.y,h.x⟩

lemma valid (s c) : P.Valid (line s c) 1 :=
  ⟨zero_le_one,fun n => by rw [h.x,h.y,line_d,one_mul]; exact le_rfl⟩


lemma homog (s) : P.Homog (line s 0) 1 :=
  P.homog_graph _ _ _ zero_le_one (fun n => by rw [h.x,h.y,one_mul]; rfl)

lemma point_of_order {s c}
    (hh : ∀ᶠ n in atTop,
      Bound (cool p n) (a.val n - s.val n * b.val n - c.val n))
    (hf : f ∈ P.order (line s c) r) :
    f ∈ P.point a b r := by
  refine mem_of_le (P.test_mono ?_ le_rfl) hf
  filter_upwards [hh] with n hc
  intro x y hx
  rw [h.x,h.y] at hx
  rw [orderZone,line_apply,h.x,line_d,Nat.cast_one,mul_one]
  refine ⟨?_,(b.bound n).sub_iff.mp (hx.2.mono (cool_pos p n).le)⟩
  rw [show _ - s.val n * y - c.val n =
      (x - a.val n) - s.val n * (y - b.val n) +
      (a.val n - s.val n * b.val n - c.val n) by ring]
  exact (hx.1.sub (by simpa using (s.bound n).mul hx.2)).add hc

end Cool

lemma line_zero (c d) :
    P.order (line 0 c) d = P.padX.van c.val d := by
  rw [← W.order_root, ← P.order_rod]
  refine P.test_congr (Eventually.of_forall fun n x y => ?_) _
  rw [orderZone,line_apply,line_d]
  simp [orderZone,Bow.d,Bow.apply]


/-- Degree bound in Y in (X−sY,Y) coordinates. -/
def skinny (s : Center p) (d) :=
  P.test (fun n x y => Bound 0 (x - s.val n * y) ∧ Bound (- P.y.σ p n) y) (-d)

lemma skinny_zero (d) : P.skinny 0 d = P.padY.deg d := by
  rw [W.deg_cloud,P.test_y (fun n y => Bound (- P.y.σ p n) y)]
  simp [skinny]

lemma Lens.skinny {P : Plane W} {s b R} (l : P.Lens (line s b) R) (d) :
    l.chart.Face (P.skinny s d) (fun x => x true ≤ d) := by
  refine (l.test_as _ 0 (-1) _ (Eventually.of_forall fun n x y => ?_)).congr (by simp)
  simp only [region,line_apply,zero_mul,neg_one_mul,(b.bound n).sub_iff,
    R.big n (neg_nonpos.mpr (P.y.σ_pos p n).le)]

/-- A skinny box inside the full aperture simplex. -/
def strip (s : Center p) (d a) :=
  (P.padX.deg d ⊓ P.skinny s a) ⊓ P.total 1 P.y.A

namespace Cool

variable {P} (h : P.Cool) {s : Center p} {a d e : ℝ}
include h

abbrev side (s) := (h.valid s 0).full (.root 0)


lemma strip_size (s) (hd : 0 ≤ d) (ha : 0 ≤ a) (hx : d ≤ P.x.A)
    (hy : d + a ≤ P.y.A) :
    size (P.strip s d a) = d * a * P.density := by
  refine (h.side s).size_box (((h.side s).degX d).inf ((h.side s).skinny a))
    hd ha fun x hx0 hx1 => ?_
  refine ((h.valid s 0).domain ..).mpr ⟨⟨hx0,hx1.1.trans hx,?_⟩,?_⟩ <;>
    linarith [hx1.1,hx1.2]

lemma strip_total (hf : f ∈ P.strip s d a) : f ∈ P.total 1 (d+a) := by
  simp only [strip,FM.mem_inf] at hf
  let c := h.side s
  exact (c.total (h.valid s 0) _).get hf.2
    (((c.degX d).gives hf.1.1).and ((c.skinny a).gives hf.1.2))
    (fun _ _ h => by simpa using add_le_add h.1 h.2)

lemma strip_of_total (s) (hf : f ∈ P.total 1 a) (hd : a ≤ d) (ha : a ≤ P.y.A) :
    f ∈ P.strip s d a := by
  let c := h.side s
  have hf' := mem_of_le (P.total_mono _ ha) hf
  refine FM.mem_inf.mpr ⟨((c.degX d).inf (c.skinny a)).get hf'
    ((c.total (h.valid s 0) a).gives hf) ?_,hf'⟩
  intro x hx hxa
  obtain ⟨⟨⟨hx,hy⟩,_⟩,_⟩ := (c.mem_domain x).mp hx
  constructor <;> linarith


lemma strip_read (s c) (d a r) :
    Sends (P.remainder (line s c) 1 r) (P.strip s d a) (P.strip s r a) := by
  let hv := h.valid s c
  intro f hf
  simp only [strip,FM.mem_inf] at *
  exact ⟨⟨hv.remainder_low ..,
    hv.preserves _ hf.2 ((hv.full (.root 0)).skinny a) hf.1.2⟩, hv.remainder_full ..⟩

lemma strip_chop (s d a e) :
    Pres (P.chop 1 e) (P.strip s d a) := by
  intro f hf
  let c := h.side s
  let hu := (c.degX d).inf (c.skinny a)
  rw [strip,FM.mem_inf] at *
  have ht := P.chop_total zero_le_one hf.2 e
  exact ⟨hu.take ht (c.chop (h.homog s) hf.2 (hu.gives hf.1) e),ht⟩

lemma strip_order (hf : f ∈ P.strip s d a) (he : f ∈ P.initial 1 e) :
    f ∈ P.order (line s 0) (e-a) := by
  simp only [strip,FM.mem_inf] at hf
  let c := h.side s
  exact (c.order _).get hf.2
    (((c.skinny a).gives hf.1.2).and ((c.initial (h.homog s) e).gives he))
    (fun _ _ h => by linarith [h.1,h.2])


lemma initial_of_order (hf : f ∈ P.total 1 P.y.A) (ho : f ∈ P.order (line s 0) e) :
    f ∈ P.initial 1 e := by
  let c := h.side s
  refine (c.initial (h.homog s) _).get hf ((c.order e).gives ho)
    fun x hx hxe => ?_
  simpa using hxe.trans (le_add_of_nonneg_right (show 0 ≤ x true from hx.1.1 true))

end Cool

lemma total_le_degX (d) : P.total 1 d ≤ P.padX.deg d :=
  (P.total_swap d).symm.le.trans (P.swap.total_le_degY zero_le_one d)

lemma van_of_line_zero (hf : f ∈ P.order (line 0 a) r) :
    f ∈ P.padX.van a.val r :=
  mem_of_le (P.line_zero a r).le hf

end Plane
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
