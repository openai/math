module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.TrillScale

/-!
# Reading the prism faces
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat Common.Hodge Marker Set
open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C}

open Trill Trill.Ax
namespace Triple

variable (D : Triple W)

lemma raw_face (a d e r) :
    D.full.Face (D.test (raw a d e) r) (fun v => r ≤ a * v χ + d * v τ + e * v ζ) := by
  have h (n x t z) : raw (p := p) a d e n x t z ↔
      region (.blank p) 0 0 a d e n x t z := by
    simp [raw, region, Graph.blank, Graph.fn]
  rw [D.congr h, ← D.ray]
  exact (D.full.face_ray _).congr (by simp [Clip.holds,dot])

lemma credit_full (q c d) :
    D.full.Face (D.credit q c d) (fun v => q * v χ + v τ + c * v ζ ≤ d) :=
  (D.raw_face ..).congr (by simp [← neg_add,-neg_add_rev])

lemma degX (d) : (W.pad D.X).deg d = D.test (raw (-1) 0 0) (-d) := by
  rw [W.deg_cloud, D.test_x (fun n x => Bound (-D.X.σ p n) x)]
  exact D.congr (by simp [raw,D.coolX]) _

lemma x_full (d) : D.full.Face ((W.pad D.X).deg d) (fun v => v χ ≤ d) := by
  rw [D.degX]
  exact (D.raw_face ..).congr (by simp)

lemma t_full (d) : D.full.Face (D.P.padX.deg d) (fun v => v τ ≤ d) := by
  rw [W.deg_cloud, D.P.test_x (fun n y => Bound (-D.P.x.σ p n) y), D.test_plane]
  rw [D.congr (V := raw 0 (-1) 0) (by simp [raw,D.coolP.x])]
  exact (D.raw_face ..).congr (by simp)

lemma z_full (d) : D.full.Face (D.P.padY.deg d) (fun v => v ζ ≤ d) := by
  rw [W.deg_cloud, D.P.test_y (fun n y => Bound (-D.P.y.σ p n) y), D.test_plane]
  rw [D.congr (V := raw 0 0 (-1)) (by simp [raw,D.coolP.y])]
  exact (D.raw_face ..).congr (by simp)

lemma total_full (d) : D.full.Face (D.P.total 1 d) (fun v => v τ + v ζ ≤ d) := by
  rw [Plane.total, D.test_plane, D.congr (V := raw 0 (-1) (-1))
    (by simp [raw,Plane.raw,D.coolP.x,D.coolP.y])]
  exact (D.raw_face ..).congr (by simp [← neg_add,-neg_add_rev])

variable (G : Graph p) (s b : Center p)

lemma region_face (a d e r) :
    (D.chart G s b).Face (D.test (region G s b a d e) r)
      (fun v => r ≤ a * v χ + d * v τ + e * v ζ) := by
  rw [← D.ray]
  exact ((D.chart G s b).face_ray _).congr (by simp [Clip.holds,dot])

lemma credit_face {c : ℝ} (hc : c ≤ 1) (d) :
    (D.chart G s b).Face (D.credit G.Q c d) (fun v => G.Q * v χ + v τ + c * v ζ ≤ d) := by
  rw [credit, ← D.congr (region_raw G s b hc)]
  exact (D.region_face ..).congr (by simp [← neg_add,-neg_add_rev])

lemma x_face (d) :
    (D.chart G s b).Face ((W.pad D.X).deg d) (fun v => v χ ≤ d) := by
  have h (n x t z) : raw (-1) 0 0 n x t z ↔ region G s b (-1) 0 0 n x t z := by
    simp only [raw,region,zero_mul,neg_one_mul]
    rw [← and_assoc, ← and_assoc]
    refine and_congr_left fun hz => ?_
    rw [(Graph.line _ _ _ le_rfl hz).sub_iff]
    exact and_congr_left fun ht => ((G.unit n ht hz).mono
      (neg_nonpos.mpr (cool_pos ..).le)).sub_iff.symm
  rw [D.degX,D.congr h]
  exact (D.region_face ..).congr (by simp)

def order := D.test (fun n x t z => Bound (cool p n) (x - G.fn n t z) ∧ Bound 0 t ∧ Bound 0 z)

lemma order_face (d) :
    (D.chart G s b).Face (D.order G d) (fun v => d ≤ v χ) := by
  rw [order, D.congr (V := region G s b 1 0 0)]
  · exact (D.region_face ..).congr (by simp)
  intro n x t z
  simp only [region, one_mul, zero_mul]
  exact and_congr_right' (and_congr_left fun hz => (Graph.line _ _ _ le_rfl hz).sub_iff.symm)

lemma blade (a) : (D.chart G s b).Blade ((W.pad D.X).deg a) (D.order G a) :=
  Chart.Face.blade_axis χ a (D.x_face ..) (D.order_face ..)

lemma line_face (r) :
    (D.chart G s b).Face (D.P.order (Plane.line s b) r) (fun v => r ≤ v τ) := by
  rw [Plane.order, D.test_plane, D.congr (V := region G s b 0 1 0)]
  · exact (D.region_face ..).congr (by simp)
  intro n x t z
  unfold Plane.orderZone region
  rw [D.coolP.x,show (Plane.line s b).d n = 1 from rfl,Nat.cast_one,mul_one,
    zero_mul,one_mul,Plane.line_apply,sub_sub,add_comm]
  refine and_congr_left fun ⟨ht,hz⟩ => (G.unit n ?_ hz).sub_iff.symm
  exact (Graph.line _ _ _ le_rfl hz).sub_iff.mp (ht.mono (cool_pos ..).le)

variable {f g : El W.room}

/-- Prism fits the degree box. T,Z have different apertures; the tariff
on Z is discounted by T/Z. This is important when input Z degree is much
larger than the T aperture, even though both are fixed in secondary units. -/
lemma fit {δ d e} (h : G.Q * d + δ + D.rate * e ≤ D.T)
    (hx : f ∈ (W.pad D.X).deg d)
    (ht : f ∈ D.P.padX.deg δ)
    (hz : f ∈ D.P.padY.deg e) :
    f ∈ D.prism G := by
  refine (D.credit_full ..).get (mem_top _)
    ((((D.x_full _).gives hx).and ((D.t_full _).gives ht)).and ((D.z_full _).gives hz)) ?_
  rintro v _ ⟨⟨x,t⟩,z⟩
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left x (Nat.cast_nonneg _)) t)
    (mul_le_mul_of_nonneg_left z D.rate_pos.le)).trans h

structure Splits (a : ℝ) (f g : El W.room) : Prop where
  dom : f ∈ D.prism G
  cod : g ∈ D.prism G
  deg : g ∈ (W.pad D.X).deg a
  high : f - g ∈ D.order G a

lemma exists_split (a) (hf : f ∈ D.prism G) : ∃ g, D.Splits G a f g := by
  obtain ⟨g,hg,hx,he⟩ := (D.blade G 0 0 a).exists_part hf
  exact ⟨g,hf,hg,hx,he⟩

namespace Splits
variable {D G} {a : ℝ} (h : D.Splits G a f g)
include h

lemma sub {v : El W.room} (hv : v ∈ D.prism G) (hx : v ∈ (W.pad D.X).deg a) :
    D.Splits G a (f - v) (g - v) :=
  ⟨Subobject.sub_mem _ h.dom hv, Subobject.sub_mem _ h.cod hv,
    Subobject.sub_mem _ h.deg hx, by simpa using h.high⟩

lemma credit {c r} (hc : c ≤ 1) (hf : f ∈ D.credit G.Q c r) : g ∈ D.credit G.Q c r :=
  (D.credit_face G 0 0 hc r).take h.cod ((D.blade ..).preserves h.dom h.deg h.high
    ((D.credit_face G 0 0 hc r).gives hf))

lemma short {d δ} (hx : f ∈ (W.pad D.X).deg d) (ht : f ∈ D.P.padX.deg δ) :
    g ∈ D.P.padX.deg (G.Q * d + δ) := by
  have hf : f ∈ D.credit G.Q 0 (G.Q * d + δ) := by
    refine (D.credit_full ..).get (mem_top _)
      (((D.x_full _).gives hx).and ((D.t_full _).gives ht)) ?_
    rintro v _ ⟨x,t⟩
    simpa using add_le_add (mul_le_mul_of_nonneg_left x (Nat.cast_nonneg G.Q)) t
  refine (D.t_full _).get (mem_top _)
    ((D.credit_full ..).gives (h.credit zero_le_one hf)) ?_
  intro v hv e
  have := mul_nonneg (Nat.cast_nonneg G.Q) (hv.1.1 χ)
  linarith

lemma total {d r} (hx : f ∈ (W.pad D.X).deg d) (ht : f ∈ D.P.total 1 r) :
    g ∈ D.P.total 1 (G.Q * d + r) := by
  have hf : f ∈ D.credit G.Q 1 (G.Q * d + r) := by
    refine (D.credit_full ..).get (mem_top _)
      (((D.x_full _).gives hx).and ((D.total_full _).gives ht)) ?_
    rintro v _ ⟨x,t⟩
    simpa [add_assoc] using add_le_add (mul_le_mul_of_nonneg_left x (Nat.cast_nonneg G.Q)) t
  refine (D.total_full _).get (mem_top _)
    ((D.credit_full ..).gives (h.credit le_rfl hf)) ?_
  intro v hv e
  have := mul_nonneg (Nat.cast_nonneg G.Q) (hv.1.1 χ)
  linarith

lemma through (hq : 0 < (G.Q : ℝ)) {d r}
    (hf : f ∈ D.test (region G s b 1 (G.Q : ℝ)⁻¹ 0) d) (hr : r ≤ G.Q * (d - a)) :
    g ∈ D.P.order (Plane.line s b) r := by
  refine (D.line_face ..).get h.cod
    (((D.blade ..).preserves h.dom h.deg h.high ((D.region_face ..).gives hf)).and
      ((D.x_face ..).gives h.deg)) ?_
  rintro v _ ⟨e,x⟩
  refine hr.trans ((le_inv_mul_iff₀ hq).mp ?_)
  linarith

end Splits

end Triple

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
