module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Gold

/-! # An expense certificate for a projector via a triangle -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk
variable {D : Desk}
open Cap ED Scale

/-- Certificate for a single balanced projection.
Given L at s, R at t, use the whole triangle at s+t
as middle shape for packing. -/
structure Clasp (c d : D.U) (L R : D.RShape) (s t : ℝ) : Prop where
  le : c ≤ d
  left : PlaysWell L
  right : PlaysWell R
  hs : 0 ≤ s
  ht : 0 ≤ t
  beam : D.Beam c (L.triangle R) d (s+t)
  width (I : Band) (hi : I.Pos) {δ : ℝ} (hδ : 0 ≤ δ) (hk : δ ≤ 1) :
    D.E.h (↑(L.cone I d s ⊓ R.cone I d (t-δ*t)) : Set D.R) {0} ≤
      ENNReal.ofReal (δ * D.size d * I.mass 0)

namespace Clasp

private theorem retain {V : Type} [AddCommGroup V]
    {X Y : ℝ → AddSubgroup V} (h : Antitone X) (k : Antitone Y)
    {v u : V} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hv : v ∈ tri X Y (s+t)) (hu : u ∈ X s) (hr : v-u ∈ Y t) :
    u ∈ tri X Y (s+t) := by
  obtain ⟨-,hh,hv⟩ := mem_tri.mp hv
  refine mem_tri.mpr ⟨h hs hu, by simpa using (Y 0).sub_mem hh (k ht hr), ?_⟩
  intro i j hi hj hij
  by_cases e : i ≤ s
  · exact AddSubgroup.mem_sup_left (h e hu)
  · simpa using (X i ⊔ Y j).sub_mem (hv i j hi hj hij)
      (AddSubgroup.mem_sup_right (k (by linarith) hr))

private def tilt (X : D.RShape) (r : ℝ) := X.change (fun t : ℝ => t • r)

private theorem tilt_regular {X : D.RShape} (h : X.Regular) {r : ℝ}
    (hr : 0 ≤ r) : (tilt X r).Regular :=
  h.change (Shape.rate_smul hr)

private theorem tilt_cone {X : D.RShape} (h : X.Regular) {r : ℝ}
    (hr : 0 ≤ r) (I d) : (tilt X r).cone I d 1 = X.cone I d r := by
  rw [tilt,h.change_cone (Shape.rate_smul hr),posPart_eq_self.mpr zero_le_one,one_smul]

private theorem tilt_pulse {X : D.RShape} (h : X.Regular) {r : ℝ}
    (hr : 0 ≤ r) (G : Type) [AddCommGroup G] (d) :
    (tilt X r).pulse G d 1 = X.pulse G d r :=
  Shape.pulse_eq (tilt_cone h hr ..)

variable {c d : D.U} {L R : D.RShape} {s t : ℝ} (h : Clasp c d L R s t)

private def knot (_ : Clasp c d L R s t) : Pack D.B Unit Unit where
  L := tilt L s
  v := d
  F _ := tilt (L.triangle R) (s+t)
  u _ := d
  T _ _ := tilt R t
  D _ _ := {d}

private theorem thin : h.knot.Width D.E (D.size d) where
  nonneg := D.size_nonneg _
  bound I _ hi δ hδ hk := by
    refine (D.E.h_mono ?_ le_rfl).trans (h.width I hi hδ.le hk.le)
    rintro x ⟨hl,hr⟩
    change x ∈ (tilt L s).cone I d 1 at hl
    obtain ⟨e,he,hr⟩ := hr () ()
    change e = d at he
    subst e
    rw [tilt_cone h.left.reg h.hs] at hl
    change x ∈ (tilt R t).cone I d (1-δ) at hr
    rw [tilt,h.right.reg.change_cone (Shape.rate_smul h.ht),
      posPart_eq_self.mpr (sub_nonneg.mpr hk.le), smul_eq_mul,sub_mul,one_mul] at hr
    exact ⟨hl,hr⟩

variable [RadAPI]
include h

private theorem mid : PlaysWell (L.triangle R) := h.left.tri h.right

private theorem regular : h.knot.Regular where
  left := tilt_regular h.left.reg h.hs
  mid _ := tilt_regular h.mid.reg (add_nonneg h.hs h.ht)
  test _ _ := tilt_regular h.right.reg h.ht
  directed _ _ := by
    intro a ha b hb
    change a = d at ha
    change b = d at hb
    exact ⟨d,rfl,le_of_eq ha,le_of_eq hb⟩
  reaches _ _ := ⟨d,rfl,le_rfl⟩

private theorem interp {b} (hb : 0 ≤ b) : h.knot.Interpolates b := by
  intro I _ _ x hx
  have e : (tilt (L.triangle R) (s+t)).cone I d 1 =
      tri (L.cone I d) (R.cone I d) (s+t) :=
    (tilt_cone h.mid.reg (add_nonneg h.hs h.ht) I d).trans
      (h.left.triangle_cone h.right I d _)
  have hv := e.le (hx ())
  have l := h.left.coast_cone .id I d
  have r := h.right.coast_cone .id I d
  obtain ⟨y,hy,z,hz,g⟩ := AddSubgroup.mem_sup.mp (l.split r le_rfl hv)
  have ht : x () - y ∈ R.cone I d t := by rwa [← g,add_sub_cancel_left]
  refine ⟨y, (tilt_cone h.left.reg h.hs I d).ge hy,
    fun _ => e.ge (retain l.anti r.anti h.hs h.ht hv hy ht), fun _ _ => ⟨d,rfl,?_⟩⟩
  exact (h.regular.test () ()).cone_mono le_rfl le_rfl (sub_le_self _ hb)
    ((tilt_cone h.right.reg h.ht I d).ge ht)

variable [Algebra K0 D.R] [Quartic] [Package] [D.B.Scalar] [SMulCommClass K0 D.E.R D.R]
  {m : ℕ} [NeZero m]

private theorem force (pack : Pack.Statement)
    {r : ℝ} {x y : Pulse D.B (J m)} (hx : D.B.Gauge c r x)
    (hy : y ∈ L.pulse (J m) d s)
    (hz : x-y ∈ R.pulse (J m) d t)
    {H : ℝ} (hH : 1 < H) (hr : 0 < r) :
    D.E.Force (32 * D.size d / H) (fun g => D.B.Gauge d (100 * H * r) (g • y)) := by
  have hv := h.beam.pulse h.mid.reg hx.2.1
  refine pack D.E h.knot h.regular h.thin hH hr (h.interp (sq_nonneg _)) ?_ (.inl ?_)
  · refine ⟨(tilt_pulse h.left.reg h.hs _ _).ge hy, fun _ =>
      (tilt_pulse h.mid.reg (add_nonneg h.hs h.ht) (J m) d).ge ?_⟩
    rw [h.left.triangle_pulse D.exc.radial h.right D.exc.luminous.shimmers] at hv ⊢
    exact retain (h.left.coast_pulse (J m) .id d).anti
      (h.right.coast_pulse (J m) .id d).anti h.hs h.ht hv hy hz
  · intro _
    refine ⟨c,h.le,Shape.sensor_le ?_,x,hx,fun _ => ⟨d,rfl,?_⟩⟩
    · change (Shape.flat D.B ℝ).cone Band.unit c 0 ≤
        (tilt (L.triangle R) (s+t)).cone Band.unit d 1
      rw [tilt_cone h.mid.reg (add_nonneg h.hs h.ht),
        Shape.cone,Shape.flat_family]
      exact h.beam.pass h.mid.reg
    · have hz' : y-x ∈ R.pulse (J m) d t := by
        simpa using (R.pulse (J m) d t).neg_mem hz
      exact (h.regular.test () ()).pulse_mono le_rfl
        (sub_le_self _ (sq_nonneg _)) ((tilt_pulse h.right.reg h.ht _ d).ge hz')

theorem tab (pack : Pack.Statement) (hd : Damp d)
    {i} {A : D.keyboard i}
    (identify : ∀ (x : D.leaves (Coef.pair m)) (u : D.Folio (Coef.pair m)),
      x.val ∈ D.page c →
      u ∈ test L d s → D.interpret _ x - u ∈ test R d t →
      D.interpret _ (D.run i _ A x) = u) :
    D.Tab m i A c d 21 1 := by
  intro H hH
  have hsize := D.size_nonneg d
  have : 0 < H := by linarith
  let H' := H^21 / 100
  have h' : 7680 * H ≤ H' := by
    unfold H'
    rw [pow_succ,le_div_iff₀ (by norm_num : (0:ℝ) < 100),mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (7680:ℝ)*100 ≤ 2^20).trans
      (pow_le_pow_left₀ (by norm_num) hH 20)) this.le
  have h'1 : 1 < H' := by linarith
  refine ⟨one_le_pow₀ (by linarith), by positivity, fun r hr => Point.Force.h_le ?_⟩
  intro x hx
  have hg : D.B.Gauge c r x.val := hx
  have hv : x.val ∈ D.page c := hg.2.1
  have ht : D.interpret _ x ∈ test (L.triangle R) d (s+t) :=
    h.beam.pulse h.mid.reg hv
  obtain ⟨u,hu,hz⟩ := h.left.split h.right hd ht s t le_rfl
  have eq := identify x u hv hu hz
  subst u
  let y := D.run i _ A x
  have hy := h.force pack hg (y := y.val) hu hz h'1 (by linarith)
  rw [show 100*H' = H^21 by unfold H'; ring] at hy
  refine (hy.mono ?_).imp ?_
  · rw [one_mul,div_le_div_iff₀ (by linarith : 0 < H') (by positivity : 0 < 240*H)]
    exact (show _ = D.size d * (7680 * H) by ring).trans_le
      (mul_le_mul_of_nonneg_left h' hsize)
  · intro g hg
    change D.run i _ A (g • x) ∈ D.penBall m d _
    rw [D.E.equivar_linearMap (D.run i _ A)]
    exact hg

end Clasp

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
