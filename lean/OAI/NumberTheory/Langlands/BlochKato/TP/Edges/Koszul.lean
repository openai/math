module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Palette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Bills
public import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Koszul left exactness for disjoint bills
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

open Wall

theorem step_nonneg (x) : Width.Nonneg (step x) :=
  (Width.nonneg_sq _).smul (by norm_num)

theorem sum_nonneg {d} (hd : 0 ≤ d) : Width.Nonneg (sumWidth d) :=
  (Width.nonneg_sq _).smul hd

theorem sum_add (d e) : sumWidth (d+e) = sumWidth d + sumWidth e :=
  add_smul ..

variable [Division] [TorsionData]
variable {U V W : Wid} {f g : Fn}

theorem Tests.move (h : Tests f U V) {U' V'} (e : V'-U' = V-U) : Tests f U' V' := by
  rw [Tests,e]; exact h

theorem Tests.neg (h : Tests f U V) : Tests (-f) U V := Submodule.neg_mem _ h

theorem Tests.mul [TorsionLaws] (h : Tests f V W) (k : Tests g U V) : Tests (f*g) U W := by
  simpa [Tests] using gamma_mul h k

theorem along_tests [TorsionLaws] {d s} (h : s ∈ unary d) (e : V-U = sumWidth d) :
    Tests (along s) U V := by
  rw [Tests,e]; exact along_mem h

theorem color_tests [TorsionLaws] {x} (e : V-U = step x) (i) : Tests (color x i) U V := by
  rw [Tests,e]; exact gamma_of_unary (col_mem _) _

namespace Canvas.Laws

variable {E : Point} {a : Canvas E} {G : Wid → Prop} (h : a.Laws G)
include h

theorem act_zero (hu : G U) (hv : G V) (u : a.X U) : a.act V 0 u = 0 := by
  have z : Tests 0 U V := Submodule.zero_mem _
  simpa using h.add hu hv z z u

theorem neg (hu : G U) (hv : G V) (hf : Tests f U V) (u : a.X U) :
    a.act V (-f) u = -a.act V f u := by
  rw [eq_neg_iff_add_eq_zero, ← h.add hu hv hf.neg hf, neg_add_cancel, h.act_zero hu hv]

theorem swap {Y} (hu : G U) (hv : G V) (hw : G W) (hy : G Y)
    (hf : Tests f U V) (hg : Tests g U W) (e : Y-W = V-U) (u : a.X U) :
    a.act Y g (a.act V f u) = a.act Y f (a.act W g u) := by
  have e' : Y-V = W-U := by rw [sub_eq_iff_eq_add.mp e]; abel
  rw [h.mul hu hv hy hf (hg.move e'), h.mul hu hw hy hg (hf.move e),mul_comm]

theorem step_up (hu : G U) (x : I → P) : G (U + Edges.step x) :=
  h.up hu (by simpa using step_nonneg x)

theorem extent (hu : G U) (x) {u v : a.X U}
    (e : ∀ i, a.act (U + Edges.step x) (color x i) u = a.act (U + Edges.step x) (color x i) v) :
    u = v :=
  sub_eq_zero.mp ((h.pair hu (add_sub_cancel_left _ _) (add_sub_cancel_left _ _)).inj _
    (fun i => by rw [map_sub, e, sub_self]))

variable [TorsionLaws]

private theorem expand {H} (hu : G U) (hv : G V) (hw : G W) (hh : G H)
    (hf : Tests f U V) (hg : Tests g U W) {p q : Fn}
    (hp : Tests p V H) (hq : Tests q W H) (u : a.X U) :
    a.act H (p*f+q*g) u = a.act H p (a.act V f u) + a.act H q (a.act W g u) := by
  rw [h.add hu hh (hp.mul hf) (hq.mul hg),
    h.mul hu hv hh hf hp,h.mul hu hw hh hg hq]

private theorem contract {Y H M} (hv : G V) (hw : G W) (hy : G Y) (hh : G H) (hm : G M)
    (hf : Tests f U V) (hg : Tests g U W) {p q : Fn}
    (hp : Tests p V H) (hq : Tests q W H)
    (e : Y-W = V-U) (em : M-H = V-U)
    (u : a.X V) (v : a.X W) (hmatch : a.act Y g u = a.act Y f v) :
    a.act M f (a.act H p u + a.act H q v) = a.act M (p*f+q*g) u := by
  have e' := sub_eq_iff_eq_add.mp e
  have e'' := sub_eq_iff_eq_add.mp em
  have b : Tests g V Y := hg.move (by rw [e']; abel)
  have c : Tests q Y M := hq.move (by rw [e',e'']; abel)
  rw [map_add,h.mul hv hh hm hp (hf.move em), h.swap hw hh hy hm hq (hf.move e)
    (by rw [e',e'']; abel), ←hmatch,h.mul hv hy hm b c,mul_comm p f,
    h.add hv hm ((hf.move em).mul hp) (c.mul b)]

omit h [TorsionLaws] in
structure Koszul (a : Canvas E) (U V W Y : Wid) (f g : Fn) : Prop where
  ext {u v : a.X U} (s : a.act V f u = a.act V f v)
    (t : a.act W g u = a.act W g v) : u = v
  lift {u : a.X V} {v : a.X W} (eq : a.act Y g u = a.act Y f v) :
    ∃ k : a.X U, a.act V f k = u ∧ a.act W g k = v

private theorem koszul_of {Y} (hu : G U) (hv : G V) (hw : G W) (hy : G Y)
    (hf : Tests f U V) (hg : Tests g U W) (e : Y-W = V-U)
    (x : I → P) (gen : ∀ i, ∃ p q, Tests p V (U + step x) ∧ Tests q W (U + step x) ∧
      p*f+q*g = color x i) :
    Koszul a U V W Y f g := by
  have hh := h.step_up hu x
  have vm := h.step_up hv x
  have wm := h.step_up hw x
  choose p q hp hq he using gen
  constructor
  · intro _ _ s t
    apply h.extent hu x
    intro i
    rw [← he i]
    simp only [h.expand hu hv hw hh hf hg (hp i) (hq i),s,t]
  intro u v eqn
  let z := fun i => a.act (U+step x) (p i) u + a.act (U+step x) (q i) v
  have l (i) : a.act (V+step x) f (z i) = a.act (V+step x) (color x i) u := by
    rw [←he]
    exact h.contract hv hw hy hh vm hf hg (hp i) (hq i) e (by abel) u v eqn
  have r (i) : a.act (W+step x) g (z i) = a.act (W+step x) (color x i) v := by
    dsimp [z]
    rw [←he, add_comm (p i*f), add_comm (a.act _ _ u)]
    exact h.contract hw hv hy hh wm hg hf (hq i) (hp i)
      (by rw [sub_eq_iff_eq_add.mp e]; abel) (by abel) v u eqn.symm
  have hk := h.step_up hh x
  have c (A : Wid) i : Tests (color x i) A (A+step x) :=
    color_tests (add_sub_cancel_left _ _) i
  have cross i j : a.act (U+step x+step x) (color x i) (z j) =
      a.act (U+step x+step x) (color x j) (z i) := by
    rw [← he i,h.expand hh vm wm hk (hf.move (by abel)) (hg.move (by abel))
      ((hp i).move (by abel)) ((hq i).move (by abel)), l,r]
    rw [h.swap hv vm hh hk (c V j) (hp i) (by abel),
      h.swap hw wm hh hk (c W j) (hq i) (by abel), ← map_add]
  obtain ⟨k,ek⟩ := (h.pair hu (add_sub_cancel_left _ _) (add_sub_cancel_left _ _)).lift z
    (cross false true)
  refine ⟨k,h.extent hv x (fun i => ?_),h.extent hw x (fun i => ?_)⟩
  · rw [h.swap hu hv hh vm hf (c U i) (by abel),ek,l]
  · rw [h.swap hu hw hh wm hg (c U i) (by abel),ek,r]

theorem koszul {d e s t Y} (hu : G U)
    (k : Coprime d e s t)
    (v : V-U = sumWidth d) (w : W-U = sumWidth e) (y : Y-W = V-U) :
    Koszul a U V W Y (along s) (along t) := by
  have hv : G V := h.up hu (by rw [v]; exact sum_nonneg k.snn)
  have hw : G W := h.up hu (by rw [w]; exact sum_nonneg k.tnn)
  have hy : G Y := h.up hw (by rw [y,v]; exact sum_nonneg k.snn)
  let m := d + e + 1
  let x : I → P := m • 1
  refine h.koszul_of hu hv hw hy (along_tests k.left v) (along_tests k.right w) y x ?_
  intro i
  have high : d + e < m^2 * 2 := by
    dsimp [m]
    nlinarith [k.snn,k.tnn,sq_nonneg (d+e)]
  have step' : step x = sumWidth (m^2 * 2) := by
    rw [step, sumWidth, Width.sq_smul, mul_comm, mul_smul]
  obtain ⟨p,hp,q,hq,g⟩ := k.generate _ high _ (unary_scale (col_mem i) m)
  refine ⟨along p, along q, along_tests hp ?_, along_tests hq ?_, ?_⟩
  · rw [step',sub_eq_iff_eq_add.mp v]
    simp [sumWidth,sub_smul]
    abel
  · rw [step',sub_eq_iff_eq_add.mp w]
    simp [sumWidth,sub_smul]
    abel
  · rw [mul_comm, mul_comm (along q)]
    funext b
    change (s*p+t*q) (b 0 + b 1 + b 2) = col i (x ⬝ᵥ b)
    rw [g]
    simp [x,dotProduct,Fin.sum_univ_succ,Rat.smul_def,mul_add,add_assoc]
