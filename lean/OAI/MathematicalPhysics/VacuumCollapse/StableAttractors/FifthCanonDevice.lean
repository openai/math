module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonRay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Helix
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spectrometer construction

Internal file. We derive the Observe API and the coarse estimates
used in Spectrum. Main parts:

- Polynomial algebra of the helicity readouts. `cellChart` re-interfaces
  `readChart` as a fixed local stencil, linear in cell data.
- Symbol estimates in the setting of one beam (`Device.Panel`) and its
  variation (`Device.Edit`).
- Response coefficients `N`, reset and rephased variation `D`, and the
  observation device `obs`. Finite tray of words through degree d0.
- Symbol estimates on these coefficients; ray primitives; bias stencil.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

namespace Fifth.Canon
open scoped Dominance Est Price
open Ep (K)
open ER
open scoped EstAuto

namespace Helix

/-! ## Polynomial algebra of readings -/

section
open scoped ER.PolyRel.Tactic
variable (b : Base) (s : Sight) (fr : PolFrame) (δ : Base) (c : GFix)
variable (p h : Bool) (k : ℝ) (x : X 4)

lemma read_linear : IsLinearMap ℂ (read b s fr p h k x) := by
  unfold read Function.comp
  polylinear

lemma readChart_linear : IsLinearMap ℂ (readChart b s fr δ c h x) := by
  unfold readChart Function.comp
  dsimp only
  polylinear

open scoped ComplexConjugate

lemma conj_imag : conj (imag p) = imag (!p) := by cases p <;> simp [imag]

lemma star_read (a : FaceJet) :
    star (read b s fr p h k x a) = read b s fr (!p) (!h) k x (star a) := by
  unfold read
  polygraph (starRingEnd ℂ)
  all_goals simp only [PolyRel.graph, Function.comp_apply, up, Complex.conj_ofReal,
    map_inv₀, map_mul, conj_imag]

lemma star_readChart (a : FaceJet) :
    star (readChart b s fr δ c h x a) = readChart b s fr δ c (!h) x (star a) := by
  dsimp only [readChart]
  polygraph (starRingEnd ℂ)
  all_goals simp only [PolyRel.graph, Function.comp_apply, up, Complex.conj_ofReal, conj_imag]

/-- Local stencil inputs: variation of rescaled metric and scale (before adjusting),
and `(v(x), dv(x), d)` from chart/scale adjustment. -/
abbrev Cell := (Ten ℝ × ℝ) × (X 4 × Four (X 4) × ℝ)

def cell : Cell :=
  ((δ.g x, δ.s x), c.v x, grad4 c.v x, c.d)

def cellL (q : Cell) : ℝ := q.2.2.2 + q.1.2 / b.s x

def cellMetric (q : Cell) : Ten ℝ :=
  q.1.1 + (Raw.J (b.g x) (grad4 b.g x) (Raw.z (b.a x)) q.2.1 q.2.2.1 +
    cellL b x q • b.g x)

def cellChart (q : Cell) (a : FaceJet) : ℂ :=
  let es := up ∘ fr.e x
  chart (up (cellMetric b x q)) (up q.2.1) (up ∘ q.2.2.1)
    (cellL b x q) (up (Raw.z (b.a x))) (up (s.cov x))
    (up ∘ grad4 s.cov x) (up (fr.n x)) es (circ (imag h) es)
    (a none) (a ∘ some)

/-- Using a cell agrees definitionally with the original `readChart`. -/
lemma cellChart_eq :
    cellChart b s fr h x (cell δ c x) = readChart b s fr δ c h x := rfl

lemma cellL_linear : IsLinearMap ℝ (cellL b x) := by
  unfold cellL
  simp_rw [div_eq_mul_inv]
  polylinear

lemma cellMetric_linear : IsLinearMap ℝ (cellMetric b x) := by
  unfold cellMetric
  polylinear
  exact cellL_linear ..

lemma cellChart_input (a : FaceJet) : IsLinearMap ℝ (fun q => cellChart b s fr h x q a) := by
  let es := up ∘ fr.e x
  let f (w : Ten ℂ × Four ℂ × Four (Four ℂ) × ℂ) :=
    chart w.1 w.2.1 w.2.2.1 w.2.2.2 (up (Raw.z (b.a x))) (up (s.cov x))
      (up ∘ grad4 s.cov x) (up (fr.n x)) es (circ (imag h) es)
      (a none) (a ∘ some)
  have hf : IsLinearMap ℂ f := by unfold f; polylinear
  let g (q : Cell) : Ten ℂ × Four ℂ × Four (Four ℂ) × ℂ :=
    (up (cellMetric b x q), up q.2.1, up ∘ q.2.2.1, cellL b x q)
  have hg : IsLinearMap ℝ g := by
    constructor
    · intro p q
      unfold g
      rw [(cellMetric_linear b x).map_add, (cellL_linear b x).map_add]
      ext <;> simp [up]
    · intro r p
      unfold g
      rw [(cellMetric_linear b x).map_smul, (cellL_linear b x).map_smul]
      ext <;> simp [up]
  exact (((hf.mk' _).restrictScalars ℝ).comp (hg.mk' _)).isLinear

lemma cell_zero : cell 0 0 x = 0 := by
  have h : grad4 (fun _ : X 4 => (0 : X 4)) x = 0 := funext fun i => pd_const i _
  unfold cell
  change ((0, 0), 0, grad4 (fun _ => (0 : X 4)) x, (0:ℝ)) = (0 : Cell)
  rw [h]; rfl

lemma readChart_zero (a : FaceJet) : readChart b s fr 0 0 h x a = 0 := by
  rw [← cellChart_eq, cell_zero]
  exact ((cellChart_input b s fr h x a).mk' _).map_zero

end

def head (e : Fin 2 → X 4) (h : Bool) (a : Ten ℂ) : ℂ :=
  half * bil a (circ (imag h) (up ∘ e)) (circ (imag h) (up ∘ e))

private lemma half_complex : (half : ℂ) = 2⁻¹ := by norm_num [half]

private lemma bil_expand (a : Ten ℂ) (v : Four ℂ) :
    bil a v v = ∑ i, ∑ j, unpack a i j * v i * v j := by
  unfold bil dotProduct Raw.mv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma head_plus (e : Fin 2 → X 4) (a : Ten ℂ) : head e true a = plus e a := by
  rw [head, bil_expand, half_complex, mul_comm, ← div_eq_mul_inv]
  rfl

lemma head_minus (e : Fin 2 → X 4) (a : Ten ℂ) : head e false a = minus e a := by
  rw [head, bil_expand, half_complex, mul_comm, ← div_eq_mul_inv]
  have : circ (imag false) (up ∘ e) =
      fun i => e 0 i - Complex.I * e 1 i := by
    funext i
    simp [circ, up, imag, sub_eq_add_neg]
  rw [this]; rfl

/-! ## Symbol estimates for readings

First at the level of individual polynomial operations.
Then a cell with its jets; `error_sym` isolates the principal
helicity component, correction has inverse K factor. -/

section

variable {x : ℋ (X 4)} {d a b c : ℝ}

private lemma sym_bil
    {A : ℋ (X 4 → Ten ℂ)} {B C : ℋ (X 4 → Four ℂ)}
    (hA : K.Sym d a A x) (hB : K.Sym d b B x) (hC : K.Sym d c C x) :
    K.Sym d (a+b+c) (fun y => bil (A y) (B y) (C y)) x := by
  unfold bil Raw.mv unpack
  est

private lemma sym_circ
    {es : ℋ (X 4 → Fin 2 → Four ℂ)}
    (h : Bool) (hes : K.Sym d a es x) :
    K.Sym d a (fun y => circ (imag h) (es y)) x := by
  unfold circ
  est

private lemma sym_de
    {δg : ℋ (X 4 → Ten ℂ)} {es : ℋ (X 4 → Fin 2 → Four ℂ)} {e : ℋ (X 4 → Four ℂ)}
    (hg : K.Sym d a δg x) (hes : K.Sym d 0 es x) (he : K.Sym d 0 e x) :
    K.Sym d a (fun y => de (δg y) (es y) (e y)) x := by
  have hr (i : Fin 2) : K.Sym d a (fun y => bil (δg y) (e y) (es y i)) x :=
    (sym_bil hg he (hes.apply i)).kmono (by price)
  unfold de
  est

private lemma sym_W
    {A u : ℋ (X 4 → Ten ℂ)} {P n : ℋ (X 4 → Four ℂ)}
    (hu : K.Sym d 0 u x) (hP : K.Sym d 0 P x) (hn : K.Sym d 0 n x)
    (hA : K.Sym d a A x) :
    K.Sym d a (fun y => W (u y) (P y) (n y) (A y)) x := by
  have h : K.Sym d a (fun y =>
      Raw.mv (A y) (n y) - (half * bil (A y) (n y) (n y)) • P y) x := by
    unfold Raw.mv unpack
    est [sym_bil hA hn hn]
  have mv {B : ℋ (X 4 → Four ℂ)} (hB : K.Sym d a B x) :
      K.Sym d a (fun y => Raw.mv (u y) (B y)) x := by
    unfold Raw.mv unpack
    est
  exact mv h

private lemma sym_row
    {A : ℋ (X 4 → Four (Ten ℂ))} {B C : ℋ (X 4 → Four ℂ)}
    (hA : K.Sym d a A x) (hB : K.Sym d b B x) (hC : K.Sym d 0 C x) :
    K.Sym d (a+b) (fun y => row (A y) (B y) (C y)) x := by
  unfold row
  est [(fun i => sym_bil (hA.apply i) hC hC), (fun i => sym_bil (hA.apply i) hB hC)]

private lemma sym_r
    {g : ℋ (X 4 → Ten ℂ)} {dg : ℋ (X 4 → Four (Ten ℂ))}
    {dP : ℋ (X 4 → Four (Four ℂ))} {z n e v : ℋ (X 4 → Four ℂ)}
    (hg : K.Sym d 0 g x) (hdg : K.Sym d a dg x) (hz : K.Sym d a z x)
    (hdP : K.Sym d a dP x) (hn : K.Sym d 0 n x) (he : K.Sym d 0 e x)
    (hv : K.Sym d b v x) :
    K.Sym d (a+b) (fun y => r (g y) (dg y) (z y) (dP y) (n y) (e y) (v y)) x := by
  unfold r
  est [sym_row hdg hv he, sym_bil hg he he, sym_bil hg hv hn]

section

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [Algebra ℚ R]

lemma sym_pack
    {A : ℋ (X 4 → Four (Four R))} (hA : K.Sym d a A x) :
    K.Sym d a (fun y => pack (A y)) x := by
  apply Gauge.Sym.pi
  rintro i
  induction i using Sym2.inductionOn with
  | hf i j =>
    change K.Sym d a (fun y => unpack (pack (A y)) i j) x
    simp_rw [unpack_pack]
    est

private lemma sym_J {g : ℋ (X 4 → Ten R)} {dg : ℋ (X 4 → Four (Ten R))}
    {z v : ℋ (X 4 → Four R)} {dv : ℋ (X 4 → Four (Four R))}
    (hg : K.Sym d a g x) (hdg : K.Sym d (a+b) dg x) (hz : K.Sym d b z x)
    (hv : K.Sym d c v x) (hdv : K.Sym d (c+b) dv x) :
    K.Sym d (a+b+c) (fun y => Raw.J (g y) (dg y) (z y) (v y) (dv y)) x := by
  have hp : K.Sym d (a+b+c) (fun y => pack (fun i => Raw.mv (g y) (dv y i))) x := by
    apply sym_pack
    unfold Raw.mv unpack
    est
  unfold Raw.J Raw.physD
  est

end

private lemma sym_chart
    {δg : ℋ (X 4 → Ten ℂ)} {Z : ℋ (X 4 → Four ℂ)}
    {dZ : ℋ (X 4 → Four (Four ℂ))} {l : ℋ (X 4 → ℂ)}
    {z P : ℋ (X 4 → Four ℂ)} {dP : ℋ (X 4 → Four (Four ℂ))}
    {n e : ℋ (X 4 → Four ℂ)} {es : ℋ (X 4 → Fin 2 → Four ℂ)}
    {A : ℋ (X 4 → Ten ℂ)} {B : ℋ (X 4 → Four (Ten ℂ))}
    (hm : K.Sym d (c+b) δg x) (hv : K.Sym d c Z x) (hdv : K.Sym d (c+b) dZ x)
    (hl : K.Sym d (c+b) l x)
    (hz : K.Sym d b z x) (hP : K.Sym d 0 P x) (hdP : K.Sym d b dP x)
    (hn : K.Sym d 0 n x) (hes : K.Sym d 0 es x) (he : K.Sym d 0 e x)
    (hA : K.Sym d a A x) (hB : K.Sym d (a+b) B x) :
    K.Sym d (a+b+c) (fun y =>
      chart (δg y) (Z y) (dZ y) (l y) (z y) (P y) (dP y) (n y) (es y) (e y) (A y) (B y)) x := by
  have hg : K.Sym d (a+b+c) (fun y =>
      Raw.J (A y) (B y) (z y) (Z y) (dZ y) + l y • A y) x :=
    (sym_J hA hB hz hv hdv).add ((hl.ksmul hA).kmono (by price))
  have hc : K.Sym d (a+b+c)
      (fun y i => ((dZ y i ⬝ᵥ P y) + (Z y ⬝ᵥ dP y i)) • A y) x := by est
  unfold chart
  est [sym_bil hA (sym_de hm hes he) he, sym_bil hg he he, sym_row hc hn he]

end

end Helix

open Helix

section

variable {a d : ℝ} {x : ℋ (X 4)} {ι κ : Type} [Fintype ι] [Fintype κ]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.kup {f : ℋ (X 4 → ι → ℝ)}
    (h : K.Sym d a f x) : K.Sym d a (fun y => up (f y)) x := by unfold up; est

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.kup2 {f : ℋ (X 4 → ι → κ → ℝ)}
    (h : K.Sym d a f x) : K.Sym d a (fun y => up ∘ f y) x :=
  .pi fun i => (h.apply i).kup

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.kgrad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} (h : K.Sym d a f x) :
    K.Sym d (a+d) (grad4 f) x := .pi h.kpd

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.kinv₀ {R : Type} [NormedField R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] {f : ℋ (X 4 → R)} (h : K.Sym d 0 f x) (hl : K.Lo 0 (f x)) :
    K.Sym d 0 (fun y => (f y)⁻¹) x := by
  exact (h.inv (by dominance only [hl]) hl.ne_zero).mono (by dominance)

end

namespace Device

/-- One beam with its response table. -/
structure Panel where
  b : Base
  s : Sight
  f : Face

/-- Variation inputs to the spectrometer. -/
structure Edit where
  δ : Base
  c : GFix
  df : FaceCoef

section
variable [Epoch]

structure Good (P : ℋ Panel) : Prop where
  base : Base.Ok P.b
  sight : Sight.Ok P.s P.b
  face : Face.Ok P.f P.b P.s

structure Ready (P : ℋ Panel) (V : ℋ Edit) : Prop extends Good P where
  perturb : Base.Sized V.δ 0.001
  pull : GFix.Sized V.c 0.001
  var : Face.OkVar P.f V.df

end

section
variable [Epoch] {P : ℋ Panel} {V : ℋ Edit}
variable {x : ℋ (X 4)} {d a b : ℝ}

namespace Good

variable (h : Good P) (hx : World x) (hd : Ep.z ≤ d)
include h hx hd

lemma invTen_sym : K.Sym d 0 (fun y => invTen (P.b.g y)) x :=
  sym_pack ((h.base.tensor_inv_sym hx).kcost hd)

private lemma cov_grad :
    K.Sym d Ep.z (grad4 P.s.cov) x :=
  ((h.sight.cov_sym hx).kgrad.kmono (by price)).kcost hd

private lemma g_grad :
    K.Sym d Ep.z (grad4 P.b.g) x :=
  ((h.base.g _ hx).kgrad.kmono (by price)).kcost hd

private lemma z_sym :
    K.Sym d Ep.z (fun y => Raw.z (P.b.a y)) x := by
  apply Gauge.Sym.pi
  intro i
  exact (((h.base.a _ hx).kcost hd).kmono (Epoch.tiny_pos _).le).apply (.z i)

private lemma axes :
    K.Sym d 0 (fun y => up ∘ P.f.frame.e y) x :=
  ((h.face.pol.axes_reg x hx).kcost hd).kup2

private lemma n : K.Sym d 0 (fun y => up (P.f.frame.n y)) x :=
  ((h.face.pol.n_reg x hx).kcost hd).kup

private lemma circ (hel : Bool) :
    K.Sym d 0 (fun y => Helix.circ (imag hel) (up ∘ P.f.frame.e y)) x :=
  sym_circ hel (h.axes hx hd)

lemma head_sym {A : ℋ (X 4 → Ten ℂ)} (hA : K.Sym d a A x) (hel : Bool) :
    K.Sym d a (fun y => head (P.f.frame.e y) hel (A y)) x := by
  have he := h.circ hx hd hel
  unfold head
  est [sym_bil hA he he]

section
variable {q : ℋ (X 4 → Helix.Cell)} (hq : K.Sym d b q x)

include hq

private lemma cellL_sym : K.Sym d b (fun y => cellL P.b y (q y)) x := by
  unfold cellL
  simp_rw [div_eq_mul_inv]
  have hsi := ((h.base.s _ hx).kcost hd).kinv₀ (h.base.units _ hx)
  est

lemma cellMetric_sym :
    K.Sym d (b + Ep.z) (fun y => cellMetric P.b y (q y)) x := by
  have hgo := (h.base.g _ hx).kcost hd
  have hdr := (h.g_grad hx hd).kmono (show Ep.z ≤ 0+Ep.z by price)
  have hz : b ≤ b + Ep.z := le_add_of_nonneg_right (Epoch.tiny_pos _).le
  have hj := sym_J hgo hdr (h.z_sym hx hd) hq.snd.fst (hq.snd.snd.fst.kmono hz)
  exact (hq.fst.fst.kmono hz).add ((hj.kmono (by price)).add
    (((h.cellL_sym hx hd hq).ksmul hgo).kmono (by price)))

private lemma cellChart_inner {A : ℋ (X 4 → FaceJet)} (hA : K.Sym d a A x) (hel : Bool) :
    K.Sym d (a + Ep.z + b)
      (fun y => cellChart P.b P.s P.f.frame hel y (q y) (A y)) x := by
  have hz (t : ℝ) : t ≤ t + Ep.z := le_add_of_nonneg_right (Epoch.tiny_pos _).le
  have hm := h.cellMetric_sym hx hd hq
  have hl : K.Sym d b (fun y => Complex.ofReal (cellL P.b y (q y))) x :=
    (h.cellL_sym hx hd hq).clm Complex.ofRealCLM
  have hB : K.Sym d a (fun y => A y ∘ some) x := .pi (fun i => hA.apply (some i))
  have hh := sym_chart hm.kup hq.snd.fst.kup (hq.snd.snd.fst.kup2.kmono (hz b))
    (hl.kmono (hz b)) (h.z_sym hx hd).kup ((h.sight.cov_sym hx).kcost hd).kup
    (h.cov_grad hx hd).kup2 (h.n hx hd) (h.axes hx hd) (h.circ hx hd hel)
    (hA.apply none) (hB.kmono (hz a))
  exact hh

end

lemma error_sym {A : ℋ (X 4 → FaceJet)} (hA : K.Sym d a A x) (pos hel : Bool) :
    K.Sym d (a + Ep.z - 1)
      (fun y => Helix.read P.b P.s P.f.frame pos hel K.val y (A y)
        - head (P.f.frame.e y) hel (A y none)) x := by
  have hg := ((h.base.g _ hx).kcost hd).kup
  have hn := h.n hx hd
  have he := h.circ hx hd hel
  have hw := sym_W (h.invTen_sym hx hd).kup ((h.sight.cov_sym hx).kcost hd).kup
    hn (hA.apply none)
  have hr := sym_r hg (h.g_grad hx hd).kup2 (h.z_sym hx hd).kup
    (h.cov_grad hx hd).kup2 hn he hw
  have hB : K.Sym d a (fun y => A y ∘ some) x := .pi (fun i => hA.apply (some i))
  have hz : a+0 ≤ Ep.z+a := by price only [show 0 < Ep.z from Epoch.tiny_pos _]
  have hrow := (sym_row hB hn he).kmono hz
  have hl : K.Bd (-1) ((imag pos * (K.val : ℂ))⁻¹) := by dominance only
  have hz' := (Gauge.Sym.kfixed (half : ℂ)).kmul₀
    ((Gauge.Sym.kconst hl).kmul (hrow.sub hr))
  have hu := hz'.kmono (show _ ≤ a + Ep.z - 1 by price)
  unfold Helix.read Helix.T head
  simp_rw [half_diff]
  exact hu
where
  half_diff (z u : ℂ) : half * (z+u) - half * z = half * u := by ring

variable [Ladder]

lemma read_sym {A : ℋ (X 4 → FaceJet)} (hA : K.Sym d a A x) (pos hel : Bool) :
    K.Sym d a (fun y => Helix.read P.b P.s P.f.frame pos hel K.val y (A y)) x := by
  simpa only [sub_add_cancel] using
    ((h.error_sym hx hd hA pos hel).kmono (show _ ≤ a by price)).add
      (h.head_sym hx hd (hA.apply none) hel)

lemma cellChart_sym {q : ℋ (X 4 → Helix.Cell)} (hq : K.Sym d 0.002 q x)
    {A : ℋ (X 4 → FaceJet)} (hA : K.Sym d a A x) (hel : Bool) :
    K.Sym d (a + 0.004)
      (fun y => cellChart P.b P.s P.f.frame hel y (q y) (A y)) x :=
  (h.cellChart_inner hx hd hq hA hel).kmono (by price)

end Good

namespace Ready

variable [Ladder] (h : Ready P V) (hx : World x) (hd : Ep.z ≤ d)
include h hx hd

private lemma cell_sym : K.Sym d 0.002 (cell V.δ V.c) x := by
  have hv := h.pull.v _ hx
  have hv' := hv.kcost hd
  have hc : K.Sym d 0.001 (fun _ => V.c.d) x := .kconst h.pull.d
  have hg := (h.perturb.g _ hx).kcost hd
  have hs := (h.perturb.s _ hx).kcost hd
  unfold cell
  est [hv.kgrad.kcost hd]

lemma metric_sym : K.Sym d 0.004 (V.c.metric P.b V.δ) x :=
  (h.cellMetric_sym hx hd (h.cell_sym hx hd)).kmono (by price)

lemma readChart_sym {A : ℋ (X 4 → FaceJet)} (hA : K.Sym d a A x) (hel : Bool) :
    K.Sym d (a + 0.004)
      (fun y => readChart P.b P.s P.f.frame V.δ V.c hel y (A y)) x :=
  h.cellChart_sym hx hd (h.cell_sym hx hd) hA hel

end Ready

end

/-! ## Response tables -/

abbrev Token := Σ n : ℕ, Word n

def blank : Token := ⟨0, Fin.elim0⟩

lemma len_pos {i : Token} (hi : i ≠ blank) : 1 ≤ i.1 := by
  obtain ⟨n, i⟩ := i
  cases n with
  | zero => exact (hi (congrArg _ (Subsingleton.elim i Fin.elim0))).elim
  | succ n => exact Nat.succ_pos _

-- Block reduction of the 10000+ range.

def depth [Epoch] : ℕ := Classical.choose (show ∃ n, n = Ep.d0 from ⟨_, rfl⟩)

lemma depth_eq [Epoch] : depth = Ep.d0 :=
  Classical.choose_spec (show ∃ n, n = Ep.d0 from ⟨_, rfl⟩)

def tray [Epoch] : Finset Token :=
  (Finset.range (depth + 1)).sigma (fun _ => Finset.univ)

lemma tray_iff [Epoch] (i : Token) : i ∈ tray ↔ i.1 ≤ depth := by simp [tray]

lemma tray_len [Epoch] (i : Token) : i ∈ tray ↔ i.1 ≤ Ep.d0 := by
  rw [tray_iff, depth_eq]

lemma tray_blank [Epoch] : blank ∈ tray := (tray_iff _).mpr (Nat.zero_le _)

/-- Symbol of (label) differentiation. -/
def mon (i : Token) (ξ : X 3) : ℂ :=
  ∏ j, Complex.I * ξ (i.2 j)

lemma mon_blank (ξ : X 3) : mon blank ξ = 1 := by
  unfold mon blank; simp

lemma mon_zero {i : Token} (hi : i ≠ blank) : mon i 0 = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ (⟨0, len_pos hi⟩ : Fin i.1)) (by simp)

lemma poly_mon (i : Token) : Poly.Map i.1 (mon i) := by
  have hf (j : Fin i.1) : Poly.Map 1 (fun ξ : X 3 => Complex.I * ξ (i.2 j)) := by
    have he : Poly.Map 1 (fun ξ : X 3 => ξ (i.2 j)) := Poly.Map.id.eval _
    have hc := he.linear Complex.ofRealCLM.toLinearMap
    have hh := (Poly.Map.const (d := 0) Complex.I).mul hc
    exact hh
  simpa using! (Poly.Map.finprod (e := fun _ => 1) Finset.univ (fun j _ => hf j))

lemma sym_mon {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {f : ℋ (E → X 3)} {x : ℋ E} {d a : ℝ}
    (h : K.Sym d a f x) (i : Token) :
    K.Sym d (a*i.1) (fun y => mon i (f y)) x := by
  have hp (j : Fin i.1) : K.Sym d a (fun y => Complex.I * (f y (i.2 j))) x := by est
  have hu := Gauge.Sym.prod (s := fun _ => K.val ^ a)
    (f := fun j y => Complex.I * (f y (i.2 j)))
    Finset.univ (fun j _ => hp j)
  unfold Scale.Sym mon
  have e [Cur] := Real.rpow_mul K.pos.le a i.1
  simpa [e] using hu

namespace Panel

variable (P : Panel) (V : Edit)

def principal (hel : Bool) (i : Token) (x : X 4) : ℂ :=
  head (P.f.frame.e x) hel (P.f.coef i.1 i.2 x none)

lemma principal_blank (x : X 4) :
    P.principal true blank (P.s.foot x) = M P.s P.f x :=
  head_plus ..

/-- Right side for the varied carrier phase. -/
def rhs (x : X 4) : ℝ :=
  Raw.mv (V.c.metric P.b V.δ x) (P.s.vec P.b x) ⬝ᵥ (P.s.vec P.b x) / 2

variable [Cur]

/-- Nominal reading on the positive charge. -/
def N (hel : Bool) (i : Token) (x : X 4) : ℂ :=
  Helix.read P.b P.s P.f.frame true hel K.val x (P.f.coef i.1 i.2 x)

/-- Unreset variation (chart phase already removed). -/
def U (hel : Bool) (i : Token) (x : X 4) : ℂ :=
  Helix.read P.b P.s P.f.frame true hel K.val x (V.df i.1 i.2 x)
  + readChart P.b P.s P.f.frame V.δ V.c hel x (P.f.coef i.1 i.2 x)

/-- Zeroth-order relative response at positive helicity. -/
def q (x : X 4) := P.U V true blank x / P.N true blank x

def factor (r : ℝ) (x : X 4) : ℂ :=
  r + Complex.I * (P.q V x).im

/-- Reset variation after phase adjustment. -/
def D (r : ℝ) (hel : Bool) (i : Token) (x : X 4) :=
  P.U V hel i x - P.factor V r x * P.N hel i x

def bias (x : X 4) : ℝ := (P.q V (P.s.foot x)).re

def phaseDatum (x : X 4) :=
  V.c.v x ⬝ᵥ P.s.cov x + (P.q V x).im / K.val

/-- Adjusted carrier phase variation: impose the phase
correction `(Im q)/K` (beyond the chart adjustment) at the foot and solve the linearized eikonal. -/
def phase :=
  P.s.trace (P.phaseDatum V) + P.s.prim P.b (P.rhs V)

def vector (x : X 4) : X 4 :=
  Raw.mv (invTen (P.b.g x)) (grad4 (P.phase V) x -
    Raw.mv (V.c.metric P.b V.δ x) (P.s.vec P.b x))

def negTransport (x : X 4) : X 3 :=
  -(fderiv ℝ P.s.Y x (P.vector V x))

/-- Label variation with face data zero. -/
def label := P.s.prim P.b (P.negTransport V)

/-- Coefficients of the response polynomial. -/
def A (r : ℝ) (i : Token) (x : X 4) :=
  P.D V r true i (P.s.foot x) / P.N true blank (P.s.foot x)

variable [Epoch]

/-- Relative discrepancy on a single positive slot (before label variation contribution). -/
def signal (r : ℝ) (x : X 4) (ξ : X 3) :=
  ∑ i ∈ tray, mon i ξ * P.A V r i x

/-- Combined polynomial for fast and bias contributions.
For good inputs `signal ... 0` equals `bias - r`. Thus
this polynomial equals signal plus the bias contribution. -/
def poly (r : ℝ) (x : X 4) (ξ : X 3) : ℂ :=
  P.signal V r x ξ - P.signal V r x 0 + 2 * Complex.ofReal (P.bias V x - r)

def obs : Obs where
  bias := P.bias V
  p := P.poly V
  δY := P.label V

lemma poly_Map (r : ℝ) (x : X 4) : Poly.Map Ep.d0 (P.poly V r x) := by
  have hs : Poly.Map Ep.d0 (P.signal V r x) := by
    apply Poly.Map.sum
    intro i hi
    have h := (poly_mon i).mul (Poly.Map.const (d := 0) (P.A V r i x))
    exact h.mono (by rw [add_zero]; exact (tray_len i).mp hi)
  exact (hs.sub (.const _)).add (.const _)

lemma signal_zero (r : ℝ) (x : X 4) (hn : P.N true blank (P.s.foot x) ≠ 0) :
    P.signal V r x 0 = Complex.ofReal (P.bias V x - r) := by
  unfold signal
  rw [Finset.sum_eq_single_of_mem blank tray_blank]
  · rw [mon_blank, one_mul, A, D, sub_div, mul_div_cancel_right₀ _ hn]
    let z := P.q V (P.s.foot x)
    change z - (r + Complex.I * z.im) = Complex.ofReal (z.re - r)
    apply Complex.ext <;> simp
  · intro i _ hi
    rw [mon_zero hi, zero_mul]

lemma poly_eq (r : ℝ) (x : X 4) (hn : P.N true blank (P.s.foot x) ≠ 0)
    (ξ : X 3) :
    P.poly V r x ξ = P.signal V r x ξ + Complex.ofReal (P.bias V x - r) := by
  rw [poly, signal_zero _ _ _ _ hn]; ring

end Panel

def still : Edit := ⟨0, 0, 0⟩

namespace Panel

variable [Cur] (P : Panel)

lemma U_still (hel : Bool) (i : Token) (x : X 4) : P.U still hel i x = 0 := by
  have h : Helix.read P.b P.s P.f.frame true hel K.val x 0 = 0 :=
    ((read_linear ..).mk' _).map_zero
  dsimp [U, still]
  rw [readChart_zero, add_zero]
  exact h

lemma q_still (x : X 4) : P.q still x = 0 := by rw [q, U_still, zero_div]

lemma poly_still [Epoch] (x : X 4) (ξ : X 3) : P.poly still 0 x ξ = 0 := by
  simp [poly, signal, A, D, factor, bias, q_still, U_still]

end Panel

/-! ## Cost (price) of response tables

Use slope `w := 0.8 * Ep.l`, so World interpolation can inherit the
price of an undifferentiated helicity reading for the whole symbol.
`gain` is the regularity gain proportional to word length. -/

variable [Epoch] [ladder : Ladder] {P : ℋ Panel} {V : ℋ Edit} {x : ℋ (X 4)}
local notation "w" => 0.8 * Ep.l

lemma z_le : Ep.z ≤ w := by price

def gain (i : Token) : ℝ := 0.05 * Ep.m * i.1

omit ladder in
lemma gain_blank : gain blank = 0 := by simp [gain, blank]

namespace Good
open scoped EvRW

variable (h : Good P) (hx : World x)
include h hx

lemma coef_sym {i : Token} (hi : i ∈ tray) :
    K.Sym w (0.005 - gain i) (P.f.coef i.1 i.2) x :=
  (h.face.coef.reg x hx i.1 ((tray_len _).mp hi) i.2).kcost z_le

lemma principal_sym {i : Token} (hi : i ∈ tray) (hel : Bool) :
    K.Sym w ((if hel then 0 else -0.87) - gain i) (P.principal hel i) x := by
  apply hx.renew (a := 0.005 - gain i) le_rfl
  · intro y hy
    exact h.head_sym hy z_le ((h.coef_sym hy hi).apply none) hel
  · intro y hy
    unfold Panel.principal
    cases hel
    · simp_rw [head_minus]
      exact h.face.coef.minus_small y hy i.1 ((tray_len _).mp hi) i.2
    · simp_rw [head_plus]
      have hg := h.face.plus_bound y hy i.1 ((tray_len _).mp hi) i.2
      exact hg.mono (by simp [gain])

lemma N_sub_sym {i : Token} (hi : i ∈ tray) (hel : Bool) :
    K.Sym w (-0.99 - gain i) (fun y => P.N hel i y - P.principal hel i y) x :=
  (h.error_sym hx z_le (h.coef_sym hx hi) true hel).kmono (by price)

lemma N_sym {i : Token} (hi : i ∈ tray) (hel : Bool) :
    K.Sym w ((if hel then 0 else -0.87) - gain i) (P.N hel i) x := by
  have hf := h.principal_sym hx hi hel
  have hh : -0.99 - gain i ≤ (if hel then 0 else -0.87) - gain i := by
    split <;> price
  simpa only [sub_add_cancel] using ((h.N_sub_sym hx hi hel).kmono hh).add hf

lemma N_blank_sym : K.Sym w 0 (P.N true blank) x := by
  simpa [gain_blank] using h.N_sym hx tray_blank true

omit ladder in
lemma principal_lo : K.Lo 0 (P.principal true blank x) := by
  simp_rw [Panel.principal, head_plus]
  exact h.face.plus_lower x hx

lemma N_lo : K.Lo 0 (P.N true blank x) := by
  dominance only [gain_blank, (h.N_sub_sym hx tray_blank true).kval, h.principal_lo hx]

lemma M_ok :
    K.Sym w 0 (M P.s P.f) x ∧ K.Lo 0 (M P.s P.f x) := by
  have he : Ev (M P.s P.f = P.s.trace (P.principal true blank)) := by
    evt []; funext z; exact (P.principal_blank z).symm
  evrw [he]
  have hy := h.sight.foot_world hx
  refine ⟨h.sight.trace_sym le_rfl hx ?_, h.principal_lo hy⟩
  simpa [gain_blank] using h.principal_sym hy tray_blank true

end Good

namespace Ready

variable (h : Ready P V) (hx : World x)
include h hx

lemma df_sym {i : Token} (hi : i ∈ tray) :
    K.Sym w (1.04 - gain i) (V.df i.1 i.2) x :=
  (h.var.reg x hx i.1 ((tray_len _).mp hi) i.2).kcost z_le

lemma U_sym {i : Token} (hi : i ∈ tray) (hel : Bool) :
    K.Sym w ((if hel then 1.04 else 0.12) - gain i) (P.U V hel i) x := by
  apply Gauge.Sym.add
  · cases hel
    · have hp : K.Sym w (0.12 - gain i)
          (fun y => head (P.f.frame.e y) false (V.df i.1 i.2 y none)) x := by
        apply hx.renew (a := 1.04 - gain i) le_rfl
        · intro y hy
          exact h.head_sym hy z_le ((h.df_sym hy hi).apply none) false
        · intro y hy
          simp_rw [head_minus]
          exact h.var.minus_small y hy i.1 ((tray_len _).mp hi) i.2
      have he := h.error_sym hx z_le (h.df_sym hx hi) true false
      simpa only [sub_add_cancel] using!
        (he.kmono (show _ ≤ 0.12 - gain i by price)).add hp
    · exact h.read_sym hx z_le (h.df_sym hx hi) true true
  · exact (h.readChart_sym hx z_le (h.coef_sym hx hi) hel).kmono (by split <;> price)

lemma q_sym : K.Sym w 1.04 (P.q V) x := by
  unfold Panel.q
  simp_rw [div_eq_mul_inv]
  exact ((h.U_sym hx tray_blank true).kmul
    ((h.N_blank_sym hx).kinv₀ (h.N_lo hx))).kmono (by simp [gain_blank])

lemma bias_sym : K.Sym w 1.04 (P.bias V) x :=
  (h.sight.trace_sym le_rfl hx (h.q_sym (h.sight.foot_world hx))).clm Complex.reCLM

section

variable {r : ℋ ℝ} (hr : K.Bd 1.06 r)
include hr

lemma factor_sym : K.Sym w 1.06 (P.factor V r) x := by
  unfold Panel.factor
  have hc : K.Sym w 1.06 (fun _ => Complex.ofReal r) x :=
    (Gauge.Sym.kconst hr).clm Complex.ofRealCLM
  est [h.q_sym hx]

lemma D_sym {i : Token} (hi : i ∈ tray) (hel : Bool) :
    K.Sym w ((if hel then 1.06 else 0.19) - gain i) (P.D V r hel i) x :=
  ((h.U_sym hx hi hel).kmono (by split <;> price)).sub
    (((h.factor_sym hx hr).kmul (h.N_sym hx hi hel)).kmono (by split <;> price))

lemma A_sym {i : Token} (hi : i ∈ tray) :
    K.Sym w (1.06 - gain i) (P.A V r i) x := by
  have hy := h.sight.foot_world hx
  have hk := ((h.D_sym hy hr hi true).kmul ((h.N_blank_sym hy).kinv₀ (h.N_lo hy))).kmono
    (show _ ≤ 1.06 - gain i by simp)
  unfold Panel.A
  simp_rw [div_eq_mul_inv]
  exact h.sight.trace_sym le_rfl hx hk

private lemma signal_sym {ξ : ℋ (X 3)} (hξ : K.Bd Ep.p ξ) :
    K.Sym w 1.06 (fun y => P.signal V r y ξ) x := by
  unfold Panel.signal
  apply Gauge.Sym.sum
  intro i hi
  exact ((sym_mon (.kconst hξ) i).kmul (h.A_sym hx hr hi)).kmono
    (by unfold gain; price)

lemma poly_sym {ξ : ℋ (X 3)} (hξ : K.Bd Ep.p ξ) :
    K.Sym w 1.1 (fun y => P.poly V r y ξ) x := by
  have h0 := h.signal_sym hx hr (ξ := 0) .zero
  have hc : K.Sym w 1.06 (fun _ => r) x := .kconst hr
  unfold Panel.poly
  est [h.signal_sym hx hr hξ, h.bias_sym hx]

end

/-! ## Eikonal integration and label transport -/

lemma rhs_sym : K.Sym w 0.004 (P.rhs V) x := by
  have hm := h.metric_sym hx z_le
  unfold Panel.rhs Raw.mv unpack
  est [(h.sight.vec_sym h.base hx).kcost z_le]

lemma phaseDatum_sym : K.Sym w 0.05 (P.phaseDatum V) x := by
  unfold Panel.phaseDatum
  est [(h.sight.cov_sym hx).kcost z_le, (h.pull.v _ hx).kcost z_le, h.q_sym hx]

lemma phase_sym : K.Sym w 0.05 (P.phase V) x :=
  (h.sight.trace_sym le_rfl hx (h.phaseDatum_sym (h.sight.foot_world hx))).add
    ((h.sight.prim_sym h.base le_rfl hx
      (fun _ hy => h.rhs_sym hy.1)).kmono (by price))

lemma vector_sym : K.Sym w 0.06 (P.vector V) x := by
  have hm := h.metric_sym hx z_le
  unfold Panel.vector Raw.mv unpack
  est [h.invTen_sym hx z_le, (h.phase_sym hx).kgrad, (h.sight.vec_sym h.base hx).kcost z_le]

lemma negTransport_sym : K.Sym w 0.06 (P.negTransport V) x :=
  (((h.sight.Y_wander hx z_le).kfderiv.keval (h.vector_sym hx)).kmono (by price)).neg

lemma label_sym : K.Sym w 0.06 (P.label V) x :=
  (h.sight.prim_sym h.base le_rfl hx
    (fun _ hy => h.negTransport_sym hy.1)).kmono (by price)

omit ladder in
lemma phase_foot : Ev (P.phase V (P.s.foot x) = P.phaseDatum V (P.s.foot x)) := by
  evt [h.sight.foot_foot hx, h.sight.trace_prim hx (P.rhs V)] with he hp
  unfold Sight.trace at hp
  unfold Panel.phase
  rw [Pi.add_apply, hp, add_zero, Sight.trace, he]

omit ladder in
lemma label_foot : Ev (P.label V (P.s.foot x) = 0) :=
  h.sight.trace_prim hx _

lemma along_label :
    K.Negl (P.s.alongD P.b (P.label V) x - P.negTransport V x) :=
  h.sight.along_prim h.base (fun _ hy => h.negTransport_sym hy) hx

lemma along_phase : K.Negl (P.s.alongD P.b (P.phase V) x - P.rhs V x) := by
  have hd := h.phaseDatum_sym (h.sight.foot_world hx)
  have hf := h.sight.trace_sym le_rfl hx hd
  have hg := h.sight.prim_sym h.base le_rfl hx (fun _ hy => h.rhs_sym hy.1)
  have h1 := h.sight.along_trace h.base hx hd
  have h2 := h.sight.along_prim h.base (fun _ hy => h.rhs_sym hy) hx
  apply (h1.add h2).congr
  evt [hf.1.diff le_top, hg.1.diff le_top] with hf hg
  simp_rw [Sight.alongD_eq]
  rw [Panel.phase, fderiv_add hf hg, ← add_sub_assoc]; rfl

omit ladder in
lemma bias_foot : Ev (P.bias V (P.s.foot x) = P.bias V x) := by
  evt [h.sight.foot_foot hx] with e
  unfold Panel.bias
  rw [e]

omit hx in
lemma obs_ok : Obs.Ok (P.obs V) P.s where
  bias_reg _ hy := (h.bias_sym hy).kmono (by price)
  p_reg _ hy _ hr _ hξ := h.poly_sym hy hr hξ
  δY_reg _ hy := (h.label_sym hy).kmono (by price)
  foot y hy := by
    evt [h.label_foot hy, h.sight.foot_foot hy] with e h0
    refine ⟨e, fun r => ?_⟩
    funext ξ
    simp only [Panel.obs, Panel.poly, Panel.signal, Panel.A, Panel.bias, h0]
  poly := by evt []; exact P.poly_Map V
  constant := by
    evt []; intro r y
    simp only [Panel.obs, Panel.poly, sub_self, zero_add]

end Ready

/-! ## The stencil for real reset at the origin -/

private def stencil [Cur] (P : Panel) (j : BiasInput) : ℝ :=
  ((Helix.read P.b P.s P.f.frame true true K.val 0 j.2.2
    + cellChart P.b P.s P.f.frame true 0 (j.1, j.2.1) (P.f.coef 0 Fin.elim0 0))
    / P.N true blank 0).re

omit [Epoch] ladder in
private lemma stencil_linear [Cur] (P : Panel) : IsLinearMap ℝ (stencil P) := by
  let L : BiasInput →ₗ[ℝ] FaceJet := (LinearMap.snd ..).comp (LinearMap.snd ..)
  let J : BiasInput →ₗ[ℝ] Helix.Cell :=
    (LinearMap.fst ..).prod ((LinearMap.fst ..).comp (LinearMap.snd ..))
  let A := (read_linear P.b P.s P.f.frame true true K.val 0).mk' _
  let B := (cellChart_input P.b P.s P.f.frame true 0 (P.f.coef 0 Fin.elim0 0)).mk' _
  let C := (A.restrictScalars ℝ).comp L + B.comp J
  let D := LinearMap.mulRight ℝ (P.N true blank 0)⁻¹
  unfold stencil
  simp_rw [div_eq_mul_inv]
  exact (Complex.reCLM.toLinearMap.comp (D.comp C)).isLinear

private def stencilMap [Cur] (P : Panel) : BiasInput →L[ℝ] ℝ :=
  ((stencil_linear P).mk' _).toContinuousLinearMap

lemma Good.bias_stencil (h : Good P) :
    ∃ L : ℋ (BiasInput →L[ℝ] ℝ), K.Bd 1.02 L ∧
      Ev (∀ (V : Edit), P.bias V 0 = L (biasInput V.δ V.c V.df)) := by
  refine ⟨stencilMap P, Scale.Bd.of_clm ?_, ?_⟩
  · intro j hj
    have hA : K.Sym w 0 (fun _ : X 4 => j.2.2) 0 :=
      Gauge.Sym.kconst (by est)
    have hJ : K.Sym w 0.002 (fun _ : X 4 => (j.1, j.2.1)) 0 :=
      Gauge.Sym.kconst (by est)
    have h1 := h.read_sym .zero z_le hA true true
    have h2 := h.cellChart_sym .zero z_le hJ (h.coef_sym .zero tray_blank) true
    have h3 := (h.N_blank_sym .zero).kinv₀ (h.N_lo .zero)
    have ha := (h1.kmono (by rw [gain_blank]; price)).add h2
    have hz := (((ha.kmul h3).clm Complex.reCLM).kmono
      (show _ ≤ 1.02 by rw [gain_blank]; price)).kval
    change K.Bd 1.02 (stencil P j)
    unfold stencil
    simp_rw [div_eq_mul_inv]
    exact hz
  · evt [h.sight.foot_zero] with e
    intro V
    rw [Panel.bias, e]
    rfl

end Device

end Fifth.Canon

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
