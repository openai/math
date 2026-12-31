module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio.Varnish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Advanced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Comparing the colors of spins

A link has a shared reference polarization across its two ends (enamel).
We'll also use *mark screens* at either end, which record link twist.
Here we pass between them by phases; we're content with accuracy
through infinitesimals. The wedge calculation shows how the phase
change drives a determinant, independent of common rotations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Param Iris
open scoped ComplexConjugate Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
local notation "ly" => Budget.level YY

/-! ## Comparing near-standard pairs -/

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

def Rime (x y : Hy E) : Prop :=
  ∃ z : Hy E, NearStd YY z x ∧ NearStd YY z y

namespace Rime

variable {x y z : Hy E}

lemma diff (h : Rime x y) : ‖x - y‖ ≺[ly] 1 := by
  obtain ⟨z, a, b⟩ := h
  have h := a.close
  have g := b.close
  simp only [dist_eq_norm] at h g
  exact FacePatch.small_trans h g.norm_gap_symm

lemma symm (h : Rime x y) : Rime y x :=
  let ⟨z, a, b⟩ := h
  ⟨z, b, a⟩

lemma trans (h : Rime x y) (g : Rime y z) : Rime x z :=
  let ⟨_, a, b⟩ := h
  ⟨_, a, near_by b g.symm.diff⟩

lemma right (h : Rime x y) : Rime y y :=
  h.symm.trans h

lemma rw_left (h : Rime x y) (g : Ev (x = z)) : Rime z y :=
  let ⟨_, a, b⟩ := h
  ⟨_, a.congr g, b⟩

lemma rw_right (h : Rime x y) (g : Ev (y = z)) : Rime x z :=
  (h.symm.rw_left g).symm

lemma bounded [ProperSpace E] (h : ‖x‖ ≲[ly] 1) : Rime x x :=
  let ⟨_, a⟩ := NearStd.of_bounded h
  ⟨_, a, a⟩

lemma of_right (h : Rime y y) (g : ‖x - y‖ ≺[ly] 1) : Rime x y :=
  let ⟨_, a, _⟩ := h
  ⟨_, near_by a g, a⟩

lemma order (h : Rime x y) (g : ‖y‖ ≐[ly] 1) : ‖x‖ ≐[ly] 1 :=
  (Budget.SameOrder.norm_of_close (h.diff.trans_bound g.2)).trans g

lemma prod {u v : Hy F} (h : Rime x y) (g : Rime u v) : Rime (x, u) (y, v) :=
  let ⟨_, a, b⟩ := h
  let ⟨_, c, d⟩ := g
  ⟨_, a.prod c, b.prod d⟩

lemma map (h : Rime x y) {f : E → F} (hf : Continuous f) : Rime (f x) (f y) :=
  let ⟨_, a, b⟩ := h
  ⟨_, a.map_const hf, b.map_const hf⟩

lemma minus {u v : Hy E} (h : Rime x y) (g : Rime u v) : Rime (x - u) (y - v) :=
  (h.prod g).map (continuous_fst.sub continuous_snd)

lemma mul {A : Type} [NormedRing A] {x y u v : Hy A}
    (h : Rime x y) (g : Rime u v) : Rime (x * u) (y * v) :=
  (h.prod g).map (continuous_fst.mul continuous_snd)

variable {x y : Hy ℂ}

lemma smul [NormedSpace ℂ E] {u v : Hy E} (h : Rime x y) (g : Rime u v) :
    Rime (x • u) (y • v) :=
  (h.prod g).map (continuous_fst.smul continuous_snd)

lemma fourth (h : Rime x y) : Rime (x ^ 4) (y ^ 4) :=
  h.map (continuous_id'.pow 4)

lemma rotate {e f : Hy Spin.Pair} (h : Rime e f) (g : Rime x y) :
    Rime (Spin.rot e x) (Spin.rot f y) :=
  (h.prod g).map (Spin.contDiff_rot (m := 1)).continuous

lemma twin (h : Rime x y) : Rime (doublet x) (doublet y) :=
  h.map (by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_conj.comp (continuous_id'.pow 2)
    · exact continuous_id'.pow 2)

end Rime

def Silver (x : Hy ℂ) := Ev (‖x‖ = 1)

namespace Silver

variable {x y : Hy ℂ}

lemma ev (h : Silver x) : Ev (‖x‖ = 1) := h

lemma rime (h : Silver x) : Rime x x := .bounded (.of_ev_eq h)

lemma mul (h : Silver x) (g : Silver y) : Silver (x * y) :=
  filter_all _ => by rw [norm_mul, ¡h.ev, ¡g.ev, mul_one]

lemma bar (h : Silver x) : Silver (conj x) :=
  filter_all _ => by rw [Complex.norm_conj, ¡h.ev]

end Silver

/-! ## Glint algebra -/

abbrev Helices := Fin 2 → ℂ

/-- Glint specified up to scalar and infinitesimal errors. -/
structure Shows (g : Hy Helices) (z : Hy ℂ) : Prop where
  silver : Silver z
  phase : ∃ r : Hy ℂ, ‖r‖ ≐[ly] 1 ∧ Rime g (r • doublet z)

lemma Flash.shows [Scale] {f g : Hy PolFlag} {M : Hy Proc} {z : Hy ℂ}
    (h : Flash f g M z) (ok : Scale.Ok) :
    Shows (ttDiag f g M) z :=
  let ⟨r, u, d⟩ := h.diag
  ⟨h.unit, r, u,
    ((Rime.bounded u.1).smul (Silver.rime h.unit).twin).of_right (d.small ok)⟩

def wedge (x y : Helices) := x 0 * y 1 - y 0 * x 1

lemma foil (r s z w : ℂ) :
    (r • doublet z) * (s • doublet w) = (r * s) • doublet (z * w) := by
  ext i : 1
  fin_cases i <;> simp [doublet] <;> ring

lemma cancel {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by simp [Complex.mul_conj', h]

lemma wedge_norm (r s : ℂ) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖wedge (r • doublet z) (s • doublet w)‖ = ‖r‖ * ‖s‖ * ‖z ^ 4 - w ^ 4‖ := by
  have e :
      -(wedge (r • doublet z) (s • doublet w)) * (z * w) ^ 2 =
        r * s * (z ^ 4 - w ^ 4) := by
    simp [wedge, doublet]
    linear_combination
      (r * s * z ^ 4 * (w * conj w + 1)) * (cancel hw)
      - (r * s * w ^ 4 * (z * conj z + 1)) * (cancel hz)
  simpa [hz, hw] using congrArg norm e

namespace Shows

variable {g k : Hy Helices} {z w : Hy ℂ}

lemma congr (h : Shows g z) (e : Ev (g = k)) : Shows k z :=
  let ⟨r, u, d⟩ := h.phase
  ⟨h.silver, r, u, d.rw_left e⟩

lemma change (h : Shows g z) (s : Silver w) (e : Rime z w) : Shows g w :=
  let ⟨r, u, d⟩ := h.phase
  ⟨s, r, u, d.trans ((Rime.bounded u.1).smul e.twin)⟩

lemma mul (h : Shows g z) (f : Shows k w) : Shows (g * k) (z * w) :=
  let ⟨r, u, d⟩ := h.phase
  let ⟨s, v, e⟩ := f.phase
  ⟨h.silver.mul f.silver, _, by simpa using u.mul v, (d.mul e).rw_right (.of_forall (foil ..))⟩

lemma apart (h : Shows g z) (f : Shows k w)
    (s : ‖z ^ 4 - w ^ 4‖ ≐[ly] 1) : ‖wedge g k‖ ≐[ly] 1 := by
  obtain ⟨r, u, d⟩ := h.phase
  obtain ⟨t, v, e⟩ := f.phase
  have c : Continuous (Function.uncurry wedge) := by
    unfold Function.uncurry wedge
    fun_prop
  refine ((d.prod e).map c).order ((Budget.SameOrder.of_ev_eq
    (filter_all _ => wedge_norm _ _ ¡h.silver.ev ¡f.silver.ev)).trans ?_)
  simpa using (u.mul v).mul s

end Shows

/-- Aligned phase up to common spin and infinitesimal errors. -/
def Foiled (g : Hy Helices) (c tw : Hy ℂ) :=
  ∃ z : Hy ℂ, Shows g z ∧ Rime z (c * tw)

lemma split_foil {c a b : Hy ℂ} {g k : Hy Helices}
    (s : ‖a ^ 4 - b ^ 4‖ ≐[ly] 1) (u : Silver c)
    (ga : Foiled g c a) (kb : Foiled k c b) : ‖wedge g k‖ ≐[ly] 1 := by
  obtain ⟨z, zg, za⟩ := ga
  obtain ⟨w, wk, wb⟩ := kb
  refine zg.apart wk ((za.fourth.minus wb.fourth).order
    ((Budget.SameOrder.of_ev_eq ?_).trans s))
  exact filter_all _ => by rw [mul_pow, mul_pow, ← mul_sub, norm_mul, norm_pow, ¡u.ev,
    one_pow, one_mul]

/-- A leg measured against its mark screens.
`a,b` will be the phases passing from enamel conventions to mark
conventions; `m` the reading in mark screens. -/
structure Measured (g : Hy Helices) (a b m : Hy ℂ) : Prop where
  src : Silver a
  dst : Silver b
  reading : Silver m
  measured : Shows g (conj a * b * m)

lemma foiled {g k : Hy Helices} {a b s u m n t : Hy ℂ}
    (h : Measured g a u m) (f : Measured k s b n) (e : Rime (conj s * u) t) :
    Foiled (g * k) (conj a * b * m * n) t :=
  ⟨_, h.measured.mul f.measured,
    (((((h.src.bar.mul f.dst).mul h.reading).mul f.reading).rime).mul e).rw_left
      (.of_forall (by intro; ring))⟩

lemma shifted {g : Hy Helices} {z a b α β w : Hy ℂ} (s : Shows g z)
    (ha : Silver a) (hb : Silver b) (i : Silver α) (j : Silver β) (hw : Silver w)
    (h : ‖conj (b * β) * z * (a * α) - w‖ ≺[ly] 1) :
    Measured g a b (conj α * β * w) := by
  have u := (i.bar.mul j).mul hw
  refine ⟨ha, hb, u, s.change ((ha.bar.mul hb).mul u) ?_⟩
  have p := (ha.mul i)
  have q := (hb.mul j)
  refine ((p.bar.mul q).rime.mul (hw.rime.of_right h)).rw_left ?_ |>.rw_right ?_
  · exact filter_all _ => by
      linear_combination z * ((b * β) * conj (b * β)) * cancel ¡p.ev + z * cancel ¡q.ev
  · exact filter_all _ => by rw [map_mul]; ring

/-! ## Mark phases -/

open EAlg.Reduced

def scale (u : EAlg.Ten ℝ) := Real.exp (size u)

def lit (p : Prism) : Spin.Pair := (scale p.u)⁻¹ • p.e

lemma lit_cont : Continuous lit :=
  continuous_iff_continuousAt.mpr (fun _ =>
    (((size_cd (n := 1) contDiffAt_id.fst).continuousAt.rexp).inv₀
      (Real.exp_pos _).ne').smul continuousAt_id.snd.snd)

lemma decode_sq (u : EAlg.Ten ℝ) :
    decode u = scale u ^ 2 • EAlg.mat (body u) := by
  rw [decode, scale, two_mul, Real.exp_add, sq]

lemma lit_pos {p : Prism} (h : p.Ok) : Spin.Pos (decode p.u) (sp p.k) (lit p) := by
  rw [decode_sq]
  exact h.pos.conformal (Real.exp_pos _).ne'

lemma decoded_cont : Continuous (fun p : Prism => decode p.u) :=
  continuous_iff_continuousAt.mpr (fun _ =>
    (decode_cd (n := 1) contDiffAt_id.fst).continuousAt)

/-- Rotation from reference to mark screen; computed after exact
prism adjustment at the mark. -/
def turn (q : Prism) (e : Spin.Pair) : ℂ := Spin.ratio (decode q.u) (lit q) e

variable [Scale]

structure Inlaid (p q : Hy Prism) (e : Hy Spin.Pair) : Prop where
  mark : Twin q p
  pos : Ev (Spin.Pos (decode q.u) (sp q.k) e)

lemma Twin.rime {p q : Hy Prism} (h : Twin p q) : Rime p q :=
  let ⟨_, _, d⟩ := h.halo
  ⟨_, d.fst, d.snd⟩

namespace Inlaid

variable {p q r : Hy Prism} {e f : Hy Spin.Pair} (h : Inlaid p q e)
include h

lemma silver : Silver (turn q e) :=
  filter_all _ => (lit_pos ¡h.mark.valid).norm_ratio ¡h.pos

lemma align (k : Twin r p) :
    Rime (Spin.rot (lit r) (turn q e)) e :=
  (((k.rime.trans h.mark.rime.symm).map lit_cont).rotate h.silver.rime).rw_right
    (filter_all _ => (lit_pos ¡h.mark.valid).rot_ratio ¡h.pos)

lemma peel (k : Twin r p) {z : Hy ℂ} (u : Silver z) {d : Hy Spin.Pair}
    (g : Ev (d = Spin.rot e z)) :
    ‖Spin.rot (lit r) (turn q e * z) - d‖ ≺[ly] 1 :=
  ((((h.align k).rotate u.rime).rw_left (.of_forall (Spin.rot_rot ..))).rw_right
    (g.mono Eq.symm)).diff

lemma twist (k : Inlaid p r f) :
    Rime (conj (turn q e) * turn r f) (Spin.ratio (decode q.u) e f) := by
  have d := (h.mark.rime.symm.right.map decoded_cont).prod
    ((h.align h.mark).prod (k.align h.mark))
  refine (d.map (Spin.contDiff_ratio (m := 1)).continuous).rw_left ?_
  exact filter_all _ => by
    dsimp
    rw [Spin.ratio, Spin.coord_rot, Spin.rot_first,
      (lit_pos ¡h.mark.valid).toScreen.coord_vec]

end Inlaid

open Bichar
open Geo (Captured)
open Spin (Pos rot Pair)

/-- Exact spin transfer at a crossing. -/
structure Transfer (g : Met) (s : ℝ) (x : Bichar.Phase) (t : ℝ) (y : Bichar.Phase)
    (E F : Pair) (z : ℂ) : Prop where
  src : Pos (g (tx s x.1)) x.2 E
  dst : Pos (g (tx t y.1)) y.2 F
  sent : Spin.moved g s x t E = rot F z

omit [Scale] in
lemma Transfer.shift {g s x t y E F z} (h : Transfer g s x t y E F z) (i j : ℂ) :
    Spin.ratio (g (tx t y.1)) (rot F j) (Spin.moved g s x t (rot E i)) =
      conj j * z * i := by
  rw [Spin.moved_rot, h.sent, Spin.rot_rot, Spin.ratio, Spin.coord_rot,
    Spin.rot_first, h.dst.toScreen.coord_vec, mul_assoc]

/-- Test for a phase reading with rotated mark screens. -/
def Tide (b : Hy Bow) (g : Hy Met) (e f : Hy Pair) (u v : Hy ℂ) (k : Hy Helices) :=
  ∀ {g' : Hy Met}, Ev ((g' : Met) = g) →
  ∀ {d d' : Hy Pair} {α β w : Hy ℂ}, Silver α → Silver β →
    Ev (d = rot e α) → Ev (d' = rot f β) →
      Silver w → Captured b g' d d' w →
        Measured k u v (conj α * β * w)

lemma tide {p q x y r s : Hy Prism} {b : Hy Bow} {g : Hy Met} {e f : Hy Pair} {z : Hy ℂ}
    {k : Hy Helices} (h : Inlaid p x e) (l : Inlaid q y f)
    (u : Twin r p) (v : Twin s q) (a : Shows k z)
    (m : Ev (Transfer g (b.l 0) (b.start 0) (b.r 0) (b.finish 0) (lit r) (lit s) z)) :
    Tide b g e f (turn x e) (turn y f) k := by
  intro g' hg d d' α β w i j he hf hw hc
  refine shifted a h.silver l.silver i j hw ?_
  refine Budget.Bound.trans_strict ?_ (hc _ _ (h.peel u i he) (l.peel v j hf) ?_ ?_)
  · exact .of_ev_eq (filter_all _ => by dsimp only; rw [¡hg, (¡m).shift])
  · exact filter_all _ => by
      dsimp only; rw [¡hg]; exact (¡m).src.rotate ¡(h.silver.mul i).ev
  · exact filter_all _ => by
      dsimp only; rw [¡hg]; exact (¡m).dst.rotate ¡(l.silver.mul j).ev

/-! ## Exact transfer and conformal decoding -/

abbrev skin (u : Fld) : Met := fun x => EAlg.mat (body (u x))

structure Seat (u : Fld) (s : ℝ) (x : Phase) (p : Prism) : Prop where
  ok : p.Ok
  base : p.u = u (tx s x.1)
  freq : sp p.k = x.2

omit [Scale]

variable {u : Fld} {s t : ℝ} {x y : Phase} {p q : Prism}

lemma Seat.pos (h : Seat u s x p) : Pos (skin u (tx s x.1)) x.2 p.e := by
  rw [skin, ← h.base, ← h.freq]; exact h.ok.pos

lemma Seat.wav (h : Seat u s x p) : p.k = wav (skin u (tx s x.1)) x.2 := by
  rw [skin, ← h.base, ← h.freq]; exact h.ok.wav.eq h.ok.good.sliced

abbrev beam (u : Fld) (s : ℝ) (x : Phase) (p : Prism) (t : ℝ) :=
  Spin.moved (skin u) s x t p.e

def shine (u : Fld) (s : ℝ) (x : Phase) (p : Prism) (t : ℝ) (y : Phase) (q : Prism) :=
  Spin.ratio (skin u (tx t y.1)) q.e (beam u s x p t)

structure Ray (u : Fld) (s : ℝ) (x : Phase) (p : Prism) (t : ℝ) (y : Phase) (q : Prism)
    (U : Set (V 4)) : Prop where
  src : Seat u s x p
  dst : Seat u t y q
  through : Through (skin u) U s x t
  finish : ray (skin u) s x t = y

namespace Ray

variable {U : Set (V 4)} (h : Ray u s x p t y q U) [CurvatureAPI]
include h

lemma pos : Pos (skin u (tx t y.1)) y.2 (beam u s x p t) := by
  rw [← h.finish]
  exact Spin.moved_pos h.through.lives h.src.pos

lemma norm : ‖shine u s x p t y q‖ = 1 := h.dst.pos.norm_ratio h.pos

lemma forward : beam u s x p t = rot q.e (shine u s x p t y q) :=
  (h.dst.pos.rot_ratio h.pos).symm

lemma reverse : q.e = rot (beam u s x p t) (conj (shine u s x p t y q)) := by
  rw [h.forward, Spin.rot_rot, cancel h.norm, Spin.rot_one]

structure Backlit (u : Fld) (g : Met) (U : Set (V 4)) : Prop where
  opens : IsOpen U
  cd : ∀ z ∈ U, ContDiffAt ℝ 1 u z
  reg : ∀ z ∈ U, Bichar.Regular g z
  metric : ∀ z ∈ U, g z = decode (u z)

lemma transfer [ConformalAPI] {g : Met} (k : Backlit u g U) :
    Transfer g s x t y (lit p) (lit q) (shine u s x p t y q) := by
  have i : tx s x.1 ∈ U := by simpa using h.through.mem _ Set.left_mem_uIcc
  have j : tx t y.1 ∈ U := by simpa [h.finish] using h.through.mem _ Set.right_mem_uIcc
  refine ⟨?_, ?_, ?_⟩
  · rw [k.metric _ i, ← h.src.base, ← h.src.freq]
    exact lit_pos h.src.ok
  · rw [k.metric _ j, ← h.dst.base, ← h.dst.freq]
    exact lit_pos h.dst.ok
  · have e := Spin.moved_conformal h.through k.opens k.reg
      (c := fun z => (scale (u z))⁻¹)
      (fun z a => ((size_cd (k.cd z a)).exp).inv (Real.exp_pos _).ne')
      (fun _ _ => inv_ne_zero (Real.exp_pos _).ne')
      (fun z a => by
        rw [k.metric z a, decode_sq, inv_pow, scale,
          inv_smul_smul₀ (pow_ne_zero _ (Real.exp_pos _).ne')])
      h.src.pos
    rw [lit, lit, h.src.base, h.dst.base, Spin.rot_smul_pair, ← h.forward, e, h.finish]

end Ray

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio
