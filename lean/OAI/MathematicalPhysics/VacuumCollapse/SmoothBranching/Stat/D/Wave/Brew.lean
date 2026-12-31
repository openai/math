module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Pulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Turn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Half-wave recipe

Global properties of the symbol algorithm, especially the structure
of its dependence on insertions. Also, definition of the ingredients.

* `Scene`: the parameters of the construction, incl. chart,
  frequency, background, chart index and mass symbol.
* `Brew`: the symbolic dependence on the insertion (polynomial
  and generated), and behavior under changes in the parameters.
* `kiln`: our particular choice of ingredients for the iteration.
  We cut the ingredients off more broadly (taper) than the
  synthesis (stamp) so as to agree with uncut values on a germ
  anywhere on its support. To obtain the polynomial structure
  we read the insertion-dependent physical jets from the chart
  insertion by symbolic differentiation. And we linearize certain
  principal data (the compass) in the metric-slot perturbation.
* `Pantry`: reduced ingredient list to have the recipe properties.
* `Scene.Lit`: active phase-space germ where we get an exact
  identification with the physical data and can verify the
  hypotheses used for subprincipal cancellation.
* `Shot.Tests`: ingredient estimates to imply the smooth parity
  and harmonization (`output`), and when local cutoffs are absent,
  also the symbolic accuracy needed for intertwining (`pass`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

local infixl:70 " ⨟ " => mx

@[expose] public section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

structure Scene where
  c : Chart
  p : ℝ
  d : Core
  j : ℤ
  m : MassSym

abbrev Display (E : Type) := Scene → Tensor → Sym E

namespace Scene

def revise (s : Scene) (d : Core) (m : MassSym) : Scene := {s with d, m}

end Scene

section

variable [Freq]

abbrev Live (s : Hy Scene) : Prop := Ready s.c s.p s.d s.m

theorem Live.base {s : Hy Scene} (h : Live (@s)) : Base s.c s.p :=
  ⟨h.valid,h.high⟩

structure Edit where
  s : Hy Scene
  d : Hy Core
  m : Hy MassSym
  base : Live s
  revised : Live (s.revise d m)
  nudge : Nudge s.d d
  funds : FundsNear s.c s.m m

def Edit.next (e : Edit) : Hy Scene := e.s.revise e.d e.m

end

/-- Exact equivalence of the scene readings needed at chart cutoffs. -/
structure Mirror where
  s : Scene
  d : Core
  j : ℤ
  m : MassSym
  same {a b : ℝ} {y : T} : Chart.Width a b → s.c.cut a b y ≠ 0 →
    s.d.row (s.c.phys s.j y) = d.row (s.c.phys j y) ∧ s.m y = m y

def Mirror.next (e : Mirror) : Scene := ⟨e.s.c, e.s.p, e.d, e.j, e.m⟩

def Scene.echo (s : Scene) (k : ℤ) : Mirror where
  s := {s with d := scroll k s.d}
  d := s.d
  j := s.j + k
  m := s.m
  same {_ _ y} _ _ := by
    simp only [Core.row_scroll, scroll_apply, add_comm s.j k, Chart.phys_add, and_self]

def Scene.matching (s : Scene) (hc : s.c.Works) {d : Core} {m : MassSym}
    (hd : ∀ x, s.j ∈ s.c.rowsAt x → s.d.row x = d.row x)
    (hm : ∀ y ∈ s.c.zone 1, s.m y = m y) : Mirror where
  s := s
  d := d
  j := s.j
  m := m
  same {_ _ y} hw hy :=
    have h := hc.cut_zone hw hy
    ⟨hd _ (by rw [hc.mem_rowsAt, hc.coords_phys]; exact h), hm y h⟩

def Scene.bare (s : Scene) : Scene := {s with m := 0}

theorem Live.bare [Freq] {s : Hy Scene} (h : Live (@s)) : Live s.bare :=
  ⟨h.valid,h.high,h.bg,.zero⟩

/-- Other frequency environment for comparisons. -/
structure Dial where
  idx : Freq
  later : @Later idx

section

variable [Freq]

/-- A negligible change in the scene readings; even change of chart
parameters. We require coincident ambient budgets. -/
structure Warp where
  s : Hy Scene
  dial : Dial
  next : Hy Scene
  base : Live s
  revised : @Live dial.idx next
  poly_eq : poly = @poly dial.idx
  subpow_eq : subpow = @subpow dial.idx
  p : Twins s.p next.p
  ε : Twins s.p⁻¹ next.p⁻¹
  b : Tiny (s.c.B - next.c.B)
  duration : Twins s.c.D next.c.D
  rate (i : Ix) : Twins (s.c.rate i) (next.c.rate i)
  m : Tiny (s.c.m - next.c.m)
  row {y : Hy T} : Ev (y ∈ s.c.zone 1) →
    Tiny (dist (s.d.row (s.c.phys s.j y)) (next.d.row (next.c.phys next.j y)))
  funds {y : Hy T} {ξ : Hy X} : Ev (y ∈ s.c.zone 1) → ‖ξ‖ ≐ₛ s.p →
    Tiny (dist (s.m y (s.p⁻¹ • ξ)) (next.m y (next.p⁻¹ • ξ)))

structure Alter extends Warp where
  q : Hy ℝ
  q' : Hy ℝ
  R : Hy ℝ
  R' : Hy ℝ
  w : Hy Tensor
  w' : Hy Tensor
  fine : Fine s.p q R w
  fine' : @Fine dial.idx next.p q' R' w'
  near : w ≋ w'

theorem Alter.twins (e : Alter) (y : Hy T) : Twins (e.w y) (e.w' y) :=
  ⟨by fgrow [(e.fine.nice y).val, e.fine.lo, subpow_le_poly], e.near y⟩

end

/-- The symbolic dependence on insertion used in the algorithm.
Here symbols are normalized to unit size. -/
structure Brew (u : Display E) : Prop where
  mirror (e : Mirror) : u e.s = u e.next
  poly : ∃ n : ℕ, ∀ s, LinePoly n (u s)
  gen [Freq] [Later] (s : Hy Scene) : Live s → Generated s.c s.p 1 (u s)
  mass [Freq] [Later] (s : Hy Scene) : Live s →
    Generated s.c s.p ((s.p ^ 2)⁻¹) (u s - u s.bare)
  edit [Freq] [Later] (e : Alter) : Blur (u e.s e.w) (u e.next e.w')

namespace Brew

variable {u v : Display E}

theorem eq (h : Brew u) (he : ∀ s w, v s w = u s w) : Brew v := by
  rwa [funext (fun s => funext (he s))]

theorem constant {a : Scene → Sym E} (step : ∀ e : Mirror, a e.s = a e.next)
    (live : ∀ [Freq] [Later] (s : Hy Scene), Live s → Narrow s.c s.p 1 1 (a s))
    (mass : ∀ [Freq] [Later] (s : Hy Scene), Live s →
      Narrow s.c s.p 1 ((s.p ^ 2)⁻¹) (a s - a s.bare))
    (edit : ∀ [Freq] [Later] (e : Warp), Blur (a e.s) (a e.next)) :
    Brew (fun s _ => a s) :=
  ⟨fun e => funext fun _ => step e, ⟨0, fun _ => .const _⟩, fun s h => .start (live s h),
    fun s h => .start (mass s h), fun e => edit e.toWarp⟩

theorem start {a : Scene → Sym E} (bare : ∀ s : Scene, a s.bare = a s)
    (step : ∀ e : Mirror, a e.s = a e.next)
    (live : ∀ [Freq] [Later] (s : Hy Scene), Live s → Narrow s.c s.p 1 1 (a s))
    (edit : ∀ [Freq] [Later] (e : Warp), Blur (a e.s) (a e.next)) :
    Brew (fun s _ => a s) :=
  constant step live (fun _ _ => by simp only [bare, sub_self]; exact .zero) edit

theorem zero : Brew (0 : Display E) :=
  start (fun _ => rfl) (fun _ => rfl) (fun _ _ => .zero) fun _ _ _ => .std 0

theorem add (h : Brew u) (g : Brew v) :
    Brew (fun s w => u s w + v s w) where
  mirror e := congrArg₂ (·+·) (h.mirror e) (g.mirror e)
  poly := by
    obtain ⟨n,a⟩ := h.poly
    obtain ⟨m,b⟩ := g.poly
    exact ⟨max n m, fun s =>
      ((a s).mono (le_max_left ..)).add ((b s).mono (le_max_right ..))⟩
  gen s hs := (h.gen s hs).add (g.gen s hs)
  mass s hs := ((h.mass s hs).add (g.mass s hs)).eq fun _ => add_sub_add_comm ..
  edit e := (h.edit e).add (g.edit e)

theorem sum {ι : Type} {l : Finset ι} {u : ι → Display E} (h : ∀ i ∈ l, Brew (u i)) :
    Brew (fun s w => ∑ i ∈ l, u i s w) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp; exact zero
  | @insert i l hi ih => simp [hi] at *; exact h.1.add (ih h.2)

theorem map (L : E →L[ℝ] F) (h : Brew u) : Brew (fun s w => sMap L (u s w)) where
  mirror e := by rw [h.mirror e]
  poly := h.poly.imp fun _ hu s => (hu s).map (sMap L)
  gen s hs := (h.gen s hs).map L
  mass s hs := ((h.mass s hs).map L).eq fun _ => (map_sub (sMap L) ..).symm
  edit e := (h.edit e).map L

def point₂ (L : E →L[ℝ] F →L[ℝ] G) :
    Sym E →ₗ[ℝ] Sym F →ₗ[ℝ] Sym G :=
  LinearMap.mk₂ ℝ (fun x y t z => L (x t z) (y t z))
    (by intros; funext t z; simp)
    (by intros; funext t z; simp)
    (fun _ _ _ => funext fun _ => funext fun _ => map_add _ _ _)
    (fun _ _ _ => funext fun _ => funext fun _ => map_smul _ _ _)

theorem bil (L : E →L[ℝ] F →L[ℝ] G) {v : Display F} (h : Brew u) (g : Brew v) :
    Brew (fun s w t z => L (u s w t z) (v s w t z)) where
  mirror e := by rw [h.mirror e, g.mirror e]
  poly := by
    obtain ⟨n,a⟩ := h.poly
    obtain ⟨m,b⟩ := g.poly
    exact ⟨n+m, fun s => (a s).map₂ (b s) (point₂ L)⟩
  gen s hs := ((h.gen s hs).bil L (g.gen s hs)).mono (by fgrow [])
  mass s hs := by
    refine Generated.eq (Generated.add
      (((h.mass s hs).bil L (g.gen s hs)).mono (by fgrow []))
      (((h.gen _ hs.bare).bil L (g.mass s hs)).mono (by fgrow []))) ?_
    intro _ w
    funext t z
    rw [Pi.sub_apply]
    simp only [Pi.add_apply, Pi.sub_apply, map_sub, _root_.sub_apply]
    exact (sub_add_sub_cancel ..).symm
  edit e := (h.edit e).bil L (g.edit e)

theorem neg (h : Brew u) : Brew (fun s w => -u s w) :=
  h.map (-ContinuousLinearMap.id _ _)

theorem sub (h : Brew u) (g : Brew v) : Brew (fun s w => u s w - v s w) :=
  (h.add g.neg).eq (fun _ _ => sub_eq_add_neg _ _)

protected theorem smu {x : Display ℝ} (hx : Brew x) (h : Brew u) :
    Brew (fun s w => smu (x s w) (u s w)) :=
  hx.bil (ContinuousLinearMap.lsmul ℝ ℝ) h

theorem mul {u : Display (CM I J)} {v : Display (CM J K)} (h : Brew u) (g : Brew v) :
    Brew (fun s w => u s w ⨟ v s w) :=
  h.bil cmatMulL g

theorem smul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [Module R E]
    [IsBoundedSMul R E] [IsScalarTower ℝ R E] (v : R) (h : Brew u) :
    Brew (fun s w => v • u s w) :=
  h.map (ContinuousLinearMap.lsmul ℝ R v)

theorem scale {r : Chart → ℝ → ℝ} (h : Brew u)
    (hr : ∀ [Freq] [Later] {c : Hy Chart} {p : Hy ℝ}, Base c p → r c p ≲ₛ 1)
    (pair : ∀ [Freq] [Later] (e : Warp), Twins (r e.s.c e.s.p) (r e.next.c e.next.p)) :
    Brew (fun s w => r s.c s.p • u s w) where
  mirror e := by rw [h.mirror e]; rfl
  poly := h.poly.imp fun _ hu s => (hu s).map ((r s.c s.p) • LinearMap.id)
  gen s hs := ((h.gen s hs).scale (hr hs.base)).mono (by fgrow [])
  mass s hs := (((h.mass s hs).scale (hr hs.base)).mono (by fgrow [])).eq
    fun _ => (smul_sub ..).symm
  edit e := (h.edit e).scale (pair _)

theorem eps (h : Brew u) : Brew (fun s w => s.p⁻¹ • u s w) :=
  h.scale (r := fun _ p => p⁻¹) (fun b => by fgrow [b.high.lower]) (fun e => e.ε)

theorem mark (i : SymIx) (h : Brew u) :
    Brew (fun s w t z => w (tx t z.1) i • u s w t z) where
  mirror e := by rw [h.mirror e]
  poly := by
    obtain ⟨n,a⟩ := h.poly
    exact ⟨1+n, fun s => LinePoly.id.map₂ (a s) (drawL s.p ([],i))⟩
  gen s hs := (h.gen s hs).draw' ([], i)
  mass s hs := ((h.mass s hs).draw' ([], i)).eq
    fun _ => funext fun _ => funext fun _ => (smul_sub ..).symm
  edit e t z := ((e.twins _).map (ContinuousLinearMap.proj i)).smul (h.edit e t z)

/-- Apply an expression of operator type directly to the insertion. -/
theorem touch {u : Display (Ten ℝ →L[ℝ] E)} (h : Brew u) :
    Brew (fun s w t z => u s w t z (w (tx t z.1))) := by
  let e (i : SymIx) : (Ten ℝ →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ _ (Pi.single i 1)
  refine (sum (l := Finset.univ) (fun i _ => (h.map (e i)).mark i)).eq ?_
  intro s w
  funext t z
  simp only [Finset.sum_apply, sMap_apply, e, ContinuousLinearMap.apply_apply,
    ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Pi.single_apply]

section

private theorem regular (h : Brew u) [Freq] [Later] {s : Hy Scene} (hs : Live s)
    {q R : Hy ℝ} {w : Hy Tensor} (hw : Fine s.p q R w) (z : Hy Phase) :
    AllJetAt Stat.poly 1 (Function.uncurry (u s w)) z :=
  allJet_of_tgood hs.high.scale hw.scale (((h.gen s hs).eval hs.base hw).good z.1 z.2)

variable [FiniteDimensional ℝ E]

theorem sd_edit (h : Brew u) [Freq] [Later] (e : Alter) (v : Phase) :
    Blur (sd v (u e.s e.w)) (sd v (u e.next e.w')) :=
  (h.edit e).sd v (h.regular e.base e.fine) (by
    rw [e.poly_eq]
    exact @regular _ _ _ _ h e.dial.idx e.dial.later _ e.revised _ _ _ e.fine')

theorem spacetime (i : Ix) (h : Brew u) :
    Brew (fun s w => s.p⁻¹ • sd (ey i) (u s w)) where
  mirror e := by rw [h.mirror e]; rfl
  poly := h.poly.imp fun _ hu s => (hu s).map (s.p⁻¹ • sd _)
  gen s hs := (h.gen s hs).spatial hs.base i
  mass s hs := ((h.mass s hs).spatial hs.base i).eq fun w =>
    (map_sub (s.p⁻¹ • sd (ey i)) (u s w) (u s.bare w)).symm
  edit e := (h.sd_edit e _).scale e.ε

protected theorem Dξ (i : Fin 3) (h : Brew u) :
    Brew (fun s w => Dξ s.p i (u s w)) where
  mirror e := by rw [h.mirror e]; rfl
  poly := h.poly.imp fun _ hu s => (hu s).map (Dξ _ _)
  gen s hs := (h.gen s hs).Dξ hs.base i
  mass s hs := ((h.mass s hs).Dξ hs.base i).eq fun w =>
    (map_sub (Dξ s.p i) (u s w) (u s.bare w)).symm
  edit e := (h.sd_edit e _).scale e.p

theorem natural (i : Ix) (h : Brew u) : Brew (fun s w => s.p⁻¹ • δ s.c i (u s w)) := by
  refine ((h.spacetime i).scale (r := fun c _ => c.rate i) ?_ (fun e => e.rate i)).eq
    (fun s w => by rw [δ_apply, smul_comm])
  intro _ _ c p b
  unfold Chart.rate
  split
  · fgrow [b.valid.dSub]
  · exact .refl _

end

variable {u : Display (CM I J)}

theorem td (i : Ix) (h : Brew u) :
    Brew (fun s w => transportD s.c s.p i (u s w)) := by
  refine ((h.natural i).smul (-Complex.I)).eq ?_
  intro s w
  rw [transportD_apply, ih, smul_assoc, smul_comm]

protected theorem balance (h : Brew u) :
    Brew (fun s w => balance s.c s.p (u s w)) := by
  simp only [balance_apply, bias_apply]
  exact h.add ((sum fun i _ => (h.Dξ i).td _).smul _)

variable {v : Display (CM J K)}

protected theorem stir (h : Brew u) (g : Brew v) (n : ℕ) :
    Brew (fun s w => stir s.c s.p n (u s w) (v s w)) := by
  induction n generalizing u v with
  | zero => exact h.mul g
  | succ n ih =>
    simp only [Wave.stir]
    exact sum fun i _ => ih (h.Dξ i) (g.td _)

protected theorem stirred (h : Brew u) (g : Brew v) (l : ℕ) :
    Brew (fun s w => stirred s.c s.p l (u s w) (v s w)) :=
  (h.stir g 1).add (sum fun _ _ => (h.stir g _).smul _)

end Brew

/-! ## Recipe closure -/

structure Kit where
  pal : Scene → Tensor → Palette
  cut : Display ℝ

namespace Kit

variable (k : Kit) (l : ℕ)

def jet : Scene → Tensor → Synth :=
  fun s w => (k.pal s w).outputJ s.c s.p l (k.cut s w)

def freq : Scene → Tensor → Gen :=
  fun s w => (k.pal s w).outputF s.c s.p l (k.cut s w)

def frame (s : Scene) : Frame :=
  packet s.c s.p (k.freq l s) (k.jet l s)

structure Brewed : Prop where
  cut : Brew k.cut
  h : Brew (fun s w => (k.pal s w).rig.h)
  J : Brew (fun s w => (k.pal s w).rig.J)
  P : Brew (fun s w => (k.pal s w).rig.P)
  L : Brew (fun s w => (k.pal s w).rig.L)
  S : Brew (fun s w => (k.pal s w).rig.S)
  C : Brew (fun s w => (k.pal s w).C)
  Q (i : Ix) : Brew (fun s w => (k.pal s w).Q i)
  src : Brew (fun s w => (k.pal s w).src)

namespace Brewed

variable {k l} (h : Brewed k) (l : ℕ)
include h

theorem residual {j : Scene → Tensor → Synth} {f : Scene → Tensor → Gen}
    (hj : Brew j) (hf : Brew f) :
    Brew (fun s w => (k.pal s w).residual s.c s.p l (j s w) (f s w)) := by
  unfold Palette.residual carry
  exact (((h.C.mul hj).add (.sum fun i _ => (h.Q i).mul (hj.td i))).add
    ((h.Q 0).mul ((hj.mul hf).add (hj.stirred hf l)))).add h.src

theorem seed : Brew (fun s w => (k.pal s w).seed s.c s.p) :=
  (h.h.map scalarL).balance

theorem iterate (n : ℕ) :
    Brew (fun s w => ((k.pal s w).iterate s.c s.p l n).1) ∧
    Brew (fun s w => ((k.pal s w).iterate s.c s.p l n).2) := by
  induction n with
  | zero => exact ⟨h.J, h.seed⟩
  | succ n ih =>
    have r := h.residual l ih.1 ih.2
    have d := h.L.mul r
    have dt := d.map tr
    simp only [Palette.iterate]
    exact ⟨ih.1.sub (h.S.mul r), ih.2.add (d.sub (dt.sub (h.P.mul dt)))⟩

theorem jet : Brew (k.jet l) := h.cut.smu (h.iterate l _).1

theorem freq : Brew (k.freq l) := h.seed.add (h.cut.smu ((h.iterate l _).2.sub h.seed))

theorem poly : ∃ n : ℕ, ∀ s,
    LinePoly n (k.frame l s).F ∧ LinePoly n (k.frame l s).J := by
  obtain ⟨n,a⟩ := (h.freq l).poly
  obtain ⟨m,b⟩ := (h.jet l).poly
  refine ⟨max n m, fun s => ⟨?_, ((b s).map (sMap paint)).mono (le_max_right ..)⟩⟩
  exact ((a s).map ((s.c.D*s.p) • sMap quarter)).mono (le_max_left ..)

theorem mirror (e : Mirror) : k.frame l e.s = k.frame l e.next := by
  rw [frame, frame, (h.freq l).mirror e, (h.jet l).mirror e]
  rfl

variable [Freq] [Later]

theorem gen {s : Hy Scene} (hs : Live s) :
    Generated s.c s.p s.p (k.frame l s).F ∧ Generated s.c s.p 1 (k.frame l s).J :=
  ⟨((h.freq l).gen s hs).actual hs.base, ((h.jet l).gen s hs).map paint⟩

theorem mass {s : Hy Scene} (hs : Live s) :
    Generated s.c s.p s.p⁻¹ ((k.frame l s).F - (k.frame l s.bare).F) ∧
    Generated s.c s.p ((s.p ^ 2)⁻¹) ((k.frame l s).J - (k.frame l s.bare).J) := by
  refine ⟨?_, (((h.jet l).mass s hs).map paint).eq fun _ => (map_sub (sMap paint) ..).symm⟩
  have he : s.c.D * s.p ≲ₛ s.p := by fgrow [hs.valid.dSub]
  exact (((((h.freq l).mass s hs).map quarter).scale he).mono (by fgrow [hs.high.pos])).eq
    fun _ => (map_sub ((s.c.D * s.p) • sMap quarter) ..).symm

theorem edit (e : Alter) :
    Blur ((k.frame l e.s).F e.w) ((k.frame l e.next).F e.w') ∧
    Blur ((k.frame l e.s).J e.w) ((k.frame l e.next).J e.w') := by
  have hd := e.duration.smul e.p
  exact ⟨(((h.freq l).edit e).map quarter).scale hd, ((h.jet l).edit e).map paint⟩

theorem response {s : Hy Scene} (hs : Live s)
    (ht : Tested hs.base (k.freq l s)) {q R : Hy ℝ} {w : Hy Tensor}
    (hw : Fine s.p q R w) : Response s.c s.p q R w (k.frame l s) :=
  ht.response ((h.freq l).gen s hs) ((h.jet l).gen s hs) hw

end Brewed

end Kit

/-! ## Ingredients -/

/-- Data at one point on a chart. Here ξ is normalized and the row
retains the full jet. -/
structure Grain where
  c : Chart
  p : ℝ
  y : T
  ξ : X
  r : RowArg

def Scene.grain (s : Scene) (z : Phase) : Grain :=
  ⟨s.c, s.p, yAt z, s.p⁻¹ • z.2.2, s.d.row (s.c.phys s.j (yAt z))⟩

def kick : Ten ℝ →L[ℝ] Point 3 :=
  (((ContinuousLinearMap.id ℝ _).prod 0).prod 0).prod 0

namespace Grain

variable (v : Grain)

def pt (g : Ten ℝ) : Point 3 :=
  coords g v.r.b0 (v.c.rho v.y) (v.c.B⁻¹ • v.ξ)

def basic : Compass := orient (v.pt v.r.g0)

def slope : Ten ℝ →L[ℝ] Compass :=
  (fderiv ℝ orient (v.pt v.r.g0)).comp kick

def flat (w : Ten ℝ) : Compass :=
  v.basic + v.slope w

def shift₀ : ℝ := shift v.c v.y v.ξ

def weigh : RowArg := v.r.scale v.p⁻¹

def body : C1 := lin v.weigh
def body₂ : C2 := quad v.weigh.g
def body₃ : C3 := cubic v.weigh.g

def dir : T := v.r.η

def factor (i r : Ix) : ℝ := v.c.rho v.y * v.c.J v.y i r

def Q (i : Ix) : Square ℝ := chartQ v.c v.y i
def damp : Square ℝ := v.c.tau (v.y 0) • v.Q 0
def move : Square ℝ := drift v.c v.y (tx 0 v.ξ)

def panelW (w : Jets ℝ) : Square ℂ :=
  block (insertLin v.weigh w) (fun i => v.dir i • ih v.p)

def staticW (w : Jets ℝ) : Square ℂ :=
  v.panelW w - ih v.p • cx v.damp + cx v.move

end Grain

def taper (c : Chart) (p : ℝ) : Sym ℝ :=
  fun t z => ribbon c p z.2 * c.cut (1/2) (3/4) (yAt (t,z))

def imprint (c : Chart) (p : ℝ) : Sym ℝ :=
  fun t z => stamp c p (yAt (t,z)) z.2

namespace Scene

variable (s : Scene)

def tape : Sym ℝ := taper s.c s.p

def bake {E : Type} [SMul ℝ E] (f : Grain → E) : Sym E :=
  smu s.tape (fun t z => f (s.grain (t,z)))

def compass (w : Tensor) : Sym Compass :=
  smu s.tape (fun t z => (s.grain (t,z)).flat (w (tx t z.1)))

def val (w : Tensor) : Sym (Ten ℝ) :=
  smu s.tape (fun t z => w (tx t z.1))

def actD (i : Ix) (f : Sym (Ten ℝ)) : Sym (Ten ℝ) :=
  ∑ r, smu (s.bake (fun v => v.factor i r)) (s.p⁻¹ • δ s.c r f)

def grad (i : Ix) (w : Tensor) : Sym (Ten ℝ) :=
  s.actD i (s.val w)

def hess (i j : Ix) (w : Tensor) : Sym (Ten ℝ) :=
  s.actD i (s.grad j w) - s.p⁻¹ • smu (s.bake fun v => v.dir i) (s.grad j w)

def jetSlot (w : Tensor) : DiffSlot → Sym (Ten ℝ)
  | .val => s.val w
  | .grad i => s.grad i w
  | .hess i j => s.hess i j w

def jet (w : Tensor) : Sym (Jets ℝ) :=
  fun t z => Jets.of (fun d => s.jetSlot w d t z)

def inserted (w : Tensor) : Sym C1 :=
  smu s.tape (fun t z => insertLin (s.grain (t,z)).weigh (s.jet w t z))

def panelW (w : Tensor) : S JetIx JetIx :=
  smu s.tape (fun t z => (s.grain (t,z)).panelW (s.jet w t z))

def staticW (w : Tensor) : S JetIx JetIx :=
  smu s.tape (fun t z => (s.grain (t,z)).staticW (s.jet w t z))

end Scene

namespace Compass

open ContinuousLinearMap

def root : Compass →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (fst _ _ _)

def jet : Compass →L[ℝ] Lift ℝ :=
  (fst _ _ _).comp ((fst _ _ _).comp (snd _ _ _))

def proj : Compass →L[ℝ] M :=
  (snd _ _ _).comp ((fst _ _ _).comp (snd _ _ _))

def left : Compass →L[ℝ] Matrix SymIx JetIx ℝ :=
  (fst _ _ _).comp ((snd _ _ _).comp (snd _ _ _))

def solve : Compass →L[ℝ] Square ℝ :=
  (snd _ _ _).comp ((snd _ _ _).comp (snd _ _ _))

end Compass

/-- Turn (taped) compass data into a rig. -/
def mount (f : Sym Compass) (g : Sym ℝ) : Rig where
  h := sMap Compass.root f + g
  J := sMap cx (sMap Compass.jet f)
  P := sMap cx (sMap Compass.proj f)
  L := sMap cx (sMap Compass.left f)
  S := sMap cx (sMap Compass.solve f)

namespace Scene

def palette (s : Scene) (w : Tensor) : Palette where
  rig := mount (s.compass w) (s.bake Grain.shift₀)
  C := s.staticW w
  Q i := sMap cx (s.bake fun v => v.Q i)
  src := Tuned.source s.p (fee s.c s.p s.m)

end Scene

def kiln : Kit where
  pal := Scene.palette
  cut s _ := imprint s.c s.p

/-! ## Closure reduced to the elementary ingredients -/

def Stock {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Grain → E) : Prop :=
  Brew (fun s _ => s.bake f)

structure Pantry : Prop where
  cut : Brew kiln.cut
  src : Brew (fun s w => (s.palette w).src)
  tape : Brew (fun s _ => s.tape)
  basic : Stock Grain.basic
  slope : Stock Grain.slope
  shift : Stock Grain.shift₀
  dir : Stock Grain.dir
  factor (i r : Ix) : Stock (fun v => v.factor i r)
  body : Stock Grain.body
  body₂ : Stock Grain.body₂
  body₃ : Stock Grain.body₃
  Q (i : Ix) : Stock (fun v => v.Q i)
  damp : Stock Grain.damp
  move : Stock Grain.move

theorem Stock.brew {f : Grain → E} (h : Stock f) : Brew (fun s _ => s.bake f) := h

protected theorem Brew.ih {u : Display (CM I J)} (h : Brew u) :
    Brew (fun s w => ih s.p • u s w) :=
  (h.smul (-Complex.I)).eps.eq (fun _ _ => smul_assoc _ _ _)

theorem Brew.slot {u : Scene → Tensor → DiffSlot → Sym (Ten ℝ)}
    (h : ∀ d, Brew (fun s w => u s w d)) :
    Brew (fun s w t z => Jets.of (fun d => u s w d t z)) := by
  let L : (DiffSlot → Ten ℝ) →L[ℝ] Jets ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Jets.of
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let J (d : DiffSlot) : Ten ℝ →L[ℝ] (DiffSlot → Ten ℝ) :=
    LinearMap.toContinuousLinearMap (LinearMap.single ℝ (fun _ => Ten ℝ) d)
  refine ((sum (l := Finset.univ) (fun d _ => (h d).map (J d))).map L).eq ?_
  intro s w
  funext t z
  simp only [sMap_apply, Finset.sum_apply]
  change L (fun d => u s w d t z) = _
  refine congrArg L ?_
  funext d
  rw [Finset.sum_apply]
  simp [J]

namespace Pantry

variable (h : Pantry)
include h

theorem compass : Brew Scene.compass :=
  (h.basic.brew.add h.slope.brew.touch).eq fun _ _ =>
    funext fun _ => funext fun _ => smul_add ..

theorem val : Brew Scene.val :=
  (h.tape.map ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (ContinuousLinearMap.id ℝ (Ten ℝ)))).touch

theorem act {u : Display (Ten ℝ)} (g : Brew u) (i : Ix) :
    Brew (fun s w => s.actD i (u s w)) :=
  .sum (fun r _ => (h.factor i r).brew.smu (g.natural r))

theorem grad (i : Ix) : Brew (fun s => s.grad i) :=
  h.act h.val i

theorem hess (i j : Ix) : Brew (fun s => s.hess i j) := by
  have d : Brew (fun s _ => s.bake (fun v => v.dir i)) :=
    h.dir.brew.map (ContinuousLinearMap.proj i : T →L[ℝ] ℝ)
  exact (h.act (h.grad j) i).sub (d.smu (h.grad j)).eps

theorem jet : Brew Scene.jet := by
  refine Brew.slot (u := Scene.jetSlot) ?_
  rintro (_|i|_)
  · exact h.val
  · exact h.grad i
  · exact h.hess _ _

theorem inserted : Brew Scene.inserted := by
  have a := h.body₂.brew.bil contract₂ h.jet
  have b := (h.body₃.brew.bil contract₂ h.jet).bil contract₂ h.jet
  refine ((h.body.brew.add (a.smul (2:ℝ))).add (b.smul (3:ℝ))).eq ?_
  intro s w
  funext t z
  let v := s.grain (t,z)
  let x := s.tape t z
  let j := s.jet w t z
  change x • insertLin v.weigh j =
    x • v.body + (2:ℝ) • contract (x • v.body₂) j +
      (3:ℝ) • contract (contract (x • v.body₃) j) j
  simp only [insertLin, smul_contract, smul_add]
  rw [smul_comm x (2:ℝ), smul_comm x (3:ℝ)]
  rfl

end Pantry

namespace Panel

def mountSeat : C1 →L[ℝ] Square ℂ :=
  cx.comp land₀ + (-Complex.I) • cx.comp land₁ + cx.comp land₂

def mountDir : T →L[ℝ] Square ℂ :=
  cx.comp (low.comp ((0 : T →L[ℝ] _).prod (ContinuousLinearMap.id ℝ T)))

theorem mount_block (c : C1) (v : T) (δ : ℂ) :
    block c (fun i => v i • δ) =
      mountSeat c + cx (Chief.top 0) + δ • mountDir v := by
  rw [block_form, seat_blocks]
  rfl

end Panel

namespace Pantry

variable (h : Pantry)
include h

theorem panelW : Brew Scene.panelW := by
  have g := h.inserted.map Panel.mountSeat
  have j := h.tape.map ((ContinuousLinearMap.id ℝ ℝ).smulRight (cx (Chief.top 0)))
  refine ((g.add j).add (h.dir.brew.map Panel.mountDir).ih).eq ?_
  intro s w
  funext t z
  simp only [Scene.panelW, smu, Grain.panelW, Panel.mount_block, Pi.add_apply,
    sMap_apply, Pi.smul_apply, Scene.bake, Scene.inserted, map_smul, smul_add]
  rw [smul_comm _ (ih _)]
  rfl

theorem staticW : Brew Scene.staticW := by
  refine ((h.panelW.sub (h.damp.brew.map cx).ih).add (h.move.brew.map cx)).eq ?_
  intro s w
  funext t z
  simp only [Scene.staticW, Scene.panelW, smu, Grain.staticW, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, sMap_apply, Scene.bake, map_smul, smul_add, smul_sub]
  rw [smul_comm _ (ih _)]
  rfl

theorem kiln : kiln.Brewed where
  cut := h.cut
  h := (h.compass.map Compass.root).add h.shift.brew
  J := (by have g := (h.compass.map Compass.jet).map cx; exact g)
  P := (by have g := (h.compass.map Compass.proj).map cx; exact g)
  L := (by have g := (h.compass.map Compass.left).map cx; exact g)
  S := (by have g := (h.compass.map Compass.solve).map cx; exact g)
  C := h.staticW
  Q i := (by have g := (h.Q i).brew.map cx; exact g)
  src := h.src

end Pantry

/-! ## Exact identification on an active germ -/

namespace Scene

def x (s : Scene) (z : Phase) : T := s.c.phys s.j (yAt z)

theorem grain_dir (s : Scene) (z : Phase) : (s.grain z).dir = dir (s.x z) :=
  s.d.row_η _

/-- Agreement between chart insertion and physical insertion, away
from the extension boundary. -/
structure Open (s : Scene) (w u : Tensor) (z : Phase) : Prop where
  zone : yAt z ∈ s.c.zone 1
  tape : s.tape z.1 z.2 = 1
  agree : w (yLin z) = u (s.x z)

section

variable {f : Sym E} {g : T → E} {z : Phase}

theorem δ_germ [FiniteDimensional ℝ E] (hz : ‖yAt z‖ < 1/2)
    (he : Function.uncurry f =ᶠ[𝓝 z] g ∘ yAt) (hd : DifferentiableAt ℝ g (yAt z))
    (c : Chart) (i : Ix) :
    δ c i f z.1 z.2 = c.delta i g (yAt z) := by
  have h := (hd.hasFDerivAt.comp z (yAt_der hz)).congr_of_eventuallyEq he
  simp only [δ_apply, Pi.smul_apply]
  rw [sd_eq h.differentiableAt]
  rw [Prod.mk.eta, h.fderiv, ContinuousLinearMap.comp_apply, yLin_ey]
  rfl

end

section

variable {s : Scene} {w u : Tensor} {z : Phase}

theorem Open.ne (h : Open s w u z) (hc : s.c.Works) : s.x z ≠ 0 :=
  hc.phys_ne h.zone s.j

theorem Open.bake {E : Type} [MulAction ℝ E] (h : Open s w u z) (f : Grain → E) :
    s.bake f z.1 z.2 = f (s.grain z) := by
  rw [Scene.bake, smu, h.tape, one_smul]

theorem Open.val (h : Open s w u z) : s.val w z.1 z.2 = u (s.x z) := by
  rw [Scene.val, smu, h.tape, one_smul]; exact h.agree

theorem Open.act {f : Sym (Ten ℝ)} {g : Tensor}
    (h : Open s w u z) (hc : s.c.Works)
    (he : Function.uncurry f =ᶠ[𝓝 z] g ∘ s.x)
    (hd : DifferentiableAt ℝ g (s.x z)) (i : Ix) :
    s.actD i f z.1 z.2 = s.p⁻¹ • Cyl.rpd i g (s.x z) := by
  unfold x at hd
  have chain (r : Ix) := δ_germ (g := g ∘ s.c.phys s.j)
    (hc.cell h.zone) he
    (hd.comp _ ((s.c.contDiff_phys s.j (n := 1)).differentiable one_ne_zero _))
    s.c r
  rw [Cyl.rpd, x, Chart.rad_phys, mul_comm _ (s.c.rho _), mul_smul, hc.pd_phys hd,
    Finset.smul_sum, Finset.smul_sum]
  simp only [actD, Finset.sum_apply, smu, Pi.smul_apply, h.bake, chain]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_comm _ s.p⁻¹, Grain.factor, mul_smul]
  rfl

variable (hc : s.c.Works) (hd : Cyl.IsCd 2 u) (hz : ∀ᶠ z' in 𝓝 z, Open s w u z')
include hc hd hz

theorem grad_eq (i : Ix) : s.grad i w z.1 z.2 = s.p⁻¹ • Cyl.rpd i u (s.x z) :=
  have h := hz.self_of_nhds
  h.act hc (hz.mono fun _ h => h.val) (hd.differentiableAt (h.ne hc) (by simp)) i

theorem hess_eq (i j : Ix) :
    s.hess i j w z.1 z.2 =
      (s.p⁻¹ ^ 2) •
        (Cyl.rpd i (Cyl.rpd j u) (s.x z) - dir (s.x z) i • Cyl.rpd j u (s.x z)) := by
  have h := hz.self_of_nhds
  have ha := h.act (f := s.grad j w) (g := s.p⁻¹ • Cyl.rpd j u) hc
    ((eventually_eventually_nhds.mpr hz).mono fun _ hz => grad_eq hc hd hz j)
    (((hd.rpd j (l := 1) le_rfl).differentiableAt (h.ne hc) one_ne_zero).const_smul _) i
  simp only [hess, Pi.sub_apply, Pi.smul_apply, smu, ha, h.bake, grad_eq hc hd hz,
    Cyl.rpd_const_smul]
  rw [pow_two, mul_smul, smul_sub, smul_sub]
  rw [smul_comm ((s.grain z).dir i) s.p⁻¹, grain_dir]

theorem jet_eq :
    s.jet w z.1 z.2 = Jets.scale s.p⁻¹ (jPhys u (s.x z)) := by
  have h := hz.self_of_nhds
  rw [← Jets.ofWJ_toWJ (jPhys u _), jPhys_toWJ (h.ne hc) (hd.contDiffAt (h.ne hc)),
    rj2_eq hd]
  have ext {x y : Jets ℝ} (h : ∀ d, x.part d = y.part d) : x = y :=
    funext fun i => congrFun (h i.1) i.2
  refine ext fun d => ?_
  rw [Jets.part_scale]
  cases d with
  | val =>
    rw [show DiffSlot.val.order = 0 from rfl, pow_zero, one_smul]
    exact h.val
  | grad i =>
    rw [show (DiffSlot.grad i).order = 1 from rfl, pow_one]
    exact grad_eq hc hd hz i
  | hess i j => exact hess_eq hc hd hz i j

end

section

variable (s : Scene) (u : Tensor)

def station : Station :=
  ⟨s.c,s.p,s.j,s.d.g + u,s.d.block⟩

def actualPt (z : Phase) : Point 3 :=
  coords ((s.station u).met z) ((s.station u).block z) ((s.station u).ρ z) ((s.station u).k z)

def actualCompass : Sym Compass :=
  smu s.tape (fun t z => orient (s.actualPt u (t,z)))

def high (z : Phase) : Square ℝ :=
  let st := s.station u
  Chief.K (Gravity.linA (st.met z) (st.block z)) (st.ρ z) (st.ζ z)

def low (z : Phase) : Square ℝ :=
  let st := s.station u
  Chief.lower (st.B z) (dir (s.x z)) - st.τ z • Chief.Q (st.ρ z)

def pivot : Pivot where
  rig := mount (s.actualCompass u) (s.bake Grain.shift₀)
  K t z := cx (s.high u (t,z))
  lower t z := ih s.p • cx (s.low u (t,z))

theorem actualPt_eq (z : Phase) :
    s.actualPt u z = (s.grain z).pt ((s.grain z).r.g0) + kick (u (s.x z)) := by
  simp only [grain, Grain.pt, Core.row_g0, Core.row_b0, coords, kick]
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) ?_
  all_goals exact (add_zero _).symm

theorem height (t : ℝ) (z : PS 3) :
    (s.pivot u).rig.h t z =
      s.tape t z * ((s.station u).ζ (t,z) 0 + Wave.shift s.c (yAt (t,z)) (s.p⁻¹ • z.2)) := by
  simp only [pivot, mount, Pi.add_apply, sMap_apply, actualCompass, smu, bake, map_smul]
  rw [mul_add]
  rfl

theorem phase_eq (hp : 0 < s.p) :
    phase s.c s.p (s.d.g + u) s.j = (-(s.c.D*s.p)) • (s.pivot u).rig.h := by
  funext t z
  simp only [Pi.smul_apply, height, tape, taper, Wave.shift, Station.ζ, Station.met,
    station, Station.x, yAt, Station.k, kAt, Bichar.wav, tx_zero, phase, Chart.ham, Chart.root]
  rw [smul_comm s.c.B⁻¹ s.p⁻¹, Bichar.ham_smul _ _ (inv_nonneg.mpr hp.le),
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem tape_width : Chart.Width (1/2) (3/4) := by constructor <;> norm_num

theorem tape_one (hc : s.c.Works) (t : ℝ) (z : PS 3)
    (hz : yAt (t,z) ∈ s.c.zone (1/2)) (ha : z.2 ∈ ann s.c s.p (4/2)) :
    s.tape t z = 1 := by
  rw [tape, taper, ribbon, band_one (by norm_num) ha, hc.cut_one tape_width hz, mul_one]

theorem plane_eq (hc : s.c.Works) :
    plane s.c s.p s.d s.j (s.d.g + u) =
      smu (imprint s.c s.p) (sMap Compass.jet (s.actualCompass u)) := by
  funext t z
  rw [plane, tint, Chief.polarJet_eq, smu, sMap_apply, actualCompass, smu, map_smul, imprint]
  by_cases h : stamp s.c s.p (yAt (t,z)) z.2 = 0
  · unfold yAt at *
    simp only [h, zero_smul]
  obtain ⟨hy,ha⟩ := stamp_mem hc h
  rw [tape_one s hc t z (hc.zone_mono (by norm_num) hy)
    (ann_mono one_pos (by norm_num) ha), one_smul]
  rfl

theorem plane_spin (hc : s.c.Works) :
    sMap cx (plane s.c s.p s.d s.j (s.d.g + u)) =
      smu (imprint s.c s.p) (s.pivot u).rig.J := by
  rw [s.plane_eq u hc]
  exact funext fun _ => funext fun _ => map_smul cx ..

end

/-- Geometry on the active germ. -/
structure Lit (s : Scene) (w u : Tensor) (z : Phase) : Prop where
  works : s.c.Works
  glow : ∀ᶠ z' in 𝓝 z, Open s w u z'
  regular : (s.d.row (s.x z)).Regular
  pair : GoodPair ((s.station u).met z) ((s.station u).block z)
  cg : ContDiffAt ℝ 1 (s.d.g + u) (s.x z)
  cb : ContDiffAt ℝ 1 s.d.block (s.x z)
  cu : Cyl.IsCd 2 u
  ne : (s.station u).k z ≠ 0
  diff : DifferentiableAt ℝ (Function.uncurry (s.pivot u).rig.h) z

namespace Lit

variable {s : Scene} {w u : Tensor} {z : Phase} (h : Lit s w u z)
include h

theorem here : Open s w u z := h.glow.self_of_nhds

theorem actual : s.actualCompass u z.1 z.2 = orient (s.actualPt u z) := by
  rw [actualCompass, smu, h.here.tape, one_smul]

theorem aligned :
    (s.station u).Aligned (s.palette w) (s.pivot u) z where
  works := h.works
  zone := h.here.zone
  pair := h.pair
  cg := h.cg
  cb := h.cb
  ne := h.ne
  diff := h.diff
  phase := by rw [height, h.here.tape, one_mul]; rfl
  J := by simp only [pivot, mount, sMap_apply, h.actual]; rfl
  P := by simp only [pivot, mount, sMap_apply, h.actual]; rfl
  L := by simp only [pivot, mount, sMap_apply, h.actual]; rfl
  S := by simp only [pivot, mount, sMap_apply, h.actual]; rfl
  K := rfl
  Q i := by simp only [palette, sMap_apply, h.here.bake]; rfl
  lower := rfl

variable [Gravity.API] [Gravity.StressAPI]

theorem static :
    (s.palette w).C z.1 z.2 =
      chartC s.c s.p s.d s.j u (yAt z) (tx 0 (s.p⁻¹ • z.2.2)) := by
  change s.staticW w z.1 z.2 = _
  rw [staticW, smu, h.here.tape, one_smul, Prod.mk.eta, jet_eq h.works h.cu h.glow,
    Grain.staticW, Grain.panelW, chartC, panel, grain_dir]
  have he := weight_insertLin h.regular (jPhys u (s.x z)) s.p⁻¹
  unfold x at he
  rw [he]
  rfl

theorem fit : Tuned.Fit s.c s.p (s.palette w) (guide s.c s.p s.d s.j u)
    (fee s.c s.p s.m) z.1 z.2 :=
  fit_guide h.aligned.Q h.static rfl

end Lit

end Scene

/-! ## Local estimates reduced to ingredient tests -/

def Scene.gap (s : Scene) (u : Tensor) : S JetIx JetIx :=
  let st := s.station u
  fun t z => panel s.p s.d u (st.x (t,z)) -
    (cx (Chief.top (Gravity.linA (st.met (t,z)) (st.block (t,z)))) +
      ih s.p • cx (Chief.lower (st.B (t,z)) (dir (st.x (t,z)))))

theorem frame_strip (s : Scene) (l : ℕ) (w : Tensor) :
    (kiln.frame l s).U w = kiln.jet l s w :=
  funext fun _ => funext fun _ => strip_paint _

structure Shot extends Spot where
  d : Hy Core
  j : Hy ℤ
  m : Hy MassSym
  u : Hy Tensor
  w : Hy Tensor

instance : Coe Shot Spot := ⟨Shot.toSpot⟩

namespace Shot

variable (s : Shot)

def scene : Hy Scene := ⟨s.c, s.p, s.d, s.j, s.m⟩

abbrev cut : Hy (Sym ℝ) := imprint s.c s.p
abbrev pal : Hy Palette := s.scene.palette s.w
abbrev pivot : Hy Pivot := s.scene.pivot s.u

structure Flash : Prop where
  lit : Here s (fun t z => s.scene.Lit s.w s.u (t,z))
  gap : Depth s 2 (s.scene.gap s.u)
  Q (i : Ix) : Depth s 0 (s.pal.Q i)
  src : Depth s 2 s.pal.src
  high : Size s 1 (fun t z => s.scene.high s.u (t,z))
  low : Size s s.q (fun t z => s.scene.low s.u (t,z))

structure Tests : Prop where
  works : Ev s.c.Works
  pos : Ev (0 < s.p)
  cut : Size s 1 s.cut
  compass : Size s 1 (s.scene.actualCompass s.u)
  shift : Size s 1 (s.scene.bake Grain.shift₀)
  flat : Size s (s.μ^2) (s.scene.compass s.w - s.scene.actualCompass s.u)
  active : Flash s ∨ Coin s s.cut 0

namespace Tests

variable {s} (h : Tests s)
include h

theorem principal :
    Size s 1 (plane s.c s.p s.d s.j (s.d.g + s.u)) :=
  ((h.cut.smu (h.compass.map Compass.jet)).mono (by fgrow [])).congr
    (.of_ev (h.works.mono fun hc => s.scene.plane_eq _ hc))

theorem phase : Size s 1 s.pivot.rig.h := by
  have g := (h.compass.map Compass.root).add h.shift
  exact g

theorem approach : Flat s s.pal.rig s.pivot.rig := by
  have A {I J : Type} [Fintype I] [Fintype J] (L : Compass →L[ℝ] Matrix I J ℝ) :
      Same s 2 (sMap cx (sMap L (s.scene.compass s.w)))
        (sMap cx (sMap L (s.scene.actualCompass s.u))) :=
    .of ((Depth.cx2 (h.flat.map L)).eq (by intro; rw [map_sub, map_sub]))
  have b : Size s (s.μ^2) (s.pal.rig.h - s.pivot.rig.h) :=
    (h.flat.map Compass.root).eq (by
      intro
      simp only [pal, pivot, Scene.palette, Scene.pivot, mount, map_sub, add_sub_add_right_eq_sub])
  exact ⟨b.sec, A Compass.jet, (A Compass.proj).mono (by decide),
    (A Compass.left).mono (by decide), (A Compass.solve).mono (by decide)⟩

theorem depthJ : Depth s 0 s.pivot.rig.J := by
  have g := Depth.cx0 (h.compass.map Compass.jet)
  exact g

variable [PolarBase] [Gravity.API] [Gravity.StressAPI]

theorem tuned (hf : Flash s) : Tuned s s.pal s.pivot where
  phase := h.phase
  J := h.depthJ
  P := by have g := Depth.cx0 (h.compass.map Compass.proj); exact g
  L := by have g := Depth.cx0 (h.compass.map Compass.left); exact g
  S := by have g := Depth.cx0 (h.compass.map Compass.solve); exact g
  flat := h.approach
  K := by have g := Depth.cx0 hf.high; exact g
  lower := by have g := Depth.lower hf.low; exact g
  Q := hf.Q
  src := hf.src
  compare := .of (hf.gap.congr (hf.lit.imp fun _ _ h => h.aligned.discrepancy h.static))
  span := hf.lit.imp fun _ _ h => h.aligned.span
  skew := hf.lit.again.imp fun t z h => by
    have g := Station.skew (z := (t,z)) (h.mono fun _ h => h.aligned)
    exact g

variable (l : ℕ)

theorem output :
    Same s 1 (kiln.jet l s.scene s.w) (smu s.cut s.pivot.rig.J) ∧
    Harmonized s s.pivot.rig.h (kiln.freq l s.scene s.w) := by
  have g := Tuned.output l h.phase h.approach.phase h.cut (h.active.imp_left h.tuned)
  exact g

theorem bright (low : s.q ≲[s.b] 1) :
    CastSize s (plane s.c s.p s.d s.j (s.d.g+s.u)) ((kiln.frame l s.scene).J s.w) := by
  have g := h.principal.cast ((h.output l).1.trans
    (.coin (.of_ev (h.works.mono fun hc => (s.scene.plane_spin s.u hc).symm)))) low
  exact g

theorem left (low : s.q ≲[s.b] 1) :
    LeftSize s (Wave.phase s.c s.p (s.d.g+s.u) s.j) ((kiln.frame l s.scene).F s.w) := by
  have g := (h.output l).2.left low _ (h.pos.mono (s.scene.phase_eq s.u))
  exact g

omit [PolarBase] [Gravity.API] [Gravity.StressAPI] in
theorem flash (hc : Coin s s.cut 1) : Flash s := by
  refine h.active.resolve_right fun hz => ?_
  have bad := (hz.symm.trans hc).here
  have hb : Ev False := bad.mono fun h => zero_ne_one h.self_of_nhds
  exact hb.exists.choose_spec

theorem follow (hc : Coin s s.cut 1) :
    Same s 1 ((kiln.frame l s.scene).U s.w) s.pivot.rig.J := by
  simp only [frame_strip]
  refine (h.output l).1.trans (.coin (hc.here.imp ?_))
  intro _ t z he
  dsimp only
  rw [smu, he, Pi.one_apply, Pi.one_apply, one_smul]

theorem pass (hc : Coin s s.cut 1)
    (hm : Size s 1 (Tuned.takeMask (guide s.c s.p s.d s.j s.u))) :
    Size s (s.μ ^ (l+2))
      ((guide s.c s.p s.d s.j s.u).pass s.p
        ((kiln.frame l s.scene).U s.w)
        ((kiln.frame l s.scene).F s.w)
        (fee s.c s.p s.m) (l+2)) := by
  simp only [frame_strip]
  have hf := h.flash hc
  have g := (h.tuned hf).pass l (L := fee s.c s.p s.m) (hf.lit.imp fun _ _ h => h.fit) hm hc
  exact g

end Tests
end Shot

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
