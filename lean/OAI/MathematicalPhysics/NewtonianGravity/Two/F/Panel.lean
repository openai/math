module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal.Spec

import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.UMonad

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul Terminal
open scoped Gauge Pair Close UProd

/-! ## Board -/

/-- Auxiliary tie parameters, one pair for each wing. -/
abbrev Ties := Pair × Pair

abbrev Knobs := Ties × Dials

/-- Internal coordinates for a passage. Knobs; relative spin; planar
coordinates `(s,t)`; a normal pair; bindings.
Projections: `fst`, `rsp`, `st`, `bud`, `bindings`. Constructor: `plant`. -/
abbrev Board := Knobs × ℝ × (Pair × Pair) × Pair

variable [World]

namespace Board

@[ultra] def rsp (x : Ul Board) : Ul ℝ := x.snd.fst

@[ultra] def st (x : Ul Board) : Ul Pair := x.snd.snd.fst.fst

@[ultra] def bud (x : Ul Board) : Ul Pair := x.snd.snd.fst.snd

@[ultra] def bindings (x : Ul Board) : Ul Pair := x.snd.snd.snd

@[ultra] def plant (k : Ul Knobs) (u : Ul ℝ) (v n ij : Ul Pair) : Ul Board :=
  pair k (pair u (pair (pair v n) ij))

/-- Pure variation in `(s,t)`. -/
def leafDir (v : Ul Pair) : Ul Board := plant 0 0 v 0 0

def es := leafDir (std Pair.e₁)

def et := leafDir (std Pair.e₂)

/-- Nominal point with ties, spin and internal plane coordinates specified. -/
def start (c : Clock) (η : Ul Ties) (u : Ul ℝ) (v : Ul Pair) : Ul Board :=
  plant (pair η (nominal c)) u v 0 (pair (c.s 0.4) 0)

/-- The physical requirement applies when ties are fixed as at `x`
and dials are filled. -/
def Live (c : Clock) (x y : Ul Board) : Prop :=
  y.fst.fst = x.fst.fst ∧ Filled c y.fst.snd

/-- Infinitesimal variation at fixed calibration parameters. -/
structure FixedKnobs (v : Ul Board) : Prop where
  knobs : v.fst = 0
  rsp : Board.rsp v = 0

end Board

open Board

/-- The board has two **banks** corresponding to the ends of
the passage: each has its own tie parameter and binding. To
allow working also with passages in reversed orientation, specify
the bank of an edge explicitly. -/
inductive Bank
  | entrance
  | exit

def Bank.opposite : Bank → Bank
  | .entrance => .exit
  | .exit => .entrance

namespace Bank

def sign : Bank → Ul ℝ
  | .entrance => -1
  | .exit => 1

/-- Tie parameters. -/
def slot : Bank → Ul Board → Ul Pair
  | .entrance => fun x => x.fst.fst.fst
  | .exit => fun x => x.fst.fst.snd

/-- Binding. -/
def clasp : Bank → Ul Board → Ul ℝ
  | .entrance => fun x => (bindings x).fst
  | .exit => fun x => (bindings x).snd

end Bank

/-! ## Panels and edges -/

/-- One endpoint, and its normal matrix. -/
structure Edge where
  f : Ul Board → Ul Dock
  mat : Ul Board → Ul Pair.End

namespace Edge

variable (E : Edge)

/-- East coordinate (position, momentum). -/
def east (x : Ul Board) : Ul Pair := (E.f x).fst.fst

/-- s variation of east. -/
def along (x : Ul Board) : Ul Pair := ud E.east x es

/-- t variation of east. -/
def across (x : Ul Board) : Ul Pair := ud E.east x et

/-- Density in internal coordinates. -/
def jac (x : Ul Board) : Ul ℝ := uarea (E.along x) (E.across x)

/-- Momentum tilt, i.e. s variation. -/
def tilt (x : Ul Board) : Ul ℝ := (E.along x).snd

structure Normal (y : Ul Board) : Prop where
  plane : (E.f y).fst.snd = 0
  push (v : Ul Board) : (ud E.f y v).fst.snd = uclm (E.mat y) (bud v)

structure Valid (g : Gauge (Ul ℝ)) (x : Ul Board) (s : Bank) (sign : Ul ℝ) : Prop where
  good : Good g ⊤ E.f x 1
  mat : Good g ⊤ E.mat x 1
  clasp {y} : y ≈⟦g⟧ x → (E.f y).snd.fst = s.clasp y
  normal {y} : y ≈⟦g⟧ x → bud y = 0 → E.Normal y
  det {y} : y ≈⟦g⟧ x → bud y = 0 → udet (E.mat y) = sign

/-- Transmission test: for transverse planar-coordinate
variations with very small endpoint east variation, get a specific
order for the phase variation. -/
def Sends (c : Clock) (y : Ul Board) (v : Pair) (w : Ul ℝ) : Prop :=
  ∀ v', un (v' - std v) ≺⟦c.p⟧ 1 →
    un (ud E.east y (leafDir v')) ≼⟦c.g⟧ c.s 1 →
    (ud E.f y (leafDir v')).snd.snd ≍⟦c.g⟧ w

/-- Entrance alignment: position zero, fold density zero and
horizontal line, to high accuracy. The tangents are also standardized
up to smaller-than-polynomial errors. -/
structure Aligned (c : Clock) (x : Ul Board) : Prop where
  center : (E.east x).fst ≼⟦c.g⟧ c.s prec
  jac : E.jac x ≼⟦c.g⟧ c.s prec
  tilt : E.tilt x ≼⟦c.g⟧ c.s prec
  along : un (E.along x - std Pair.e₁) ≺⟦c.p⟧ 1
  across : un (E.across x) ≺⟦c.p⟧ 1
  simple : ud E.jac x es ≍⟦c.p⟧ 1

/-- Aim terminal east at zero, with *tiny positive* terminal slope. -/
structure Aimed (c : Clock) (x : Ul Board) : Prop where
  center : un (E.east x) ≼⟦c.g⟧ c.s prec
  along : un (E.along x) ≺⟦c.p⟧ 1
  across : un (E.across x - pair 1 (c.sp 1)) ≼⟦c.g⟧ c.s prec

end Edge

/-- A passage in internal coordinates; both endpoints given as
functions on the board, also a fee for use with the physical
requirement. -/
structure Panel where
  left : Edge
  right : Edge
  fee : Ul Board → Ul Pair

namespace Panel

variable (P : Panel)

/-- Validity on the monad of `x` (including the pullback identity).
Usually the right bank `s` is `exit` and, for bud zero, both matrices
have determinant 1. In the opposite orientation they have
determinant −1 there. -/
structure Valid (g : Gauge (Ul ℝ)) (x : Ul Board) (s : Bank) : Prop where
  bound : un x ≼⟦g⟧ 1
  left : P.left.Valid g x s.opposite s.sign
  right : P.right.Valid g x s s.sign
  area {y v w} : y ≈⟦g⟧ x → FixedKnobs v → FixedKnobs w →
    uport (ud P.left.f y v) (ud P.left.f y w) =
      uport (ud P.right.f y v) (ud P.right.f y w)

structure Wet (T : Setup) (y : Ul Board) : Prop where
  wet : Sails T (rsp y) .past .future (P.left.f y) (P.right.f y) (P.fee y)
  cont : Cts P.fee y

/-- Overall normal transport (bud zero; ordinary orientation). -/
def mat (x : Ul Board) : Ul Pair.End :=
  P.right.mat x * uadj (P.left.mat x)

/-- Normal activation readout. -/
def active (x : Ul Board) : Ul ℝ :=
  (uclm (uadj (P.mat x) * ud P.mat x es) (std Pair.e₁)).fst

/-!
Rank tests in the gauge at height √K:

* Changing spin, keeping the east positions fixed, must move
  the tilt.
* Changing one dial (its first component) or the entrance binding, keeping the positions
  and tilt fixed (spin free), must move the fold determinant.
-/

/-- Tangent meeting the three constraints to first order. -/
structure Silent (c : Clock) (x v : Ul Board) : Prop where
  bound : un v ≼⟦c.p⟧ 1
  bud : Board.bud v = 0
  left : (ud P.left.east x v).fst ≺⟦c.p⟧ 1
  right : (ud P.right.east x v).fst ≺⟦c.p⟧ 1
  tilt : ud P.left.tilt x v ≺⟦c.p⟧ 1

structure Pivots (c : Clock) (x : Ul Board) : Prop where
  speed {v} : P.Silent c x v → v.fst = 0 → bindings v = 0 → rsp v ≠ 1
  dial {v} : P.Silent c x v → bindings v = 0 →
    ∀ i, v.fst = pair 0 (basis i) → ¬ ud P.left.jac x v ≺⟦c.p⟧ 1
  entrance {v} : P.Silent c x v → v.fst = 0 → bindings v = pair 1 0 →
    ¬ ud P.left.jac x v ≺⟦c.p⟧ 1

structure Passes (T : Setup) (c : Clock) (y : Ul Board) : Prop where
  wet : P.Wet T y
  left : bud y = 0 → P.left.Sends c y Pair.e₂ 1
  right : bud y = 0 → P.right.Sends c y Pair.e₁ (c.s Exp.r)

/-- Panel prepared to start tuning at nominal `x`. -/
structure Ready (T : Setup) (c : Clock) (α : Ul ℝ) (x : Ul Board) : Prop where
  rsp : Board.rsp x - 1 ≺⟦⊥⟧ 1
  valid : P.Valid c.p x .exit
  aligned : P.left.Aligned c x
  aimed : P.right.Aimed c x
  rotate : un (P.mat x - std Pair.rot α) ≼⟦c.g⟧ c.s prec
  active : P.active x ≍⟦c.p⟧ 1
  pivots : P.Pivots c x
  passes {y} : y ≈⟦c.p⟧ x → Live c x y → P.Passes T c y

end Panel

/-- Target at this stage: a prepared panel. -/
def Prepared (T : Setup) (c : Clock) (α : Ul ℝ) : Prop :=
  ∃ P : Panel, ∃ η u v, P.Ready T c α (start c η u v)

/-- Final part of calibration. -/
def Finale.Spec : Prop :=
  ∀ [World] (T : Setup), T.Good → ∀ (c : Clock), Tune c →
    ∀ α, Prepared T c α → ∃ f : Focus, f.Valid T α ∧ f.s = c.s

/-! ## Board lemmas -/

section

variable {g : Gauge (Ul ℝ)} {x y : Ul Board}

namespace Board

section

variable (k : Ul Knobs) (u : Ul ℝ) (v n b : Ul Pair)

@[scoped simp] lemma fst_plant : (plant k u v n b).fst = k := fst_pair ..

@[scoped simp] lemma rsp_plant : rsp (plant k u v n b) = u := by
  simp only [plant, rsp, snd_pair, fst_pair]

@[scoped simp] lemma st_plant : st (plant k u v n b) = v := by
  simp only [plant, st, snd_pair, fst_pair]

@[scoped simp] lemma bud_plant : bud (plant k u v n b) = n := by
  simp only [plant, bud, snd_pair, fst_pair]

@[scoped simp] lemma bindings_plant : bindings (plant k u v n b) = b := by
  simp only [plant, bindings, snd_pair]

end

lemma plant_eta (x : Ul Board) : plant x.fst (rsp x) (st x) (bud x) (bindings x) = x := by
  transfer
  rfl

lemma eq_plant {k u v n b} (hk : x.fst = k) (hu : rsp x = u) (hv : st x = v)
    (hn : bud x = n) (hb : bindings x = b) : x = plant k u v n b := by
  rw [← hk, ← hu, ← hv, ← hn, ← hb, plant_eta]

lemma leafDir_eq (v : Ul Pair) : leafDir v = v.fst • es + v.snd • et := by
  unfold es et leafDir
  transfer
  simp [Pair.e₁, Pair.e₂, Prod.smul_mk]

lemma ud_leafDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Ul Board → Ul E) (x : Ul Board) (v : Ul Pair) :
    ud f x (leafDir v) = v.fst • ud f x es + v.snd • ud f x et := by
  rw [leafDir_eq, ud_add_input, ud_smul_input, ud_smul_input]

lemma plant_bound {k : Ul Knobs} {u : Ul ℝ} {v n b : Ul Pair}
    (hk : un k ≼⟦g⟧ 1) (hu : un u ≼⟦g⟧ 1) (hv : un v ≼⟦g⟧ 1)
    (hn : un n ≼⟦g⟧ 1) (hb : un b ≼⟦g⟧ 1) :
    un (plant k u v n b) ≼⟦g⟧ 1 :=
  hk.vpair (hu.vpair ((hv.vpair hn).vpair hb))

lemma plant_close {k k' : Ul Knobs} {u u' : Ul ℝ} {v v' n n' b b' : Ul Pair}
    (hk : k ≈⟦g⟧ k') (hu : u ≈⟦g⟧ u') (hv : v ≈⟦g⟧ v')
    (hn : n ≈⟦g⟧ n') (hb : b ≈⟦g⟧ b') :
    plant k u v n b ≈⟦g⟧ plant k' u' v' n' b' :=
  hk.npair (hu.npair ((hv.npair hn).npair hb))

lemma plant_diff {r : Ul ℝ}
    {k k' : Ul Knobs} {u u' : Ul ℝ} {v v' n n' b b' : Ul Pair}
    (hk : un (k - k') ≼⟦g⟧ r) (hu : un (u - u') ≼⟦g⟧ r) (hv : un (v - v') ≼⟦g⟧ r)
    (hn : un (n - n') ≼⟦g⟧ r) (hb : un (b - b') ≼⟦g⟧ r) :
    un (plant k u v n b - plant k' u' v' n' b') ≼⟦g⟧ r :=
  hk.npair (hu.npair ((hv.npair hn).npair hb))

lemma leafDir_bound {v : Ul Pair} (hv : un v ≼⟦g⟧ 1) :
    un (leafDir v) ≼⟦g⟧ 1 :=
  plant_bound (by trop) (by trop) hv (by trop) (by trop)

lemma leafDir_close {v v' : Ul Pair} (h : v ≈⟦g⟧ v') :
    leafDir v ≈⟦g⟧ leafDir v' :=
  plant_close .nrefl .nrefl h .nrefl .nrefl

lemma es_bound : un es ≼⟦g⟧ 1 := leafDir_bound (by trop)

lemma et_bound : un et ≼⟦g⟧ 1 := leafDir_bound (by trop)

end Board

end

/-! ## Bank lemmas -/

namespace Board

/-- Origin for preparation. -/
def origin (c : Clock) : Ul Board := plant (pair 0 (nominal c)) 1 0 0 0

lemma origin_bound (c : Clock) {g : Gauge (Ul ℝ)} : un (origin c) ≼⟦g⟧ 1 := by
  have h := (nominal_small c).mono bot_le
  unfold origin
  exact plant_bound (by trop [h]) (by trop) (by trop) (by trop) (by trop)

@[scoped simp] lemma origin_bud (c : Clock) : bud (origin c) = 0 := bud_plant ..

lemma leaf_fixed (v : Ul Pair) : FixedKnobs (leafDir v) :=
  ⟨fst_plant .., rsp_plant ..⟩

end Board

namespace Bank

variable (s : Bank) (x : Ul Board)

omit [World] in
lemma opposite_opposite : s.opposite.opposite = s := by cases s <;> rfl

lemma sign_opposite : s.opposite.sign = -s.sign := by cases s <;> simp [opposite, sign]

lemma slot_eq_zero (h : x.fst.fst = 0) : s.slot x = 0 := by
  cases s <;> simp [slot, h]

lemma clasp_eq_zero (h : bindings x = 0) : s.clasp x = 0 := by
  cases s <;> simp [clasp, h]

lemma slot_fixed {v} (hv : FixedKnobs v) : s.slot v = 0 :=
  s.slot_eq_zero _ (by simp [hv.knobs])

@[scoped simp] lemma slot_origin (c : Clock) : s.slot (origin c) = 0 :=
  s.slot_eq_zero _ (by simp [origin])

@[scoped simp] lemma clasp_origin (c : Clock) : s.clasp (origin c) = 0 :=
  s.clasp_eq_zero _ (bindings_plant ..)

@[scoped simp] lemma clasp_leaf (v : Ul Pair) : s.clasp (leafDir v) = 0 :=
  s.clasp_eq_zero _ (bindings_plant ..)

/-! ### Calculus -/

variable {x} {g : Gauge (Ul ℝ)}

lemma slot_good (hx : un x ≼⟦g⟧ 1) : Good g ⊤ s.slot x 1 := by
  cases s <;> simp only [slot] <;> ujet <;> exact hx

lemma clasp_good (hx : un x ≼⟦g⟧ 1) : Good g ⊤ s.clasp x 1 := by
  cases s <;> simp only [clasp, bindings] <;> ujet <;> exact hx

lemma ud_slot (x v : Ul Board) : ud s.slot x v = s.slot v := by
  cases s <;> simp only [slot] <;> udiff <;> rfl

lemma ud_clasp (x v : Ul Board) : ud s.clasp x v = s.clasp v := by
  cases s <;> simp only [clasp, bindings] <;> udiff <;> rfl

lemma slot_line (x v : Ul Board) (t : Ul ℝ) :
    s.slot (x + t • v) = s.slot x + t • s.slot v := by
  cases s <;> simp [slot]

end Bank

lemma Board.bud_line (x v : Ul Board) (t : Ul ℝ) :
    bud (x + t • v) = bud x + t • bud v := by simp [bud]

open Bank

variable {g : Gauge (Ul ℝ)} {x y : Ul Board} {s : Bank}

/-! ## Derivatives on edges -/

namespace Edge.Valid

variable {E : Edge} {sign : Ul ℝ} (h : E.Valid g x s sign)

include h

lemma shift (hy : y ≈⟦g⟧ x) : E.Valid g y s sign where
  good := h.good.shift hy
  mat := h.mat.shift hy
  clasp hz := h.clasp (hz.ntrans hy)
  normal hz := h.normal (hz.ntrans hy)
  det hz := h.det (hz.ntrans hy)

lemma gauge {g' : Gauge (Ul ℝ)} (hg : g ≤ g') : E.Valid g' x s sign where
  good := h.good.gauge hg
  mat := h.mat.gauge hg
  clasp hz := h.clasp (hz.mono hg)
  normal hz := h.normal (hz.mono hg)
  det hz := h.det (hz.mono hg)

lemma east : Good g ⊤ E.east x 1 := h.good.fst.fst

lemma along : Good g ⊤ E.along x 1 := h.east.vgood es_bound

lemma across : Good g ⊤ E.across x 1 := h.east.vgood et_bound

lemma tilt : Good g ⊤ E.tilt x 1 := h.along.snd

lemma jac : Good g ⊤ E.jac x 1 := (h.along.area h.across).mono (by trop)

lemma ud_east (v : Ul Board) : ud E.east x v = (ud E.f x v).fst.fst := by
  unfold Edge.east
  rw [ud_fst h.good.oneCont.fst, ud_fst h.good.oneCont]

lemma ud_tilt (v : Ul Board) : ud E.tilt x v = (ud E.along x v).snd :=
  ud_snd h.along.oneCont v

lemma ud_jac (v : Ul Board) :
    ud E.jac x v =
      uarea (ud E.along x v) (E.across x) + uarea (E.along x) (ud E.across x v) :=
  ud_area h.along.oneCont h.across.oneCont v

lemma ud_clasp (hg : SmallGauge g) (v : Ul Board) :
    (ud E.f x v).snd.fst = s.clasp v := by
  have k := h.good.oneCont.snd
  have l := s.clasp_good (x := 0) (g := g) (by trop)
  rw [← ud_snd h.good.oneCont, ← ud_fst k]
  exact (ud_eq_of_monad hg k.fst.internal l.internal (fun _ => h.clasp) v).trans (s.ud_clasp ..)

end Edge.Valid

namespace Panel.Valid

variable {P : Panel}

section

variable (h : P.Valid g x s)
include h

lemma shift (hy : y ≈⟦g⟧ x) : P.Valid g y s where
  bound := hy.nbound h.bound
  left := h.left.shift hy
  right := h.right.shift hy
  area hz := h.area (hz.ntrans hy)

lemma gauge {g' : Gauge (Ul ℝ)} (hg : g ≤ g') : P.Valid g' x s where
  bound := h.bound.mono hg
  left := h.left.gauge hg
  right := h.right.gauge hg
  area hz := h.area (hz.mono hg)

end

variable (h : P.Valid g x .exit)
include h

lemma mat : Good g ⊤ P.mat x 1 :=
  (h.right.mat.end_mul h.left.mat.adj).mono (by trop)

lemma det (hx : bud x = 0) : udet (P.mat x) = 1 := by
  rw [Panel.mat, udet_mul, udet_adj, h.right.det .nrefl hx, h.left.det .nrefl hx]
  exact one_mul _

lemma active : Good g ⊤ P.active x 1 :=
  let h₁ := h.mat.adj.end_mul (h.mat.vgood es_bound)
  (h₁.uclm (Good.const (std Pair.e₁))).fst.mono (by trop)

end Panel.Valid

end OAI.MathematicalPhysics.NewtonianGravity.Two.F
