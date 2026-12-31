module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Attach

import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.UltraImplicit
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul Terminal
open scoped Pair Gauge Close UProd FastNormed

variable [World]

/-! ## Entrance profile -/

@[expose] public section

namespace Board

def eu := plant 0 1 0 0 0

def ei := plant 0 0 0 0 (pair 1 0)

def ed (a : Fin m) := plant (pair 0 (basis a)) 0 0 0 0

/-- Variation of spin and leaf coordinates. -/
def move (u : Ul ℝ) (v : Ul Pair) := plant 0 u v 0 0

lemma eu_bound {g : Gauge (Ul ℝ)} : un eu ≼⟦g⟧ 1 := by
  unfold eu; apply plant_bound <;> trop

lemma move_eq (u v) : move u v = u • eu + v.fst • es + v.snd • et := by
  unfold move eu es et leafDir
  transfer
  simp [Pair.e₁, Pair.e₂, Prod.smul_mk]

lemma ud_move {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Ul Board → Ul V) (x : Ul Board) (u v) :
    ud f x (move u v) = u • ud f x eu + v.fst • ud f x es + v.snd • ud f x et := by
  rw [move_eq]
  simp only [ud_add_input, ud_smul_input]

lemma plant_add (k u s n b k' u' s' n' b') :
    plant k u s n b + plant k' u' s' n' b' =
      plant (k + k') (u + u') (s + s') (n + n') (b + b') := by
  transfer; rfl

end Board

open Board

namespace Edge

/-- Position variation. -/
def Y (E : Edge) (c : Clock) (v : Ul Board) := (ud E.east (origin c) v).fst

/-- Density variation. -/
def D (E : Edge) (c : Clock) (v : Ul Board) := ud E.jac (origin c) v

/-- Tilt variation. -/
def G (E : Edge) (c : Clock) (v : Ul Board) := ud E.tilt (origin c) v

/-- Rates at entrance after attaching the first wing.

L measures the boost. It is large on `l`, just a unit on `p`.
Thus the gauge for the table is `l`.

```
          s        t       spin    binding  dial
Y        unit      0         L      unit     0
D        unit    0/unit     ≤1       0       0
G        ≤ L     unit       L⁴      ≤1       0
```

In particular, the spin variation of tilt stands out.
-/
structure Rates (E : Edge) (c : Clock) (L : Ul ℝ) : Prop where
  large : 1 ≺⟦c.l⟧ L
  moderate : L ≍⟦c.p⟧ 1
  Ys : E.Y c es ≍⟦c.l⟧ 1
  Yt : E.Y c et = 0
  Yu : E.Y c eu ≍⟦c.l⟧ L
  Yi : E.Y c ei ≍⟦c.l⟧ 1
  Yd (a) : E.Y c (ed a) = 0
  Ds : E.D c es ≍⟦c.l⟧ 1
  Dt : E.D c et = 0 ∨ E.D c et ≍⟦c.l⟧ 1
  Du : E.D c eu ≼⟦c.l⟧ 1
  Di : E.D c ei = 0
  Dd (a) : E.D c (ed a) = 0
  Gs : E.G c es ≼⟦c.l⟧ L
  Gt : E.G c et ≍⟦c.l⟧ 1
  Gu : E.G c eu ≍⟦c.l⟧ L ^ (4 : ℕ)
  Gi : E.G c ei ≼⟦c.l⟧ 1
  Gd (a) : E.G c (ed a) = 0

/-- Position rates at exit after both attachments. -/
structure ExitRates (E : Edge) (c : Clock) : Prop where
  Ys : E.Y c es = 0
  Yt : E.Y c et ≍⟦c.l⟧ 1
  Yu : E.Y c eu ≼⟦c.l⟧ 1
  Yi : E.Y c ei = 0
  Yd (a) : E.Y c (ed a) ≍⟦c.l⟧ 1

end Edge

namespace Panel

open Bank

/-- First diagonal of the left edge's right logarithmic
derivative (normal matrix, variation in s). -/
def sweep (P : Panel) (x : Ul Board) :=
  (uclm (ud P.left.mat x es * uadj (P.left.mat x)) (std Pair.e₁)).fst

/-- Profile after attaching the entrance, before choosing ties.

This gathers
* position, tilt, density and their variations at entrance;
* behavior of the **other** edge (still a seed edge), for
  attaching the terminal;
* activation of the left normal matrix, at a much higher rate
  than the variation of the right normal matrix;
* signal behavior on both sides.
-/
structure Profile (P : Panel) (T : Setup) (c : Clock) (L : Ul ℝ) : Prop where
  sound : P.Valid c.p (origin c) exit
  center : (P.left.east (origin c)).fst ≺⟦c.p⟧ 1
  along : P.left.along (origin c) ≈⟦c.p⟧ std Pair.e₁
  across : P.left.across (origin c) = 0
  rates : P.left.Rates c L
  inside : ∃ a : Pair, ‖a‖ < T.r ∧ P.right.east (origin c) = std a
  tangent : ∃ b : Pair, b ≠ 0 ∧ P.right.across (origin c) = std b
  spin : un (ud P.right.east (origin c) eu) ≼⟦⊥⟧ 1
  binding : ud P.right.east (origin c) ei = 0
  dial (a) : ud P.right.east (origin c) (ed a) = 0
  left_mat : un (P.left.mat (origin c)) ≼⟦⊥⟧ 1
  right_mat : un (P.right.mat (origin c)) ≼⟦⊥⟧ 1
  sweep : P.sweep (origin c) ≍⟦c.l⟧ L
  quiet : un (ud P.right.mat (origin c) es) ≼⟦⊥⟧ 1
  trigger : P.right.Trigger c Pair.e₁
  filled {y} : y ≈⟦c.p⟧ origin c →
    UMesh (entrance.slot y) →
    (entrance.slot y).fst ≍⟦c.g⟧ 1 → (entrance.slot y).snd ≍⟦c.g⟧ 1 →
    P.Wet T y ∧ P.left.Signal c y Pair.e₂ 1

end Panel

end

open Board

/-! ## Rank -/

namespace Edge

private lemma Y_move (E : Edge) (c : Clock) (u v) :
    E.Y c (move u v) = u * E.Y c eu + v.fst * E.Y c es + v.snd * E.Y c et := by
  simp only [Y, ud_move, ufst_add, ufst_smul]
  rfl

private lemma D_move (E : Edge) (c : Clock) (u v) :
    E.D c (move u v) = u * E.D c eu + v.fst * E.D c es + v.snd * E.D c et :=
  ud_move ..

private lemma G_move (E : Edge) (c : Clock) (u v) :
    E.G c (move u v) = u * E.G c eu + v.fst * E.G c es + v.snd * E.G c et :=
  ud_move ..

private lemma Y_add (E : Edge) (c : Clock) (x y) :
    E.Y c (x + y) = E.Y c x + E.Y c y := by simp only [Y, ud_add_input, ufst_add]

private lemma D_add (E : Edge) (c : Clock) (x y) :
    E.D c (x + y) = E.D c x + E.D c y := ud_add_input ..

private lemma G_add (E : Edge) (c : Clock) (x y) :
    E.G c (x + y) = E.G c x + E.G c y := ud_add_input ..

namespace Rates

variable {A B : Edge} {c : Clock} {L u : Ul ℝ} {v : Ul Pair}
  (h : A.Rates c L) (k : B.ExitRates c)

include h

/-- Rank for alignment. Modulo the monad in `p`. -/
lemma rank
    (Y : A.Y c (move u v) ≺⟦c.p⟧ 1)
    (D : A.D c (move u v) ≺⟦c.p⟧ 1)
    (G : A.G c (move u v) ≺⟦c.p⟧ 1) :
    u ≺⟦c.p⟧ 1 ∧ v.fst ≺⟦c.p⟧ 1 ∧ v.snd ≺⟦c.p⟧ 1 := by
  rw [Y_move, h.Yt, mul_zero, add_zero] at Y
  rw [D_move] at D
  rw [G_move] at G
  have hu : u ≺⟦c.p⟧ 1 := by
    by_contra huge
    -- Y forces s of order Lu. D then forces t of that order,
    -- so in G the spin term dominates.
    have hs : v.fst ≍⟦c.l⟧ L * u := by
      trop [Y, h.Ys, h.Yu, huge, c.lp, h.moderate]
    have ht : v.snd ≍⟦c.l⟧ L * u := by
      trop [D, h.Ds, h.Dt, h.Du, huge, hs, c.lp, h.large]
    trop [G, h.Gs, h.Gt, h.Gu, huge, hs, ht, c.lp, h.large]
  have hs : v.fst ≺⟦c.p⟧ 1 := by trop [Y, h.Ys, h.Yu, hu, c.lp, h.moderate]
  exact ⟨hu, hs, by trop [G, h.Gs, h.Gt, h.Gu, hu, hs, c.lp, h.moderate]⟩

include k

lemma speed
    (Y : A.Y c (move 1 v) ≺⟦c.p⟧ 1)
    (Z : B.Y c (move 1 v) ≺⟦c.p⟧ 1)
    (G : A.G c (move 1 v) ≺⟦c.p⟧ 1) : False := by
  rw [Y_move, h.Yt, one_mul, mul_zero, add_zero] at Y
  rw [Y_move, k.Ys, one_mul, mul_zero, add_zero] at Z
  rw [G_move, one_mul] at G
  have hs : v.fst ≍⟦c.l⟧ L := by trop [Y, h.Ys, h.Yu, c.lp, h.large]
  have ht : v.snd ≼⟦c.l⟧ 1 := by trop [Z, k.Yt, k.Yu, c.lp]
  trop [G, h.Gs, h.Gt, h.Gu, hs, ht, c.lp, h.large]

lemma dial (a : Fin m)
    (Y : A.Y c (move u v + ed a) ≺⟦c.p⟧ 1)
    (Z : B.Y c (move u v + ed a) ≺⟦c.p⟧ 1)
    (D : A.D c (move u v + ed a) ≺⟦c.p⟧ 1)
    (G : A.G c (move u v + ed a) ≺⟦c.p⟧ 1) : False := by
  rw [Y_add, h.Yd, add_zero] at Y
  rw [D_add, h.Dd, add_zero] at D
  rw [G_add, h.Gd, add_zero] at G
  rw [Y_add, Y_move, k.Ys, mul_zero, add_zero] at Z
  trop [h.rank Y D G, Z, k.Yu, k.Yt, k.Yd a, c.lp]

lemma entrance
    (Y : A.Y c (move u v + ei) ≺⟦c.p⟧ 1)
    (Z : B.Y c (move u v + ei) ≺⟦c.p⟧ 1)
    (D : A.D c (move u v + ei) ≺⟦c.p⟧ 1)
    (G : A.G c (move u v + ei) ≺⟦c.p⟧ 1) : False := by
  rw [Y_add, Y_move, h.Yt, mul_zero, add_zero] at Y
  rw [Y_add, Y_move, k.Ys, k.Yi, mul_zero, add_zero, add_zero] at Z
  rw [D_add, D_move, h.Di, add_zero] at D
  rw [G_add, G_move] at G
  -- Z and D control t and s by u (mod tiny terms).
  let r := max |u| ((L ^ (2 : ℕ))⁻¹)
  have ht : v.snd ≼⟦c.l⟧ r := by
    unfold r; trop [Z, k.Yu, k.Yt, c.lp, h.moderate]
  have hs : v.fst ≼⟦c.l⟧ r := by
    unfold r at *
    trop [D, ht, h.Du, h.Ds, h.Dt, c.lp, h.moderate]
  have hu : L * r ≺⟦c.l⟧ 1 := by
    unfold r at *
    trop [G, h.Gs, h.Gt, h.Gu, h.Gi, hs, ht, c.lp, h.large]
  unfold r at *
  trop [Y, h.Ys, h.Yu, h.Yi, hs, hu, c.lp, h.large]

end Rates
end Edge

/-! ### Applying the pivots -/

namespace Attachment
open Bank

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : Setup} {c : Clock} {P : Panel} {k : Ul Board → Ul V} {M : Leg V}
  {r : Wiring V} {Q : Panel} {L : Ul ℝ}
  (h : Attachment T c exit P k M r Q)
  {x : Ul Board} (hx : x ≈⟦c.p⟧ origin c)

include h hx

private lemma silent {v} (hv : Q.Silent c x v)
    (hk : v.fst.fst = 0) (hb : (bindings v).snd = 0) :
    P.left.Y c v ≺⟦c.p⟧ 1 ∧
      Q.right.Y c v ≺⟦c.p⟧ 1 ∧
      P.left.G c v ≺⟦c.p⟧ 1 ∧
      (ud Q.left.jac x v ≺⟦c.p⟧ 1 → P.left.D c v ≺⟦c.p⟧ 1) := by
  have hs := exit.slot_eq_zero v hk
  have he := h.sound.left.east.vdiff hv.bound hx .nrefl
  have hz := h.sound.right.east.vdiff hv.bound hx .nrefl
  have ht := h.sound.left.tilt.vdiff hv.bound hx .nrefl
  have hd := h.sound.left.jac.vdiff hv.bound hx .nrefl
  rw [h.left_ud_east hs, exit.put_eq hb] at he
  rw [h.left_ud_tilt hs, exit.put_eq hb] at ht
  rw [h.left_ud_jac hs, exit.put_eq hb] at hd
  unfold Edge.Y Edge.G Edge.D
  trop [hv.left, he.nfst, hv.right, hz.nfst, hv.tilt, ht, hd]

lemma pivots (ha : P.left.Rates c L) (hz : Q.right.ExitRates c) : Q.Pivots c x where
  speed {v} hv hk hb hu := by
    obtain ⟨Y, Z, G, -⟩ := h.silent hx hv (by simp [hk]) (by simp [hb])
    have e : v = move 1 (st v) := eq_plant hk hu rfl hv.bud hb
    rw [e] at Y Z G
    exact ha.speed hz Y Z G
  dial {v} hv hb a hk hd := by
    obtain ⟨Y, Z, G, f⟩ := h.silent hx hv (by simp [hk]) (by simp [hb])
    have D := f hd
    have e : v = move (rsp v) (st v) + ed a := by
      simp only [move, ed, plant_add, zero_add, add_zero]
      exact eq_plant hk rfl rfl hv.bud hb
    rw [e] at Y Z D G
    exact ha.dial hz a Y Z D G
  entrance {v} hv hk hb hd := by
    obtain ⟨Y, Z, G, f⟩ := h.silent hx hv (by simp [hk]) (by simp [hb])
    have D := f hd
    have e : v = move (rsp v) (st v) + ei := by
      simp only [move, ei, plant_add, zero_add, add_zero]
      exact eq_plant hk rfl rfl hv.bud hb
    rw [e] at Y Z D G
    exact ha.entrance hz Y Z D G

end Attachment

/-! ## Entrance alignment -/

namespace Panel

open Bank

/-- Exact alignment constraints, solved before attaching the
terminal wing. -/
structure Seated (P : Panel) (c : Clock) (x : Ul Board) : Prop where
  near : x ≈⟦c.p⟧ origin c
  bud : Board.bud x = 0
  dials : x.fst.snd = nominal c
  tie : exit.slot x = 0
  binding : exit.clasp x = 0
  center : (P.left.east x).fst = 0
  jac : P.left.jac x = 0
  tilt : P.left.tilt x = 0

namespace Profile

variable {T : Setup} {c : Clock} {P : Panel} {L : Ul ℝ}
  (h : P.Profile T c L)

private def point (c : Clock) (x : Ul ((Ties × ℝ) × ℝ × Pair)) : Ul Board :=
  plant (pair x.fst.fst (nominal c)) x.snd.fst x.snd.snd 0 (pair x.fst.snd 0)

private def residual (E : Edge) (x : Ul Board) :=
  pair (E.east x).fst (pair (E.jac x) (E.tilt x))

private lemma ud_point (x) (v : Ul (ℝ × Pair)) :
    ud (point c) x (pair 0 v) = move v.fst v.snd := by
  unfold point plant
  udiff
  simp only [fst_pair, snd_pair, ufst_zero, usnd_zero, upair_zero]
  rfl

include h

private lemma residual_small : un (residual P.left (origin c)) ≺⟦c.p⟧ 1 := by
  have hj : P.left.jac (origin c) = 0 := by rw [Edge.jac, h.across, uarea_zero_right]
  have ht : P.left.tilt (origin c) ≺⟦c.p⟧ 1 := by
    simpa [Edge.tilt, show std (0 : ℝ) = 0 from by transfer; rfl] using h.along.nsnd.nreal
  unfold residual
  trop [h.center, hj, ht]

private lemma ud_residual (v : Ul Board) :
    ud (residual P.left) (origin c) v =
      pair (P.left.Y c v) (pair (P.left.D c v) (P.left.G c v)) := by
  unfold residual
  udiff [h.sound.left.east, h.sound.left.jac, h.sound.left.tilt]
  rfl

/-- With entrance tie prescribed (small), exit tie zero, solve
the alignment equations using s, t, spin. -/
lemma seat {η : Ul Pair} (hη : un η ≺⟦c.p⟧ 1) :
    ∃ u v, P.Seated c (start c (pair η 0) u v) := by
  let b : Ul (ℝ × Pair) := pair 1 0
  have hb : un b ≼⟦c.p⟧ 1 := by unfold b; trop
  have e : point c (pair 0 b) = origin c := by simp [point, b, origin]
  have ha : Good c.p ⊤ (point c) (pair 0 b) 1 := by
    unfold point plant
    ujet! <;> trop [hb, nominal_small c, c.pg]
  have hr : Good c.p ⊤ (residual P.left) (point c (pair 0 b)) 1 := by
    rw [e]
    exact h.sound.left.east.fst.pair (h.sound.left.jac.pair h.sound.left.tilt)
  have hsmall : un (residual P.left (point c (pair 0 b))) ≺⟦c.p⟧ 1 := e.symm ▸ h.residual_small
  obtain ⟨i, hi⟩ := (ha.post hr le_top).implicit_self c.small_p le_top hb hsmall (by
    intro v _ hv
    rw [ud_post ha.oneCont hr.oneCont, ud_point, e, h.ud_residual] at hv
    have hy := hv.vfst.nreal
    have hd := hv.vsnd.vfst.nreal
    have hg := hv.vsnd.vsnd.nreal
    simp only [fst_pair, snd_pair] at hy hd hg
    have ans := h.rates.rank hy hd hg
    trop [un_prod v, un_prod v.snd, ans])
  let z : Ul (Ties × ℝ) := pair (pair η 0) (c.s 0.4)
  have hz : z ≈⟦c.p⟧ 0 := by
    rw [sub_zero]
    unfold z
    trop [hη, c.pg, c.tiny]
  have hn := ha.vcont (hz.npair (hi.near hz))
  have hw := hi.eqn hz
  have hp : point c (pair z (i z)) = start c (pair η 0) (i z).fst (i z).snd := by
    simp [point, z, start]
  rw [hp, e] at hn
  rw [hp, residual] at hw
  refine ⟨_, _, hn, bud_plant .., ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [start]
  · simp [slot, start]
  · simp [clasp, start]
  · simpa using congrArg fst hw
  · simpa using congrArg (fun x => x.snd.fst) hw
  · simpa using congrArg (fun x => x.snd.snd) hw

end Profile

end Panel

namespace Attachment
open Bank

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : Setup} {c : Clock} {P : Panel} {k : Ul Board → Ul V} {M : Leg V}
  {r : Wiring V} {Q : Panel} {L : Ul ℝ}
  (h : Attachment T c exit P k M r Q)
  {x y : Ul Board}

include h

lemma core_seated (hx : P.Seated c x) : r.core x = x := by
  rw [h.core_zero hx.near hx.tie, exit.put_eq hx.binding]

/-- Entrance alignment survives the fine tie. -/
lemma aligned (hp : P.Profile T c L) (hx : P.Seated c x)
    (hy : un (y - x) ≼⟦c.g⟧ c.s prec) : Q.left.Aligned c y := by
  have ht := c.s_small.lt_one prec_pos
  have hn : y ≈⟦c.p⟧ origin c := ((hy.trans_lt ht).mono c.pg).ntrans hx.near
  have h0 := h.sound.left
  have hg := (h0.shift hx.near).gauge c.pg
  have hz := slot_origin exit c
  constructor
  · have e := (hy.nmap hg.east ht).nfst.nreal
    rw [h.left_east x, h.core_seated hx, hx.center, sub_zero] at e
    exact e
  · have e := (hy.nmap hg.jac ht).nreal
    rw [h.left_jac hx.near hx.tie, h.core_seated hx, hx.jac, sub_zero] at e
    exact e
  · have e := (hy.nmap hg.tilt ht).nreal
    rw [h.left_tilt hx.near hx.tie, h.core_seated hx, hx.tilt, sub_zero] at e
    exact e
  · have e := hn.nmap h0.along
    rw [h.left_along .nrefl hz, h.core_origin] at e
    exact e.ntrans hp.along
  · have e := hn.nmap h0.across
    rwa [h.left_across .nrefl hz, h.core_origin, hp.across, sub_zero] at e
  · have e := h0.jac.vdiff es_bound hn .nrefl
    have hs : exit.slot es = 0 := exit.slot_fixed (leaf_fixed _)
    have eq : exit.put es 0 = es := exit.put_leaf _
    rw [h.left_ud_jac hs, eq] at e
    have d := hp.rates.Ds.mono c.lp
    unfold Edge.D at d
    trop [e, d]

end Attachment

/-! ## Normal activation -/

namespace Panel.Valid

variable {P : Panel} {x : Ul Board} {g : Gauge (Ul ℝ)} (h : P.Valid g x .exit)
include h

lemma mat_left (hb : bud x = 0) : P.mat x * P.left.mat x = P.right.mat x := by
  rw [Panel.mat, mul_assoc, uadj_mul_cancel (h.left.det .nrefl hb), mul_one]

lemma active_plus_sweep (hg : SmallGauge g) (hb : bud x = 0) :
    P.active x + P.sweep x = (uclm
      (uadj (P.mat x) * ud P.right.mat x es * uadj (P.left.mat x))
      (std Pair.e₁)).fst := by
  have hd : ud P.right.mat x es =
      ud P.mat x es * P.left.mat x + P.mat x * ud P.left.mat x es := by
    rw [← ud_end_mul h.mat.oneCont h.left.mat.oneCont]
    symm
    apply ud_congr_line hg (h.mat.oneCont.end_mul h.left.mat.oneCont) h.right.mat.oneCont
    intro t ht
    exact (h.shift ht).mat_left (by rw [bud_line, hb, es, leafDir, bud_plant, smul_zero, zero_add])
  unfold Panel.active Panel.sweep
  vgrade [hd, umul_adj_cancel (h.left.det .nrefl hb), uadj_mul_cancel (h.det hb)]

end Panel.Valid

lemma Panel.Profile.kernel {P : Panel} {T : Setup} {c : Clock} {L : Ul ℝ}
    (hp : P.Profile T c L) : P.right.along (origin c) = 0 := by
  rw [Edge.along, hp.sound.right.ud_east, es, hp.trigger.kernel, ufst_zero]

namespace Attachment

open Bank Wiring

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : Setup} {c : Clock} {P : Panel} {k : Ul Board → Ul V} {M : Leg V}
  {r : Wiring V} {Q : Panel} {L : Ul ℝ}
  (h : Attachment T c exit P k M r Q)
  {x : Ul Board}

include h

/-- The sweep created at the entrance dominates; the terminal
wing sees no s variation at the origin. -/
lemma activation (hp : P.Profile T c L) (hn : un (M.north (base P k c)) ≼⟦c.l⟧ 1)
    (hx : x ≈⟦c.p⟧ origin c) : Q.active x ≍⟦c.p⟧ 1 := by
  have hs : exit.slot es = 0 := exit.slot_fixed (leaf_fixed _)
  have eq : exit.put es 0 = es := exit.put_leaf _
  have ha : Q.left.mat (origin c) = P.left.mat (origin c) := by
    simp only [h.left_mat, h.core_origin]
  have sweep : Q.sweep (origin c) ≍⟦c.l⟧ L := by
    rw [Panel.sweep, h.left_ud_mat hs, eq, ha]
    exact hp.sweep
  have hl : un (Q.left.mat (origin c)) ≼⟦c.l⟧ 1 := by
    rw [ha]; exact hp.left_mat.mono bot_le
  have hr : un (Q.right.mat (origin c)) ≼⟦c.l⟧ 1 := by
    simp only [h.right_mat, h.wing_origin, h.core_origin]
    vgrade [hn, hp.right_mat.mono (bot_le : ⊥ ≤ c.l)]
  have hd : un (ud Q.right.mat (origin c) es) ≼⟦c.l⟧ 1 := by
    have ew : ud r.wing (origin c) es = 0 := by
      simp [h.ud_wing_es, hp.kernel, Leg.atZero]
    rw [h.right_ud_mat hs, eq, ew, ud_zero_input, zero_mul, zero_add]
    vgrade [hn, hp.quiet.mono (bot_le : ⊥ ≤ c.l)]
  have bounded : Q.active (origin c) + Q.sweep (origin c) ≼⟦c.l⟧ 1 := by
    rw [h.sound.active_plus_sweep c.small_p (origin_bud _), Panel.mat]
    vgrade [hl, hr, hd] unfolding [uadj]
  have large : Q.active (origin c) ≍⟦c.l⟧ L := by
    trop [sweep, bounded, hp.rates.large]
  trop [hx.nmap h.sound.active, (large.mono c.lp).trans hp.rates.moderate]

end Attachment

/-! ## Terminal attachment and aiming -/

namespace Panel.Profile

open Bank

variable {c : Clock}

/-! ### Targets -/

def tip (c : Clock) : Ul Pair := pair 1 (c.sp 1)

lemma tip_fst : (tip c).fst = 1 := fst_pair ..

lemma tip_bound (c : Clock) : un (tip c) ≼⟦⊥⟧ 1 := by
  unfold tip
  trop [c.tiny_p]

lemma tangent_target (c : Clock) {b : Pair} {v : Ul Pair}
    (hb : b ≠ 0) (hv : v ≈⟦⊥⟧ std b) :
    ∃ M : Ul Pair.End, udet M = 1 ∧ un M ≼⟦⊥⟧ 1 ∧ uclm M v = tip c := by
  obtain ⟨z, hz⟩ := Pair.exists_area_ne_zero hb
  have nz : std (Pair.area b z) ≠ 0 := by transfer; exact hz
  have near : uarea v (std z) ≈⟦⊥⟧ std (Pair.area b z) := by
    rw [show std (Pair.area b z) = uarea (std b) (std z) from by transfer; rfl]
    vgrade [hv] unfolding [uarea]
  have ha : uarea v (std z) ≍⟦⊥⟧ 1 := by trop [near, nz]
  let w := (uarea v (std z))⁻¹ • std z
  have hw : un w ≼⟦⊥⟧ 1 := by unfold w; vgrade [ha]
  have hd : udet (ucols v w) = 1 := by
    rw [udet_cols]
    unfold w uarea
    rw [uclm_smul_input]
    exact inv_mul_cancel₀ (show uarea v (std z) ≠ 0 from by trop [ha])
  refine ⟨ucols (tip c) (std Pair.e₂) * uadj (ucols v w), ?_, ?_, ?_⟩
  · rw [udet_mul, udet_adj, hd, mul_one, udet_cols, uarea_apply, tip_fst]
    generalize tip c = t
    transfer
    simp
  · vgrade [tip_bound c, hv, hw] unfolding [uadj, ucols]
  · rw [umul_apply, show uclm (uadj (ucols v w)) v = std Pair.e₁ from
      by simpa only [ucols_e₁] using uadj_apply_apply hd (std Pair.e₁), ucols_e₁]

lemma stays_inside {a : Pair} {ρ : ℝ} (ha : ‖a‖ < ρ)
    {x : Ul Pair} (hx : x ≈⟦⊥⟧ std a) : un x < std ρ := by
  have he : 0 < std (ρ - ‖a‖) := by transfer; exact sub_pos.mpr ha
  have hlt : un (x - std a) < std (ρ - ‖a‖) := by trop [hx, he]
  transfer [hlt]
  exact fun h => lt_of_le_of_lt (norm_le_norm_sub_add _ a) (lt_sub_iff_add_lt.mp h)

lemma normal_target {A : Ul Pair.End} (hd : udet A = 1) (hA : un A ≼⟦⊥⟧ 1) (α : Ul ℝ) :
    ∃ N : Ul Pair.End, udet N = 1 ∧ un N ≼⟦⊥⟧ 1 ∧ N * A = std Pair.rot α := by
  refine ⟨std Pair.rot α * uadj A, ?_, ?_, ?_⟩
  · rw [udet_mul, udet_rot, udet_adj, hd, one_mul]
  · have r : un (std Pair.rot α) ≼⟦⊥⟧ 1 := by
      have e : un (std Pair.rot α) ≤ 2 := by transfer; exact Pair.norm_rot_le _
      trop [e]
    vgrade [r, hA] unfolding [uadj]
  · rw [mul_assoc, uadj_mul_cancel hd, mul_one]

lemma spin_near {x} (hx : x ≈⟦c.p⟧ origin c) : rsp x - 1 ≺⟦⊥⟧ 1 := by
  have e : rsp (origin c) = 1 := rsp_plant ..
  nth_rw 1 [← e]
  exact hx.nsnd.nfst.nreal.mono bot_le

/-! ### Construction at the seated point -/

abbrev Params := Dials × ℝ

def param (x : Ul Board) : Ul Params := pair x.fst.snd (rsp x)

lemma controls (c : Clock) : Controls c param where
  good := ((Good.id (origin_bound c)).fst.snd.pair (Good.id (origin_bound c)).snd.fst)
  diff x v := by unfold param rsp; udiff; rfl
  fixed hv := by simp [param, hv.knobs, hv.rsp]

/-- Wing steers at `x` but attaches at the origin as usual. -/
structure Stage (T : Setup) (c : Clock) (L α : Ul ℝ) (P : Panel) (x : Ul Board)
    (M N : Ul Pair.End) (W : Leg Params) (r : Wiring Params) (Q : Panel) : Prop where
  pre : P.Profile T c L
  seat : P.Seated c x
  tangent : uclm M (P.right.across x) = tip c
  rotate : N * P.mat x = std Pair.rot α
  wing : Wing T c (rsp x) (P.right.east x) M N W
  fit : Attachment T c exit P param W r Q

variable {T : Setup} {L α : Ul ℝ} {P : Panel} {x : Ul Board}

def pointWing (P : Panel) (c : Clock) (x : Ul Board) :=
  base c (rsp x) (P.right.east x)

lemma points_near (hp : P.Profile T c L) (hs : P.Seated c x) :
    Wiring.base P param c ≈⟦c.p⟧ pointWing P c x := by
  have hk := hs.near.nmap (controls c).good
  unfold param at hk
  rw [hs.dials] at hk
  have he := hs.near.nmap hp.sound.right.east
  unfold Wiring.base pointWing base Leg.atZero param
  apply Gauge.LT.nsymm
  apply Gauge.LT.npair hk
  apply Gauge.LT.npair _ .nrefl
  exact he.npair .nrefl

/-- Now use steering at the seated point to set the targets;
the terminal wing gives the dials for later too. -/
lemma stage (hT : T.Good) (ha : CanAim T c)
    (hp : P.Profile T c L) (hs : P.Seated c x) (α : Ul ℝ) :
    ∃ M N W r Q, Stage T c L α P x M N W r Q := by
  have h0 := hp.sound
  have hx := h0.shift hs.near
  obtain ⟨a, ha', ea⟩ := hp.inside
  have hie : un (P.right.east x) < std T.r := by
    apply stays_inside ha'
    rw [← ea]
    have e := hs.near.nmap h0.right.east
    exact e.mono bot_le
  obtain ⟨b, hb, eb⟩ := hp.tangent
  have vt := hs.near.nmap h0.right.across
  rw [eb] at vt
  obtain ⟨M, hM, hm, em⟩ := tangent_target c hb (vt.mono bot_le)
  have hmat : un (P.mat x) ≼⟦⊥⟧ 1 := by
    have e := hs.near.nmap h0.mat
    apply (e.mono bot_le).nbound
    vgrade [hp.left_mat, hp.right_mat] unfolding [Panel.mat, uadj]
  obtain ⟨N, hN, hn, en⟩ := normal_target (hx.det hs.bud) hmat α
  obtain ⟨W, hw⟩ := ha _ _ _ _ (spin_near hs.near) hie hM hN hm hn
  have hl := (hw.valid.gauge c.lp).shift (points_near hp hs)
  obtain ⟨r, Q, h⟩ := Attachment.attach hT hp.sound (controls c) hl
  exact ⟨M, N, W, r, Q, hp, hs, em, en, hw, h⟩

namespace Stage

variable {M N : Ul Pair.End} {W : Leg Params} {r : Wiring Params} {Q : Panel}
  (h : Stage T c L α P x M N W r Q) {y : Ul Board}

include h

lemma point : r.wing x = base c (rsp x) (P.right.east x) := by
  simp only [h.fit.wing, h.fit.core_seated h.seat, param, h.seat.dials,
    h.fit.bind_zero h.seat.near h.seat.tie, h.seat.binding, upair_zero]
  rw [base, Leg.atZero, Edge.east, ← pair_fst_snd (P.right.f x).fst,
    (h.pre.sound.right.normal h.seat.near h.seat.bud).plane, fst_pair]

lemma near :
    Wiring.base P param c ≈⟦c.l⟧ base c (rsp x) (P.right.east x) :=
  (points_near h.pre h.seat).mono c.lp

lemma leg : W.Valid c.l (Wiring.base P param c) := h.wing.valid.shift h.near

/-! ### Aim -/

lemma center : un (Q.right.east x) ≼⟦c.g⟧ c.s prec := by
  rw [h.fit.right_east, h.point]
  exact h.wing.center

lemma across : un (Q.right.across x - tip c) ≼⟦c.g⟧ c.s prec := by
  rw [h.fit.right_across h.seat.near h.seat.tie h.seat.bud,
    h.fit.core_seated h.seat, h.point, ← h.tangent]
  have hv := (h.pre.sound.right.shift h.seat.near).across.val.mono c.pg
  vgrade c.tiny [h.wing.east, hv]

lemma along : Q.right.along (origin c) = 0 := by
  rw [h.fit.right_along .nrefl (slot_origin ..) (origin_bud _),
    h.fit.core_origin, h.pre.kernel, uclm_zero_input]

lemma mat : un (Q.mat x - std Pair.rot α) ≼⟦c.g⟧ c.s prec := by
  have e : Q.mat x = W.north (base c (rsp x) (P.right.east x)) * P.mat x := by
    simp only [Panel.mat, h.fit.right_mat, h.fit.left_mat, h.fit.core_seated h.seat, h.point,
      mul_assoc]
  rw [e, ← h.rotate]
  have hm := (h.pre.sound.shift h.seat.near).mat.val.mono c.pg
  vgrade c.tiny [h.wing.north, hm]

lemma aim (hy : un (y - x) ≼⟦c.g⟧ c.s prec) : Q.right.Aimed c y := by
  have ht := c.s_small.lt_one prec_pos
  have hn := ((hy.trans_lt ht).mono c.pg).ntrans h.seat.near
  have h0 := h.fit.sound.right
  have hg := (h0.shift h.seat.near).gauge c.pg
  refine ⟨(hy.nmap hg.east ht).nbound h.center, ?_, (hy.nmap hg.across ht).ntrans h.across⟩
  have e := hn.nmap h0.along
  rwa [h.along, sub_zero] at e

/-! ### Exit variations -/

lemma across_fst : Q.right.Y c et ≍⟦c.l⟧ 1 := by
  have e := (h.fit.sound.right.across.vcont h.seat.near).nsymm.ntrans
    ((h.across.trans_lt (c.s_small.lt_one prec_pos)).mono c.pg)
  have f := (e.nfst.mono c.lp).nreal
  rw [tip_fst] at f
  change (Q.right.across (origin c)).fst ≍⟦c.l⟧ 1
  trop [f]

lemma change_position {v} (hs : exit.slot v = 0) (he : exit.clasp v = 0) (hb : bud v = 0) :
    Q.right.Y c v =
      (ud W.center (Wiring.base P param c)
        (Leg.atZero (param v) (ud P.right.east (origin c) v))).fst := by
  rw [Edge.Y, h.fit.right_ud_east, h.fit.ud_wing_origin hs hb, exit.put_eq he, he, upair_zero]
  rfl

lemma spin : Q.right.Y c eu ≼⟦c.l⟧ 1 := by
  have hp : un (param eu) ≼⟦c.l⟧ 1 := by simp [param, eu]; trop
  have hv : un (Leg.atZero (param eu) (ud P.right.east (origin c) eu)) ≼⟦c.l⟧ 1 := by
    unfold Leg.atZero; trop [hp, h.pre.spin]
  rw [h.change_position]
  · exact (h.leg.center_good.vbound hv).vfst.nreal
  all_goals simp [eu, slot, clasp]

lemma binding : Q.right.Y c ei = 0 := by
  rw [h.change_position, h.pre.binding]
  · simp only [param, ei, fst_plant, rsp_plant, usnd_zero, Leg.atZero, upair_zero]
    rw [ud_zero_input, ufst_zero]
  all_goals simp [ei, slot, clasp]

lemma dial (a) : Q.right.Y c (ed a) ≍⟦c.l⟧ 1 := by
  rw [h.change_position, h.pre.dial]
  · simp only [param, ed, fst_plant, rsp_plant, snd_pair, Leg.atZero, upair_zero]
    have hv : un (pair (pair (basis a) 0) 0 : Ul (Params × Dock)) ≼⟦c.l⟧ 1 := by
      trop [norm_basis a]
    have e := h.wing.valid.center_good.vdiff hv h.near .nrefl
    trop [e.nfst, h.wing.sensitivity a]
  all_goals simp [ed, slot, clasp]

lemma rates : Q.right.ExitRates c where
  Ys := by change (Q.right.along (origin c)).fst = 0; rw [h.along, ufst_zero]
  Yt := h.across_fst
  Yu := h.spin
  Yi := h.binding
  Yd := h.dial

/-! ### Filling -/

omit h in
/-- The two ties: coarse on entrance, fine on exit. -/
structure Tied (c : Clock) (y : Ul Board) : Prop where
  left : UMesh (entrance.slot y)
  right : UMesh (exit.slot y)
  coarse : (entrance.slot y).fst ≍⟦c.g⟧ 1 ∧ (entrance.slot y).snd ≍⟦c.g⟧ 1
  fine : (exit.slot y).fst * (exit.slot y).snd ≍⟦c.g⟧ c.s (2.5 * prec)

omit h in
lemma Tied.of {z : Ul Board} (t : Tied c y) (he : z.fst.fst = y.fst.fst) : Tied c z := by
  constructor
  · simpa [slot, he] using t.left
  · simpa [slot, he] using t.right
  · simpa [slot, he] using t.coarse
  · simpa [slot, he] using t.fine

lemma passes (hy : y ≈⟦c.p⟧ origin c)
    (ht : Tied c y) (hf : Filled c y.fst.snd) : Q.Passes T c y := by
  have tc := ht.of (z := r.core y) (by rw [h.fit.core_knobs y])
  obtain ⟨cw, cs⟩ := h.pre.filled (h.fit.core_near hy) tc.left tc.coarse.1 tc.coarse.2
  obtain ⟨ww, rate⟩ := h.wing.filled (((h.fit.wing_near hy).mono c.lp).ntrans h.near)
    (by simpa [h.fit.wing_fst, param] using hf)
  have resp : (r.wing y).fst.snd = rsp y := by simp [h.fit.wing_fst, param]
  rw [resp] at ww
  have price : (exit.slot y).fst * (exit.slot y).snd * W.q (r.wing y) ≍⟦c.g⟧ c.s Exp.r := by
    have e : c.s (2.5 * prec) * c.s cost = c.s Exp.r := by
      rw [← c.s.add, cost, add_sub_cancel]
    rw [← e]
    trop [ht.fine, rate]
  have ls := h.fit.left_signal hy cs
  have rs := h.fit.right_signal hy h.pre.trigger (c.s_small.lt (by decide +kernel)) price
  exact ⟨h.fit.wet hy ht.right cw ww,
    fun hb => ls.sends (h.fit.sound.left.shift hy) hb,
    fun hb => rs.sends (h.fit.sound.right.shift hy) hb⟩

lemma ready (hy : un (y - x) ≼⟦c.g⟧ c.s prec) (ht : Tied c y) :
    Q.Ready T c α y := by
  have tiny := c.s_small.lt_one prec_pos
  have hn := ((hy.trans_lt tiny).mono c.pg).ntrans h.seat.near
  have hm := ((h.fit.sound.shift h.seat.near).gauge c.pg).mat
  exact
    { rsp := spin_near hn
      valid := h.fit.sound.shift hn
      aligned := h.fit.aligned h.pre h.seat hy
      aimed := h.aim hy
      rotate := (hy.nmap hm tiny).ntrans h.mat
      active := h.fit.activation h.pre h.leg.north_good.val hn
      pivots := h.fit.pivots hn h.pre.rates h.rates
      passes hz live := h.passes (hz.ntrans hn) (ht.of live.1) live.2 }

end Stage

/-! ## Result -/

/-- Add the terminal wing to complete preparation. -/
public theorem prepares (hp : P.Profile T c L) (hT : T.Good)
    (ha : CanAim T c) (α : Ul ℝ) : Prepared T c α := by
  obtain ⟨η, me, small, e₁, e₂⟩ := c.coarse_mesh
  obtain ⟨u, v, hs⟩ := hp.seat small
  obtain ⟨M, N, W, r, Q, h⟩ := stage hT ha hp hs α
  obtain ⟨ξ, mx, fine, x₁, x₂⟩ := c.mesh prec_pos
  refine ⟨Q, pair η ξ, u, v, h.ready ?_ ?_⟩
  · apply plant_diff _ .nrefl .nrefl .nrefl .nrefl
    apply Gauge.LE.npair _ .nrefl
    apply Gauge.LE.npair .nrefl
    rwa [sub_zero]
  · constructor <;> simp only [slot, start, fst_plant, fst_pair, snd_pair]
    · exact me
    · exact mx
    · exact ⟨e₁, e₂⟩
    rw [show 2.5 * prec = prec + 1.5 * prec by ring, c.s.add]
    trop [x₁, x₂]

end Panel.Profile
end OAI.MathematicalPhysics.NewtonianGravity.Two.F
