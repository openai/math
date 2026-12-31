module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Cold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Shared
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Nature.Symmetry

/-!
# Moving station expressions

Continuation of `Symmetry` (ADS jbelt).

* Compare jet data for two solves under a `Move`, commuting with the
  formal series derivatives (including the velocity and shift terms).
* Encode and carry the transformation through to the density and current.
* Commute with the output readings.
* Through the recursion, also with compatible loads.
* Consequences for symmetries of the raw solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Nature

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc
open scoped ZoomCalc.Tablet ComplexConjugate FastAdd

variable [Zoom]

namespace Motion
variable (g : Motion)

theorem der [ArcTheory] {f : K4 → KC} {X} (h : HolAt f (g.source X)) (z : KC) (j) :
    Cal.D j (fun Y => z * g.kc (f (g.source Y))) X =
      z * ↑(g.axis j) * g.kc (Cal.D j f (g.source X)) := by
  have d : HasDifZ g.source X (Pi.single j 1) (g.axis j • Pi.single j 1) := by
    unfold source axis
    by_cases e : g = .reverse
    · simp only [e, ↓reduceIte]
      rw [show revWeight j • Pi.single j 1 = rev (Pi.single j 1) by
        ext i; by_cases h : i = j <;> simp [rev_apply, h]]
      exact HasDifZ.id.linear revLin
    · simp only [ite_eq_right e, one_smul]
      exact HasDifZ.id
  simp only [Cal.D_zoom]
  calc
    _ = z * g.kc (difZ f (g.source X) (g.axis j • Pi.single j 1)) :=
      ((d.comp h).linear (z • g.kc.toLinearMap)).difZ
    _ = _ := by rw [h.difZ_dir_smul, g.kc_smul, KC.smul_def, mul_assoc]

def sign : KC := g.turn 1

theorem turn_kc (x : KC) : g.turn x = g.sign * x := by
  unfold sign turn
  split <;> simp

theorem coe_turn (x : K) : (↑(g.turn x) : KC) = g.sign * g.kc ↑x := by
  rw [g.kc_ofK, ← g.turn_kc]
  unfold turn; split <;> simp

theorem axis_three : g.axis 3 = g.axis 0 := by
  unfold axis
  split <;> rfl

variable [Request] [Design] [Forecast] (s : Stage)

theorem source_pulse (i X) : pulse s (g.turn i) X = g.kc (pulse s i (g.source X)) := by
  cases g
  · rfl
  · exact (pulse_rev ..).symm
  · exact pulse_neg ..

theorem dt_sign (j) :
    ↑(dt s j) * KC.I * g.sign = ↑(g.axis j) * g.kc (↑(dt s j) * KC.I) := by
  have e : KC.I * g.sign = ↑(g.axis 0) * g.kc KC.I := by
    simpa only [map_one, mul_one, KC.smul_def, sign] using g.i_turn 1
  rw [mul_assoc, e, map_mul, kc_ofK, mul_left_comm]
  unfold dt
  split
  · next h => rw [h]
  · split
    · next h => rw [h, g.axis_three]
    · simp
end Motion

variable {σ τ : Type} [Finite σ] [Finite τ] {b b' : Book}

namespace Move

variable (p : Move σ τ b b')

/-- Scalar components paired through degree `n`. `z` carries any axis signs. -/
def Bond (n : ℕ) (z : K) (f : Wick σ b) (f' : Wick τ b') :=
  ∀ d, d.size ≤ n → ∀ m, p.Here m → ∀ i X,
    f' (p.idx d) (p.ink m) (p.g.turn i) X =
      (p.fac d m * ↑z) * p.g.kc (f d m i (p.g.source X))

/-- Matching one degree of fields, on all inks considered. -/
def Link (d : Degree σ) (f : Ink b.Wave → Beat → MF) (f' : Ink b'.Wave → Beat → MF) :=
  ∀ m, p.Here m → ∀ i, f' (p.ink m) (p.g.turn i) = p.fac d m • p.g.field (f m i)

/-- Matching fields through n. -/
def Tie (n : ℕ) (f : Shelf σ b MF) (f' : Shelf τ b' MF) :=
  ∀ d, d.size ≤ n → p.Link d (f d) (f' (p.idx d))

/-- Matching metric data, raw. -/
structure Slate (n : ℕ) (x : Sheet (Wick σ b)) (y : Sheet (Wick τ b')) : Prop where
  di : p.Bond n 1 x.di y.di
  base : p.Bond n 1 x.base y.base
  lam : p.Bond n 1 x.lam y.lam
  g' (i j) : p.Bond n (p.g.axis i * p.g.axis j) (x.g i j) (y.g i j)
  dg (k i j) :
    p.Bond n (p.g.axis k * (p.g.axis i * p.g.axis j)) (x.dg k i j) (y.dg k i j)
  ddg (k l i j) :
    p.Bond n (p.g.axis k * (p.g.axis l * (p.g.axis i * p.g.axis j)))
      (x.ddg k l i j) (y.ddg k l i j)

/-- Pairings of angular measurements we're interested in. -/
def Paired (l : b.Wave → K) (l' : b'.Wave → K) :=
  ∀ a ∈ p.region, l' (p.book.wave a.2) = l a.2

/-- Transformation law for a current cell. -/
def Flow (d : Degree σ) (m : Ink b.Wave) (v v' : K4 → Fin 4 → KC) :=
  ∀ X j, v' X j = p.fac d m * ↑(p.g.axis 0 * p.g.axis j) * p.g.kc (v (p.g.source X) j)

variable {p} {n : ℕ} {f : Shelf σ b MF} {f' : Shelf τ b' MF}

theorem tie_iff :
    p.Tie n f f' ↔ ∀ i j, p.Bond n (p.g.axis i * p.g.axis j) (cord f i j) (cord f' i j) := by
  simp only [Bond, cord, Matrix.of_apply]
  constructor
  · intro h j k d hd m hm i X
    rw [h d hd m hm i, Pi.smul_apply, Matrix.smul_apply, p.g.field_apply, KC.smul_def,
      smul_eq_mul, mul_assoc]
  · intro h d hd m hm i
    funext X j k
    rw [h j k d hd m hm, Pi.smul_apply, Matrix.smul_apply, p.g.field_apply, KC.smul_def,
      smul_eq_mul, mul_assoc]

variable {l : b.Wave → K} {l' : b'.Wave → K}

theorem rollBy_match (hr : p.Paired l l') {m} (hm : p.Here m) :
    rollBy b' l' (p.ink m) = ↑(p.g.axis 0) * p.g.kc (rollBy b l m) := by
  rw [rollBy, rollBy, p.dot (f := l) (fun a ha => hr a (hm a ha)), p.g.coe_turn, ← p.g.turn_kc]
  rw [p.g.i_turn, KC.smul_def]

theorem Bond.roll {f : Wick σ b} {f' : Wick τ b'} {z} (h : p.Bond n z f f')
    (hr : p.Paired l l') :
    p.Bond n (p.g.axis 0 * z) (roll l f) (roll l' f') := by
  intro d hd m hm i X
  simp only [Pod.roll, Pi.smul_apply, smul_eq_mul]
  rw [h d hd m hm, rollBy_match hr hm, map_mul, KC.ofK_mul]
  ac_rfl

variable [Request] [Design] [Forecast] {s : Stage}

/-! ## Passing through encoded Einstein expressions -/

private theorem spun_scale {d} {x : Coil} (hx : Spun s b d x) (z : K) :
    Spun s b d (z • x) := by
  rw [← IsScalarTower.algebraMap_smul KC z]
  exact hx.mul_left (LiftsOn.const _)

omit [Finite σ] in
private theorem unspool_smul (x : Wire σ) (z : K) :
    unspool s b (z • x) = z • unspool s b x := by
  funext d
  rw [unspool, Series.smul_apply, ← IsScalarTower.algebraMap_smul KC z]
  rw [Pi.smul_apply, ← IsScalarTower.algebraMap_smul KC z]
  exact monitor_mul_left s b (fun _ => ↑z) _

section Wire
variable [GenericTheory] (stage : s.Valid) (cap : n ≤ s.shelves)

def route (p : Move σ τ b b') : Route s σ τ b b' where
  face := p.face
  U := {d | d.size ≤ n}
  φ := p.atom
  q := p.law
  stage := stage
  inj := p.atom_inj
  customs := p.customs s cap

variable [RecipeTheory]

private theorem Bond.ship {f : Wick σ b} {f' : Wick τ b'} {z} (h : p.Bond n z f f')
    (hf : ReadyToShip s f) (hf' : ReadyToShip s f') :
    (p.route stage cap).rel.r 0 (z • send s f) (send s f') := by
  intro d hd
  change d.size ≤ n at hd
  have c := hd.trans cap
  have c' := le_trans (p.idx_size d).le c
  refine ⟨spun_scale (hf.shipped stage _ c) z, ?_, ?_⟩
  · have j := hf'.shipped stage _ c'
    rw [p.idx_size] at j
    exact j
  change ∀ m, p.law 0 d m (unspool s b (z • send s f) d m)
    (unspool s b' (send s f') (p.idx d) (p.ink m))
  intro m
  rw [unspool_smul, Pi.smul_apply, hf.read stage c, hf'.read stage c']
  intro hm i X
  rw [h d hd m hm]
  simp only [Pi.smul_apply, KC.smul_def, map_mul, p.g.kc_ofK, mul_assoc]

private theorem read {x : Wire σ} {y : Wire τ} {z : K} (h : (p.route stage cap).rel.r 0 (z • x) y) :
    p.Bond n z (unspool s b x) (unspool s b' y) := by
  have k := (p.route stage cap).read h
  rw [unspool_smul] at k
  intro d hd m hm i X
  specialize k d hd m hm i X
  simp only [Pi.smul_apply, KC.smul_def, map_mul, p.g.kc_ofK, ← mul_assoc] at k
  exact k

private theorem Bond.shipOne {f : Wick σ b} {f' : Wick τ b'} (h : p.Bond n 1 f f')
    (hf : ReadyToShip s f) (hf' : ReadyToShip s f') :
    (p.route stage cap).rel.r 0 (send s f) (send s f') := by
  simpa only [one_smul] using h.ship stage cap hf hf'

namespace Slate

variable {x : Sheet (Wick σ b)} {y : Sheet (Wick τ b')}
  (h : p.Slate n x y)
  (hx : x.Stamped s) (hy : y.Stamped s)
include h hx hy

private theorem tinted :
    p.g.Tinted (p.route stage cap).rel (x.encode s) (y.encode s) where
  x_good := hx.good
  y_good := hy.good
  di := h.di.shipOne stage cap hx.di hy.di
  base := h.base.shipOne stage cap hx.base hy.base
  lam := h.lam.shipOne stage cap hx.lam hy.lam
  g' i j := (h.g' i j).ship stage cap (hx.g i j) (hy.g i j)
  dg k i j := (h.dg k i j).ship stage cap (hx.dg k i j) (hy.dg k i j)
  ddg k l i j := (h.ddg k l i j).ship stage cap (hx.ddg k l i j) (hy.ddg k l i j)

include stage cap

theorem den (i j) : p.Bond n (p.g.axis i * p.g.axis j)
    (x.decodeDen s i j) (y.decodeDen s i j) := by
  apply read stage cap
  have result := (h.tinted stage cap hx hy).den (p.route stage cap).trench i j
  rw [← Sheet.density_eq, ← Sheet.density_eq] at result
  exact result

variable (hr : p.Paired l l')
  (hx' : (x.toMJ.map (roll l)).Every (ReadyToShip s))
  (hy' : (y.toMJ.map (roll l')).Every (ReadyToShip s))
include hr hx' hy'

theorem theta (i) : p.Bond n (p.g.axis 0 * p.g.axis i)
    (x.decodeTheta s (x.toMJ.map (roll l)) i)
    (y.decodeTheta s (y.toMJ.map (roll l')) i) := by
  apply read stage cap
  have result := (h.tinted stage cap hx hy).theta (p.route stage cap).trench
    (v := (x.toMJ.map (roll l)).map (send s))
    (w := (y.toMJ.map (roll l')).map (send s))
    (fun j k => ((h.g' j k).roll hr).ship stage cap (hx'.g j k) (hy'.g j k))
    (fun k i j => ((h.dg k i j).roll hr).ship stage cap (hx'.dg k i j) (hy'.dg k i j)) i
  rw [← Sheet.current_eq, ← Sheet.current_eq] at result
  exact result

end Slate
end Wire

/-! ## Moving the metric data -/

namespace Match
variable {R : Drive s b} {R' : Drive s b'} {w w' : ℝ}
variable (h : p.Match R R' w w')
include h

theorem velocity {m} (hm : p.Here m) (e i) :
    R'.velocity e (p.ink m) (p.g.turn i) =
      p.g.sign * p.scale.pace e * p.g.kc (R.velocity e m i) := by
  let L : KC →+ KC := (p.scale.pace e • p.g.kc.toLinearMap).toAddMonoidHom
  rw [mul_assoc, ← p.g.turn_kc]
  change _ = p.g.turn (L _)
  rw [Drive.velocity, Drive.velocity, Word.map_dot]
  refine p.dot (fun a ha => ?_)
  rw [h.respects.side]
  split
  · next he =>
      rw [h.pace a i (hm a ha), he]
      rfl
  · rw [map_zero]

variable [GenericTheory]

private theorem propel {m} (hm : p.Here m) (e i X) {z}
    {u u' : Beat → K4 → KC}
    (hu : ∀ j, u' (p.g.turn j) X = z * p.g.kc (u j (p.g.source X)))
    (hl : Lifts (fun j => u' j X)) :
    R'.propel e (p.ink m) u' (p.g.turn i) X =
      (p.g.sign * p.scale.pace e * z) * p.g.kc (R.propel e m u i (p.g.source X)) := by
  refine p.blend (k := fun j => R'.velocity e (p.ink m) j * pulse s j X)
    (l := fun j => u' j X) (h := fun j => u j (p.g.source X))
    (f := fun j => R.velocity e m j * pulse s j (p.g.source X)) i ?_ hu ?_
  · intro j
    rw [h.velocity hm, p.g.source_pulse, map_mul, mul_assoc]
  · exact (((LiftsOn.const (p.ink m) |>.pair .id).post (h.right.lifts_velocity e)).mul
      ((LiftsOn.id.pair (.const X)).post (lifts_pulse s))).mul
      (((LiftsOn.const (p.g.turn i)).sub .id).post hl)

variable (cap : n ≤ s.shelves)
include cap

section Diff

variable {u : Wick σ b} {u' : Wick τ b'} {e : ℤˣ} {z : K}
  (pair : p.Bond n z u u') (left : Paint s R.row w e u) (right : Paint s R'.row w' e u')
include pair right

private theorem fringe {d : Degree σ} (hd : d.size ≤ n) {m} (hm : p.Here m) (i X) :
    R'.fringe u' (p.idx d) (p.ink m) (p.g.turn i) X =
      p.g.sign * (p.fac d m * ↑z) * p.g.kc (R.fringe u d m i (p.g.source X)) := by
  simp only [Drive.fringe, Pi.add_apply, Finset.sum_apply, map_add, mul_add]
  congr 1
  · rw [tag, tag]
    by_cases a : Degree.ofToken .shift ≤ d
    · rw [ite_eq_left (by rwa [← h.token, p.idx_le]), ite_eq_left a]
      rw [← h.token, p.idx_sub a, h.lens_idx, h.tail hm]
      have small := (MI.size_mono (tsub_le_self (b := Degree.ofToken .shift))).trans hd
      have fee := p.fac_incr (d - Degree.ofToken .shift) .shift m
      rw [tsub_add_cancel_of_le a, show p.scale.token .shift = 1 from rfl, one_mul] at fee
      simp only [Pi.smul_apply, pair _ small _ hm, smul_eq_mul, map_mul, fee, p.g.coe_turn]
      ac_rfl
    · rw [ite_eq_right (by rwa [← h.token, p.idx_le]), ite_eq_right a]; simp
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tag, tag]
    by_cases a : Degree.ofToken (.pace k) ≤ d
    · rw [ite_eq_left (by rwa [← h.token, p.idx_le]), ite_eq_left a, ← h.token, p.idx_sub a]
      have small := (MI.size_mono (tsub_le_self (b := Degree.ofToken (.pace k)))).trans hd
      have fee := p.fac_incr (d - Degree.ofToken (.pace k)) (.pace k) m
      rw [tsub_add_cancel_of_le a, Scale.token] at fee
      have can := right _ ((p.idx_size _).le.trans (small.trans cap))
      rw [h.propel hm k i X (fun j => pair _ small _ hm j X)
        (((LiftsOn.const _).pair (LiftsOn.id.pair (.const X))).post can.lifts), fee]
      ac_rfl
    · rw [ite_eq_right (by rwa [← h.token, p.idx_le]), ite_eq_right a]; simp

include left

theorem der [ArcTheory] (j) : p.Bond n (p.g.axis j * z) (R.D j u) (R'.D j u') := by
  intro d hd m hm i X
  have hol := ((left d (hd.trans cap)).uniform m i).holAt (p.g.source X)
  simp only [Drive.D, Pi.add_apply, Pi.smul_apply, Drive.diagonal, map_add, mul_add,
    h.lens_idx, smul_eq_mul]
  rw [KC.ofK_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [funext (pair d hd m hm i), p.g.der hol]
    ac_rfl
  · rw [h.damp hm, p.g.coe_turn, pair d hd m hm]
    rw [mul_assoc p.g.sign, ← mul_assoc _ p.g.sign, p.g.dt_sign]
    simp only [map_mul]
    ac_rfl
  · rw [h.fringe cap pair right hd hm, mul_assoc p.g.sign, ← mul_assoc _ p.g.sign,
      p.g.dt_sign]
    simp only [map_mul]
    ac_rfl

end Diff

omit h cap [Request] [Design] [Forecast] [GenericTheory] in
private theorem on_unit {u u' : K4 → KC} (hu : ∀ X, u' X = p.g.kc (u (p.g.source X))) :
    p.Bond n 1 (unit b u) (unit b' u') := by
  classical
  intro d _ m _ i X
  simp only [unit, Match.resting]
  split
  · next r => rw [hu, r.1, r.2.1, p.fac_zero, KC.ofK_one, one_mul, one_mul]
  · simp

variable [ArcTheory] {e : ℤˣ} (fields : p.Tie n f f')
  (left : R.Manifest w e f) (right : R'.Manifest w' e f')
include fields left right

private theorem dBond (k i j) :
    p.Bond n (p.g.axis k * (p.g.axis i * p.g.axis j)) (R.D k (cord f i j))
      (R'.D k (cord f' i j)) :=
  h.der cap (tie_iff.mp fields i j) (left.paint.g i j) (right.paint.g i j) k

private theorem ddBond (k l i j) :
    p.Bond n (p.g.axis k * (p.g.axis l * (p.g.axis i * p.g.axis j)))
      (R.DD k l (cord f i j)) (R'.DD k l (cord f' i j)) := by
  intro d hd m hm t X
  have z (k l) := h.der cap (h.dBond cap fields left right l i j)
    (left.paint.dg l i j) (right.paint.dg l i j) k d hd m hm t X
  have half : p.g.kc EE.half = EE.half := by simp [EE.half, map_ofNat]
  simp only [Drive.DD, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [z, z, mul_left_comm (p.g.axis l) (p.g.axis k), ← mul_add, map_mul, half, map_add,
    mul_left_comm]

theorem slate : p.Slate n (R.slate f) (R'.slate f') where
  di := on_unit h.pen_di
  base := on_unit h.pen_mu
  lam := on_unit fun _ => by rw [h.pen, p.g.kc_ofK]
  g' := tie_iff.mp fields
  dg := h.dBond cap fields left right
  ddg := h.ddBond cap fields left right

theorem den [RecipeTheory] : p.Tie n (R.den f) (R'.den f') :=
  tie_iff.mpr ((h.slate cap fields left right).den h.left.stage cap left.toStamped right.toStamped)

end Match

theorem Match.bare [RecipeTheory] [GenericTheory] [ArcTheory] [CargoTheory]
    {R : Drive s b} {R' : Drive s b'} {w w' : ℝ} (h : p.Match R R' w w')
    (cap : n ≤ s.shelves)
    {x : Spool σ b} {y : Spool τ b'} {e}
    (fields : p.Tie n (x e) (y e))
    (left : R.Manifest w e (x e)) (right : R'.Manifest w' e (y e))
    (hl : Rot s b l) (hl' : Rot s b' l') (hr : p.Paired l l')
    {d : Degree σ} (hd : d.size ≤ n) {m} (hm : p.Here m) (i) :
    p.Flow d m (R.bare x l e d m i)
      (R'.bare y l' e (p.idx d) (p.ink m) (p.g.turn i)) :=
  fun X j => (h.slate cap fields left right).theta h.left.stage cap
    left.toStamped right.toStamped hr (h.left.turn left hl) (h.right.turn right hl')
    j d hd m hm i X

end Move

/-! ## Comparing readouts: reversal of the wing integral -/

namespace Motion

theorem pave_source [IntegrationTheory] [GenericTheory] (g : Motion) {u : K4 → KC}
    (lift : Lifts u) (short : Short u) (still : Still u) :
    pave (fun X => g.kc (u (g.source X))) = g.kc (pave u) := by
  cases g
  · rfl
  · exact pave_rev lift short still
  · exact pave_conj _

end Motion

variable [Request] [Design] [Forecast] {s : Stage}

private theorem still_chirp (hb : b.Valid s) {m} (hm : b.Clear m) {i} {v : K4 → Fin 4 → KC}
    (h : b.Cane s m (s.sound i) v) (e) :
    Still (fun X => Drive.chirp s (tone b m i) e X (v X)) := by
  let read (X : K4) := (s.α * s.ct) • (wing s e (X 2) • v X 0) +
    s.τ • (wing s e (X 2) • v X 3)
  have t : Flo (b.tine s m (s.sound i)) read := by
    intro X y u k hk
    simp only [read, h.flo X y u k hk, Pi.smul_apply, show (X + shift4 y u k) 2 = X 2 from
      add_zero (X 2), smul_comm (_ : K) (_ : KC), ← smul_add]
  have c := (flo_pulse s (-tone b m i)).mul t
  have e : (s.sound (-tone b m i), 0) = -(b.strand m (s.sound i)) := by
    simp [Book.strand, hb.charge_of_clear hm, tone, s.sound_neg, s.sound_add, add_comm]
  rw [e, Frame.lab_neg, Book.tine, neg_add_cancel] at c
  exact c.still

namespace Move

variable {p : Move σ τ b b'} {d : Degree σ} {m : Ink b.Wave} {i : Beat}

theorem chirp {v v'} (h : p.Flow d m v v') (s : Stage) (i e X) :
    Drive.chirp s (p.g.turn i) e X (v' X) =
      p.fac d m * p.g.kc (Drive.chirp s i e (p.g.source X) (v (p.g.source X))) := by
  have x : p.g.source X 2 = X 2 := by
    unfold Motion.source
    split
    · rw [rev_apply]; exact one_mul _
    · rfl
  rw [Drive.chirp, Drive.chirp, ← p.g.turn_neg, p.g.source_pulse, h X, h X,
    p.g.axis_three, p.g.axis_sq, KC.ofK_one, mul_one, x]
  rw [map_mul, map_add, mul_left_comm (p.fac d m), mul_add (p.fac d m)]
  simp only [KC.smul_def, map_mul, p.g.kc_ofK]
  ac_rfl

namespace Match
variable {R : Drive s b} {R' : Drive s b'} {w w' : ℝ}
variable (h : p.Match R R' w w')
include h

theorem ww [IntegrationTheory] [GenericTheory]
    {θ : Rack σ b (K4 → Fin 4 → KC)} {φ : Rack τ b' (K4 → Fin 4 → KC)}
    (hc : ∀ e, b.Cane s m (s.sound i) (θ e d m i))
    (hf : ∀ e, p.Flow d m (θ e d m i) (φ e (p.idx d) (p.ink m) (p.g.turn i))) :
    Drive.ww s φ (p.idx d) (p.ink m) (p.g.turn i) =
      p.fac d m * p.g.kc (Drive.ww s θ d m i) := by
  classical
  rw [Drive.ww_meter, Drive.ww_meter]
  simp only [Drive.meter, h.clear, h.tone_zero]
  split
  · next a =>
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [← p.g.pave_source (Drive.liftsOn_chirp s (.const _) .id (hc e).reg.lifts _)
        ⟨_, fun _ => Drive.chirp_support⟩ (still_chirp h.left.book a.1 (hc e) e)]
      rw [← smul_eq_mul, ← pave_smul, h.tone_turn]
      exact congrArg pave (funext (chirp (hf e) s _ e))
  · simp

theorem jump {g : Spool σ b} {g' : Spool τ b'}
    (t : ∀ e, Tine s b m i (g e d m i))
    (k : ∀ e, g' e (p.idx d) (p.ink m) (p.g.turn i) = p.fac d m • p.g.field (g e d m i)) :
    R'.jump g' (p.idx d) (p.ink m) (p.g.turn i) =
      p.fac d m • p.g.ribbon (R.jump g d m i) := by
  classical
  simp only [Drive.jump, h.clear]
  split
  · rw [k, k, ← smul_sub, ← p.g.field_sub]
    exact h.mark ((t _).sub h.bark (t _)) _
  · rw [p.g.ribbon_zero, smul_zero]

theorem pay [GenericTheory]
    {sec : Shelf σ b KC} {sec' : Shelf τ b' KC} {n : ℕ}
    (hf : ∀ (d : Degree σ), d.size ≤ n → ∀ m, p.Here m → ∀ i,
      sec' (p.idx d) (p.ink m) (p.g.turn i) = p.fac d m * p.g.kc (sec d m i))
    (hs : ∀ d, d.size ≤ n → Lifts (Function.uncurry (sec' d)))
    (hd : d.size ≤ n) (hm : p.Here m) (i a) :
    R'.pay sec' (p.atom a) (p.idx d) (p.ink m) (p.g.turn i) =
      p.fac d m * p.g.kc (R.pay sec a d m i) := by
  classical
  simp only [Drive.pay, ← h.idx_toll, p.idx_le, p.mem_ink, h.clear, h.tone_zero]
  split
  · next test =>
      obtain ⟨ha, ht, _⟩ := test
      have loc := hm _ ha
      obtain ⟨u, hu⟩ := exists_add_of_le ht
      obtain ⟨v, hv⟩ := exists_add_of_le (show ({a} : Ink b.Wave) ≤ m by simpa)
      subst d m
      rw [p.idx_add, p.ink_add, show p.ink {a} = _ from Multiset.map_singleton ..]
      simp only [add_tsub_cancel_left, p.fac_add, p.fac_toll]
      have small := (MI.size_mono le_add_self).trans hd
      refine p.blend i (fun j => h.strike a j loc) (hf u small v ((p.here_add ..).mp hm).2) ?_
      exact (((LiftsOn.const _).pair .id).post h.right.row.lifts_strike).mul
        (((LiftsOn.const _).pair ((LiftsOn.const _).sub .id)).post
          (hs _ ((p.idx_size _).le.trans small)))
  · simp

end Match

/-! ## The recursion

For a pair of compatible engine builds we will get matched outputs.
Allow different cutoffs, comparing through the lesser cutoff.
Assume extra compatibility of loads, unless we're comparing only
on dry terms (these won't depend on loads).

In particular, solving with loads doesn't change dry terms.
-/

variable (p)

def Twin (x : Spool σ b) (y : Spool τ b') :=
  ∀ e d, p.Link d (x e d) (y e (p.idx d))

/-- Compatibility on wet terms. -/
structure Wet (R : Engine σ s b) (R' : Engine τ s b') (k n : ℕ) : Prop where
  load (d : Degree σ) : d.size ≤ n → ¬d.Dry →
    let d' := p.idx d
    p.Twin (R.prior d) (R'.prior d') → ∀ e,
      p.Link d (R.load (R.prior d) e d) (R'.load (R'.prior d') e d')
  mop (d : Degree σ) : d.size ≤ n → ¬d.Dry →
    let d' := p.idx d
    p.Twin (R.prior d) (R'.prior d') →
    p.Slate n (R.slate (R.prior d 1)) (R'.slate (R'.prior d' 1)) →
    p.Slate n (R.slate (R.through 1)) (R'.slate (R'.through 1)) →
    p.Link d (R.tide d) (R'.tide d') →
    p.Link d (R.tideCorrection d) (R'.tideCorrection d')
  ward (d : Degree σ) : d.size ≤ n → ¬d.Dry → p.Twin (R.run n) (R'.run n) →
    ∀ {l l'}, Rot s b l → Rot s b' l' → p.Paired l l' →
    ∀ e m, p.Here m → ∀ i, p.Flow d m
      (R.ward (R.run k) l e d m i)
      (R'.ward (R'.run n) l' e (p.idx d) (p.ink m) (p.g.turn i))

structure Setup (R : Engine σ s b) (R' : Engine τ s b') (k n : ℕ) (w w' : ℝ) : Prop
    extends p.Match R.toDrive R'.toDrive w w' where
  wet : p.Wet R R' k n
  le : n ≤ k
  first : R.Built w k
  second : R'.Built w' n

/-- Outputs to compare. -/
structure Echo (s : Stage) (x : Tree σ b) (y : Tree τ b')
    (d : Degree σ) (m : Ink b.Wave) (i : Beat) : Prop where
  fields (e) : y.g e (p.idx d) (p.ink m) (p.g.turn i) = p.fac d m • p.g.field (x.g e d m i)
  sec : y.sec (p.idx d) (p.ink m) (p.g.turn i) = p.fac d m * p.g.kc (x.sec d m i)
  jump : y.jump (p.idx d) (p.ink m) (p.g.turn i) = p.fac d m • p.g.ribbon (x.jump d m i)
  pay (a) : y.pay (p.idx d) (p.ink m) (p.g.turn i) (p.atom a) =
    p.fac d m * p.g.kc (x.pay d m i a)
  ww {l l'} : Rot s b l → Rot s b' l' → p.Paired l l' →
    y.ww (p.idx d) (p.ink m) (p.g.turn i) l' = p.fac d m * p.g.kc (x.ww d m i l)

variable {p} {R : Engine σ s b} {R' : Engine τ s b'}
variable {k n : ℕ} {w w' : ℝ}

theorem Compatible.setup [PrismTheory] [BookTheory] [BarkTheory]
    (h : p.Compatible R.toDrive R'.toDrive) (x : R.Built w k) (y : R'.Built w' n)
    (le : n ≤ k) (wet : p.Wet R R' k n) : p.Setup R R' k n w w' :=
  ⟨h.matches x.valid y.valid, wet, le, x, y⟩

namespace Setup
variable (h : p.Setup R R' k n w w')
include h

private theorem dry (hd : d.Dry) : (p.idx d).Dry := by
  change (lens s (p.idx d)).dry
  rw [h.lens_idx]
  exact hd

private theorem pass_through (e) : p.Tie n (R.through e) (R'.through e) :=
  fun _ _ _ _ _ => h.through ..

section Step
variable (hd : d.size ≤ n)
include hd

private theorem size : d.size ≤ s.shelves := hd.trans h.second.cap

private theorem barrel₁ : R.Barrel w k d :=
  h.first.barrel d (hd.trans h.le)

private theorem barrel₂ : R'.Barrel w' n (p.idx d) :=
  h.second.barrel _ ((p.idx_size d).le.trans hd)

private theorem cut₁ : R.Cut w (R.prior d) :=
  h.first.cut _ (le_trans (Nat.sub_le ..) (hd.trans h.le))

private theorem cut₂ : R'.Cut w' (R'.prior (p.idx d)) :=
  h.second.cut _ (le_trans (Nat.sub_le ..) ((p.idx_size d).le.trans hd))

variable (ih : p.Twin (R.prior d) (R'.prior (p.idx d)))
include ih

private theorem loaded (e) :
    p.Link d (R.load (R.prior d) e d) (R'.load (R'.prior (p.idx d)) e (p.idx d)) := by
  by_cases dry : d.Dry
  · rw [h.first.load_zero d e (hd.trans h.le) dry,
      h.second.load_zero _ _ ((p.idx_size d).le.trans hd) (h.dry dry)]
    intro m hm i
    simp [p.g.field_zero]
  · exact h.wet.load d hd dry ih e

variable [RecipeTheory] [GenericTheory] [ArcTheory] [CargoTheory]

private theorem source (e) : p.Link d (R.source e d) (R'.source e (p.idx d)) := by
  intro m hm i
  have D := h.den h.second.cap (fun a _ => ih e a)
    ((h.cut₁ hd).manifest h.left e) ((h.cut₂ hd).manifest h.right e) d hd m hm i
  have T := h.den h.second.cap (h.pass_through e)
    (h.left.through_manifest e) (h.right.through_manifest e) d hd m hm i
  simp only [Engine.source, Engine.defect, Pi.add_apply, Pi.sub_apply,
    h.first.density, h.second.density]
  rw [D, T, h.loaded hd ih e _ hm, p.g.field_add, p.g.field_sub, smul_add, smul_sub]

private theorem casted (e) (hm : p.Here m) (i) :
    R'.casted e (p.idx d) (p.ink m) (p.g.turn i) =
      (p.fac d m • p.g.field (R.casted e d m i).1,
        p.fac d m * p.g.kc (R.casted e d m i).2) := by
  rw [Engine.casted_eq, h.source hd ih e _ hm, h.goal hm, h.lens_idx]
  exact h.cast (lens_valid s d) hm ((h.barrel₁ hd).entry e m i) _ e

private theorem draft (e) :
    p.Link d (R.draft (R.prior d) e d)
      (R'.draft (R'.prior (p.idx d)) e (p.idx d)) := by
  have cast : p.Link d (fun m i => (R.casted e d m i).1)
      (fun m i => (R'.casted e (p.idx d) m i).1) :=
    fun _ hm i => congrArg Prod.fst (h.casted hd ih e hm i)
  by_cases dry : d.Dry
  · rw [(h.barrel₁ hd).dry e dry, (h.barrel₂ hd).dry e (h.dry dry)]
    exact cast
  rw [Engine.draft, Engine.draft]
  split
  · next he =>
      subst e
      have mop := h.wet.mop d hd dry ih
        (h.slate h.second.cap (fun a _ => ih 1 a)
          ((h.cut₁ hd).manifest h.left 1) ((h.cut₂ hd).manifest h.right 1))
        (h.slate h.second.cap (h.pass_through 1)
          (h.left.through_manifest 1) (h.right.through_manifest 1))
        cast
      intro m hm i
      simp only [Pi.add_apply, p.g.field_add, smul_add]
      exact congrArg₂ _ (cast m hm i) (mop m hm i)
  · exact cast

private theorem fill (e) :
    p.Link d (R.fill (R.prior d) e d)
      (R'.fill (R'.prior (p.idx d)) e (p.idx d)) := by
  intro m hm i
  have t := ((h.barrel₁ hd).draft e).tine h.left.row.width (h.size hd) m i
  rw [Engine.fill, Engine.fill, h.stub, h.draft hd ih e _ hm, h.lens_idx,
    h.bind hm t, h.stitch]
  simp only [p.g.field_add, smul_add]

end Step

variable [RecipeTheory] [GenericTheory] [ArcTheory] [CargoTheory]

theorem run (j) (hj : j ≤ n) : p.Twin (R.run j) (R'.run j) := by
  induction j with
  | zero =>
    rw [Engine.run, Engine.run]
    intro e d m hm i
    exact h.stub ..
  | succ j ih =>
    specialize ih (Nat.le_of_succ_le hj)
    intro e d
    rw [R.run_step, R'.run_step, p.idx_size]
    split
    · next a =>
        have t : p.Twin (R.prior d) (R'.prior (p.idx d)) := by
          simpa only [Engine.prior, p.idx_size, a, Nat.add_sub_cancel]
        simpa only [Engine.prior, p.idx_size, a, Nat.add_sub_cancel] using
          h.fill (a.le.trans hj) t e
    · exact ih e d

private theorem finalRun (e) : p.Tie n (R.run k e) (R'.run n e) := by
  intro d hd
  rw [R.run_stable _ (hd.trans h.le), ← R.run_stable _ hd]
  exact h.run n le_rfl e d

private theorem sec (hd : d.size ≤ n) (hm : p.Here m) (i) :
    (R'.solve n).sec (p.idx d) (p.ink m) (p.g.turn i) =
      p.fac d m * p.g.kc ((R.solve k).sec d m i) := by
  change (R'.casted (reader ..) (p.idx d) (p.ink m) (p.g.turn i)).2 =
    _ * p.g.kc (R.casted (reader ..) d m i).2
  have t : p.Twin (R.prior d) (R'.prior (p.idx d)) := by
    rw [Engine.prior, Engine.prior, p.idx_size]
    exact h.run _ ((Nat.sub_le ..).trans hd)
  rw [h.casted hd t _ hm]
  by_cases hl : Live s b m i
  · rw [h.reader_turn hl]
  · have z (e) : (R.casted e d m i).2 = 0 :=
      not_ne_iff.mp fun ne => hl (((h.barrel₁ hd).exit e m i).sec ne).1
    rw [z, z]

private theorem flow (hd : d.size ≤ n) (hm : p.Here m) (i)
    {l l'} (hl : Rot s b l) (hl' : Rot s b' l') (hr : p.Paired l l') (e) :
    p.Flow d m
      ((R.solve k).theta l e d m i)
      ((R'.solve n).theta l' e (p.idx d) (p.ink m) (p.g.turn i)) := by
  have bare := h.bare h.second.cap (h.finalRun e)
    ((h.first.cut k le_rfl).manifest h.left e)
    ((h.second.cut n le_rfl).manifest h.right e)
    hl hl' hr hd hm i
  have ward : p.Flow d m (R.ward (R.run k) l e d m i)
      (R'.ward (R'.run n) l' e (p.idx d) (p.ink m) (p.g.turn i)) := by
    by_cases dry : d.Dry
    · rw [h.first.ward_zero d l e (hd.trans h.le) dry hl,
        h.second.ward_zero _ l' e ((p.idx_size d).le.trans hd) (h.dry dry) hl']
      intro X j; simp
    · exact h.wet.ward d hd dry (h.run n le_rfl) hl hl' hr e m hm i
  intro X j
  simp only [Engine.solve, Drive.present, Engine.current,
    h.first.current, h.second.current, Pi.add_apply]
  rw [bare X j, ward X j, map_add, mul_add]

/-- Comparison of engine outputs through n. -/
theorem echo [IntegrationTheory] (hd : d.size ≤ n) (hm : p.Here m) (i) :
    p.Echo s (R.solve k) (R'.solve n) d m i where
  fields e := h.finalRun e d hd m hm i
  sec := h.sec hd hm i
  jump := h.jump
    (fun e => ((h.first.cut k le_rfl).fine e d).tine h.left.row.width (h.size hd) _ _)
    (fun e => h.finalRun e d hd m hm i)
  pay a := h.pay (sec := (R.solve k).sec)
    (fun _ a _ b => h.sec a b)
    (fun _ a => (h.second.barrel _ a).lifts_sec) hd hm i a
  ww hl hl' hr := h.ww
    (fun e => ((h.barrel₁ hd).theta _ e hl).cane m i)
    (h.flow hd hm i hl hl' hr)

end Setup
end Move
end

open ZoomCalc
open scoped ZoomCalc.Tablet ComplexConjugate FastAdd

/-! ## Single-book specializations -/

variable [Zoom] {σ τ : Type} [Finite σ] [Finite τ] {b b' : Book}

def dyeScale (c : Atom b → KC) : Scale b := ⟨c, fun _ => 1, 1, 1, 1⟩
def plain (b : Book) := dyeScale (b := b) (fun _ => 1)

omit [Finite σ] in
theorem dye_prod (c : Atom b → KC) (d : Degree σ) (m) :
    (dyeScale c).prod d m = (m.map c).prod := by
  have e (t) : (dyeScale c).token t = 1 := by cases t <;> rfl
  simp only [Scale.prod, e, one_pow, Finset.prod_const_one, mul_one]
  rfl

omit [Finite σ] in
theorem plain_prod (d : Degree σ) (m) : (plain b).prod d m = 1 := by
  simp [plain, dye_prod]

def solo (F : Face (Tag σ) (Tag τ)) (g : Motion) (k : Scale b) : Move σ τ b b :=
  ⟨F, .refl _, g, k, Set.univ⟩

variable {F : Face (Tag σ) (Tag τ)} {g : Motion} {k : Scale b} {m : Ink b.Wave}

theorem solo_here : (solo F g k).Here m := fun _ _ => trivial

theorem solo_paired {l} : (solo F g k).Paired l l := fun _ _ => rfl

theorem solo_rot {l l'} (h : (solo F g k).Paired l l') : l' = l :=
  funext fun i => h (1, i) trivial

theorem direct_ink : (solo F .direct k).ink m = m := Multiset.map_id _

def transform (g : Motion) (r : Row b) : Row b where
  strike a i := g.kc (r.strike (g.turn a.1, a.2) (g.turn i))
  pace j i := g.kc (r.pace j (g.turn i))
  reset := g.field r.reset
  thru e i := g.field (r.thru e (g.turn i))
  needle i := g.ribbon (r.needle (g.turn i))

theorem plain_act (r : Row b) : (plain b).act r = r := by
  apply Row.ext <;> simp [Scale.act, plain, dyeScale]

theorem dye_act (c) (r : Row b) : (dyeScale c).act r = r.dye c := by
  apply Row.ext <;> simp [Scale.act, dyeScale, Row.dye]

variable [Request] [Design] [Forecast] {s : Stage}

theorem compatible {R R' : Drive s b}
    (token : ∀ t, F.idx (Degree.ofToken t) = Degree.ofToken t)
    (width : ∀ d, lens s (F.idx d) = lens s d)
    (prism : R'.toPrism = R.toPrism) (row : R'.row = k.act (transform g R.row))
    (even : ∀ a, k.strike (g.turn a.1, a.2) = k.strike a) :
    (solo F g k).Compatible R R' where
  respects := InBook.Respects.refl
  whole _ := .refl _
  token := token
  lens_idx := width
  pilot := by rw [prism]
  rho _ _ := by rw [prism]; rfl
  delta _ _ := by rw [prism]; rfl
  strike a i _ := by
    simp only [row, Scale.act, transform, Move.atom, solo, Pi.smul_apply, g.turn_turn]
    rw [← even a]
    rfl
  pace a i _ := by
    simp only [row, Scale.act, transform, solo, Pi.smul_apply, g.turn_turn]; rfl
  reset := by rw [row]; rfl
  thru e i := by simp only [row, Scale.act, transform, solo, Pi.smul_apply, g.turn_turn]
  needle i := by simp only [row, Scale.act, transform, solo, Pi.smul_apply, g.turn_turn]

namespace Move.Echo
variable {x : Tree σ b} {y : Tree τ b} {d : Degree σ} {i : Beat}

theorem read (h : (solo F .direct k).Echo s x y d m i)
    (a : Path b) (ha : a.Allowed s) :
    y.read (F.idx d) m i a = k.prod d m * x.read d m i a := by
  cases a with
  | jump t =>
    have z := h.jump
    rw [direct_ink] at z
    exact congrFun z t
  | pay a =>
    have z := h.pay a
    rw [direct_ink] at z
    exact z
  | ww l =>
    have z := h.ww ha ha solo_paired
    rw [direct_ink] at z
    exact z

theorem proportional {F : Face (Tag σ) (Tag σ)} {y : Tree σ b}
    (h : (solo F .direct k).Echo s x y d m i) (he : F.idx d = d) :
    Proportional s x y d m i (k.prod d m) := by
  have e : (solo F .direct k).idx d = d := he
  obtain ⟨field, sec, _⟩ := id h
  rw [direct_ink, e] at field sec
  exact ⟨fun _ ok => by simpa only [he] using h.read _ ok, field, sec⟩

theorem mirror {F : Face (Tag σ) (Tag σ)} {y : Tree σ b}
    (h : (solo F .mirror (plain b)).Echo s x y d m i) :
    Mirror s x y d (F.idx d) m i := by
  obtain ⟨fields, sec, jump, pay, ww⟩ := h
  have z : (solo F .mirror (plain b)).fac d m = 1 := plain_prod d m
  simp only [z, one_smul, one_mul] at fields sec jump pay ww
  exact ⟨jump, pay, fun hl => ww hl hl solo_paired, fields, sec⟩

theorem reversal {x y : Tree Empty b} {d}
    (h : (solo (.refl _) .reverse (plain b)).Echo s x y d m i) :
    Cold.Reversal s x y d m i := by
  obtain ⟨fields, sec, jump, pay, ww⟩ := h
  have z : (solo (.refl _) .reverse (plain b)).fac d m = 1 := plain_prod d m
  simp only [z, one_smul, one_mul] at fields sec jump pay ww
  exact ⟨jump, pay, fun hl => ww hl hl solo_paired, fields, sec⟩

theorem copy {x : Tree Empty b} {d : Degree τ}
    (h : (solo (Degree.face τ) .direct (plain b)).Echo s x y d.purePart m i)
    (hd : d.Dry) : Copy s x y d m i := by
  let p := solo (Degree.face τ) .direct (plain b)
  have z : p.fac d.purePart m = 1 := plain_prod _ _
  have e : p.idx d.purePart = d := hd.inject_purePart
  obtain ⟨field, sec, _⟩ := id h
  rw [direct_ink, z, e] at field sec
  simp only [one_smul, one_mul] at field sec
  refine ⟨?_, field, sec⟩
  have t := h.read
  rw [show (Degree.face τ).idx d.purePart = d from e, plain_prod] at t
  simpa only [one_mul] using t

end Move.Echo

/-! ## Symmetries with loads

Corroborate the hooks in `Hue`. The comparison at a fixed grade
for these moves does not need a four-dimensional axis transformation;
we use the same degree face as in the hook. -/

section

omit [Request] [Design] [Forecast]

variable {t : Hue σ b} (hw : t.Works)

def style : Hue σ b → Motion
  | .mirror _ => .mirror
  | .dye _ => .direct

def gain : Hue σ b → Scale b
  | .mirror _ => plain b
  | .dye c => dyeScale c

def twirl : Move σ σ b b :=
  solo hw.face (style t) (gain t)

theorem twirl_axis (j) : (twirl hw).g.axis j = 1 := by cases t <;> rfl

theorem twirl_source (X) : (twirl hw).g.source X = X := by cases t <;> rfl

theorem twirl_turn (i) : (twirl hw).g.turn i = t.note i := by cases t <;> rfl

theorem twirl_ink (m) : (twirl hw).ink m = t.ink m := by
  cases t
  · rfl
  · exact Multiset.map_id _

theorem twirl_fac (d m z) :
    (twirl hw).fac d m * (twirl hw).g.kc z = t.act m z := by
  change (gain t).prod d m * _ = _
  cases t with
  | mirror => rw [gain, plain_prod, one_mul]; rfl
  | dye => rw [gain, dye_prod]; rfl

theorem twirl_law : (twirl hw).law = t.Rate := by
  funext r d m u v
  have hm : (twirl hw).Here m := solo_here
  simp only [Move.law, Hue.Rate, hm, true_implies, twirl_source, twirl_turn, twirl_fac]

variable {hw} {n : ℕ}

theorem Move.Bond.twirl_pair {u v}
    (h : (twirl hw).Bond n 1 u v) : t.Paired n u v := by
  intro d hd m i X
  have a := h d hd m solo_here i X
  rw [twirl_ink, twirl_turn, KC.ofK_one, mul_one, twirl_source, twirl_fac] at a
  exact a

theorem Move.Slate.twirl_pairs {x y}
    (h : (twirl hw).Slate n x y) : x.Pairs (t.Paired n) y := by
  obtain ⟨di, base, lam, g, dg, ddg⟩ := h
  simp only [twirl_axis, mul_one] at g dg ddg
  exact ⟨⟨fun i j => (g i j).twirl_pair, fun k i j => (dg k i j).twirl_pair,
    fun k l i j => (ddg k l i j).twirl_pair⟩,
    di.twirl_pair, base.twirl_pair, lam.twirl_pair⟩

theorem twirl_link {d u v} : (twirl hw).Link d u v ↔ t.Plates u v := by
  have hm (m) : (twirl hw).Here m := solo_here
  have e {x y : MF} : x = y ↔ ∀ X j k, x X j k = y X j k :=
    ⟨fun h => h ▸ fun _ _ _ => rfl, fun h => by funext; exact h ..⟩
  simp only [Move.Link, Hue.Plates, hm, true_implies, twirl_ink, twirl_turn,
    e, Pi.smul_apply, Matrix.smul_apply, Motion.field_apply,
    twirl_source, twirl_axis, mul_one, one_smul, smul_eq_mul, twirl_fac]

theorem Move.Twin.holds {x y} (h : (twirl hw).Twin x y) : t.Holds x y :=
  fun e d => twirl_link.mp (h e d)

end

section

variable {t : Hue σ b} (hw : t.Works) {R R' : Engine σ s b} {n : ℕ} (h : t.Hook R R' n)

include hw

public theorem customs [GenericTheory] (cap : n ≤ s.shelves) :
    Customs s {d | d.size ≤ n} t.Rate := by
  rw [← twirl_law hw]
  exact (twirl hw).customs s cap

include h

private theorem loads (d : Degree σ) (hd : d.size ≤ n)
    (k : (twirl hw).Twin (R.prior d) (R'.prior (t.index d))) :
    t.HoldsTo n (R.load (R.prior d)) (R'.load (R'.prior (t.index d))) := by
  simp only [Engine.prior, hw.size] at k ⊢
  exact h.load _ ((Nat.sub_le ..).trans hd) k.holds

theorem twirl_wet : (twirl hw).Wet R R' n n where
  load d hd _ k e := twirl_link.mpr (loads hw h d hd k e d hd)
  mop d hd _ k a b c :=
    twirl_link.mpr (h.mop d hd k.holds a.twirl_pairs b.twirl_pairs (loads hw h d hd k)
      (twirl_link.mp c))
  ward d hd _ k l l' hl _ paired e m _ i X j := by
    rw [solo_rot paired, twirl_ink, twirl_turn, twirl_axis, twirl_axis, twirl_source,
      one_mul, KC.ofK_one, mul_one, twirl_fac]
    exact h.ward k.holds l hl e d hd m i X j

theorem twirl_setup [PrismTheory] [BookTheory] [BarkTheory] {w w' : ℝ}
    (x : R.Built w n) (y : R'.Built w' n)
    (prism : R'.toPrism = R.toPrism)
    (row : R'.row = (gain t).act (transform (style t) R.row)) :
    (twirl hw).Setup R R' n n w w' :=
  (compatible (F := hw.face) (R := R.toDrive) (R' := R'.toDrive)
    t.index_token hw.lens prism row (by cases t <;> exact fun _ => rfl)).setup
    x y le_rfl (twirl_wet hw h)

end

/-! ## Dry comparisons -/

theorem dry_wet {p : Move Empty τ b b'}
    {R : Engine Empty s b} {R' : Engine τ s b'} {n n'} : p.Wet R R' n n' where
  load d _ h := (h (Degree.dry_empty d)).elim
  mop d _ h := (h (Degree.dry_empty d)).elim
  ward d _ h := (h (Degree.dry_empty d)).elim

def inclusion (e : InBook b b') (m : Ink b.Wave) : Move Empty Empty b b' :=
  ⟨.refl _, e, .direct, plain b, {a | a ∈ m}⟩

section

variable {R : Drive s b} {R' : Drive s b'} {e : InBook b b'}

theorem like (h : Cold.Like R.toPrism R.row m e R'.toPrism R'.row) :
    (inclusion e m).Compatible R R' where
  respects := h.respects
  whole := h.whole
  token _ := rfl
  lens_idx _ := rfl
  pilot := h.pilot
  rho := h.rho
  delta := h.delta
  strike a i ha := (congrFun (h.strike a ha) i).trans (one_mul _).symm
  pace a i ha := (congrFun (h.pace a ha) i).trans (one_mul _).symm
  reset := h.reset.trans (one_smul KC _).symm
  thru j i := (congrFun (congrFun h.thru j) i).trans (one_smul KC _).symm
  needle i := (congrFun h.needle i).trans (one_smul KC _).symm

theorem Move.Echo.same {x : Tree Empty b} {y : Tree Empty b'} {d i}
    (h : (inclusion e m).Echo s x y d m i) :
    Cold.Same s x y m e d i := by
  obtain ⟨_, _, jump, pay, ww⟩ := h
  have z : (inclusion e m).fac d m = 1 := plain_prod d m
  simp only [z, one_smul, one_mul] at jump pay ww
  exact ⟨jump, pay, ww⟩

end

/-! ## Consequences -/

variable [RecipeTheory] [GenericTheory] [ArcTheory] [CargoTheory]
  [IntegrationTheory] [PrismTheory] [BarkTheory] [BookTheory] [VaultTheory]
variable {w : ℝ}

public theorem twists {R : Engine σ s b} {n} (x : R.Built w n) : R.Twists n where
  dry d m i hd h := by
    let p := solo (Degree.face σ) .direct (plain b)
    have c : p.Compatible R.toDrive R.toDrive :=
      compatible Degree.inject_ofToken lens_inject rfl
        ((plain_act _).symm) (fun _ => rfl)
    have pair := c.setup (VaultTheory.built x.valid) x x.cap dry_wet
    exact (pair.echo (h.size_purePart.le.trans hd) (m := m) solo_here i).copy h
  mirror π hp _ _ y prism row hook := by
    have hw : (Hue.mirror (b := b) π).Works := hp
    have pair := twirl_setup hw hook x y prism
      (row.trans (plain_act _).symm)
    refine ⟨(pair.run n le_rfl).holds, fun d m i hd => ?_⟩
    exact Move.Echo.mirror (F := hw.face) (pair.echo hd (m := m) solo_here i)
  dye c hc _ _ y prism row hook d m i hd := by
    have hw : (Hue.dye (σ := σ) c).Works := hc
    have pair := twirl_setup hw hook x y prism
      (row.trans (dye_act c _).symm)
    rw [← dye_prod c d]
    exact Move.Echo.proportional (F := hw.face) (pair.echo hd (m := m) solo_here i) rfl

private theorem brew {π : Prism s b} {r : Row b} (v : π.Valid) (hr : r.Valid s w)
    {π' : Prism s b'} {r' : Row b'} {w'} (v' : π'.Valid) (hr' : r'.Valid s w')
    {p : Move Empty Empty b b'} (h : p.Compatible (Drive.mk π r) (Drive.mk π' r'))
    {d : Degree Empty} (hd : d.size ≤ s.shelves) (hm : p.Here m) (i) :
    p.Echo s (π.brew r) (π'.brew r') d m i :=
  (h.setup (VaultTheory.built ⟨v, hr⟩) (VaultTheory.built ⟨v', hr'⟩) le_rfl dry_wet).echo
    hd hm i

variable {π : Prism s b} {r : Row b} (v : π.Valid) (hr : r.Valid s w)
  {d : Degree Empty} (hd : d.size ≤ s.shelves) (act : Cold.Actions s b)
include v hr hd

public theorem same {π' : Prism s b'} {r' : Row b'} {w'} (v' : π'.Valid)
    (hr' : r'.Valid s w') {e : InBook b b'} (h : Cold.Like π r m e π' r') (i) :
    Cold.Same s (π.brew r) (π'.brew r') m e d i :=
  (brew v hr v' hr' (like h) hd (m := m) (fun _ ha => ha) i).same

include act

public theorem reversal (i) : Cold.Reversal s (π.brew r) (π.brew r.rev) d m i := by
  apply Move.Echo.reversal
  exact brew v hr v (act.reverse hr) (compatible (fun _ => rfl) (fun _ => rfl)
    rfl (plain_act _).symm (fun _ => rfl)) hd solo_here i

public theorem mirror (i) : Mirror s (π.brew r) (π.brew r.conjugate) d d m i := by
  apply Move.Echo.mirror (F := .refl _)
  exact brew v hr v (act.conjugate hr) (compatible (fun _ => rfl) (fun _ => rfl)
    rfl (plain_act _).symm (fun _ => rfl)) hd solo_here i

public theorem scale (hk : Lifts k.strike) (i) :
    Proportional s (π.brew r) (π.brew (k.act r)) d m i (k.prod d m) := by
  refine Move.Echo.proportional (F := .refl _) ?_ rfl
  exact brew v hr v (act.scale hr k hk) (compatible (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl)) hd solo_here i

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Nature
