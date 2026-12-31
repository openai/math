module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportSemi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthTilesPaths
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Station
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Match

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Short
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.FlatRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.PDO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierOffsetAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Weighted
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Symbol operations for Riccati tiles

A fixed set of conventions on symbol bounds; manipulations with Sobolev data;
interface with genuinely rapid sequences and Gabor analysis; soundness of the codec.

Roadmap:

* Processing medium. Symbol calculus at our scales, on raw (not necessarily rapid)
  coefficient arrays (`TVec`). `Charge` (and `Live`), `Ready` arrays for all fixed Sobolev
  levels, `Fuzzy` agreement. In particular, take Riccati symbols in the `Wave.Semi.Graphs`
  convention of `Wave.Transport.Semi`.
* Realize PDOs on pages (rapid sequences, `Four`), `Mode`. This uses normalization
  (elliptic weights to take a field at level r to a page at level 0) and row clipping.
  Then transfer the symbol calculus and Gabor localization to all fixed power accuracy.
* The `Studio` sign transforms, operating on pairs of pages; together with Gabor
  to/from tiles these make a `Radio` in the Station sense. The two sign transforms
  are inverse modulo negligible.
* Check spatial localization in terms of two physical cutoffs (`gates`), using flatness
  over separated tiles.

Result `Prepared.sound`; additionally, `split_near` and `recover` permit identifying the
raw signs with the rapid ones and the synthesized tiles in the propagation proof.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

set_option autoImplicit false
open scoped Accelerate FastAdditive Wave.FastMat

open scoped Matrix.Norms.Elementwise
open StableAttractors StableAttractors.Torus StableAttractors.PDO StableAttractors.Wave.Semi Filter Topology

open scoped StableAttractors.Dominance StableAttractors.Price

variable {k : Scale} {ι : Type} [Fintype ι]
local notation "K[" x "]" => (k.val ^ (x : ℝ))
local notation "D" => (FourS ι k.val)
local notation "M" => (mesh k.val)

@[expose] public section

/-- Extra accuracy to request in the coefficient perturbation. -/
def guardCost (n : ℕ) := 1000000000 * (n+1 : ℝ)

abbrev Mtrx (ι : Type) := Matrix ι ι ℂ
abbrev SymbM (ι : Type) := Phase → Mtrx ι
abbrev TVec (ι : Type) := ι → Torus.D 3

abbrev act (a : SymbM ι) (x : TVec ι) : TVec ι := opM (1/2) a x
abbrev joinW (a b : SymbM ι) : SymbM ι := compM (1/2) a b

scoped infixr:70 " ⋆w " => joinW

abbrev raiseM [DecidableEq ι] (R j : ℝ) : SymbM ι := Wave.HF.weightM ι R j

variable {m n c d : ℝ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Charge -/

/-- Default tile symbol bound. Order m, costing c powers.
Derivatives cost k^1800 spatially, k^1800/λ in frequency.
Through every fixed order. -/
def Charge (k : Scale) (m c : ℝ) (a : ℋ (Phase → E)) :=
  (plan k).Strong (k.val ^ (1800:ℝ)) ⊤ m (k.val ^ c) a

lemma plan_dom {x y : ℋ ℝ} (h : k.g.Dom x y) : (plan k).g.Dom x y := h

namespace Charge

section
variable {a b : ℋ (Phase → E)}

lemma of_strong {distCost s : ℋ ℝ} (h : (plan k).Strong distCost ⊤ m s a)
    (hd : k.g.Dom distCost K[1800]) (hs : k.g.Dom s K[c]) : Charge k m c a :=
  (h.cost hd).amp hs

lemma of_semi {a : ℋ (ℝ → Phase → E)} {s : ℋ ℝ} (h : Strong k m s a)
    (t : ℋ ℝ) (hs : k.g.Dom s K[c]) : Charge k m c (a t) :=
  of_strong (h.eval t (Ev.all trivial)) (by unfold cost; dominance only) hs

lemma strong (h : Charge k m c a) : (plan k).Strong K[1800] ⊤ m K[c] a := h

lemma sy (h : Charge k m c a) : (plan k).S m K[c] a := h.strong.sy

lemma mono (h : Charge k m c a) (mn : m ≤ n) (cd : c ≤ d) :
    Charge k n d a :=
  h.strong.mono mn (plan_dom (by dominance only [cd]))

lemma shift (h : Charge k m c a) (mn : m ≤ n) (le : c+10000000*(m-n) ≤ d) :
    Charge k n d a := by
  refine (h.strong.shift mn).amp (plan_dom ?_)
  change k.g.Dom (K[c] * K[10000000] ^ (m-n)) K[d]
  dominance only [le]

lemma crude (h : Charge k m c a) : ∃ l, (plan k).S l 1 a := by
  have a := h.shift (n := m+|c|) (d := 0) (by price) (by price)
  exact ⟨_, by simpa only [Real.rpow_zero] using! a.sy⟩

lemma congr (h : Charge k m c a) (g : Ev (a = b)) : Charge k m c b :=
  h.strong.congr g

lemma add (h : Charge k m c a) (g : Charge k m c b) : Charge k m c (a+b) :=
  h.strong.add g.strong

lemma sub (h : Charge k m c a) (g : Charge k m c b) : Charge k m c (a-b) :=
  h.strong.sub g.strong

lemma map (h : Charge k m c a) (L : E →L[ℝ] F) : Charge k m c (fun z => L (a z)) :=
  h.strong.map L

lemma dx (h : Charge k m c a) (i : Fin 3) : Charge k m (c+1800) (dx i a) :=
  (h.strong.dx i le_top).amp (plan_dom (by dominance only))

lemma const (v : E) : Charge k 0 0 (fun _ => v) :=
  (Plan.Strong.const v).amp (plan_dom (by dominance only))

lemma one [One E] : Charge (E := E) k 0 0 1 := const _

lemma smul {u : ℋ (Phase → ℝ)} (h : Charge k n d u) (g : Charge k m c a) :
    Charge k (n+m) (d+c) (fun z => u z • a z) :=
  (h.strong.smul g.strong).amp (plan_dom (by dominance only))

lemma bd (h : Charge k 0 c a) (z : ℋ Phase) : k.Bd c (a z) := by
  apply Scale.Bd.of_dom
  simpa only [Real.rpow_zero, mul_one] using! h.sy.val z

end

variable {a b : ℋ (SymbM ι)}

lemma star (h : Charge k m c a) : Charge k m c (star a) :=
  h.strong.conjTranspose

lemma join (h : Charge k m c a) (g : Charge k n d b) :
    Charge k (m+n) (c+d) (a ⋆w b) :=
  (h.strong.compM g.strong _).amp (plan_dom (by dominance only))

lemma rem₁ (h : Charge k m c a) (g : Charge k n d b) :
    Charge k (m+n-1) (c+d+3600) ((a ⋆w b) - a*b) :=
  (h.strong.compSub g.strong _ le_top).amp (plan_dom (by dominance only))

variable {z : ℋ Phase}

lemma flat_left (h : Charge k m c a) (g : Charge k n d b)
    (e : (plan k).Flat a z) : (plan k).Flat (a ⋆w b) z := by
  obtain ⟨_, h⟩ := h.crude
  obtain ⟨_, g⟩ := g.crude
  exact h.compM_flat_left g _ e

lemma flat_right (h : Charge k m c a) (g : Charge k n d b)
    (e : (plan k).Flat b z) : (plan k).Flat (a ⋆w b) z := by
  obtain ⟨_, h⟩ := h.crude
  obtain ⟨_, g⟩ := g.crude
  exact h.compM_flat_right g _ e

lemma raise [DecidableEq ι] (j : ℝ) :
    Charge k j 0 (raiseM (ι := ι) (base k.val) j) :=
  of_strong ((plan k).strong_weightM _ _) (by dominance only) (by dominance only)

end Charge

/-- Symbol rapidly decreasing everywhere. -/
def Silent (k : Scale) (a : ℋ (Phase → E)) :=
  ∀ m : ℝ, (plan k).S m 1 a

lemma Silent.of_semi {a : ℋ (ℝ → Phase → E)} (h : ∀ m, Strong k m 1 a)
    (t : ℋ ℝ) : Silent k (a t) :=
  fun m => ((h m).eval t (Ev.all trivial)).sy

lemma Charge.silent {a : ℋ (Phase → E)} (h : Charge k m c a)
    (e : ∀ z : ℋ Phase, (plan k).Flat a z) :
    Silent k a := (Plan.flat_all_iff h.sy.per).mp e

lemma Silent.small {a : ℋ (Phase → E)} (h : Silent k a) (m c : ℝ) :
    (plan k).S m K[c] a := by
  refine ((h (m-|c|)).shift (by price)).amp (plan_dom ?_)
  change k.g.Dom (1 * K[10000000] ^ (m-|c|-m)) _
  dominance only

end

/-! ## Time-dependent criterion -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open TopologicalSpace
def timer (k : Scale) (U : ℋ (Opens ℝ)) : Clock where
  dom := U
  isOpen := Ev.all U.isOpen
  scale := k.val ^ (1800:ℝ)

/-- Time-dependent version (time derivatives cost k^1800 too). -/
abbrev Live (k : Scale) (U : ℋ (Opens ℝ)) (m c : ℝ) (a : ℋ (ℝ → Phase → E)) :=
  (plan k).TStrong (timer k U) (k.val ^ (1800:ℝ)) ⊤ ⊤ m (k.val ^ c) a

variable {U : ℋ (Opens ℝ)} {a : ℋ (ℝ → Phase → E)}

lemma Live.charge (h : Live k U m c a) (t : ℋ ℝ) (ht : Ev (t ∈ U)) :
    Charge k m c (a t) := h.eval t ht

lemma Live.of_sym
    (hper : Ev (∀ t ∈ U, ∀ ξ, Per fun x => a t (x, ξ)))
    (h : ∀ t : ℋ ℝ, Ev (t ∈ U) → ∀ z : ℋ Phase,
      k.g.Sym ⊤ (Function.uncurry a) (t, z) (fineCap K[1800] ((plan k).L z.2)) K[c]) :
    Live k U 0 c a := by
  refine Plan.tStrong_of_sym hper ?_ ?_
  · intro ξ i
    apply plan_dom
    have le : Ev (K[10000000] ≤ (plan k).L ξ) := Ev.all ((plan k).R_le_L ξ)
    cases i
    · change k.g.Dom K[1800] ((plan k).L ξ ^ (0.01:ℝ))
      dominance only [le]
    · change k.g.Dom (K[1800] / (plan k).L ξ) ((plan k).L ξ ^ (-0.99:ℝ))
      dominance only [le]
  intro t ht z
  simpa only [timer, Real.rpow_zero, mul_one] using! h t ht z

end

/-! ## Level controls -/

/-- All fixed degrees of regularity. -/
def Ready (u : ℋ (TVec ι)) := ∀ l, Ev ((LTwo ι).Has l u)

variable {a b : ℋ (SymbM ι)} {u v : ℋ (TVec ι)} {l r : ℝ}

namespace Ready

lemma deck (h : Ready u) (k : Scale) (l) : Ev ((FourS ι k.val).Has l u) :=
  (h l).mono fun hu => (four_port (ι := ι) k.val).has.symm ▸ hu

lemma of_deck (h : ∀ l, Ev ((D).Has l u)) : Ready u :=
  fun l => (h l).mono fun hu => (four_port (ι := ι) k.val).has ▸ hu

lemma page (x : ℋ (Four ι k.val)) : Ready x.raw :=
  of_deck fun _ => Ev.all (x.has _)

lemma add (h : Ready u) (g : Ready v) : Ready (u+v) :=
  fun l => ((h l).and (g l)).mono fun p => p.1.add p.2

lemma sub (h : Ready u) (g : Ready v) : Ready (u-v) :=
  fun l => ((h l).and (g l)).mono fun p => p.1.sub p.2

end Ready

lemma Silent.act_negl (h : Silent k a) (hu : k.ModtH D l u) (r) :
    k.NeglH D r (act a u) := by
  have op : k.NeglOp D l D r (act a) := by
    intro c
    simpa only [sub_sub_cancel] using! (h.small (l-r) c).opM_bound (1/2) l
  exact op.apply hu

namespace Charge

lemma op (h : Charge k m c a) (le : r+m ≤ l) :
    k.g.Op D l D r (act a) K[c] := by
  have g : k.g.Op D l D (l-m) (act a) K[c] := h.sy.opM_bound _ _
  exact g.lower le_rfl (by price only [le])

lemma apply_bd (h : Charge k m c a) (hu : k.BdH D l d u) (le : r+m ≤ l) :
    k.BdH D r (c+d) (act a u) :=
  (h.op le).control_pow hu

lemma ready (h : Charge k m c a) (hu : Ready u) : Ready (act a u) :=
  Ready.of_deck (fun _ => (h.op le_rfl).has (hu.deck k _))

lemma act_join (h : Charge k m c a) (g : Charge k n d b) (hu : Ready u) :
    Ev (act (a ⋆w b) u = act a (act b u)) :=
  h.sy.opM_compM g.sy _ (hu.deck k 0)

lemma add_act (h : Charge k m c a) (g : Charge k n d b) (hu : Ready u) :
    Ev (act (a+b) u = act a u + act b u) :=
  h.sy.opM_add_left g.sy _ (hu.deck k 0)

lemma sub_act (h : Charge k m c a) (g : Charge k n d b) (hu : Ready u) :
    Ev (act (a-b) u = act a u - act b u) :=
  h.sy.opM_sub_left g.sy _ (hu.deck k 0)

end Charge

/-! ## Normalization -/

section
omit [Fintype ι]

abbrev lift (v j : ℝ) (x : TVec ι) := liftR (base v) j x

lemma lift_add (v j) (x y : TVec ι) : lift v j (x+y) = lift v j x + lift v j y :=
  funext fun _ => funext fun _ => smul_add ..

lemma lift_sub (v j) (x y : TVec ι) : lift v j (x-y) = lift v j x - lift v j y :=
  funext fun _ => funext fun _ => smul_sub ..

lemma lift_neg (v j) (x : TVec ι) : lift v j (lift v (-j) x) = x := by
  rw [lift, lift, ← liftR_add, add_neg_cancel, liftR_zero]

lemma neg_lift (v j) (x : TVec ι) : lift v (-j) (lift v j x) = x := by
  rw [lift, lift, ← liftR_add, neg_add_cancel, liftR_zero]

end

lemma Ready.lift (hu : Ready u) (k : Scale) (j) : Ready (lift k.val j u) :=
  of_deck (k := k) fun l => (hu.deck k (l+j)).mono fun h => has_liftR_iff.mpr h

lemma lift_bd (j) :
    k.BdH D l c (lift k.val j u) ↔ k.BdH D (l+j) c u := by
  constructor
  · intro h
    exact ⟨h.has.mono (fun h => has_liftR_iff.mp h), h.control.dom.congr
      (Ev.all (norm_liftR ..))⟩
  intro h
  exact ⟨h.has.mono (fun h => has_liftR_iff.mpr h), h.control.dom.congr
    (Ev.all (norm_liftR ..).symm)⟩

lemma lift_modt (j) :
    k.ModtH D l (lift k.val j u) ↔ k.ModtH D (l+j) u :=
  exists_congr fun _ => lift_bd j

lemma lift_negl (j) :
    k.NeglH D l (lift k.val j u) ↔ k.NeglH D (l+j) u :=
  forall_congr' fun _ => lift_bd j

section
variable [DecidableEq ι]

lemma one_act (x : TVec ι) : act 1 x = x := opM_one ..

lemma raise_act [Cur] (k : Scale) (j) :
    act (raiseM (base k.val) j) = (lift k.val j : TVec ι → TVec ι) :=
  Wave.HF.opM_weightM _ (Real.one_le_rpow k.one_lt.le (by norm_num)) _

def wrap (v l r : ℝ) (a : SymbM ι) :=
  raiseM (base v) l ⋆w a ⋆w raiseM (base v) (-r)

namespace Charge

lemma wrap (h : Charge k m c a) (l r) :
    Charge k (m+l-r) c (wrap k.val l r a) :=
  ((raise l).join (h.join (raise (-r)))).mono (by price) (by price)

lemma shiftM (h : Charge k m c a) (j) :
    Charge k m c (Wave.HF.shiftM (base k.val) j a) :=
  (h.wrap j j).mono (by price) le_rfl

lemma wrap_act (h : Charge k m c a) (l r) (hu : Ready u) :
    Ev (act (Tiles.wrap k.val l r a) u =
      lift k.val l (act a (lift k.val (-r) u))) := by
  evt [(raise l).act_join (h.join (raise (-r))) hu,
      h.act_join (raise (-r)) hu] with g f
  rw [Tiles.wrap, g, f, raise_act, raise_act]

lemma shift_act (h : Charge k m c a) (j) (hu : Ready u) :
    Ev (act (Wave.HF.shiftM (base k.val) j a) (lift k.val j u) =
      lift k.val j (act a u)) := by
  have g := h.wrap_act j j (hu.lift k j)
  simp only [neg_lift] at g
  exact g

lemma wrap_flat (h : Charge k m c a) (l r) {z : ℋ Phase}
    (e : (plan k).Flat a z) : (plan k).Flat (Tiles.wrap k.val l r a) z :=
  (raise _).flat_right (h.join (raise _)) (h.flat_left (raise _) e)

end Charge
end

/-! ## Mesh compatibility and leakage -/

lemma match_plan : Grid.Matches k (mesh k.val) (plan k) where
  gauge := rfl
  growth := ⟨10000000, by norm_num, k.pow_mag _⟩
  fine i := by
    change k.g.Dom _ (K[10000000] ^ (0.01:ℝ))
    dominance only [res_bd (k := k) i]

lemma packOp :
    k.g.Op (LTwo ι) 0 (TTwo ι M) 0 (M).packV K[0] :=
  Gauge.Op.of_ev (Ev.all (M).packV_op_zero) (by dominance only)

lemma unpackOp :
    k.g.Op (TTwo ι M) 0 (LTwo ι) 0 (M).unpackV K[0] :=
  Gauge.Op.of_ev (Ev.all (M).unpackV_op_zero) (by dominance only)

lemma maskOp (A : ℋ (Set (Index k.val))) :
    k.g.Op (TTwo ι M) 0 (TTwo ι M) 0 ((M).maskV A) K[0] :=
  Gauge.Op.of_ev (Ev.all ((M).maskV_op 0 A)) (by dominance only)

/-- Flat over these tiles (including the box guard). -/
abbrev Dark (k : Scale) (A : ℋ (Set (Index k.val))) (a : ℋ (SymbM ι)) :=
  Grid.Quiet (mesh k.val) (plan k) a A

variable {A : ℋ (Set (Index k.val))}

lemma Charge.dark_left (h : Charge k m c a) (g : Charge k n d b)
    (e : Dark k A a) : Dark k A (a ⋆w b) :=
  fun i hi x hx => h.flat_left g (e i hi x hx)

lemma Charge.dark_right (h : Charge k m c a) (g : Charge k n d b)
    (e : Dark k A b) : Dark k A (a ⋆w b) :=
  fun i hi x hx => h.flat_right g (e i hi x hx)

end

/-! ## Row clipping
Use `cropped_spec` from Rapid for order zero symbol operators. -/

lemma sparse_four (ι : Type) [Fintype ι] :
    ∃ d : ℝ, ∀ v, HScale.Sq (FourS ι v).w (-3) 1 d := by
  obtain ⟨C, -, hc⟩ := bd_of_decay 3 (r := 3) (by norm_num)
  have h : (tor 3).Bd (-3) (fun _ => 1) (C*1) := hc _ (fun _ => by norm_num)
  have h' (R) : (torR 3 R).Bd (-3) (fun _ => 1) C := by
    simpa only [mul_one, max_eq_right (by norm_num : (-3:ℝ) ≤ 0), Real.rpow_zero, one_mul]
      using bd_to_torR h R
  exact ⟨_, fun v => (HScale.bd_pi_finite (fun _ : ι => h' (base v))).toSq⟩

/-- Symbol action with row clip (to enforce genuine rapid preservation
without simultaneous all-level bounds). -/
def clipped (v : ℝ) (a : SymbM ι) :
    Four ι v →ₗ[ℝ] Four ι v :=
  cropped _ (act a)

/-! ## Between unwrapped symbols and rapid-data operators

We work with operators realizing a PDO (`Mode`), composing them rather than always
comparing against a canonical choice. This permits both the clipped realization and
an exact one for the simple spatial multipliers.
-/

section
variable {m c d l r : ℝ} {a b : ℋ (SymbM ι)}
variable {f g : ℋ (Four ι k.val →ₗ[ℝ] Four ι k.val)} {x : ℋ (Four ι k.val)}

/-- f carries pages according to symbol a on fields (input pages
normalized to level r, output pages normalized to level l). -/
structure Mode (k : Scale) (l r c : ℝ) (a : ℋ (SymbM ι))
    (f : ℋ (Four ι k.val →ₗ[ℝ] Four ι k.val)) : Prop where
  fee : Fee k c f
  sym : Charge k (r-l) c a
  near {x : ℋ (Four ι k.val)} (hx : k.Modt x) :
    Fuzzy k (FourS ι k.val) 0 (f x).raw
      (lift k.val l (act a (lift k.val (-r) x.raw)))

set_option backward.isDefEq.respectTransparency.types false in
private lemma Charge.clipped_aux (h : Charge k 0 c a) :
    Fee k c (clipped k.val a) ∧ (∀ x : ℋ (Four ι k.val), k.Modt x →
      Fuzzy k D 0 (act a x.raw) (clipped k.val a x).raw) := by
  obtain ⟨d, hd⟩ := sparse_four ι
  have op m : k.g.Op D m D m (act a) K[c] := h.op (by price)
  exact cropped_spec op (Ev.all (fun i =>
    le_trans (by unfold base; price +logs only [k.one_lt]) (le_wtR _ i.2))) (Ev.all (hd _))

namespace Mode

lemma mono (h : Mode k l r c a f) (le : c ≤ d) : Mode k l r d a f :=
  ⟨h.fee.mono le, h.sym.mono le_rfl le, h.near⟩

lemma sub (h : Mode k l r c a f) (g' : Mode k l r c b g) :
    Mode k l r c (a-b) (f-g) where
  fee := h.fee.sub g'.fee
  sym := h.sym.sub g'.sym
  near {x} hx := by
    refine ((h.near hx).sub (g'.near hx)).trans (Fuzzy.of_ev ?_)
    evt [h.sym.sub_act g'.sym ((Ready.page x).lift k (-r))] with e
    rw [e, lift_sub]

lemma negl (h : Mode k l r c a f) (s : Silent k a) (hx : k.Modt x) :
    k.Negl (f x) := by
  apply (Port.raw_negl (Port.refl D)).mpr
  refine (h.near hx).negl ((lift_negl _).mpr (s.act_negl (l := r) ?_ _))
  rw [lift_modt, add_neg_cancel]
  exact (Port.raw_modt (Port.refl D)).mp hx

variable [DecidableEq ι]

lemma id (l) : Mode (ι := ι) k l l 0 1 LinearMap.id where
  fee := Fee.identity
  sym := by rw [sub_self]; exact .one
  near hx := Fuzzy.of_ev (Ev.all (by intro; rw [one_act, lift_neg]; rfl))

lemma identity (h : Mode k l l c a f) (hc : 0 ≤ c) (s : Silent k (a-1))
    (hx : k.Modt x) : Blur k (f x) x :=
  (h.sub ((id _).mono hc)).negl s hx

lemma charge (h : Mode k l r c a f) :
    Charge k 0 c (wrap k.val l r a) :=
  (h.sym.wrap l r).mono (by price) le_rfl

lemma wrapped (h : Mode k l r c a f) (hx : k.Modt x) :
    Fuzzy k D 0 (act (wrap k.val l r a) x.raw) (f x).raw :=
  (Fuzzy.of_ev (h.sym.wrap_act l r (Ready.page x))).trans (h.near hx).symm

lemma comp (h : Mode k l m c a f) (g' : Mode k m r d b g) :
    Mode k l r (c+d) (a ⋆w b) (f.comp g) where
  fee := h.fee.comp g'.fee
  sym := (h.sym.join g'.sym).mono (by price) le_rfl
  near {x} hx := by
    have op := h.charge.op (by norm_num : (0:ℝ)+0 ≤ 0)
    refine (h.wrapped (g'.fee.modt hx)).symm.trans
      (((g'.near hx).map (Ev.all ((g x).has _)) op).trans (Fuzzy.of_ev ?_))
    have u := (Ready.page x).lift k (-r)
    evt [h.sym.act_join g'.sym u,
        h.sym.wrap_act l m ((g'.sym.ready u).lift k m)] with i e
    rw [i, e, neg_lift]

lemma clip (h : Charge k (r-l) c a) :
    Mode k l r c a (clipped k.val (wrap k.val l r a)) := by
  have hw := ((h.wrap l r).mono (n := 0) (by price) le_rfl).clipped_aux
  refine ⟨hw.1, h, fun {x} hx => (hw.2 x hx).symm.trans ?_⟩
  exact Fuzzy.of_ev (h.wrap_act _ _ (Ready.page x))

lemma exact_mode (h : Charge k (r-l) c a)
    (e : ∀ x : ℋ (Four ι k.val), Ev ((f x).raw =
      lift k.val l (act a (lift k.val (-r) x.raw)))) :
    Mode k l r c a f where
  sym := h
  near _ := Fuzzy.of_ev (e _)
  fee := by
    apply Fee.of_op (fun _ => ((h.wrap l r).mono (n := 0) (by price) le_rfl).op (by price))
    intro x
    evt [e x, h.wrap_act l r (Ready.page x)] with u v
    exact u.trans v.symm

end Mode

variable {A : ℋ (Set (Index k.val))}
section
variable [DecidableEq ι] {y : ℋ (Tape ι k.val)}

lemma Mode.dark (h : Mode k l r c a f) (e : Dark k A a) :
    Dark k A (wrap k.val l r a) :=
  fun i hi x hx => h.sym.wrap_flat _ _ (e i hi x hx)

/-- No significant leakage into dark tiles. -/
lemma Mode.record (h : Mode k l r c a f) (e : Dark k A a) (hx : k.Modt x) :
    k.Negl (select A (record (f x))) := by
  apply (Port.raw_negl (tape_port _)).mpr
  simp only [select_raw, record_raw]
  have fuzz := Port.fuzzy (four_port _) (h.wrapped hx).symm
  apply (fuzz.map (Ev.all ((four_port _).rapid (f x) _)) ((maskOp A).comp_pow packOp)).negl
  exact (match_plan.quiet_pack h.charge.sy (h.dark e) (1/2) 0 0).apply
    ((Port.raw_modt (four_port _)).mp hx)

/-- Nor from dark tiles. -/
lemma Mode.play (h : Mode k l r c a f) (e : Dark k A a) (hy : k.Modt y)
    (only : Ev (select A y = y)) :
    k.Negl (f (play y)) := by
  apply (Port.raw_negl (four_port _)).mpr
  apply (Port.fuzzy (four_port _) (h.wrapped (play_fee.modt hy))).symm.negl
  apply negl_congr ((match_plan.quiet_unpack h.charge.sy (h.dark e) (1/2) 0 0).apply
    ((Port.raw_modt (tape_port _)).mp hy))
  evt [only]
  rw [Function.comp_apply, Function.comp_apply, ← select_raw, only, play_raw]

end
end

open StableAttractors.Fourth.Ultra

/-! ## Gate symbols

The exact operator:
`swatch` = spatial multiplier, `dye` = corresponding operator on pages,
`hue` = symbol of the multiplier. For the cutoffs this symbol has the
required bounds and spatial localization (separated tiles are dark).
-/

section
open StableAttractors.Slab

lemma event_fits (t : ℋ ℝ) (z : ℋ Phase) :
    k.g.Fits ⊤ (fun x : Node => Ray.event x.1 x.2) (t, z)
      (fineCap K[1800] ((plan k).L z.2)) (fun _ => K[10]) := by
  have a := compressed (x := (t, z)) (g := k.g) (d := K[1800])
    (((plan k).L_pos z.2).mono fun h => h.ne') (by dominance only)
  let L := (X.consEquiv 3).toLinearIsometry.toContinuousLinearMap
  exact ((a.fst.prodMk a.snd.fst).clm L).fits (by intro; dominance only)

variable {F : ℋ (St ℝ)}

lemma charge_rise (h : Fourth.Ultra.Quiet k δ F) (t : ℋ ℝ) (d : ℝ) :
    Charge k 0 0 (fun z => rise (gate k.val t F) d z.1) := by
  have a : Live k ⊤ 0 0 (fun t z => rise (gate k.val t F) d z.1) := by
    refine Live.of_sym (Ev.all (fun t _ _ => (rise (gate k.val t F) d).per)) ?_
    intro t _ z
    simp only [rise_at, gate_at, Real.rpow_zero]
    have g := (Gauge.Sym.const (show k.g.Dom K[5] K[5] from .refl)).mul
      (quiet_sym h (Ray.event t z))
    have s : k.g.Drift ⊤ (fun y => K[5] * F y) (Ray.event t z)
        (fun _ => K[10]) 1 :=
      g.drift.reprice (fun _ => by dominance only) (fun _ => by dominance only)
    exact (event_fits t z).postSym (s.sub (.const d)).smoothTransition
  exact a.charge t (Ev.all trivial)

lemma charge_fall (h : Fourth.Ultra.Quiet k δ F) (t : ℋ ℝ) :
    Charge k 0 0 (fun z => fall (gate k.val t F) z.1) :=
  (Charge.const 1).sub (charge_rise h t 1)

def swatch (w : Sp ℝ) : Sp (ι → ℂ) →ₗ[ℝ] Sp (ι → ℂ) :=
  (pick false).comp ((paint w).comp (LinearMap.inl ..))

lemma swatch_at (w) (u : Sp (ι → ℂ)) (x) :
    swatch w u x = w x • u x :=
  congrArg Prod.fst (at_paint w (u, 0) x)

lemma pick_paint (w) (p : Datum ι) (e) : pick e (paint w p) = swatch w (pick e p) := by
  refine SM.ext (fun x => ?_)
  rw [swatch_at]
  cases e
  · exact congrArg Prod.fst (at_paint ..)
  exact congrArg Prod.snd (at_paint ..)

def dye (v l : ℝ) (w : Sp ℝ) :
    Four ι v →ₗ[ℝ] Four ι v :=
  mirror (sender v l) (swatch w)

lemma dye_sender (v l w) (u : Sp (ι → ℂ)) :
    dye v l w (sender v l u) = sender v l (swatch w u) := by
  exact (mirror_apply ..).symm

lemma part_tint (v n w) (x : Pair ι v) (e) :
    Rapid.part e (tint v n w x) = dye v (level n e) w (Rapid.part e x) := by
  obtain ⟨p, rfl⟩ := (view v n).surjective x
  rw [← view_paint, part_cast, part_cast, dye_sender, pick_paint]

variable [DecidableEq ι]

def hue (w : Sp ℝ) : SymbM ι := fun z => w z.1 • 1

lemma charge_hue {w : ℋ (Sp ℝ)} (h : Charge k 0 0 (fun z => w z.1)) :
    Charge k 0 0 (hue (ι := ι) w) :=
  (Charge.smul h .one).mono (by norm_num) (by norm_num)

lemma hue_act (w : Sp ℝ) (u : Sp (ι → ℂ)) :
    act (hue w) (fun i => fc (fun x => u x i)) =
      fun i => fc (fun x => swatch w u x i) := by
  have hw : Test (fun x => (w x : ℂ)) :=
    ⟨fun x j => congrArg _ (w.per x j), Complex.ofRealCLM.contDiff.comp w.smooth⟩
  rw [act]
  rw [show hue w = fun z => (fun x => w x • (1 : Mtrx ι)) z.1 from rfl,
    opM_space _ (fun x => w x • (1 : Mtrx ι))]
  funext i
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have hu : Test (fun x => u x i) := ⟨fun x j => congrFun (u.per x j) i,
      contDiff_pi.mp u.smooth i⟩
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, swatch_at, Pi.smul_apply,
      Complex.real_smul, mul_one]
    exact (fc_mul_test hw.integrable hu).symm
  intro j _ h
  simp only [Matrix.smul_apply, Matrix.one_apply_ne h.symm, smul_zero, fc_zero, zero_mulD]

lemma dye_act (v l) (w : Sp ℝ) (x : Four ι v) :
    (dye v l w x).raw = lift v l (act (hue w) (lift v (-l) x.raw)) := by
  obtain ⟨u, rfl⟩ := (sender v l).surjective x
  rw [dye_sender, sender_raw, sender_raw, neg_lift, hue_act]

lemma dye_mode {w : ℋ (Sp ℝ)} (h : Charge k 0 0 (fun z => w z.1)) (l) :
    Mode k l l 0 (hue (ι := ι) w) (dye k.val l w) :=
  Mode.exact_mode (by rw [sub_self]; exact charge_hue h)
    (fun _ => Ev.all (dye_act ..))

private lemma gate_small {v : ℝ} (hv : Large v) {F : St ℝ} (h : Slow v F) (t : ℝ)
    {x y : X 3} (hx : x ∈ (mesh v).box y 2) :
    |gate v t F x - gate v t F y| < 1 := by
  rw [gate_at, gate_at, ← mul_sub]
  have g := h (X.cons t x) (X.cons t y)
  rw [← X.cons_sub, X.norm_cons, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at g
  price +logs only [g, hv.box hx, hv.1]

variable (t : ℋ ℝ)

lemma dark_hue {w : ℋ (Sp ℝ)} (h : Fourth.Ultra.Quiet k δ F)
    {A : ℋ (Set (Index k.val))}
    (e : Ev (∀ i ∈ A, ∀ x, |gate k.val t F x - gate k.val t F ((mesh k.val).center i.1)| < 1 →
      w x = 0)) :
    Dark k A (hue (ι := ι) w) := by
  intro i hi x hx
  apply Plan.Flat.of_zero
  evt [e, hi, hx, large k, quiet_slow h] with e hi hx hv hs
  have hc : Continuous (fun z : Phase => |gate k.val t F z.1 -
      gate k.val t F ((mesh k.val).center i.1)|) :=
    (((gate k.val t F).smooth.continuous.comp continuous_fst).sub continuous_const).abs
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (gate_small hv hs t hx))] with z hz
  rw [hue, e i hi _ hz, zero_smul]; rfl

lemma dark_rise (h : Fourth.Ultra.Quiet k δ F)
    {A : ℋ (Set (Index k.val))}
    (ha : Ev (A ⊆ lowerGate k.val (gate k.val t F))) :
    Dark k A (hue (ι := ι) (rise (gate k.val t F) 4)) := by
  apply dark_hue t h
  evt [ha]
  intro i hi x hx
  have a : gate k.val t F ((mesh k.val).center i.1) ≤ 3 := ha hi
  exact rise_low (by price only [a, hx])

lemma dark_fall (h : Fourth.Ultra.Quiet k δ F) :
    Dark k (lowerGate k.val (gate k.val t F))ᶜ (hue (ι := ι) (fall (gate k.val t F))) := by
  apply dark_hue t h
  refine Ev.all (fun i hi x hx => ?_)
  have a : 3 < gate k.val t F ((mesh k.val).center i.1) := lt_of_not_ge hi
  rw [fall_at, rise_high (by price only [a, hx]), sub_self]

lemma tint_fee {w : ℋ (Sp ℝ)} (h : Charge k 0 0 (fun z => w z.1)) (n) :
    Fee k 0 (tint (ι := ι) k.val n w) := by
  intro l b x hx
  rw [Sized.pi]; simp only [part_tint]
  exact fun e => (dye_mode h _).fee l b _ (Sized.pi.mp hx e)

end

/-! ## Sign maps and radio -/

/-- Riccati graph and inverse symbols. Indexed by the calibration parameters
`v` and `n` of the radio to be built from them. -/
public structure Studio (ι : Type) (_v : ℝ) (_n : ℕ) where
  -- Riccati graphs v=A u
  A : Bool → ℝ → SymbM ι
  -- parametrix of the difference
  T : ℝ → SymbM ι

variable [DecidableEq ι]

/-- Background and diagonalization data. -/
public structure Prepared (k : Scale) (s : ℋ (Setup ι)) (n : ℕ)
    (r : ℋ (Studio ι k.val n)) : Prop where
  level : 2 ≤ n
  mild : Mild k δ s
  graphs : Wave.Semi.Graphs k (eqn s) r.A r.T

namespace Studio

variable {v : ℝ} {n : ℕ} (r : Studio ι v n)

def slope (t : ℝ) (e) :=
  clipped v (wrap v (shiftLevel n) n (r.A e t))

def span (t : ℝ) :=
  clipped v (wrap v n (shiftLevel n) (r.T t))

def jump (t : ℝ) := r.slope t true - r.slope t false

/-- Analysis: normalized pair to signs. -/
public def split (t : ℝ) : Pair ι v →ₗ[ℝ] Pair ι v :=
  Rapid.collect.comp (LinearMap.pi (fun e =>
    Rapid.part true - (r.slope t (!e)).comp (Rapid.part false)))

/-- Synthesis: signs to normalized pair. -/
def combine (t : ℝ) : Pair ι v →ₗ[ℝ] Pair ι v :=
  let u := (r.span t).comp (Rapid.part true - Rapid.part false)
  let w := Rapid.part true + (r.slope t false).comp u
  Rapid.collect.comp (LinearMap.pi (fun e => cond e w u))

/-- Add Gabor analysis/synthesis. -/
public def radio : Radio ι v where
  encode t := (stereo record).comp (r.split t)
  decode t := (r.combine t).comp (stereo play)

variable (t : ℝ)

lemma part_split (x) (e) :
    Rapid.part e (r.split t x) =
      Rapid.part true x - r.slope t (!e) (Rapid.part false x) := rfl

lemma combine_f (x) :
    Rapid.part false (r.combine t x) =
      r.span t (Rapid.part true x - Rapid.part false x) := rfl

lemma combine_t (x) :
    Rapid.part true (r.combine t x) =
      Rapid.part true x + r.slope t false (Rapid.part false (r.combine t x)) := rfl

public lemma encode (x) :
    r.radio.encode t x =
      stereo record (r.split t x) := by rfl

lemma decode (x) :
    r.radio.decode t x =
      r.combine t (stereo play x) := rfl

lemma encode_decode (x) :
    r.radio.decode t (r.radio.encode t x) =
      r.combine t (r.split t x) := by
  rw [encode, decode]
  apply congrArg
  apply Rapid.parts_ext
  intro e
  rw [part_stereo, part_stereo, play_record]

end Studio

public lemma level_true {n : ℕ} (hn : 0 < n) : (level n true : ℝ) = shiftLevel n := by
  rw [level, Nat.cast_sub hn, Nat.cast_one, shiftLevel]

variable {s : ℋ (Setup ι)} {n : ℕ} {r : ℋ (Studio ι k.val n)}

namespace Prepared
variable (h : Prepared k s n r) (t : ℋ ℝ)
include h

public lemma pos : 0 < n := Nat.lt_of_succ_lt h.level

public lemma charge_A (e) : Charge k 1 1 (r.A e t) :=
  Charge.of_semi (h.graphs.strong e) t (by unfold cost; dominance only)

lemma charge_T : Charge k (-1) 1 (r.T t) :=
  Charge.of_semi h.graphs.param t (by unfold cost; dominance only)

lemma slope_mode (e) : Mode k (shiftLevel n) n 1 (r.A e t) (r.slope t e) :=
  Mode.clip ((h.charge_A t e).mono (by unfold shiftLevel; price) le_rfl)

lemma span_mode : Mode k n (shiftLevel n) 1 (r.T t) (r.span t) :=
  Mode.clip ((h.charge_T t).mono (by unfold shiftLevel; price) le_rfl)

public lemma split_fee : Fee k 1 (r.split t) := by
  intro l b x hx
  rw [Sized.pi] at hx ⊢
  intro e
  simp only [Studio.part_split]
  exact ((hx true).mono (by price)).sub ((h.slope_mode t _).fee l b _ (hx false))

lemma combine_fee : Fee k 2 (r.combine t) := by
  intro l b x hx
  rw [Sized.pi] at hx ⊢
  have u : Sized k l (1+b) (Rapid.part false (r.combine t x)) :=
    (h.span_mode t).fee l b _ ((hx true).sub (hx false))
  intro e
  cases e
  · exact u.mono (by price)
  · simp only [Studio.combine_t]
    exact ((hx true).mono (by price)).add (((h.slope_mode t _).fee l _ _ u).mono (by price))

lemma jump_mode : Mode k (shiftLevel n) n 1 (r.A true t - r.A false t) (r.jump t) :=
  (h.slope_mode t true).sub (h.slope_mode t false)

lemma left {u : ℋ (Four ι k.val)} (hu : k.Modt u) :
    Blur k (r.span t (r.jump t u)) u :=
  ((h.span_mode t).comp (h.jump_mode t)).identity (by norm_num)
    (Silent.of_semi h.graphs.left t) hu

lemma right {u : ℋ (Four ι k.val)} (hu : k.Modt u) :
    Blur k (r.jump t (r.span t u)) u :=
  ((h.jump_mode t).comp (h.span_mode t)).identity (by norm_num)
    (Silent.of_semi h.graphs.right t) hu

variable {x : ℋ (Pair ι k.val)} {y : ℋ (Score ι k.val)}

/-- Analysis agrees with the sign reading formula (modulo negligible). -/
public lemma split_near (hx : k.Modt x) (e) :
    Fuzzy k D 0 (Rapid.part e (r.split t x)).raw
      ((Rapid.part true x).raw - lift k.val (shiftLevel n)
        (act (r.A (!e) t) (lift k.val (-(n:ℝ)) (Rapid.part false x).raw))) := by
  simp only [Studio.part_split]
  exact Fuzzy.refl.sub ((h.slope_mode t _).near (modt_part hx false))

/-- The two clipped transforms are inverse modulo negligible. -/
lemma combine_split (hx : k.Modt x) : Blur k (r.combine t (r.split t x)) x := by
  have u : Blur k (Rapid.part false (r.combine t (r.split t x))) (Rapid.part false x) := by
    simp only [Studio.combine_f, Studio.part_split, Bool.not_true, Bool.not_false,
      sub_sub_sub_cancel_left]
    exact h.left t (modt_part hx false)
  refine blur_parts.mpr (fun e => ?_)
  cases e
  · exact u
  · simp only [Studio.combine_t, Studio.part_split, Bool.not_true]
    refine (Blur.add (Blur.of_ev (Ev.all rfl)) ((h.slope_mode t false).fee.close u)).trans
      (Blur.of_ev (Ev.all (sub_add_cancel ..)))

lemma split_combine (hx : k.Modt x) : Blur k (r.split t (r.combine t x)) x := by
  refine blur_parts.mpr ?_
  rintro (_|_)
  · simp only [Studio.part_split, Studio.combine_t, Bool.not_false, ← sub_sub_eq_add_sub,
      Studio.combine_f]
    exact (Blur.sub (Blur.of_ev (Ev.all rfl)) (h.right t ((modt_part hx true).sub
      (modt_part hx false)))).trans (Blur.of_ev (Ev.all (sub_sub_cancel ..)))
  · apply Blur.of_ev
    exact Ev.all (by
      intro
      rw [Studio.part_split, Studio.combine_t, Bool.not_true, add_sub_cancel_right])

/-- Tile synthesis really gives the prescribed signs (modulo negligible). -/
public lemma recover (hy : k.Modt y) :
    Blur k (r.split t (r.radio.decode t y)) (stereo play y) :=
  h.split_combine t (play_fee.stereo.modt hy)

/-! ### Gates

To see that physical cutoffs are compatible with the tile masks:
composition with a cutoff suppresses contributions to/from tiles that are dark
for its symbol, by `Mode.record` and `Mode.play`.
-/

open StableAttractors.Slab

variable {A : ℋ (Set (Index k.val))} {w : ℋ (Sp ℝ)}
variable (hw : Charge k 0 0 (fun z => w z.1))
  (hd : Dark k A (hue (ι := ι) w))

include hw hd

lemma low (hx : k.Modt x) :
    k.Negl (mask A (r.radio.encode t (tint k.val n w x))) := by
  apply negl_parts.mpr
  intro e
  simp only [part_mask, Studio.encode, part_stereo, Studio.part_split, part_tint, map_sub]
  have d := dye_mode (ι := ι) hw n
  exact ((dye_mode hw _).record hd (modt_part hx true)).sub
    (((h.slope_mode t (!e)).comp d).record
      ((h.charge_A t _).dark_right d.sym hd) (modt_part hx false))

lemma high (hy : k.Modt y) (only : Ev (Only A y)) :
    k.Negl (tint k.val n w (r.radio.decode t y)) := by
  have eqp (e) : Ev (select A (Rapid.part e y) = Rapid.part e y) := by
    evt [only]
    rw [← part_mask, only.fixed]
  have eqd : Ev (select A (Rapid.part true y - Rapid.part false y) =
      Rapid.part true y - Rapid.part false y) := by
    evt [eqp true, eqp false] with a b
    rw [map_sub, a, b]
  have md := (modt_part hy true).sub (modt_part hy false)
  apply negl_parts.mpr
  intro e
  cases e
  · have d := dye_mode (ι := ι) hw n
    simp only [part_tint, Studio.decode, Studio.combine_f, part_stereo, ← map_sub]
    exact (d.comp (h.span_mode t)).play (d.sym.dark_left (h.charge_T t) hd) md eqd
  · have d := dye_mode (ι := ι) hw (shiftLevel n)
    have u := (h.slope_mode t false).comp (h.span_mode t)
    simp only [part_tint, level_true h.pos, Studio.decode, Studio.combine_t, Studio.combine_f,
      part_stereo, map_add, ← map_sub]
    exact (d.play hd (modt_part hy true) (eqp true)).add
      ((d.comp u).play (d.sym.dark_left u.sym hd) md eqd)

omit hw hd

lemma gates {F : ℋ (St ℝ)} (hq : Fourth.Ultra.Quiet k δ F) :
    GateSound k n r.radio t F where
  fee d := (tint_fee (charge_rise hq t d) n).mono zero_le_one
  low _ ha _ := h.low t (charge_rise hq t 4) (dark_rise t hq ha)
  high _ := h.high t (charge_fall hq t) (dark_fall t hq)

/-- The sign radio has the required norm and spatial localization properties. -/
public theorem sound : Sound k n s r.radio where
  encode t := (record_fee.stereo.comp (h.split_fee t)).mono (by norm_num)
  decode t := ((h.combine_fee t).comp play_fee.stereo).mono (by norm_num)
  full t x hx := by
    simp only [Studio.encode_decode]
    exact (h.combine_split t hx).symm
  south t := h.gates t h.mild.inlet
  north t := h.gates t h.mild.outlet

end Prepared

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
