module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave.SymbolAPI
import Mathlib.LinearAlgebra.Trace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
Proofs of LiftAPI, KineticAPI.

See [CV] and [ADS] as referenced in SymbolAPI.
We use the Maxwell / Dirac decomposition in the identity coframe,
and for the null characteristic a further decomposition, with
explicit TT projectors and constraint lifts.

We proceed from explicit polynomial identities about TT polarization
and the flat symbol. We show the spatial splitting, and show how to
invert the symbol and test its kernel in the singular case. Then we
deduce the results for general coframes by pullback. Finally we prove
the important current formula on the kernel from pairing identities.

See `provideLift` and `provideKinetic` at the end for assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave

set_option autoImplicit false
noncomputable section
open scoped FastInstances FastInstances.Normed
section
open scoped Extensions.Matrix PolyFamily
open FormCalc

namespace Polaris
open scoped VRing

/-! ## Orthogonal projector onto TT -/

variable (n : V 3)

lemma selfAdj (v w : Pol) :
    dotPol (tt n v) w = dotPol v (tt n w) := by vring_mod [n]

def transp (v : Pol) : Pol := fun i j => v j i

/-- Rotate second slot -/
def R (v : Pol) : Pol := fun i => cross n (v i)

lemma R_tt (v : Pol) : R n (tt n v) = tt n (R n v) := by vring_mod [n]

section
variable {n} (hn : dot n n = 1)
include hn

public lemma projected (v : Pol) : IsTT n (tt n v) where
  transverse := by vring_mod [hn]
  symm :=
    have h : tt n v = transp (tt n v) := by vring_mod [hn]
    fun i j => congrFun (congrFun h i) j
  trace := by vring_mod [hn]

lemma fixed {v : Pol} (hv : IsTT n v) : tt n v = v := by
  let g : Pol := fun i j => (if i == j then 1 else 0) + n i * n j
  have sym : transp v = v := funext fun i => funext fun j => hv.symm j i
  have h :
      tt n v = v - long3 n (contract3 n v) - long3 (contract3 n v) n +
        (dot n (contract3 n v) / 2) • g := by vring_mod [hn, sym, hv.trace]
  rw [h, hv.transverse]
  show _ = v
  vring

public lemma idem (v : Pol) : tt n (tt n v) = tt n v :=
  fixed hn (projected hn v)

lemma tt_trace :
    ∑ ij, dotPol (polUnit ij) (tt n (polUnit ij)) = 2 := by
  simp only [dotPol_unit, Fintype.sum_prod_type, Fin.sum_univ_succ]
  vring_mod [hn]

lemma trace_tt :
    ∑ ij, dotPol (tt n (polUnit ij)) (tt n (polUnit ij)) = 2 := by
  simp only [selfAdj, idem hn, tt_trace hn]

end

public lemma row_transverse {n} {v} (hv : IsTT n v) (i : Fin 3) : dot n (v i) = 0 := by
  have h : v i = fun j => v j i := funext fun _ => hv.symm i _
  rw [h]; exact congrFun hv.transverse i

lemma R_twice {n} (hn : dot n n = 1) {v} (hv : IsTT n v) : R n (R n v) = -v := by
  funext i
  change cross n (cross n (v i)) = -v i
  have h := row_transverse hv i
  rw [show cross n (cross n (v i)) = dot n (v i) • n - dot n n • v i by vring,
    h, hn, one_smul, zero_smul, zero_sub]

lemma R_proj {n} (hn : dot n n = 1) (v) : IsTT n (R n (tt n v)) := by
  rw [R_tt]
  exact projected hn _

/-! ## Wave lift

Use tensor symmetries to see `skew` acting on the coframe
leaves a frequency-wedge expression. The dual action is
similar, with polarization rotated.
-/

public lemma tailJoin {E : Type} (t : E) (v : Sp3 E) : tail (join t v) = v := by
  funext i; fin_cases i <;> rfl

public lemma joinTail {E : Type} (v : Frm E) : join (v 0) (tail v) = v := by
  funext i; fin_cases i <;> rfl

lemma act_skew (x k v : V 4) :
    (skew x k).act v = mdot k v • x - mdot x v • k := by vring

lemma freq_row (m : Mat 4 4) (t : ℝ) (i) :
    mdot (rayInt t n) (colegs m i) = freq m t n i := by vring

public lemma waveA_pull (m : Mat 4 4) (t : ℝ) (n : V 3) (v : Pol) :
    waveA m t n v = pull₁ m (join 0 (t • inject n v)) := by
  unfold waveA polForm inject
  generalize tt n v = w
  funext i; vring

section
variable (m : Mat 4 4) (t : ℝ)

lemma pol_snd (v : Pol) (i) :
    (polPair m n v i).2 = polForm m n (-R n v) i := by
  unfold polPair polForm
  rw [(plin% (tt _)).map_neg, ← R_tt]
  generalize tt n v = w; vring

variable {n} (hn : dot n n = 1)
include hn

lemma pol_sym (v : Pol) (i j) :
    mdot (polForm m n v i) (colegs m j) = mdot (polForm m n v j) (colegs m i) := by
  have sym : transp (tt n v) = tt n v := funext fun _ => funext fun _ => (projected hn v).symm ..
  unfold polForm; revert sym
  generalize tt n v = w
  intro sym
  change _ = _
  vring_mod [sym]

lemma pol_tr (v : Pol) (i) : mdot (rayInt t n) (polForm m n v i) = 0 := by
  have h : (fun j => dot n (tt n v j)) = 0 := funext fun _ => row_transverse (projected hn v) _
  unfold polForm
  generalize tt n v = w at *
  change _ = _
  vring_mod [h]

lemma dual_wave (v : Pol) (i) :
    (waveA m t n v i).dual = waveA m t n (-R n v) i := by
  have h := pol_tr m 1 hn v i
  rw [waveA, waveA, ← pol_snd]
  change (skew _ _).dual = skew (join 0 (-cross n (tail (polForm m n v i)))) _
  generalize polForm m n v i = x at *
  have e :
      (skew x (rayInt t n)).dual - skew (join 0 (-cross n (tail x))) (rayInt t n) =
        ((0,(t * mdot (rayInt 1 n) x) • n) : LorAlg) := by vring_mod [hn]
  rw [h, mul_zero, zero_smul] at e
  exact sub_eq_zero.mp e

lemma torsion_pair (v : Pol) (i j) :
    (waveA m t n v i).act (colegs m j) - (waveA m t n v j).act (colegs m i) =
      freq m t n j • polForm m n v i - freq m t n i • polForm m n v j := by
  rw [waveA, waveA, act_skew, act_skew, freq_row, freq_row, pol_sym m hn]
  abel

lemma kinetic_wave (v : Pol) :
    kinetic (colegs m) (waveA m t n v) = -wedgeK (freq m t n) (polPair m n v) := by
  rw [show ∀ (r : Two HP), -r = (0 : Two HP) - r from fun _ => (zero_sub _).symm]
  apply Two.ext; intro i j
  rw [kinetic, get_w11, Bianchi.get_sub,
    (plin% (fun r : Two HP => Two.get r i j)).map_zero,
    wedgeK, get_w11, zero_sub, neg_sub]
  refine Prod.ext (torsion_pair m t hn v i j) ?_
  simp only [Prod.snd_sub, packAct, Prod.smul_snd, pol_snd, dual_wave m t hn]
  exact torsion_pair m t hn _ _ _

public lemma wave_kin (v : Pol) :
    kin m (freq m t n) (waveA m t n v) = 0 := by
  rw [kin_eq, kinetic_wave m t hn]
  generalize freq m t n = k, polPair m n v = w
  vring

lemma br_wave (v w : Pol) (r : ℝ) (i j) :
    (waveA m t n v i).br (waveA m r n w j) = 0 := by
  have vx := pol_tr m 1 hn v i
  have wy := pol_tr m 1 hn w j
  unfold waveA
  generalize polForm m n v i = x, polForm m n w j = y at *
  change _ = _
  vring_mod [hn, tail x, tail y, vx, wy]

lemma waveU_lift (I : Tcr) (v : Pol) (l : V 4) :
    wedgeK (freq m t n) (waveU m I t n v l) +
      map₂ (couple I) (pair₂ 0 (kinetic (colegs m) (waveA m t n v))) = 0 := by
  rw [kinetic_wave m t hn, waveU]
  generalize freq m t n = k, polPair m n v = w
  apply Two.ext; intro i j
  rw [Bianchi.get_add, wedgeK, get_w11, Bianchi.get_couple, Bianchi.get_pair]
  have get (E : Type) [AddCommGroup E] [Module ℝ E] :=
    plin% (fun x : Two E => Two.get x i j)
  rw [(get HP).map_neg, wedgeK, get_w11, (get LorAlg).map_zero, (get TAlg).map_zero]
  change _ = _
  vring

omit hn in
lemma kinetic_fst (e a) : w11 LorAlg.act a e = map₂ Prod.fst (kinetic e a) := by vring

lemma waveE_lift (Ω : ℝ) (v : Pol) (l : V 4) :
    wedgeK (freq m t n) (waveE m Ω t n v l) +
      Ω • w11 LorAlg.act (waveA m t n v) (colegs m) = 0 := by
  rw [kinetic_fst]
  rw [kinetic_wave m t hn]
  change wedgeK _ (Ω • (fun i => (polPair m n v i).1) + long4 _ l) + _ = 0
  generalize freq m t n = k, polPair m n v = w
  vring

end

/-- Reduction of the matched mean test. In exterior notation on the
coframe term, move the frequency from the curl to the coframe:
there it sees torsion. Then use the quadratic identity. -/
lemma mean {f e : Frm (V 4)} {Ω : ℝ} {a : Frm LorAlg} {k : V 4}
    (tor : wedgeK k f + Ω • w11 LorAlg.act a e = 0) :
    hWedge f (-wedgeK k a) + Ω • hWedge e (lSquare a) =
      -hTarget Ω (waveCurrent e a) := by
  have h : hWedge f (-wedgeK k a) = w12 packAct a (wedgeK k f) := by
    rw [(plin% (hWedge f)).map_neg, neg_eq_iff_eq_neg, ← (plin% (w12 packAct a)).map_neg,
      show -wedgeK k f = w11 (fun v s => s • v) f k by vring, Bianchi.wedge_swap]
    exact w12_rotate (by poly_fam) (by poly_fam) (by intros; vring) f k a
  rw [h, eq_neg_iff_add_eq_zero.mpr tor, kinetic_fst,
    (plin% (w12 packAct a)).map_neg, (plin% (w12 packAct a)).map_smul,
    Bianchi.quadratic, smul_sub, neg_add_eq_sub]
  have T (J) : Ω • hTarget 1 J = hTarget Ω J := by vring
  rw [T]
  abel

/-! ## Identity-frame symbol and spatial splitting

The 18 read slots are `maxSymb`. At (1,n) the 8 charge slots
`C` detect precisely a complementary summand to waves and
longitudinal. `inject` inserts one sign TT, `select` reads it.
-/

lemma read_kin (k : V 4) (a : Frm LorAlg) :
    readH (kin 1 k a) = maxSymb k a :=
  (readH_hWedge _).trans (anti_wedgeK ..)

@[expose] public def C := KA 1 n

lemma charge (a : Frm LorAlg) : kin 1 (join 1 n) a 0 = C n (tail a) := by
  rw [charge_kin, tailJoin]; rfl

lemma max_one (x : LorAlg) (a : MaxA) :
    maxSymb (join 1 n) (join x a) = a - long3 n x - rotA n a := by
  rw [maxSymb, tailJoin, tailJoin, show join 1 n 0 = 1 from rfl, one_smul]; rfl

public lemma unit_neg {n} (hn : dot n n = 1) : dot (-n) (-n) = 1 := by vring_mod [hn]

def combine (v w : Pol) : MaxA := fun i => (v i, w i)

lemma inject_eq (v) :
    inject n v = (2:ℝ)⁻¹ • combine (tt n v) (R n (tt n v)) := rfl

lemma select_eq (v w) :
    select n (combine v w) = tt n (v - R n w) := rfl

lemma select_dot (v : Pol) (a : MaxA) :
    dotPol v (select n a) = 2 * dotA (inject n v) a := by
  rw [select, ← selfAdj, inject_eq]
  generalize tt n v = z
  vring

lemma select_ext (a b : MaxA)
    (e : ∀ v, dotA (inject n v) a = dotA (inject n v) b) :
    select n a = select n b := by
  have h (ij) : dotPol (polUnit ij) (select n a) = dotPol (polUnit ij) (select n b) := by
    rw [select_dot, select_dot, e]
  funext i j
  specialize h (i,j)
  rw [dotPol_unit, dotPol_unit] at h
  exact h

public lemma select_lin : IsLinearMap ℝ (select n) := by poly_fam

section
variable {n} (hn : dot n n = 1)
include hn

lemma inject_sol (v : Pol) :
    kin 1 (join 1 n) (join 0 (inject n v)) = 0 := by
  have h := wave_kin 1 1 hn v
  rw [freq, one_smul, pull₁_one, waveA_pull, one_smul, pull₁_one] at h
  exact h

public lemma C_inject (v : Pol) : C n (inject n v) = 0 := by
  have h := charge n (join 0 (inject n v))
  rw [inject_sol hn, tailJoin] at h
  exact h.symm

lemma rot_inject (v : Pol) : rotA n (inject n v) = inject n v := by
  have h := read_kin (join 1 n) (join 0 (inject n v))
  rw [inject_sol hn, (plin% readH).map_zero, max_one, (plin% (long3 (E := LorAlg) n)).map_zero,
    sub_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

lemma rot_other (v : Pol) : rotA n (inject (-n) v) = -inject (-n) v := by
  have h (a) : rotA n a = -rotA (-n) a := by vring
  rw [h, rot_inject (unit_neg hn)]

public lemma transverse_inject (v : Pol) : contract3 n (inject n v) = 0 := by
  rw [← rot_inject hn]
  generalize inject n v = a; vring

public lemma select_rot (a : MaxA) : select n (rotA n a) = select n a := by
  have h (b) : dotA b (rotA n a) = dotA (rotA n b) a := by vring
  apply select_ext; intro v; rw [h, rot_inject hn]

public lemma select_long (x : LorAlg) : select n (long3 n x) = 0 := by
  rw [← select_rot hn, show rotA n (long3 n x) = 0 by vring, (select_lin n).map_zero]

public lemma select_inject (v : Pol) : select n (inject n v) = tt n v := by
  rw [inject_eq, (select_lin n).map_smul, select_eq, R_twice hn (projected hn v),
    sub_neg_eq_add, (plin% (tt n)).map_add, idem hn]
  module

public lemma select_other (v : Pol) : select n (inject (-n) v) = 0 := by
  have h := select_rot hn (inject (-n) v)
  rw [rot_other hn, (select_lin n).map_neg] at h
  exact neg_eq_self.mp h

end

@[expose] public def ann {E : Type} [Sub E] [SMul ℝ E] [Add E] (x : Frm E) :=
  x 0 - contract3 n (tail x)

/-- Testing a Maxwell symbol against one sign TT. -/
public lemma select_max {n} (hn : dot n n = 1) (k : V 4) (a : Frm LorAlg) :
    select n (maxSymb k a) =
      ann n k • select n (tail a) - select n (long3 (tail k) (ann n a)) := by
  rw [maxSymb, (select_lin n).map_sub, ← select_rot hn (rotA (tail k) _),
    ← (select_lin n).map_sub, ← (select_lin n).map_smul, ← (select_lin n).map_sub]
  congr 1
  vring

lemma select_null {n} (hn : dot n n = 1) (a : Frm LorAlg) :
    select n (maxSymb (join 1 n) a) = 0 := by
  rw [select_max hn, tailJoin, select_long hn,
    show ann n (join 1 n) = 0 by vring_mod [hn], zero_smul, sub_zero]

/-! ### Completeness of the splitting

`C` reads trace and skew on the two matrices of cross n a.
Thus `sectionC` is right inverse. The corresponding projector on each
matrix is complementary (on transverse) to `tt`. `tt` on the
two matrices precisely gives the sum of the two injected signs.
-/

def sigma (v : Pol) : V 3 :=
  row3 (v 2 1 - v 1 2) (v 0 2 - v 2 0) (v 1 0 - v 0 1)

def tau (v : Pol) := tracePol (cross3 n v)

def sig (v : Pol) := sigma (cross3 n v)

lemma C_combine (v w : Pol) :
    C n (combine v w) =
      (join (tau n v) (sig n w), join (-tau n w) (sig n v)) := by vring

def sect (s : ℝ) (x : V 3) := -cross3 n (traceSkewLift n s x)

lemma sectionC_eq (p : HP) :
    sectionC n p =
      combine (sect n (p.1 0) (tail p.2)) (sect n (-p.2 0) (tail p.1)) := by
  unfold sectionC sect
  generalize traceSkewLift n (p.1 0) (tail p.2) = v, traceSkewLift n (-p.2 0) (tail p.1) = w
  vring

public lemma transverse_section (p : HP) : contract3 n (sectionC n p) = 0 := by
  dsimp only [sectionC]
  suffices ∀ z : MaxA, contract3 n (-cross3 n z) = 0 from this _
  intro z; vring

section
variable {n} (hn : dot n n = 1)
include hn

lemma sect_right (s : ℝ) (x : V 3) :
    tau n (sect n s x) = s ∧ sig n (sect n s x) = x := by
  suffices (tau n (sect n s x), sig n (sect n s x)) = (s,x) from Prod.mk.inj this
  vring_mod [hn]

public lemma C_section (p : HP) : C n (sectionC n p) = p := by
  rw [sectionC_eq, C_combine, (sect_right hn ..).1, (sect_right hn ..).2,
    (sect_right hn ..).1, (sect_right hn ..).2, neg_neg, joinTail, joinTail]

lemma tt_sect (v : Pol) :
    tt n v = v - long3 n (contract3 n v) - sect n (tau n v) (sig n v) := by vring_mod [hn]

lemma sum_inject (v w : Pol) :
    inject n (select n (combine v w)) + inject (-n) (select (-n) (combine v w)) =
      combine (tt n v) (tt n w) := by
  have h (u) : R (-n) u = -R n u := by vring
  rw [select_eq, select_eq, inject_eq, inject_eq, idem hn, idem (unit_neg hn),
    tt_neg, h w, h, sub_neg_eq_add, (plin% (tt n)).map_sub, (plin% (tt n)).map_add,
    ← R_tt, (plin% (R n)).map_sub, (plin% (R n)).map_add, R_twice hn (projected hn w)]
  generalize R n (tt n v) = rv, R n (tt n w) = rw', tt n v = v', tt n w = w'
  change _ = _
  vring

public lemma splitting (a : MaxA) :
    inject n (select n a) + inject (-n) (select (-n) a) =
      a - long3 n (contract3 n a) - sectionC n (C n a) := by
  obtain ⟨v,w,rfl⟩ : ∃ v w, a = combine v w := ⟨fun i => (a i).1, fun i => (a i).2, rfl⟩
  rw [sum_inject hn, tt_sect hn, tt_sect hn, C_combine, sectionC_eq]
  simp only [tailJoin, show ∀ (s : ℝ) x, join s x 0 = s from fun _ _ => rfl, neg_neg]
  generalize sect n (tau n v) (sig n v) = x, sect n (tau n w) (sig n w) = y
  vring

public lemma tt_select (a : MaxA) : tt n (select n a) = select n a :=
  idem hn _

public lemma select_section (p : HP) : select n (sectionC n p) = 0 := by
  have h := congrArg (select n) (splitting hn (sectionC n p))
  rw [C_section hn, (select_lin n).map_add, select_inject hn, tt_select hn, select_other hn,
    (select_lin n).map_sub, (select_lin n).map_sub, select_long hn,
    add_zero, sub_zero, sub_self] at h
  exact h

lemma splitting_zero {a : MaxA} (hc : C n a = 0) :
    a = long3 n (contract3 n a) + inject n (select n a) + inject (-n) (select (-n) a) := by
  rw [add_assoc, splitting hn, hc, (plin% (sectionC n)).map_zero]
  abel

/-! ### Null kernel

For a symbol solution, the constraint charge vanishes. In the
remaining summands the Maxwell symbol equation reads minus polarization
and longitudinal coefficient.
-/

lemma kernel_sp {b : LorAlg} {a : MaxA}
    (ha : kin 1 (join 1 n) (join b a) = 0) :
    a = inject n (select n a) + long3 n b := by
  have hc : C n a = 0 := by
    have h := charge n (join b a)
    rw [ha, tailJoin] at h
    exact h.symm
  have e := read_kin (join 1 n) (join b a)
  rw [ha, (plin% readH).map_zero, max_one] at e
  have el : contract3 n a = b := by
    have i : contract3 n (a - long3 n b - rotA n a) = contract3 n a - b := by vring_mod [hn]
    rw [← e, (plin% (contract3 (E := LorAlg) n)).map_zero] at i
    exact sub_eq_zero.mp i.symm
  have s := splitting_zero hn hc
  rw [el] at s
  have r := congrArg (rotA n) s
  rw [(plin% (rotA n)).map_add, (plin% (rotA n)).map_add, rot_other hn, rot_inject hn,
    show rotA n (long3 n b) = 0 by vring] at r
  linear_combination (norm := module) ((2:ℝ)⁻¹) • (s - e + r)

end

/-! ### Inversion of flat symbol

At a normalized null frequency we solve except for one TT. First
subtract off solution matching charge. Then the divergence condition
means remaining Maxwell slots have zero C, so use the splitting
and solve directly.
-/

lemma divergence (w : MaxA) :
    contract4 (join 1 n) (hBuild w 0) = -C n w := by vring

lemma kin_eq_build (x : LorAlg) (a : MaxA) :
    kin 1 (join 1 n) (join x a) =
      hBuild (a - long3 n x - rotA n a) (C n a) := by
  have h := hBuild_of_lowSlot (kin_low 1 (join 1 n) (join x a))
  rw [charge, tailJoin, read_kin, max_one] at h
  exact h.symm

section
variable {n} (hn : dot n n = 1)
include hn

lemma solve_charge_zero {w : MaxA} (hc : C n w = 0) :
    kin 1 (join 1 n)
        (join (-contract3 n w) ((2:ℝ)⁻¹ • inject (-n) (select (-n) w))) =
      hBuild w 0 - hBuild (inject n (select n w)) 0 := by
  have i : C n (inject (-n) (select (-n) w)) = 0 := by
    have hh (a) : C n a = -C (-n) a := by vring
    rw [hh, C_inject (unit_neg hn), neg_zero]
  rw [kin_eq_build, (plin% (C n)).map_smul, i, smul_zero,
    (plin% (long3 (E := LorAlg) n)).map_neg,
    (plin% (rotA n)).map_smul, rot_other hn,
    ← (plin% (fun x => hBuild x 0)).map_sub]
  congr 1
  linear_combination (norm := module) -splitting_zero hn hc

lemma solve {h : Tri HP}
    (hl : lowSlot flatLegs h = 0) (hd : contract4 (join 1 n) h = 0) :
    kin 1 (join 1 n) (nullSolveFlat n h) =
      h - hBuild (inject n (select n (readH h))) 0 := by
  let b := sectionC n (h 0)
  let r := readH h - maxSymb (join 1 n) (join 0 b)
  have rem : h - kin 1 (join 1 n) (join 0 b) = hBuild r 0 := by
    have l : lowSlot flatLegs (h - kin 1 (join 1 n) (join 0 b)) = 0 := by
      rw [(plin% (lowSlot _)).map_sub, hl]
      exact sub_eq_zero.mpr (kin_low 1 _ _).symm
    have cb : C n b = h 0 := C_section hn _
    have e := hBuild_of_lowSlot l
    rw [(plin% readH).map_sub, read_kin, Pi.sub_apply, charge, tailJoin, cb, sub_self] at e
    exact e.symm
  have c : C n r = 0 := by
    have d := divergence n r
    rw [← rem, (plin% (contract4 (E := HP) _)).map_sub, hd, kin_div, sub_zero] at d
    exact neg_eq_zero.mp d.symm
  have s : select n r = select n (readH h) := by
    rw [show r = _ - _ from rfl, (select_lin n).map_sub, select_null hn, sub_zero]
  have j (x : LorAlg) (y z : MaxA) : join x (y + z) = join 0 y + join x z := by vring
  change kin _ _ (join (-contract3 n r) (b + _)) = _
  rw [j, (plin% (kin _ _)).map_add, solve_charge_zero hn c, ← rem, s]
  abel

end

/-- Numerator inversion: multiply through by the Lorentz quadratic. -/
lemma pole_after (k : V 4) (a : Frm LorAlg) :
    poleContract (raiseSlot k) (maxSymb k a) =
      mdot k k • a - long4 k (contract4 (raiseSlot k) a) := by vring

lemma after_pole {k : V 4} {h : Tri HP} (hl : lowSlot flatLegs h = 0)
    (hd : contract4 k h = 0) :
    kin 1 k (poleContract (raiseSlot k) (readH h)) = mdot k k • h := by
  let w := readH h
  let p := h 0
  change kin _ _ (poleContract _ w) = _
  have e : hBuild w p = h := hBuild_of_lowSlot hl
  rw [← e] at hd ⊢
  revert hd
  generalize w = u, p = x
  intro hd
  have read (z : MaxA) :
      maxSymb k (poleContract (raiseSlot k) z) = mdot k k • z := by vring
  have charge :
      kin 1 k (poleContract (raiseSlot k) u) 0 =
        mdot k k • x - dirac (raiseSlot k) (contract4 k (hBuild u x)) := by vring
  rw [← hBuild_of_lowSlot (kin_low ..), read_kin, read, charge, hd,
    (plin% (dirac _)).map_zero, sub_zero]
  exact (plin% (fun y : MaxA × HP => hBuild y.1 y.2)).map_smul _ (u,x)

/-! ## Returning to general frames -/

public lemma legs_pull_flat (m : Mat 4 4) : pull₁ m flatLegs = colegs m := by vring

public lemma kin_pull (m : Mat 4 4) (k : V 4) (a : Frm LorAlg) :
    kin m (pull₁ m k) (pull₁ m a) = pull₃ m (kin 1 k a) := by
  rw [kin, ← legs_pull_flat, ← pull₂_wedgeK_lor, hWedge_pull]; rfl

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

public lemma pull_long (m : Mat 4 4) (k : V 4) (x : E) :
    pull₁ m (long4 k x) = long4 (pull₁ m k) x :=
  pull₁_rank1 ..

lemma pull_contract (m : Mat 4 4) (k : V 4) (h : Tri E) :
    contract4 (pull₁ m k) (pull₃ m h) = m.det • contract4 k h :=
  w13_pull (b := (· • ·)) _ (by poly_fam) _ _

variable {m : Mat 4 4} (hm : m.det ≠ 0)
include hm

lemma inv_mul : m⁻¹ * m = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm)

lemma mul_inv : m * m⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)

public lemma out_in (a : Frm E) : pull₁ m (pull₁ m⁻¹ a) = a := by
  rw [← pull₁_mul, inv_mul hm, pull₁_one]

public lemma in_out (a : Frm E) : pull₁ m⁻¹ (pull₁ m a) = a := by
  rw [← pull₁_mul, mul_inv hm, pull₁_one]

lemma out_in₃ (h : Tri E) : pull₃ m (pull₃ m⁻¹ h) = h := by
  rw [← pull₃_mul, inv_mul hm, pull₃_one]

lemma in_out₃ (h : Tri E) : pull₃ m⁻¹ (pull₃ m h) = h := by
  rw [← pull₃_mul, mul_inv hm, pull₃_one]

end

public lemma kin_smul (m : Mat 4 4) (t : ℝ) (k : V 4) (a : Frm LorAlg) :
    kin m (t • k) a = t • kin m k a :=
  (plin% (fun x => kin m x a)).map_smul ..

section
variable {m : Mat 4 4} (hm : m.det ≠ 0)
include hm

lemma int_low {h : Tri HP} (hl : lowSlot (colegs m) h = 0) :
    lowSlot flatLegs (pull₃ m⁻¹ h) = 0 := by
  rw [← pull₁_colegs_inv hm, lowSlot, w13_pull _ (by poly_fam)]
  rw [← lowSlot, hl, smul_zero]

lemma int_kin (k : V 4) (a : Frm LorAlg) :
    pull₃ m⁻¹ (kin m k a) = kin 1 (pull₁ m⁻¹ k) (pull₁ m⁻¹ a) := by
  rw [kin, ← hWedge_pull, pull₁_colegs_inv hm, pull₂_wedgeK_lor]; rfl

lemma pole_kin (k : V 4) (a : Frm LorAlg) :
    pole m k (kin m k a) =
      quad m k • a - long4 k (contract4 (dualVec m k) a) := by
  have L := plin% (pull₁ (E := LorAlg) m)
  have c (M : Mat 4 4) (v) : contract4 v (pull₁ M a) = contract4 (push M v) a := by vring
  rw [pole, readAt, int_kin hm, read_kin, pole_after, L.map_sub, L.map_smul, pull_long,
    out_in hm, out_in hm, c]; rfl

lemma kin_pole {k : V 4} {h : Tri HP}
    (hl : lowSlot (colegs m) h = 0) (hd : contract4 k h = 0) :
    kin m k (pole m k h) = quad m k • h := by
  have d : contract4 (pull₁ m⁻¹ k) (pull₃ m⁻¹ h) = 0 := by
    rw [pull_contract, hd, smul_zero]
  have e := congrArg (pull₃ m) (after_pole (int_low hm hl) d)
  rw [← kin_pull, out_in hm, (plin% (pull₃ (E := HP) m)).map_smul, out_in₃ hm] at e
  exact e

public lemma in_frame (t : ℝ) (n : V 3) (v : Pol) :
    pull₁ m⁻¹ (waveA m t n v) = join 0 (t • inject n v) := by
  rw [waveA_pull, in_out hm]

variable {n} (hn : dot n n = 1)
include hn

public lemma obstruction_kin (t : ℝ) (a : Frm LorAlg) :
    obstruction m n (kin m (freq m t n) a) = 0 := by
  rw [obstruction, readAt, int_kin hm, int_freq hm, kin_smul, (plin% readH).map_smul,
    (select_lin n).map_smul, read_kin, select_null hn, smul_zero]

lemma obstruction_lift (t : ℝ) (v : Pol) :
    let h := obstructLift m n v
    lowSlot (colegs m) h = 0 ∧
      contract4 (freq m t n) h = 0 ∧ obstruction m n h = tt n v := by
  dsimp only [obstructLift]
  refine ⟨?_,?_,?_⟩
  · rw [← legs_pull_flat, lowSlot, w13_pull _ (by poly_fam), ← lowSlot,
      lowSlot_hBuild, smul_zero]
  · rw [freq, pull_contract, (plin% (fun x => contract4 x (hBuild _ _))).map_smul,
      divergence, C_inject hn, neg_zero, smul_zero, smul_zero]
  · rw [obstruction, readAt, in_out₃ hm, readH_hBuild, select_inject hn]

lemma obstruction_wave (k : V 4) (t : ℝ) (v : Pol) :
    obstruction m n (kin m k (waveA m t n v)) =
      (-(contract4 k (ray m t n))) • tt n v := by
  have c : -(contract4 k (ray m t n)) = ann n (pull₁ m⁻¹ k) * t := by
    rw [ray]; generalize m⁻¹ = M; vring
  have z : ann n (join 0 (t • inject n v)) = 0 := by
    rw [ann, tailJoin, (plin% (contract3 (E := LorAlg) n)).map_smul, transverse_inject hn,
      smul_zero, sub_zero]; rfl
  rw [obstruction, readAt, int_kin hm, in_frame hm, read_kin, select_max hn, z,
    (plin% (long3 (E := LorAlg) _)).map_zero, (select_lin n).map_zero, sub_zero,
    tailJoin, (select_lin n).map_smul, select_inject hn, c, mul_smul]

lemma read_long (t : ℝ) (b : LorAlg) :
    readWave m t n (long4 (freq m t n) b) = 0 := by
  have e : tail (long4 (t • join 1 n) b) = long3 n (t • b) := by vring
  rw [readWave, pull_long, int_freq hm, e, select_long hn, smul_zero]

variable {t : ℝ} (ht : t ≠ 0)
include ht

lemma read_wave (v : Pol) :
    readWave m t n (waveA m t n v) = tt n v := by
  rw [readWave, in_frame hm, tailJoin, (select_lin n).map_smul, select_inject hn,
    inv_smul_smul₀ ht]

lemma kin_solve {h : Tri HP} (hl : lowSlot (colegs m) h = 0)
    (hd : contract4 (freq m t n) h = 0) :
    kin m (freq m t n) (nullSolve m t n h) = h - obstructLift m n (obstruction m n h) := by
  have d := pull_contract m⁻¹ (freq m t n) h
  rw [int_freq hm, (plin% (fun x => contract4 x (pull₃ _ h))).map_smul, hd, smul_zero] at d
  have e := solve hn (int_low hm hl) ((smul_eq_zero.mp d).resolve_left ht)
  have L := plin% (pull₃ (E := HP) m)
  rw [nullSolve, (plin% (kin _ _)).map_smul, freq, kin_pull, kin_smul, L.map_smul,
    inv_smul_smul₀ ht, e, L.map_sub, out_in₃ hm]; rfl

lemma null_kernel {a : Frm LorAlg} (ha : kin m (freq m t n) a = 0) :
    a = waveA m t n (readWave m t n a) +
      long4 (freq m t n) (t⁻¹ • pull₁ m⁻¹ a 0) := by
  have e := congrArg (pull₃ m⁻¹) ha
  rw [int_kin hm, int_freq hm, kin_smul, (plin% (pull₃ (E := HP) _)).map_zero] at e
  rw [waveA_pull, readWave, (plin% (inject n)).map_smul, smul_inv_smul₀ ht, freq, ← pull_long,
    ← (plin% (pull₁ (E := LorAlg) m)).map_add]
  refine (out_in hm a).symm.trans (congrArg (pull₁ m) ?_)
  generalize pull₁ m⁻¹ a = b at *
  rw [← joinTail b] at e
  have s := kernel_sp hn ((smul_eq_zero.mp e).resolve_left ht)
  calc
    b = join (b 0) (tail b) := (joinTail b).symm
    _ = _ := by
      generalize inject n (select n (tail b)) = w at *
      rw [s]
      vring_mod [mul_inv_cancel₀ ht]

end

lemma tt_read (m : Mat 4 4) (t : ℝ) {n} (hn : dot n n = 1) (a : Frm LorAlg) :
    tt n (readWave m t n a) = readWave m t n a := by
  rw [readWave, (plin% (tt n)).map_smul, tt_select hn]

/-! ## Dimension of the characteristic fiber -/

lemma exists_freq {m : Mat 4 4} (hm : m.det ≠ 0)
    {k : V 4} (hk : k ≠ 0) (hq : quad m k = 0) :
    ∃ t n, t ≠ 0 ∧ dot n n = 1 ∧ k = freq m t n := by
  have e := out_in hm k
  rw [quad] at hq
  generalize pull₁ m⁻¹ k = v at *
  have ht : v 0 ≠ 0 := by
    intro h
    have d : dot (tail v) (tail v) = 0 := by vring_mod [h, hq]
    rw [dot, sum3_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)] at d
    have z : tail v = 0 := funext fun i =>
      mul_self_eq_zero.mp (d i (Finset.mem_univ _))
    rw [← joinTail v, h, z, show join (0 : ℝ) 0 = 0 by vring,
      (plin% (pull₁ (E := ℝ) m)).map_zero] at e
    exact hk e.symm
  refine ⟨v 0, (v 0)⁻¹ • tail v, ht, ?_, ?_⟩
  · vring_mod [v 0, hq, mul_inv_cancel₀ ht]
  · exact e.symm.trans (congrArg (pull₁ m)
      (show v = v 0 • join 1 ((v 0)⁻¹ • tail v) by vring_mod [mul_inv_cancel₀ ht]))

lemma trace_formula (L : Pol →ₗ[ℝ] Pol) :
    LinearMap.trace ℝ Pol L = ∑ ij, dotPol (polUnit ij) (L (polUnit ij)) := by
  let d ij := (plin% (dotPol (polUnit ij))).mk' _
  have e : ∑ ij, (d ij).smulRight (L (polUnit ij)) = L := by
    refine LinearMap.ext (fun v => ?_)
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, ← map_smul, ← map_sum]
    congr 1
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, d, IsLinearMap.mk'_apply, dotPol_unit,
      smul_eq_mul]
    simp [polUnit, mul_ite]
  have h := congrArg (LinearMap.trace ℝ Pol) e
  rw [map_sum] at h
  simp only [LinearMap.trace_smulRight] at h
  exact h.symm

lemma tt_dim {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {n} (hn : dot n n = 1)
    (f : E →ₗ[ℝ] Pol) (g : Pol →ₗ[ℝ] E) (fg : ∀ v, f (g v) = tt n v)
    (gf : ∀ a, g (f a) = a) :
    Module.finrank ℝ E = 2 := by
  have h : g ∘ₗ f = LinearMap.id := LinearMap.ext gf
  have h' : (Module.finrank ℝ E : ℝ) = 2 := by
    rw [← LinearMap.trace_id, ← h, LinearMap.trace_comp_comm', trace_formula]
    simp only [LinearMap.comp_apply, fg]
    exact tt_trace hn
  exact_mod_cast h'

def gauge (k h : V 4) (a : Frm LorAlg) := a - long4 k (contract4 h a)

lemma gauge_id (k : V 4) {h : V 4} {a : Frm LorAlg} (ha : contract4 h a = 0) :
    gauge k h a = a := by rw [gauge, ha, (plin% (long4 (E := LorAlg) k)).map_zero, sub_zero]

lemma contract_long {k h : V 4} (hh : contract4 k h = 1) (x : LorAlg) :
    contract4 h (long4 k x) = x := by vring_mod [hh]

lemma gauge_long {k h : V 4} (hh : contract4 k h = 1) (x : LorAlg) :
    gauge k h (long4 k x) = 0 := by rw [gauge, contract_long hh, sub_self]

lemma kernel_dim {m : Mat 4 4} (hm : m.det ≠ 0)
    {k h : V 4} (hh : contract4 k h = 1)
    (S : Submodule ℝ (Frm LorAlg))
    (hS : ∀ a, a ∈ S ↔ kin m k a = 0 ∧ contract4 h a = 0) :
    Module.finrank ℝ S = if quad m k = 0 then 2 else 0 := by
  split_ifs with hq
  · have hk : k ≠ 0 := by
      rintro rfl
      rw [show contract4 0 h = 0 by vring] at hh
      exact zero_ne_one hh
    obtain ⟨t,n,ht,hn,rfl⟩ := exists_freq hm hk hq
    let f := ((plin% (readWave m t n)).mk' _).comp S.subtype
    let g := ((plin% (gauge (freq m t n) h)).mk' _).comp ((plin% (waveA m t n)).mk' _)
    have gs (v) : g v ∈ S := by
      change gauge _ _ (waveA _ _ _ v) ∈ S
      rw [gauge, hS, (plin% (kin _ _)).map_sub, wave_kin m t hn, kin_long,
        (plin% (contract4 (E := LorAlg) h)).map_sub, contract_long hh]
      exact ⟨sub_self _, sub_self _⟩
    refine tt_dim hn f (g.codRestrict S gs) (fun v => ?_) (fun a => Subtype.ext ?_)
    · change readWave m t n (gauge _ _ (waveA _ _ _ v)) = _
      rw [gauge, (plin% (readWave _ _ _)).map_sub, read_wave hm hn ht, read_long hm hn, sub_zero]
    · obtain ⟨ak,ah⟩ := (hS _).mp a.property
      have e := congrArg (gauge (freq m t n) h) (null_kernel hm hn ht ak)
      rw [gauge_id _ ah, (plin% (gauge _ _)).map_add, gauge_long hh, add_zero] at e
      exact e.symm
  · rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro a ha
    obtain ⟨ak,ah⟩ := (hS _).mp ha
    have e := congrArg (gauge k h) (pole_kin hm k a).symm
    have L := plin% (gauge k h)
    rw [L.map_sub, L.map_smul, gauge_id _ ah, gauge_long hh, sub_zero, ak,
      (plin% (pole _ _)).map_zero, L.map_zero] at e
    exact (smul_eq_zero.mp e).resolve_left hq

/-! ## Current of the characteristic

Polarized current and pairing test. In form notation write B for
`pairCurrent`, P for `packAct`. Thus ℓ=P(a,e), J=½B(a,ℓ). We use
symmetry of B(a,P(c,e)) in a,c. Then

* for a kernel element a at k, B(a,kin(k,c))=0;
* adding longitudinal to a preserves J;
* B(a,kin(η,a)) = −2 η·J.

For a wave, the internal-time component of the pairing B(a,-) on
the symbol target reads a TT slot of `readH`. Applied to the last
identity, using the transverse crossing, this gives the formula
for J (its other components follow since J takes values parallel to
the null vector internally).
-/

local notation "B" => pairCurrent

lemma skew_pair (x y : LorAlg) (v : V 4) :
    B x (packAct y v) = -B y (packAct x v) := by vring

lemma sym_pair (a c : Frm LorAlg) (e : Frm (V 4)) :
    w12 B a (kinetic e c) = w12 B c (kinetic e a) := by
  have L x := plin% (pairCurrent x)
  simp only [w12, kinetic, get_w11, cyc, (L _).map_sub, skew_pair (a _)]
  apply tri_congr; intro i j k
  abel

lemma pair_contract (m : Mat 4 4) (k : V 4) (a c : Frm LorAlg) :
    contract4 k (w12 B a (kinetic (colegs m) c)) = -w13 B a (kin m k c) := by
  rw [kin_eq]
  generalize kinetic _ c = z
  have f : w11 (· • ·) k a = -w11 (fun x r => r • x) a k := by vring
  calc
    _ = w22 B (w11 (· • ·) k a) z :=
      (w22_assoc (h := (· • ·)) (k := B) (by poly_fam) (by poly_fam) (by poly_fam)
        (by intros; vring) ..).symm
    _ = _ := by
      rw [f, (plin% (fun x => w22 B x z)).map_neg]
      exact congrArg Neg.neg
        (w22_assoc (by poly_fam) (by poly_fam) (by poly_fam) (by intros; vring) ..)

lemma pair_kin {m : Mat 4 4} {k : V 4} {a : Frm LorAlg} (ha : kin m k a = 0)
    (c : Frm LorAlg) :
    w13 B a (kin m k c) = 0 := by
  rw [← neg_eq_zero, ← pair_contract, sym_pair, pair_contract, ha,
    (plin% (w13 B c)).map_zero, neg_zero]

lemma pair_long {m : Mat 4 4} {k : V 4} {a : Frm LorAlg} (ha : kin m k a = 0)
    (x : LorAlg) :
    w12 B (long4 k x) (kinetic (colegs m) a) = 0 := by
  have h :
      w12 B (long4 k x) (kinetic (colegs m) a) = fun i => B x (kin m k a i) := by
    rw [kin_eq]; generalize kinetic _ a = z
    funext i
    simp only [w12, cyc, Bianchi.tri_apply, long4, (plin% (B x)).map_add, (plin% (B x)).map_smul]
    have bi : IsBilinearMap ℝ B := by poly_fam
    rw [(lft bi _).map_smul, (lft bi _).map_smul, (lft bi _).map_smul]
  rw [h, ha]
  exact funext fun _ => (plin% (B x)).map_zero

lemma current_long {m : Mat 4 4} {k : V 4} {a : Frm LorAlg} (ha : kin m k a = 0)
    (b : LorAlg) :
    waveCurrent (colegs m) (a + long4 k b) = waveCurrent (colegs m) a := by
  have h₁ : kin m k (a + long4 k b) = 0 := by
    rw [(plin% (kin m k)).map_add, ha, kin_long, zero_add]
  have L (z) := plin% (fun x => w12 B x z)
  rw [waveCurrent, (L _).map_add, pair_long h₁, add_zero,
    (plin% (kinetic _)).map_add, (plin% (w12 B a)).map_add,
    sym_pair a (long4 k b), pair_long ha, add_zero]
  rfl

lemma pair_time {n} (hn : dot n n = 1) (t : ℝ) (v : Pol) (h : Tri HP) :
    w13 B (join 0 (t • inject n v)) h 0 = -(t / 2) * dotPol v (select n (readH h)) := by
  rw [select_dot, inject_eq]
  have hx := projected hn v
  have hy := R_proj hn v
  generalize R n (tt n v) = y, tt n v = x at *
  have s {z} (hz : IsTT n z) : transp z = z := funext fun _ => funext fun _ => hz.symm ..
  change _ = _
  vring_mod [s hx, hx.trace, s hy, hy.trace]

lemma pair_wave {m : Mat 4 4} (hm : m.det ≠ 0)
    (t : ℝ) {n} (hn : dot n n = 1) (v : Pol) (h : Tri HP) :
    w13 B (waveA m t n v) h 0 = -(m.det * t / 2) * dotPol v (obstruction m n h) := by
  conv => lhs; rw [waveA_pull, ← out_in₃ hm h, w13_pull _ (by poly_fam)]
  rw [Pi.smul_apply, smul_eq_mul, pair_time hn, obstruction, readAt]
  ring

def offRay (x : V 4) := x + x 0 • join (-1) n

lemma off_ray (t r : ℝ) : offRay n (r • rayInt t n) = 0 := by vring

lemma off_lin : IsLinearMap ℝ (offRay n) := by poly_fam

lemma off_current (m : Mat 4 4) (t : ℝ) {n} (hn : dot n n = 1)
    (v : Pol) (i) :
    offRay n (waveCurrent (colegs m) (waveA m t n v) i) = 0 := by
  have p (j l) : offRay n (B (waveA m t n v j) (polPair m n v l)) = 0 := by
    rw [pairCurrent, dual_wave m t hn, pol_snd,
      show (polPair m n v l).1 = polForm m n v l from rfl]
    unfold waveA
    rw [act_skew, act_skew, pol_tr m t hn, pol_tr m t hn, zero_smul, zero_smul]
    simp only [(off_lin n).map_sub, (off_lin n).map_zero, off_ray, sub_zero]
  have q (j l r) :
      offRay n (B (waveA m t n v j)
        ((wedgeK (freq m t n) (polPair m n v)).get l r)) = 0 := by
    rw [wedgeK, get_w11]
    have L := plin% (B (waveA m t n v j))
    simp only [L.map_sub, L.map_smul, (off_lin n).map_sub, (off_lin n).map_smul,
      p, smul_zero, sub_zero]
  rw [waveCurrent, kinetic_wave m t hn, (plin% (w12 B _)).map_neg, Pi.smul_apply, Pi.neg_apply,
    w12, cyc, Bianchi.tri_apply, (off_lin n).map_smul, (off_lin n).map_neg]
  simp only [(off_lin n).map_add, q, add_zero, neg_zero, smul_zero]

lemma current_wave {m : Mat 4 4} (hm : m.det ≠ 0)
    (t : ℝ) {n} (hn : dot n n = 1) (v : Pol) :
    waveCurrent (colegs m) (waveA m t n v) =
      (dotPol (tt n v) (tt n v) / 4) •
        (m.det • long4 (ray m t n) (rayInt t n)) := by
  funext i
  let k : V 4 := fun j => if i == j then 1 else 0
  have ka {E : Type} [AddCommGroup E] [Module ℝ E] (z : Frm E) :
      contract4 k z = z i := by
    simp [contract4, sum4_eq, k, ite_smul]
  have T :
      waveCurrent (colegs m) (waveA m t n v) i 0 =
      -(dotPol v (tt n v) / 4 * m.det * ray m t n i * t) := by
    rw [← ka (waveCurrent _ _), waveCurrent, (plin% (contract4 (E := V 4) k)).map_smul,
      pair_contract, Pi.smul_apply, Pi.neg_apply, pair_wave hm t hn,
      obstruction_wave hm hn, ka, (plin% (dotPol v)).map_smul]
    simp only [smul_eq_mul]; ring
  have e := off_current m t hn v i
  rw [offRay] at e
  rw [eq_neg_iff_add_eq_zero.mpr e, T, selfAdj, idem hn, Pi.smul_apply, Pi.smul_apply,
    long4, rayInt]
  module

end Polaris

/-! ## Providers -/

open Polaris
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

public theorem provideLift : LiftAPI where
  isTT_tt := projected
  tt_fixed := fixed
  tt_idem := idem
  dotPol_tt := selfAdj
  trace_tt := trace_tt
  waveA_tt _ _ _ hn v := by unfold waveA polForm; rw [idem hn v]
  waveU_tt _ _ _ _ hn v _ := by unfold waveU polPair polForm; rw [idem hn v]
  in_frame := in_frame
  kinetic_wave m t := kinetic_wave m t
  kin_wave m t := wave_kin m t
  waveU_lift m I t _ hn := waveU_lift m t hn I
  waveE_lift m Ω t _ hn := waveE_lift m t hn Ω
  current_wave := current_wave
  br_wave m t r _ hn v w := br_wave m t hn v w r
  mean_wave m Ω t _ hn v l := mean (waveE_lift m t hn Ω v l)
  linear_kin _ _ := by poly_fam
  linear_tt _ := by poly_fam
  linear_waveA _ _ _ := by poly_fam
  linear_waveU _ _ _ _ := by poly_fam
  cd_kin _ := by poly_fam
  cd_tt _ := by poly_fam
  cd_waveA _ := by poly_fam
  cd_waveU _ := by poly_fam

public theorem provideKinetic : KineticAPI where
  pole_kin := pole_kin
  kin_pole := kin_pole
  exists_freq := exists_freq
  obstruction_kin hm t _ hn := obstruction_kin hm hn t
  tt_obstruction _ _ hn _ := tt_select hn _
  obstruction_lift hm t _ hn := obstruction_lift hm hn t
  kin_nullSolve hm _ ht _ hn := kin_solve hm hn ht
  obstruction_wave hm k t _ hn := obstruction_wave hm hn k t
  tt_readWave := tt_read
  readWave_wave hm _ ht _ hn := read_wave hm hn ht
  readWave_long hm t _ hn := read_long hm hn t
  null_kernel hm _ ht _ hn := null_kernel hm hn ht
  finrank_kernel := kernel_dim
  current_long := current_long
  pair_kin := pair_kin
  pair_wave := pair_wave
  linear_pole _ _ := by poly_fam
  linear_obstruction _ _ := by poly_fam
  linear_obstructLift _ _ := by poly_fam
  linear_readWave _ _ _ := by poly_fam
  linear_nullSolve _ _ _ := by poly_fam
  cd_pole _ _ _ := by poly_fam; assumption
  cd_obstruction _ _ _ := by poly_fam; assumption
  cd_obstructLift _ := by poly_fam
  cd_readWave _ _ _ _ := by poly_fam <;> assumption
  cd_nullSolve _ _ _ _ := by poly_fam <;> assumption

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CEFE.Wave.provideLift SmoothBranching.CEFE.Wave.provideKinetic
end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave
