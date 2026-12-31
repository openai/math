module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.CPUShellSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo.ShellFeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.JoinExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCleanAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUPassNegCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUWordJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# The red amplitude shell

See Cl, V.F. Supplies the reader/motor, not yet the packet identities.

1. Indicial symbol. At each instant we apply an algebraic algorithm to
   spatial jets. For the nominal symbol these are coefficient jets in
   the aligned frame, for the slope, jets of Eulerian variations
   re-expressed in that same frame. An algebraic extension makes sense
   of "coefficient jets" in the absence of differentiability.
2. Indicial-word readout from the physical trajectory. This includes
   both the nominal amplitude (center word) and the amplitude correction
   read from field and slot variations (the Screen). We form them with a
   depth cutoff so that they can be used at low precision.
3. The pure-message test: those pieces match up perfectly through high
   gain by station playback; hence, after moving to the receiver's origin,
   cancellation is accurate to very high order.

Main APIs:

* `SymbolPaid`: computability of the indicial operator from spatial jets.
* `Play.ScreenOk`, `Play.ScreenExec`: the reader.
* `MotorOK`, `MotorExec`: the motor. Here the underlying transport
  ingredients are from `ShellGeo`; we verify the physical-frame estimates
  on the symbols and centers.
-/

/-! ## Executing the indicial operator

Coefficient-by-coefficient calculation for the indicial operator. We shear
the jet array directly; avoids any short-step probes of a comoving chart as
the rates need not be limited in this statement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Flywheel

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll

section

open Ultra Feas Low SmoothBranching.Frame Ultra.Frame Cusp Cusp.Indicial Weyl EAlg WJ
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
  Cusp.Fast Weyl.Fast
sb_fix_matrix

variable {P : Plan} {W : Work}

open SmoothBranching.Taylor

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F]

private lemma list_sum {I M : Type} [Inhabited I] [AddCommMonoid M] (l : List I) (f : I → M) :
    (∑ i ∈ Finset.range l.length, f (l[i]?.getD default)) = (l.map f).sum := by
  conv => rhs; arg 1; arg 2; rw [← List.ofFn_getElem (xs := l)]
  rw [Finset.sum_range, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

lemma msum [CoordSpace E] [Inhabited ι] {s : Hy (Multiset ι)} (hs : Std P.stage s)
    {f : Var (ι → E)} (h : ∀ {x : Hy ι}, Std P.stage x → Comp P W (f x)) :
    Comp P W ((s.map f).sum) := by
  have hl := hs.map fun s => s.toList.length
  have : Comp P W (∑ i ∈ Finset.range s.toList.length, f (s.toList[i]?.getD default)) :=
    Comp.sum_range_std hl fun i hi =>
      h (hs.map₂ (hl.of_le (filter_all _ => (¡hi).le)) fun s i => s.toList[i]?.getD default)
  refine this.congr (here_all (list_sum ..).trans ?_)
  exact congrArg (fun t : Multiset _ => (t.map f).sum) (Multiset.coe_toList _)

/-- Has accessible spatial Taylor coefficients. -/
structure Sawn (P : Plan) (W : Work) (f : Var (V 3 → E)) : Prop where
  cd {k : ℕ∞ω} [i : UIdx] [Query i] : ContDiffAt ℝ k f 0
  get {s : Hy (Multiset (Fin 3))} : Std P.stage s → Comp P W (SmoothBranching.Taylor.coeff f s)

local instance hab {n : ℕ} : Inhabited (through (Fin 3) n) := ⟨⟨0, by simp⟩⟩

namespace Sawn

lemma const [CoordSpace E] {e : Var E} (he : Comp P W e) : Sawn P W (fun _ => e) where
  cd := contDiffAt_const
  get {s} _ := by
    simp_rw [coeff_const]
    by_cases h : Ev (s = 0)
    · exact he.congr (here_all (ite_eq_left ¡h).symm)
    · exact Comp.zero.congr (here_all (ite_eq_right ¡(ev_not.mpr h)).symm)

variable {f g : Var (V 3 → E)}
lemma add [CoordSpace E] (hf : Sawn P W f) (hg : Sawn P W g) :
    Sawn P W (fun y => f y + g y) where
  cd := hf.cd.add hg.cd
  get hs := ((hf.get hs).add (hg.get hs)).congr (here_all (coeff_add hf.cd hg.cd).symm)

lemma smul [CoordSpace E] {a : Var (V 3 → ℝ)} (ha : Sawn P W a) (hf : Sawn P W f) :
    Sawn P W (fun y => a y • f y) where
  cd := ha.cd.smul hf.cd
  get {s} hs := by
    refine Comp.congr ?_ (here_all (coeff_smul ha.cd hf.cd).symm)
    exact msum (hs.map Multiset.antidiagonal) fun hx =>
      (ha.get (hx.map Prod.fst)).smul (hf.get (hx.map Prod.snd))

lemma mul {a b : Var (V 3 → ℝ)} (ha : Sawn P W a) (hb : Sawn P W b) :
    Sawn P W (fun y => a y * b y) := ha.smul hb

lemma fst {l : Var (V 3 → E × F)} (h : Sawn P W l) : Sawn P W (fun y => (l y).1) where
  cd := h.cd.fst
  get hs := (h.get hs).fst.congr (here_all (coeff_clm (.fst ℝ E F) h.cd).symm)

lemma snd {l : Var (V 3 → E × F)} (h : Sawn P W l) : Sawn P W (fun y => (l y).2) where
  cd := h.cd.snd
  get hs := (h.get hs).snd.congr (here_all (coeff_clm (.snd ℝ E F) h.cd).symm)

lemma pair {h : Var (V 3 → F)} (hf : Sawn P W f) (hh : Sawn P W h) :
    Sawn P W (fun y => (f y, h y)) where
  cd := hf.cd.prodMk hh.cd
  get hs := ((hf.get hs).pair (hh.get hs)).congr (here_all Prod.ext
    (coeff_clm (.fst ℝ E F) (hf.cd.prodMk hh.cd))
    (coeff_clm (.snd ℝ E F) (hf.cd.prodMk hh.cd)))

variable [Fintype ι] {l : Var (V 3 → ι → E)}

lemma app (h : Sawn P W l) (i : ι) : Sawn P W (fun y => l y i) where
  cd := contDiffAt_pi.mp h.cd i
  get hs := ((h.get hs).app i).congr (here_all (coeff_apply h.cd i).symm)

lemma pi (h : ∀ i, Sawn P W (fun y => l y i)) : Sawn P W l where
  cd := contDiffAt_pi.mpr fun i => (h i).cd
  get hs := Comp.pi_fixed fun i => ((h i).get hs).congr
    (here_all coeff_apply (contDiffAt_pi.mpr fun j => (h j).cd) i)

lemma sum [CoordSpace E] {u : Var (ι → V 3 → E)} (h : ∀ i, Sawn P W (u i)) :
    Sawn P W (fun y => ∑ i, u i y) where
  cd := .sum fun i _ => (h i).cd
  get hs := (Comp.sum_univ _ (fun i => (h i).get hs)).congr
    (here_all (coeff_sum (fun i _ => (h i).cd)).symm)

variable {k : Type} [Fintype k] {A : Var (V 3 → Matrix ι k E)}

lemma entry (h : Sawn P W A) (i : ι) (j : k) : Sawn P W (fun y => A y i j) :=
  (app h i).app j

lemma matrix (h : ∀ i j, Sawn P W (fun y => A y i j)) : Sawn P W A :=
  pi (fun i => pi (h i))

lemma mat {j : Type} [Fintype j] {a : Var (V 3 → Matrix ι j ℝ)} {b : Var (V 3 → Matrix j k ℝ)}
    (ha : Sawn P W a) (hb : Sawn P W b) : Sawn P W (fun y => a y * b y) :=
  matrix fun i t => sum fun z => (ha.entry i z).mul (hb.entry z t)

lemma push {b : Var Slice} {j : Var (V 3 → Jet2 (V 4))}
    (hb : Sawn P W b) (hj : Sawn P W j) : Sawn P W (fun y => (b y).push (j y)) := by
  have hbox : Sawn P W (fun y => boxJet (b y).a (j y).2) :=
    sum fun l => sum fun m => (hb.fst.entry l m).smul ((hj.snd.app l).app m)
  have h (l m) := (hj.fst.snd.app l).app m
  have hJ : Sawn P W (fun y => (j y).1.jac) := matrix fun m l => h l m
  exact pair ((hJ.mat hb.fst).mat (matrix h))
    (pair (pi fun m => (sum fun l => (h l m).smul (hb.snd.fst.app l)).add
      ((hbox.app m).smul (const Comp.mat_one))) hb.snd.snd)

lemma proj (i : Fin 3) : Sawn P W (fun y => y i) where
  cd := (contDiff_apply ℝ ℝ i).contDiffAt
  get {s} _ := by
    simp_rw [← mon_singleton i, coeff_mon]
    by_cases h : Ev (s = {i})
    · exact Comp.one.congr (here_all (ite_eq_left ¡h).symm)
    · exact Comp.zero.congr (here_all (ite_eq_right ¡(ev_not.mpr h)).symm)

lemma delta (i j : Fin 4) : Sawn P W (E := ℝ) (fun _ => if i = j then 1 else 0) := by
  by_cases h : i = j
  · simp_rw [ite_eq_left h]; exact const Comp.one
  · simp_rw [ite_eq_right h]; exact const Comp.zero

lemma append {n : ℕ} {t : Var (V 3 → ℝ)} {x : Var (V 3 → V n)}
    (ht : Sawn P W t) (hx : Sawn P W x) : Sawn P W (fun y => tx (t y) (x y)) :=
  pi (Fin.cases ht (fun j => by simp_rw [tx_succ]; exact hx.app j))

lemma drift {r : Var Rates} (hr : Comp P W r) : Sawn P W (fun _ => r.drift4) :=
  append (const Comp.zero) (append (const hr.fst) (const hr.snd.fst))

lemma unroll {r : Var Rates} (hr : Comp P W r) :
    Sawn P W (fun y => j2 (r.unroll 0) (tx 0 y)) := by
  have dn (i) : Sawn P W (fun _ => -r.drift4 i) := by
    simpa only [neg_one_mul] using (const Comp.one.neg).mul ((drift hr).app i)
  have h : Sawn P W (fun y => r.unroll 0 (tx 0 y)) := by
    refine pi fun i => ?_
    simp_rw [Rates.unroll_apply, Rates.dil4, tx_zero, sub_self, zero_mul, Real.exp_zero, one_mul]
    exact (append (const Comp.zero) (pi proj)).app i
  have hd (j i) : Sawn P W (fun y => pd j (r.unroll 0) (tx 0 y) i) := by
    simp_rw [Rates.pd_unroll, Rates.dil4, tx_zero, sub_self, zero_mul, Real.exp_zero, mul_one]
    exact (((delta ..).mul (dn i)).mul (h.app i)).add (delta ..)
  unfold j2 j1 hess
  refine pair (pair h (pi fun j => pi (hd j))) (pi fun k => pi fun j => pi fun i => ?_)
  simp_rw [Rates.pd_pd_unroll, Rates.dil4, tx_zero, sub_self, zero_mul, Real.exp_zero, mul_one]
  exact (((delta ..).mul (dn i)).mul (hd k i)).add ((delta ..).mul ((delta ..).mul (dn i)))

variable {n : Hy ℕ}

lemma model {u : Vars (Copy n)} (hu : Comp P W u) : Sawn P W (Jar.model u 0) where
  cd := Jar.cd_model contDiffAt_const contDiffAt_const contDiffAt_id
  get {s} _ := by
    unfold Jar.model
    simp_rw [sub_zero]
    by_cases h : Ev (s ∈ through (Fin 3) n)
    · let x : [UIdx] → through (Fin 3) n :=
        fun [_] => if h : s ∈ through _ n then ⟨s, h⟩ else default
      exact (hu.app x).congr (here_all by simp only [x, dite_eq_left ¡h]; exact (coeff_unpack u _).symm)
    · exact Comp.zero.congr (here_all (isPolyOn_unpack.coeff_zero ¡(ev_not.mpr h)).symm)
end Sawn

variable {n : Hy ℕ} {r : Var Rates} {u : Vars (Copy n)}

lemma std_through {k : ℕ} (hn : Std k n) (s : [UIdx] → through (Fin 3) n) : Std k s.val :=
  (hn.map (fun n => (through (Fin 3) n : Set _))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) (.of_forall s.property)

lemma recordPaid (hn : Std P.stage n) (hr : Comp P W r) (hu : Comp P W u) :
    Comp P W (record r u) := by
  unfold record trace
  simp_rw [Jar.jar_zero_eq_pack]
  exact Comp.pi fun s => ((Sawn.model hu).push (Sawn.unroll hr)).get (std_through hn s)

lemma piecePaid {s : Hy (Multiset (Fin 3))} (hs : Std P.k s)
    {l : Var (LC SymIx ℝ)} (hl : Comp P W l) (j : Fin 3) :
    CompW P W (piece s l j) := by
  have hf : Comp P W ((fact s : ℝ)⁻¹) := by
    simpa only [Rat.cast_inv, Rat.cast_natCast] using
      Comp.rat_std (P := P) (W := W) ((hs.mono P.early.le).map fun t => ((fact t : ℚ)⁻¹))
  simp_rw [Indicial.piece, Finset.sum_apply, Pi.single_apply]
  refine CompW.sum_univ _ fun k => ?_
  by_cases h : j = k.time
  · simp_rw [ite_eq_left h]
    refine (CompW.single (hs.map k.mono) ?_).smul hf
    cases k with
    | second i j => exact (hl.fst.entry i j).smul Comp.mat_one
    | first i => exact hl.snd.fst.app i
    | constant => exact hl.snd.snd
  · simp_rw [ite_eq_right h]
    exact CompW.zero

lemma rawPaid (hn : Std P.k n) (hu : Comp P W u) (j : Fin 3) :
    CompW P W (raw u j) := by
  refine CompW.intro (hn.map (· + 2)) (here_all depth_raw ..) fun t _ => ?_
  simp_rw [raw, Finset.sum_apply, WOp.coeff_sum]
  exact Comp.sum_univ_std
    ((hn.mono P.early.le).map fun n => Fintype.card (through (Fin 3) n))
    _ fun s => (piecePaid (std_through hn s) (hu.app s) j).coeff t
public theorem symbolPaid : SymbolPaid where
  code hn hr he hu j := by
    have a := rawPaid hn (recordPaid (hn.mono (Plan.early _).le) hr hu)
    have b := hr.drift_rate
    unfold Indicial.code Indicial.stamp
    refine (CompW.mul (CompW.letter (.const _)) ?_).smul he.neg
    fin_cases j
    · exact ((a 0).add ((a 1).smul b)).add ((a 2).smul (b.pow 2))
    · exact (a 1).add ((a 2).smul (Comp.ofNat.mul b))
    · exact a 2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Flywheel.symbolPaid

/-! ## Table definitions -/

@[expose] public section
open scoped Ultra.UPar
section
open SmoothBranching.Extensions

open Ultra Feas Low SmoothBranching.Frame Ultra.Frame Cusp Cusp.Indicial Weyl EAlg WJ
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
  Cusp.Fast Weyl.Fast
open Param Stab Cal Bridge ShellGeo

attribute [local instance] hab

@[upar_def] def spurs : Hy ℕ := giant 1245

/-! Everywhere linear spatial jet operator. -/

def clear (n : ℕ) : Submodule ℝ Slice where
  carrier := {f | ContDiffAt ℝ n f 0}
  zero_mem' := show ContDiffAt ℝ n _ 0 from contDiffAt_const
  add_mem' {a b} ha hb := show ContDiffAt ℝ n (fun y => a y + b y) 0 from ContDiffAt.add ha hb
  smul_mem' a x h := show ContDiffAt ℝ n (fun y => a • x y) 0 from
    (show ContDiffAt ℝ n x 0 from h).const_smul a

def tap (n : ℕ) : clear n →ₗ[ℝ] Copy n where
  toFun f := jar n f.val 0
  map_add' f g := Jar.jar_add f.property g.property
  map_smul' c _ := Jar.jar_smul c

def draw (n : ℕ) : Slice →ₗ[ℝ] Copy n := (tap n).exists_extend.choose

lemma draw_eq {n : ℕ} {l : Slice} (h : ContDiffAt ℝ n l 0) : draw n l = jar n l 0 :=
  DFunLike.congr_fun (tap n).exists_extend.choose_spec ⟨l, h⟩

abbrev Ink := V 4 → LC SymIx ℝ

def soup (n : ℕ) (f : Ink) (t : ℝ) : Copy n := draw n fun y => f (tx t y)

def stampInk (n : ℕ) (r : Frame.Rates) (m : ℝ → ℝ) : Ink →ₗ[ℝ] Symbols where
  toFun f j t := Indicial.code r (m t)⁻¹ (soup n f t) j
  map_add' f g := by
    funext j t
    simp only [soup, Pi.add_apply]
    rw [show (fun y => f (tx t y) + g (tx t y)) = (fun y => f (tx t y)) + (fun y => g (tx t y)) from rfl,
      map_add, (lin_code _ _).map_add]; rfl
  map_smul' c f := by
    funext j t
    simp only [soup, Pi.smul_apply]
    rw [show (fun y => c • f (tx t y)) = c • (fun y => f (tx t y)) from rfl,
      map_smul, (lin_code _ _).map_smul]; rfl

section
variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]

def stampOn : Hy (Plate → Ink →ₗ[ℝ] Symbols) :=
  fun z => stampInk spurs (inp z).r (mixer z)

def nominal : Hy (Plate → Symbols) := fun z => stampOn z (act z)

def slope : Hy (Plate → Fld →ₗ[ℝ] Symbols) := fun z => (stampOn z).comp (dab z)

end

lemma cd_slice {f : Ink} {t : ℝ} {x} {n : ℕ} (h : ContDiffAt ℝ n f (tx t x)) :
    ContDiffAt ℝ n (fun y => f (tx t y)) x :=
  h.comp x (contDiffAt_const.tx contDiffAt_id)

open _root_.Filter Topology

private lemma pds_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {t : ℝ} {x : V 3} (l : List (Fin 3))
    (h : ContDiffAt ℝ l.length f (tx t x)) :
    pds l (fun y => f (tx t y)) x = pds (l.map Fin.succ) f (tx t x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have d : ContDiffAt ℝ 1 (pds (l.map Fin.succ) f) (tx t x) :=
      h.pds _ (by simp [add_comm])
    have e := (continuousAt_const.tx continuousAt_id).eventually (h.eventually (by simp))
    have e' : pds l (fun y => f (tx t y)) =ᶠ[𝓝 x] (fun y => pds (l.map Fin.succ) f (tx t y)) :=
      e.mono fun y hy => ih (hy.of_le (by exact_mod_cast Nat.le_succ _))
    exact e'.pd_eq.trans (pd_tx_right (d.differentiableAt (by decide)) i)

lemma soup_eq {f : Ink} {t : ℝ} {n : ℕ} (h : ContDiffAt ℝ n f (tx t 0)) (s) :
    soup n f t s = pds (s.val.toList.map Fin.succ) f (tx t 0) := by
  have a : s.val.toList.length ≤ n := by simpa using SmoothBranching.Taylor.mem_through.mp s.property
  rw [soup, draw_eq (cd_slice h)]
  exact pds_right _ (h.of_le (by exact_mod_cast a))

section
variable {b : Budget} {k : Hy ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma jet_tx {t : Hy (E → ℝ)} {y : Hy (E → V 3)} {x : Hy E}
    (ht : JetAt b k 1 t x) (hy : JetAt b k 1 y x) :
    JetAt b k 1 (fun a => tx (t a) (y a)) x :=
  .pi (Fin.cases ht (fun i => by simp_rw [tx_succ]; exact hy.apply i))

lemma jet_sub (x : Hy E) : JetAt b k 1 (fun y => y - x) x := by
  simp_rw [sub_eq_neg_add]
  exact JetAt.comp_add_left (f := fun y => y) (-x)
    (JetAt.id (by simp only [neg_add_cancel, norm_zero]; exact .zero))

variable {a t : Hy ℝ} {f : Hy Ink}

lemma jet_slice {y : Hy (V 3)} (h : JetAt b k a f (tx t y)) (hk : b.PowClosed k) :
    JetAt b k a (fun x => f (tx t x)) y := by
  refine h.comp_centered (f := fun x => tx t x) ?_ hk
  simp_rw [← tx_sub, sub_self]
  exact jet_tx .zero (jet_sub y)

lemma jet_soup {n : Hy ℕ} (h : JetAt b (k + n) a f (tx t 0)) (hk : b.PowClosed k) :
    VJet b k a (soup n f) t := by
  refine .pi fun s => JetAt.vJet ?_
  let l : Hy (List (Fin 4)) := s.val.toList.map Fin.succ
  have le : Ev (k + l.length ≤ k + n) :=
    .of_forall (fun [_] => by simpa [l] using SmoothBranching.Taylor.mem_through.mp s.property)
  refine ((JetAt.pds l (h.of_le le)).comp_centered (f := fun u => tx u 0) ?_ hk).congr ?_
  · simp_rw [← tx_sub, sub_self]
    exact jet_tx (jet_sub t) .zero
  · have c := (h.of_le (j := n) (.of_forall (Nat.le_add_left ..))).cd
    exact filter_all _ =>
      ((continuousAt_id.tx continuousAt_const).eventually ((¡c).eventually (by simp))).mono
        fun u hu => soup_eq hu s
end

lemma warm_lim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : Hy E} (h : ‖x‖ ≲[Budget.level YY] 1) :
    VWarm YY (fun _ => True) x := by
  obtain ⟨y, s, e, d⟩ := Warm.of_lim h
  exact ⟨y, s.vStd, e, by simpa only [dist_eq_norm] using d⟩

/-! ### Applying linear devices with smooth parameters -/
section
variable {X E F : Hy Type}
  [∀ [UIdx], NormedAddCommGroup X] [∀ [UIdx], NormedSpace ℝ X]
  [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
  [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]

structure Rod (k : Hy ℕ) (p : Family (X → Prop)) (r : Family (X → E →L[ℝ] F)) : Prop where
  std : VStdFun YY r
  cd : Ev (∀ x, p x → ContDiffAt ℝ k r x)

variable [Scale] {k : Hy ℕ} {p : Family (X → Prop)} {r : Family (X → E →L[ℝ] F)}

omit [Scale] [∀ [UIdx], NormedSpace ℝ E] [∀ [UIdx], NormedSpace ℝ F] in
lemma fst_lim {v : Family (E × F)} (h : ‖v‖ ≲[Budget.level YY] 1) :
    ‖v.1‖ ≲[Budget.level YY] 1 :=
  .norm_of_le (.of_forall (norm_fst_le ..)) h

lemma Rod.jet {g : Family (ℝ → X)} {v : Family (ℝ → E)} {t a : Hy ℝ}
    (h : Rod k p r) (sk : Std YY k) (w : VWarm YY p (g t))
    (j : VJet sub k 1 g t) (l : VJet sub k a v t) :
    VJet sub k a (fun u => r (g u) (v u)) t := by
  have b := (w.vJet h.std sk h.cd).mono_budget level_le_sub
  simpa only [one_mul] using
    (j.comp_left b (sub_powers sk)).clm_apply l (sub_powers sk)

lemma strict_mul {a b : Hy ℝ} (h : a ≺[powb] 1) (g : b ≲[powb] 1) : a * b ≺[powb] 1 := by
  simpa only [one_mul] using h.mul_bound g (.of_forall one_ne_zero)

lemma strict_le {a b : Hy ℝ} (h : b ≺[powb] 1) (e : Ev (0 ≤ a ∧ a ≤ b)) : a ≺[powb] 1 :=
  (Budget.Bound.of_le (filter_all _ => (¡e).1) (filter_all _ => (¡e).2)).trans_strict h

omit [∀ [UIdx], NormedSpace ℝ E] [∀ [UIdx], NormedSpace ℝ F] in
lemma strict_pair {x y : Family E} {u v : Family F} (a : ‖x - y‖ ≺[powb] 1)
    (b : ‖u - v‖ ≺[powb] 1) : ‖(x, u) - (y, v)‖ ≺[powb] 1 :=
  strict_le (a.add b) (.of_forall
    ⟨norm_nonneg _, max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))⟩)

lemma Rod.strict {x y : Family X} {u v : Family E} (h : Rod 1 p r)
    (w : VWarm YY p x) (c : ‖x - y‖ ≺[powb] 1) (d : ‖u - v‖ ≺[powb] 1)
    (b : ‖v‖ ≲[powb] 1) :
    ‖r x u - r y v‖ ≺[powb] 1 := by
  have cd := h.cd
  have g := ((w.lip h.std (by simpa using cd) (c.antitone level_le_powb)).mono level_le_powb).trans_strict c
  have a := (w.limited h.std (filter_all _ => fun z hz => ((¡cd) z hz).continuousAt)).mono level_le_powb
  refine strict_le ((strict_mul d a).add (strict_mul g b)) (.of_forall ?_)
  intro
  refine ⟨norm_nonneg _, (norm_sub_le_norm_sub_add_norm_sub _ (r x v) _).trans ?_⟩
  rw [← map_sub, mul_comm]
  exact add_le_add ((r x).le_opNorm _) ((r x - r y).le_opNorm v)

end

lemma cd_clm {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} {r : X → E →L[ℝ] F} {x : X}
    (h : ContDiffAt ℝ (k+1) (fun z : X × E => r z.1 z.2) (x, 0)) :
    ContDiffAt ℝ k r x := by
  have a := ContDiffAt.fderiv (f := fun y => (r y : E → F)) (g := fun _ => 0) h
    contDiffAt_const le_rfl
  simpa using a

def rod (n : ℕ) (x : Frame.Rates × ℝ) : Copy n →L[ℝ] Triple :=
  ((lin_code x.1 x.2).mk' _).toContinuousLinearMap

lemma spurs_std : Std YY spurs := by upar

lemma mapClm {Θ : Type} {θ : Hy Θ} {X E F : Θ → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (s : Std YY θ) (r : ∀ i, X i → E i →L[ℝ] F i) :
    VStdFun YY (r θ) := s.vMap_fun r

lemma rod_ok (k : Hy ℕ) : Rod k (fun _ => True) (rod spurs) where
  std := mapClm spurs_std rod
  cd := .of_forall fun _ _ => cd_clm
    (cdAt_app₃ Indicial.code cd_code contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd)

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]

def torque : Hy (Plate → ℝ → Frame.Rates × ℝ) :=
  fun s t => ((inp s).r, (mixer s t)⁻¹)

section
variable [Scale]

@[upar_def] def teeth : Hy ℕ := pulseJets + 100
omit [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Scale] in
lemma teeth_std : Std YY teeth := by upar

/-- Reader control over the alignment footprint. -/
structure ClearInk (s : Hy Plate) (f : Hy Ink) (a t : Hy ℝ) : Prop where
  std : Std YY a
  jet {y : Hy (V 3)} : Ev (dome s (tx t y)) → Jet (teeth + spurs) 0 a f (tx t y)

variable [Device] [Engine] {s z : Hy Plate} {a t : Hy ℝ} {f g : Hy Ink} {m : Hy Fld}

lemma ink_act (h : FrameCase s) (t : Hy ℝ) : ClearInk s (act s) 0 t where
  std := .const 0
  jet e := Jet.zero_iff.mpr (by
    simp_rw [Real.rpow_zero]
    exact ((h.act e).mono_budget level_le_sub).of_le (by upar))

lemma ink_dab (h : FrameCase s) (hm : SlopeInput m a t) : ClearInk s (dab s m) a t where
  std := hm.1
  jet {y} e := ((h.dab (x := tx t y) hm e).2.of_le (by upar))

lemma jet_torque (h : FrameCase s) (t : Hy ℝ) :
    VJet (Budget.level YY) teeth 1 (torque s) t :=
  (VJet.const (fst_lim (h.warm t).lim)).prodMk
      ((h.mix_inv t).vJet.of_le (by upar))

lemma dome_zero (h : FrameCase s) (t : Hy ℝ) : Ev (dome s (tx t 0)) :=
  filter_all _ => by simpa [dome] using (¡h.live).reg.pos.le

lemma dome_tiny (h : FrameCase s) (t : Hy ℝ) {y : Hy (V 3)} (d : ‖y‖ ≺[Budget.level YY] 1) :
    Ev (dome s (tx t y)) := by
  have b := (d.trans_bound h.cut.2).strict
  exact filter_all _ => by simpa [dome, abs_of_pos (¡h.live).reg.pos] using (¡b.lt).le

lemma ClearInk.soup (hf : ClearInk s f a t) (h : FrameCase s) :
    VJet sub teeth (hh ^ a) (soup spurs f) t :=
  jet_soup (Jet.zero_iff.mp (hf.jet (dome_zero h t))) (sub_powers teeth_std)

lemma ClearInk.stamp (hf : ClearInk s f a t) (h : FrameCase s) (j : Hy (Fin 3)) :
    Jet teeth 0 a (stampOn s f j) t :=
  let g := jet_torque h t
  let d := (rod_ok _).jet teeth_std (warm_lim g.val) (g.mono_budget level_le_sub) (hf.soup h)
  Jet.zero_iff.mpr (d.apply j).jetAt

omit [Device] [Engine] in
lemma ClearInk.slice (hf : ClearInk s f a t) {y : Hy (V 3)} (e : Ev (dome s (tx t y))) :
    Jet (teeth + spurs) 0 a (fun x => f (tx t x)) y :=
  Jet.zero_iff.mpr (jet_slice (Jet.zero_iff.mp (hf.jet e)) (sub_powers (by upar)))

lemma soup_twin [Fact Scale.Ok] (h : FrameCase s) (k : FrameCase z)
    (hf : ClearInk s f a t) (hg : ClearInk z g a t)
    (c : ∀ y : Hy (V 3), Ev (dome s (tx t y)) → ‖f (tx t y) - g (tx t y)‖ ≺[powb] 1) :
    ‖soup spurs f t - soup spurs g t‖ ≺[powb] 1 := by
  refine scaleOk.negl_iff.mpr fun q sq => ?_
  have d : Jet spurs 0 q ((fun x => f (tx t x)) - fun x => g (tx t x)) 0 := by
    refine jet_negl spurs_std (.const 0) hf.std ?_
      (fun y e => c y (dome_tiny h t (by simpa using e.tiny))) sq
    intro y e
    have b : ‖y‖ ≺[Budget.level YY] 1 := by simpa using e.tiny
    exact ((hf.slice (dome_tiny h t b)).sub (hg.slice (dome_tiny k t b))).of_le (by upar)
  have b := Jet.zero_iff.mp d
  refine Budget.Bound.norm_of_le (filter_all _ => have bc := ¡b.cd; ?_) b.bound
  rw [soup, soup, ← map_sub, draw_eq bc]
  exact (pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr
    (fun i => norm_pds_le_jnorm bc (by simpa using SmoothBranching.Taylor.mem_through.mp i.property))

lemma mix_ne (h : FrameCase s) (t : Hy ℝ) : Ev (mixer s t ≠ 0) :=
  (h.mixed t).2.nz (.of_forall one_ne_zero)

lemma torque_twin (h : FrameCase s) (k : FrameCase z) (l : FrameTwin s z)
    (t : Hy ℝ) : ‖torque s t - torque z t‖ ≺[powb] 1 := by
  have b := l.act (dome_zero h t)
  have w : ‖mixer s t - mixer z t‖ ≺[powb] 1 := by
    refine strict_le (strict_mul b (.const ‖(-2 : ℝ)‖)) (.of_forall ?_)
    intro
    refine ⟨norm_nonneg _, ?_⟩
    rw [mixer, mixer, ← mul_sub, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (Matrix.norm_entry_le_entrywise_sup_norm
      (act s (tx t 0) - act z (tx t 0)).1).trans (norm_fst_le ..)
  have i := (h.mix_inv t).val.mono level_le_powb
  have j := (k.mix_inv t).val.mono level_le_powb
  unfold torque
  refine strict_pair l.rates (strict_le (strict_mul w (i.mul_left j)) ?_)
  exact filter_all _ => ⟨norm_nonneg _, by
    rw [inv_sub_inv ¡(mix_ne h t) ¡(mix_ne k t), div_eq_mul_inv, mul_inv, norm_mul, norm_mul,
      norm_sub_rev]⟩

section
variable [Fact Scale.Ok]

lemma stamp_twin (h : FrameCase s) (k : FrameCase z) (l : FrameTwin s z)
    (hf : ClearInk s f a t) (hg : ClearInk z g a t)
    (c : ∀ y : Hy (V 3), Ev (dome s (tx t y)) → ‖f (tx t y) - g (tx t y)‖ ≺[powb] 1)
    (j : Hy (Fin 3)) :
    ‖stampOn s f j t - stampOn z g j t‖ ≺[powb] 1 := by
  have e := (rod_ok 1).strict (warm_lim (jet_torque h t).val) (torque_twin h k l t)
    (soup_twin h k hf hg c)
    (((hg.soup k).val.mono sub_le_powb).trans (scaleOk.powb_rpow hg.std).1)
  exact strict_le e (.of_forall ⟨norm_nonneg _, norm_le_pi_norm
    (rod _ (torque s t) (soup spurs f t) - rod _ (torque z t) (soup spurs g t)) j⟩)

lemma nominal_twin (h : FrameCase s) (k : FrameCase z) (l : FrameTwin s z)
    (t : Hy ℝ) (j : Hy (Fin 3)) : ‖nominal s j t - nominal z j t‖ ≺[powb] 1 :=
  stamp_twin h k l (ink_act h t) (ink_act k t) (fun _ => l.act) j

lemma slope_twin (h : FrameCase s) (k : FrameCase z) (l : FrameTwin s z)
    (hm : SlopeInput m a t) (j : Hy (Fin 3)) :
    ‖slope s m j t - slope z m j t‖ ≺[powb] 1 :=
  stamp_twin h k l (ink_dab h hm) (ink_dab k hm)
    (fun y => l.dab (x := tx t y) hm) j

end

/-! ### Algebraic support -/

lemma ClearInk.as_write (hf : ClearInk s f a t) (h : FrameCase s) :
    Ev (∀ j, stampOn s f j t =
      write (inp s).r spurs (mixer s t) (fun y => f (tx t y)) j) := by
  have e := ((hf.slice (dome_zero h t)).of_le (j := spurs) (by upar)).cd
  exact filter_all _ => fun j => by
    rw [write_eq_code _ _ ¡e, ← draw_eq ¡e]
    rfl

lemma valid_rate (h : FrameCase s) : Ev ((inp s).r.Valid turf.a) :=
  filter_all _ => (¡h.live).reg.bright.valid

lemma motion (h : FrameCase s) : Ev ((inp s).Motion Set.univ) := by
  have b : Ev (2 ≤ turf.xt / 20) := by
    unfold Turf.xt
    simp_rw [Nat.le_div_iff_mul_le (by decide : 0 < 20),
      Nat.le_div_iff_mul_le (by decide : 0 < 100000)]
    upar
  exact filter_all _ =>
    let τ := ¡h.live; ⟨⟨τ.reg.toFine, τ.reg.base⟩, τ.law, τ.slots.of_le ¡b⟩

lemma nominal_eq (h : FrameCase s) (t : Hy ℝ) :
    Ev (∀ j, nominal s j t = write (inp s).r spurs (-2 * ((inp s).alc (tx t 0)).w)
      (fun y => (inp s).alc (tx t y)) j) := by
  exact filter_all _ => fun j => by
    have g := (¡h.agree) _ ¡(dome_zero h t)
    rw [nominal, (¡((ink_act h t).as_write h)) j, mixer, g.self_of_nhds]
    exact congrFun (write_congr _ _ _ ((continuousAt_const.tx continuousAt_id).eventually g)) _

lemma nominal_gain [SupportAPI] [AlignAPI] [LocatorAPI] (h : FrameCase s) (t : Hy ℝ) :
    Ev (∀ j, (nominal s j t - Indicial.base (ShellGeo.conn s t) j).On
      (fun u => 0.01 * α ≤ u.gain (inp s).r.weight)) := by
  have b : Ev (turf.a ≤ spurs) := by upar
  have d : Ev (spurs ≤ N turf) := by unfold N; upar
  have c : Ev (spurs ≤ 50 * N turf) := by unfold N; upar
  have a : Ev (0.01 * α ≤ 0.47 * turf.α * ((1 : ℕ) : ℝ)) := by unfold Turf.α; upar
  exact filter_all _ => fun j => by
    rw [(¡(nominal_eq h t)) j]
    have l := AlignAPI.aligned ¡turf_valid ((¡(motion h)).lamp ¡turf_valid) (Set.mem_univ t)
    exact (SupportAPI.overtone ¡turf_valid ¡(valid_rate h) ¡b ¡d
      (l.cd.of_le (Nat.cast_le.mpr ¡c)) l.pattern l.w_neg.ne j).mono
        (fun _ g => (¡a).trans (g.2 _ ¡(valid_rate h)))

lemma slope_gain [SupportAPI] (h : FrameCase s) (t : Hy ℝ) (m : Hy Fld) :
    Ev (∀ j, (slope s m j t).On (fun u => -1 ≤ u.gain (inp s).r.weight)) :=
  filter_all _ => fun j => SupportAPI.stamp ¡(valid_rate h) _ _ _ j

end

lemma stamp_depth :
    Ev (∀ s f j t, (stampOn s f j t).depth ≤ ellDepth) := by
  have b : Ev (spurs + 3 ≤ ellDepth) := by upar
  exact filter_all _ => fun _ _ _ _ => (depth_code ..).trans ¡b

lemma place_rates [Playback] [Play.Plant] : Ev (∀ s, Low.rates s = (inp s).r) :=
  filter_all _ => congrFun (¡Play.Plant.rates)

/-! ### Executing both tables -/

section
variable [Device] [Engine] [Session]
local notation "P" => plan Precision.low

/-- Samples and clearances for constructing a coefficient stack. -/
structure PaidInk (W : Work) (s : Var Plate) (f : Var Ink) (t : Var ℝ) : Prop where
  case' [Point] : Active W → FrameCase s
  clear [Point] : Active W → ClearInk s f 0 t
  sample (y : Var (V 3)) : Comp P W y → Here W (dome s (tx t y)) →
    Comp P W (f (tx t y))

variable {W : Work} {s : Var Plate} {f : Var Ink} {c t : Var ℝ}

lemma PaidInk.soup (h : PaidInk W s f t) : Comp P W (soup spurs f t) := by
  let l : Var Slice := fun y => f (tx t y)
  have ok : Std (plan .low).k spurs := by
    change Std ReaderLvl _
    upar
  suffices b : Comp P W (jar spurs l 0) by
    refine b.congr (.of fun a => ?_)
    have d := (((h.clear a).slice (dome_zero (h.case' a) t)).of_le (j := spurs) (by upar)).cd
    exact filter_all _ => (draw_eq ¡d).symm
  have le : Budget.level YY ≤ Budget.level (P).stage := Budget.level_mono YY_le_TicketLvl
  refine Comp.pi fun i => Comp.pds_std l ((std_through ok i).map Multiset.toList) ?_ ?_
  · intro _ a y b
    have j := Jet.zero_iff.mp ((h.clear a).slice (dome_tiny (h.case' a) t (b.antitone le)))
    simp_rw [Real.rpow_zero] at j
    simp_rw [zero_add]
    refine (j.mono_budget (Precision.sub_le _)).of_le ?_
    have g : Ev (spurs + 1 ≤ teeth + spurs) := by upar
    exact filter_all _ => (Nat.succ_le_succ
      (by simpa using SmoothBranching.Taylor.mem_through.mp i.property)).trans ¡g
  · intro y d b
    simp_rw [zero_add]
    exact h.sample y d (.of fun a => dome_tiny (h.case' a) t ((b a).antitone le))

lemma paid_act (e : FrameExec W c s) (h : ∀ [Point], Active W → FrameCase s)
    (ht : ValidTime W c t) : PaidInk W s (act s) t where
  case' := h
  clear a := ink_act (h a) t
  sample y d b := e.act (x := tx t y) ht (by simpa using d) b

lemma paid_dab (e : FrameExec W c s) (h : ∀ [Point], Active W → FrameCase s)
    (ht : ValidTime W c t) {m : Var Fld} (hm : FieldExec W c m)
    (r : ∀ [Point], Active W → SlopeInput m 0 t) : PaidInk W s (dab s m) t where
  case' := h
  clear a := ink_dab (h a) (r a)
  sample y d b := e.dab (x := tx t y) ht (by simpa using d) b hm

lemma PaidInk.stamp [SymbolPaid] (h : PaidInk W s f t) (e : FrameExec W c s)
    (ht : ValidTime W c t) (j : Fin 3) : CompW P W (stampOn s f j t) := by
  have l := (paid_act e h.case' ht).sample 0 Comp.zero (.of fun a => dome_zero (h.case' a) t)
  have g : Comp P W (mixer s t) := Comp.ofNat.neg.mul (l.fst.entry 0 1)
  have d := g.inv (fun a =>
    ((h.case' a).mixed t).2.mono (level_le_sub.trans (Precision.sub_le _)))
  exact SymbolPaid.code (by change Std ReaderLvl spurs; upar) e.rates d h.soup j

end

end

/-! ## Reading the center and its variation

`sample` is the observation of a tangent at one instant.
`tilt` forms the tangent to the instantaneous center inputs (View)
from the sample; it accounts for displacement of the tip.
`shade` then forms the center variation in the Eulerian convention
(this includes compensation for coordinate motion).
`blackout` gives the result on the trajectory before cutting by depth.
-/

section

open Ultra Param Stab Feas Low Cal Cusp Weyl EAlg Bridge ShellGeo
open Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
  Cusp.Fast Weyl.Fast
sb_fix_matrix

attribute [local instance] redRead

private lemma strict_brief [Scale] {v w : Hy Cusp.Word} (h : ‖v - w‖ ≺[powb] 1) :
    ‖brief spurs v - brief spurs w‖ ≺[powb] 1 :=
  strict_le h (.of_forall ⟨norm_nonneg _, by rw [← map_sub]; exact WOp.norm_cut ..⟩)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def clutch (l : E →ₗ[ℝ] F) := l.toContinuousLinearMap

lemma linear_fd {l : E → F} (h : IsLinearMap ℝ l) (x) : fderiv ℝ l 0 x = l x :=
  DFunLike.congr_fun ((clutch (h.mk' _)).fderiv (x := 0)) x

end

section

variable {θ : Turf}

abbrev Sampled (θ : Turf) := Slots θ × Ten ℝ
abbrev Panel := WJ.Jet1 (Ten ℝ)

def sample (i : Input θ) (t : ℝ) : Body θ →ₗ[ℝ] Sampled θ where
  toFun v := (v.slots t, v.u.uncurry (i.tip t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tiltAux (j : Panel) : Sampled θ →ₗ[ℝ] View θ where
  toFun x := (0, x.1, x.2 + ∑ k, x.1.frame.pt 0 k • j.2 k)
  map_add' x y := by
    change (0, x.1 + y.1, x.2 + y.2 + ∑ k,
      (x.1.frame + y.1.frame).pt 0 k • j.2 k) = _
    rw [Input.lin_pt.map_add]
    simp [add_smul, Finset.sum_add_distrib, add_add_add_comm x.2 y.2]
  map_smul' c x := by
    change (0, c • x.1, c • x.2 + ∑ k, (c • x.1.frame).pt 0 k • j.2 k) = _
    rw [Input.lin_pt.map_smul]
    simp [mul_smul, smul_add, Finset.smul_sum]

def tilt (j : Panel) : Sampled θ →L[ℝ] View θ := clutch (tiltAux j)

lemma cd_tilt (j : Panel) (k : ℕ∞ω) : ContDiffAt ℝ k (tilt (θ := θ)) j :=
  cd_clm (contDiffAt_const.prodMk (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.add
    (.sum fun m _ => (contDiffAt_pi.mp
        (Frame.Slot.cd_pt contDiffAt_snd.fst.fst contDiffAt_const) m).smul
      (contDiffAt_pi.mp contDiffAt_fst.snd m)))))

def shade (w : View θ) : View θ →L[ℝ] Cusp.Word := fderiv ℝ w.dcenter 0

lemma shade_eq (ha : 1 ≤ θ.a) (w : View θ) (h : w.frame.OK) (v) :
    shade w v = w.dcenter v :=
  linear_fd (View.lin_dcenter ha h) v

lemma cd_shade [TransportAPI] (ha : 1 ≤ θ.a) (hθ : θ.Valid) {w : View θ} (h : w.Fine) :
    ContDiffAt ℝ ∞ shade w :=
  .fderiv (View.cd_dcenter ha h.ok (TransportAPI.smooth hθ h).cd_J) contDiffAt_const le_rfl

end

lemma head_large : Ev (1 ≤ turf.a) := by upar

lemma shade_ok [TransportAPI] (k : Hy ℕ) : Rod k (View.Fine (θ := turf)) shade where
  std := mapClm goodTurf.std @shade
  cd := filter_all _ => fun _ h => (cd_shade ¡head_large ¡turf_valid h).of_le (WithTop.coe_le_coe.mpr le_top)

lemma tilt_ok (k : Hy ℕ) : Rod k (fun _ => True) (tilt (θ := turf)) where
  std := mapClm goodTurf.std @tilt
  cd := .of_forall fun _ _ => cd_tilt _ _

lemma center_std : VStdFun YY (View.center (θ := turf)) :=
  goodTurf.std.vMap_fun @View.center

lemma center_cd [TransportAPI] (k : Hy ℕ) :
    Ev (∀ w : View turf, w.Fine → ContDiffAt ℝ k View.center w) :=
  filter_all _ => fun _ h =>
    (View.cd_center (TransportAPI.smooth ¡turf_valid h).cd_J).of_le
      (WithTop.coe_le_coe.mpr le_top)

section
variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]

def lamp : Hy (Plate → ℝ → Cusp.Word) :=
  fun s t => brief spurs ((inp s).center t)

def tiltMap : Family (Plate → ℝ → (Body turf →ₗ[ℝ] View turf)) :=
  fun s t => (tilt (tipField s t)).toLinearMap.comp (sample (inp s) t)

def blackout : Family (Plate → (Body turf →ₗ[ℝ] ℝ → Cusp.Word)) :=
  fun s => .pi fun t => (shade ((inp s).view t)).toLinearMap.comp (tiltMap s t)

@[instance_reducible] def screen : Play.Screen where
  halo := fun s => .pi fun t =>
    (brief spurs).comp ((LinearMap.proj t).comp (blackout s))

@[instance_reducible] def motor : Motor := mkMotor lamp nominal slope

attribute [local instance] screen motor

lemma tilt_formula [UIdx] (s : Plate) (w : Song turf) (hw : w.rates = 0) (t : ℝ) :
    tiltMap s t w.body = (inp s).dview w.tip t := by
  rw [Input.dview, fderiv_apply_eq_sum_pd]
  exact Prod.ext hw.symm rfl

variable [Device] [Engine]
section
variable [Scale] {s z : Hy Plate} {v u : Family (Body turf)} {t a : Hy ℝ}

lemma fine_view (h : FrameCase s) : Ev (∀ t, ((inp s).view t).Fine) :=
  filter_all _ => fun _ => (¡h.live).reg.toFine.view (Set.mem_univ _)

lemma blackout_eq (h : FrameCase s) : Ev (∀ t v, blackout s v t =
    ((inp s).view t).dcenter (tiltMap s t v)) :=
  filter_all _ => fun t _ => shade_eq ¡head_large _ ((¡(fine_view h)) t).ok _

lemma blackout_song (h : FrameCase s) : Ev (∀ w : Song turf, w.rates = 0 → ∀ t,
    blackout s w.body t = (inp s).dcenter w.tip t) :=
  filter_all _ => fun w hw t => by rw [(¡(blackout_eq h)) t, tilt_formula _ _ hw]; rfl

lemma halo_song (h : FrameCase s) : Ev (∀ w : Song turf, w.rates = 0 → ∀ t,
    Play.halo s w.body t = brief spurs ((inp s).dcenter w.tip t)) :=
  filter_all _ => fun w hw t => congrArg (brief spurs) ((¡(blackout_song h)) w hw t)

/-! ### Estimates in the physical frame -/

lemma warm_view (h : FrameCase s) (t : Hy ℝ) :
    VWarm YY View.Fine ((inp s).view t) :=
  (h.warm t).mono (.of_forall fun _ e => ⟨e.1, e.2.1, e.2.2⟩)

lemma tip_small (h : FrameCase s) :
    Ev (∀ t, rad (sp ((inp s).tip t)) ≤ 0.13) :=
  filter_all _ => fun t => by
    have l := ¡h.live
    have e : sp ((inp s).tip t) ∈ (inp s).footprint (take s).cut t :=
      ⟨0, Metric.mem_closedBall_self l.reg.pos.le, (sp_tx ..).symm⟩
    exact (l.foot _ (Set.mem_univ _) _ e).1.le.trans (by norm_num)

lemma jet_view (h : FrameCase s) (t : Hy ℝ) :
    VJet sub (kReader+1) 1 (inp s).view t :=
  (((VJet.const (fst_lim (h.warm t).lim)).prodMk ((h.slots t).prodMk (h.u t).vJet.fst)).mono_budget
    level_le_sub).of_le (by upar)

lemma jet_center [TransportAPI] (h : FrameCase s) (t : Hy ℝ) :
    Jet (kReader+1) 0 0 (inp s).center t := by
  have k : Std YY (kReader+1) := by upar
  have d := ((warm_view h t).vJet center_std k (center_cd _)).mono_budget level_le_sub
  rw [Jet.zero_iff]
  simp_rw [Real.rpow_zero]
  exact ((jet_view h t).comp_left d (sub_powers k)).jetAt

lemma jet_sample (h : FrameCase s) (b : Play.Bright t a v) :
    VJet sub (kReader+1) (hh ^ a) (fun τ => sample (inp s) τ v) t := by
  have e : Lim (t - t) := by simp_rw [sub_self]; exact .zero
  have l : VJet sub Play.brightOrder (hh ^ a) v.slots t :=
    ⟨filter_all _ => (¡b.cd).contDiffAt, b.slots t e⟩
  have d := Jet.zero_iff.mp (b.field ((inp s).tip t) e)
  exact (l.of_le (by upar)).prodMk ((d.of_le (by upar)).comp_centered
    (((h.tip t).mono_budget level_le_sub).of_le (by upar)) (sub_powers (by upar))).vJet

lemma jet_tilt (h : FrameCase s) (b : Play.Bright t a v) :
    VJet sub (kReader+1) (hh ^ a) (fun τ => tiltMap s τ v) t :=
  (tilt_ok _).jet (by upar) (warm_lim (h.u t).val)
    (((h.u t).vJet.mono_budget level_le_sub).of_le (by upar)) (jet_sample h b)

lemma jet_blackout [TransportAPI] (h : FrameCase s) (b : Play.Bright t a v) :
    Jet (kReader+1) 0 a (blackout s v) t :=
  Jet.zero_iff.mpr ((shade_ok _).jet (by upar) (warm_view h t) (jet_view h t) (jet_tilt h b)).jetAt

omit [Engine] in
lemma view_twin (l : FrameTwin s z) (t : Hy ℝ) :
    ‖(inp s).view t - (inp z).view t‖ ≺[powb] 1 :=
  strict_pair l.rates (strict_pair (l.slots t) (strict_le (l.u t) (.of_forall
    ⟨norm_nonneg _, norm_fst_le (tipField s t - tipField z t)⟩)))

lemma lamp_twin [TransportAPI] (h : FrameCase s) (l : FrameTwin s z) (t : Hy ℝ) :
    ‖lamp s t - lamp z t‖ ≺[powb] 1 := by
  have c := view_twin l t
  have d := (warm_view h t).lip center_std (by simpa using center_cd 1)
    (c.antitone level_le_powb)
  exact strict_brief ((d.mono level_le_powb).trans_strict c)

lemma sample_twin (h : FrameCase s) (l : FrameTwin s z) (b : Play.Bright t 0 u)
    (dq : ‖v.slots t - u.slots t‖ ≺[powb] 1)
    (df : ∀ y : Hy (V 3), Ev (rad y ≤ 0.13) → ‖v.u t y - u.u t y‖ ≺[powb] 1) :
    ‖sample (inp s) t v - sample (inp z) t u‖ ≺[powb] 1 := by
  have d : ‖u.u.uncurry ((inp s).tip t) - u.u.uncurry ((inp z).tip t)‖ ≲[sub]
      1 * ‖(inp s).tip t - (inp z).tip t‖ := by
    refine (Mic.of_zero ((l.tip t).antitone level_le_powb)).mean_value (fun x w => ?_)
    have j := Jet.zero_iff.mp ((b.field x w.time.lim).of_le (j := 0+1) (by upar))
    simp_rw [Real.rpow_zero] at j
    exact ⟨filter_all _ => (¡j.cd).differentiableAt (by simp), j.fderiv.val⟩
  simp_rw [one_mul] at d
  have c := (d.mono sub_le_powb).trans_strict (l.tip t)
  exact strict_pair dq (strict_le
    ((df _ (filter_all _ => (¡(tip_small h)) t)).add c)
    (.of_forall ⟨norm_nonneg _, norm_sub_le_norm_sub_add_norm_sub _ (u.u.uncurry ((inp s).tip t)) _⟩))

lemma halo_twin [TransportAPI] (h : FrameCase s) (k : FrameCase z) (l : FrameTwin s z)
    (b : Play.Bright t 0 u) (dq : ‖v.slots t - u.slots t‖ ≺[powb] 1)
    (df : ∀ y : Hy (V 3), Ev (rad y ≤ 0.13) → ‖v.u t y - u.u t y‖ ≺[powb] 1) :
    ‖Play.halo s v t - Play.halo z u t‖ ≺[powb] 1 := by
  have m := (tilt_ok _).strict (warm_lim (h.u t).val) (l.u t) (sample_twin h l b dq df)
    (by simpa using (jet_sample k b).val.mono sub_le_powb)
  have n := (shade_ok _).strict (warm_view h t) (view_twin l t)
    (show ‖tiltMap s t v - tiltMap z t u‖ ≺[powb] 1 from m)
    (by simpa using (jet_tilt k b).val.mono sub_le_powb)
  exact strict_brief n
end

omit [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Device] [Engine] in
lemma depth_brief : Ev (∀ w : Cusp.Word, (brief spurs w).depth ≤ ellDepth) := by
  have b : Ev (spurs ≤ ellDepth) := by upar
  exact filter_all _ => fun _ => (WOp.depth_le.mpr (WOp.on_cut _ _)).trans ¡b

lemma blackout_high [SupportAPI] [Scale] {s : Hy Plate} (h : FrameCase s) :
    Ev (∀ t v, (blackout s v t).On (fun m => -1 ≤ m.gain (inp s).r.weight)) :=
  filter_all _ => fun t _ => by
    rw [(¡(blackout_eq h)) t]; exact SupportAPI.dcenter ¡(valid_rate h) rfl _ _

theorem screenOk [Geo] [SupportAPI] [TransportAPI] : Play.ScreenOk where
  locality {_ z} hz := by
    exact filter_all _ => fun v u t q f => by
      have e : sample (inp z) t v = sample (inp z) t u :=
        Prod.ext q (f _ ((¡(tip_small (Geo.get hz))) t))
      exact congrArg (fun x => brief spurs (shade ((inp z).view t) (tilt (tipField z t) x))) e
  read h _ b := by
    let := Fact.mk h.ok
    refine ⟨?_, filter_all _ => (¡depth_brief) _, (jet_blackout (Geo.get h) b).word_cut _⟩
    exact filter_all _ => ((¡(blackout_high (Geo.get h))) _ _).cut _
  close h k d _ := halo_twin (Geo.get h) (Geo.get k) (Geo.twin h k d)

end

attribute [local instance] screen motor

/-! ### Execution at low precision -/

section
local notation "P" => plan Precision.low
variable [Session] {W : Work}

lemma comp_tx {n : ℕ} {t : Var ℝ} {y : Var (V n)} (ht : Comp P W t) (hy : Comp P W y) :
    Comp P W (tx t y) :=
  .pi_fixed (Fin.cases ht fun i => by simp_rw [tx_succ]; exact hy.app i)

lemma comp_tilt {j : Var Panel} {x : Vars (Sampled turf)} (hj : Comp P W j) (hx : Comp P W x) :
    Comp P W (tilt j x) := by
  have hs := hx.fst.fst
  have hp : Comp P W (x.1.frame.pt 0) := by
    simp_rw [Frame.Slot.pt, Frame.Slot.X_zero]
    exact comp_tx .zero (comp_tx ((hs.app (.ang ⟨0, by simp⟩)).congr
      (here_all by simpa using (x.1.frame.coeff_P ⟨0, by simp⟩).symm)) (.pi_fixed fun i => hs.app (.move i)))
  exact .pair .zero (hx.fst.pair (hx.snd.add
    (.sum_univ _ fun i => (hp.app i).smul (hj.snd.app i))))

lemma comp_brief {w : Var Cusp.Word} (h : ∀ m : Hy Mono, Comp P W (w.coeff m)) :
    CompW P W (brief spurs w) := by
  have d : Std (P).k spurs := by change Std ReaderLvl _; upar
  refine .intro d (here_all WOp.depth_le.mpr (WOp.on_cut _ _)) (fun m e => (h m).congr ?_)
  exact here_all ((WOp.coeff_cut _ w m).trans (ite_eq_left ¡e)).symm

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]
variable [Device] [Engine] {s : Var Plate} {c t : Var ℝ}

lemma valid_tip (e : FrameExec W c s) (h : ∀ [Point], Active W → FrameCase s)
    (ht : ValidTime W c t) : ValidPoint W c ((inp s).tip t) where
  near := ht.near
  rad := .of fun a => filter_all _ => ((¡(tip_small (h a))) t).trans (by norm_num)
  comp := (comp_tx ht.comp (e.tip ht)).congr (here_all by
    simp [Input.tip, Frame.Slot.pt, ← tx_sub])

omit [Engine] in
lemma comp_view (e : FrameExec W c s) (ht : ValidTime W c t) :
    Comp P W ((inp s).view t) :=
  e.rates.pair ((e.slots ht).pair (e.u ht).fst)

lemma comp_lamp [CenterExec] (e : FrameExec W c s) (h : ∀ [Point], Active W → FrameCase s)
    (ht : ValidTime W c t) : CompW P W (lamp s t) :=
  comp_brief (CenterExec.center goodTurf (comp_view e ht) fun a => warm_view (h a) _)

lemma comp_halo [CenterExec] (e : FrameExec W c s) (h : ∀ [Point], Active W → FrameCase s)
    {v : Vars (Body turf)} (b : Play.BrightExec W c v) (ht : ValidTime W c t) :
    CompW P W (Play.halo s v t) := by
  have g : Comp P W (tiltMap s t v) := comp_tilt (e.u ht)
    ((b.slots .rfl t ht).pair (b.field .rfl _ (valid_tip e h ht)))
  exact comp_brief (fun m =>
    (CenterExec.dcenter goodTurf (comp_view e ht) (fun a => warm_view (h a) _) g m).congr
      (.of fun a => filter_all _ => congrArg (fun w => WOp.coeff w m)
        ((¡(blackout_eq (h a))) t v).symm))

end

section
variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]
variable [Device] [Engine] [Geo] [CenterExec]

theorem screenExec : Play.ScreenExec where
  run w b _ ht := comp_halo (Geo.comp w) (fun a => Geo.get (w.alive a).plate) b ht

theorem motorExec [ShellGeo.Feed] [SymbolPaid] [DatesOk] [DeviceOK] : MotorExec where
  ready {_ W i _ _} w t ht := by
    have h : ∀ [Point], Active W → FrameCase (cal.labelStack i) :=
      fun a => Geo.get (w.alive a).plate
    have e := Geo.comp w
    have r := Feed.comp w ht
    refine ⟨r.slow, r.lift, r.conn, comp_lamp e h ht, (paid_act e h ht).stamp e ht, ?_, r.flow⟩
    intro m b
    refine (paid_dab e h ht b ?_).stamp e ht
    intro _ a
    have n := ht.near a
    have x := (DatesOk.dates (w.alive a)).start_alive
    exact ⟨.const 0, n.alive x, fun _ l => b.read a _ (n.trans (.of_lim x.ok l))⟩

end

/-! ### Ward check

For a clear word given at the destination origin we first establish the
physical-frame identity through a high gain. This uses exact station
playback and the pure-message cancellation. We separately estimate both
terms at the writing slice *in* that physical frame. The gain and those
bounds yield the very high accuracy after moving to destination origin.

Rationale: this is the indicial-word version of the null response of
the chamber field to such a tape. We need this cancellation when
deducting a pure word at the joins.
-/

lemma deep_spurs : Ev (Deep turf spurs) := by
  have a : Ev (100 ≤ reserve turf spurs) := by unfold reserve Turf.α; upar
  have b : Ev (spurs ≤ N turf) := by unfold N; upar
  exact filter_all _ => ⟨¡a, ¡b⟩

lemma low_gain {r : Frame.Rates} {a} {z : EndW} (hr : r.Valid a) (g : WOp.glint a z = z) :
    z.On (fun m => m.gain r.weight ∈ Set.Icc (-1) 0) := by
  rw [← g]
  exact (WOp.on_glint _ _).mono fun m h => h.elim
    (fun e => by simp [e]) (Mono.Drift.gain hr)

lemma glint_move {a} {z : EndW} (r : Frame.Rates) (t) (g : WOp.glint a z = z) :
    WOp.glint a (r.move t z) = r.move t z := by rw [← Frame.Rates.move_glint, g]

lemma trim_ward [SupportAPI] {θ : Turf} (hθ : θ.Valid) {r : Frame.Rates} (hr : r.Valid θ.a)
    {n} (hn : Deep θ n) (w v : View θ) {z : EndW} (g : WOp.glint θ.a z = z)
    (h : (w.dcenter v + w.center * z).On (High θ r (N θ))) :
    (brief n (w.dcenter v) + brief n w.center * z).On (High θ r n) := by
  obtain ⟨c, d, _⟩ := SupportAPI.trim hθ hr hn w v r 0 0 0
  have a : reserve θ n ≤ reserve θ (N θ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn.le) (by positivity)
  have b : reserve θ n ≤ 2 * reserve θ n + -1 := by linarith [hn.large]
  have e : brief n (w.dcenter v) + brief n w.center * z =
      w.dcenter v + w.center * z -
      ((w.dcenter v - brief n (w.dcenter v)) + (w.center - brief n w.center) * z) := by
    rw [WOp.sub_mul]; abel
  rw [e]
  exact (h.mono fun _ l => a.trans l).sub
    ((d.mono fun _ l => b.trans ((add_le_of_nonpos_right (by norm_num)).trans l)).add
      (c.mul (low_gain hr g) fun _ _ _ l m p => b.trans (by
        rw [p.gain_eq]; exact add_le_add l m.1)))

section
variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]
  [Device] [Cal.Program] [Built] [AnnualOK] [DrumClean]

lemma period (s : Hy Plate) : Ev ((take s).P = cal.P) :=
  DrumClean.period (cleanTicket (AnnualOK.late s).tiny)

variable [Engine] [Playback] [Tracks] [Play.Plant] [Play.PlayKey]
  [Play.Pure] [Geo] [SupportAPI] [Scale]

lemma physical {s : Hy Plate} (h : AlivePlate s) (o : Hy ℝ) {z : Hy EndW} (g : Glint z) :
    Ev (∀ t,
      ((shadow s o z).2 t).depth ≤ ellDepth ∧
      ((shadow s o z).2 t).On (high s (-1)) ∧
      ((shadow s o z).2 t + lamp s t * (rates s).move (t - o) z).On
        (high s (reserve turf spurs))) := by
  have f := Geo.get h
  exact filter_all _ => fun t => by
    let u := (inp s).r.move (-o) z
    let song := (take s).response ((take s).wordDrive ((take s).score u))
    have gu : WOp.glint turf.a u = u := glint_move _ _ ¡g
    obtain ⟨zero, a⟩ := (¡(Play.Pure.ward h)) u gu
    have e : (shadow s o z).2 t = Play.halo s song.body t := by
      rw [(¡(Play.shadow_score (period s))) o z]; rfl
    unfold high
    rw [e, (¡place_rates) s, sub_eq_add_neg, Frame.Rates.move_add]
    refine ⟨(¡depth_brief) _, ((¡(blackout_high f)) t _).cut _, ?_⟩
    rw [(¡(halo_song f)) song zero t]
    exact trim_ward ¡turf_valid ¡(valid_rate f) ¡deep_spurs _ _ (glint_move _ _ gu) (a t)
end

/-- Either half of a backed-up pure message is small on the tape,
using a steeper exponential weight on future pages. -/
lemma glint_light {r : Frame.Rates} {a} (hr : r.Valid a)
    {z : EndW} (g : WOp.glint a z = z) {t o : ℝ} (e : t ≤ o)
    (u p : ℝ) (w : (u ≤ t ∧ p = 0) ∨ (t ≤ u ∧ 1 ≤ p)) :
    ‖r.move (u - o) z‖ ≤ 4 * (‖z‖ * Real.exp (p * r.κ * (u - t))) := by
  refine r.norm_move_le _ _ fun m => ?_
  by_cases n : z.coeff m = 0
  · rw [n, norm_zero, mul_zero]; positivity
  rw [mul_comm, hr.moveFactor_eq]
  refine mul_le_mul (WOp.norm_coeff_le _ _) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (norm_nonneg _)
  obtain ⟨l, d⟩ := low_gain hr g m n
  have h : (u - o) * (-m.gain r.weight) ≤ (u - t) * p := by
    rcases w with ⟨v,rfl⟩|⟨v,h⟩
    · rw [mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (v.trans e)) (neg_nonneg.mpr d)
    · exact mul_le_mul (by linarith) (by linarith)
        (neg_nonneg.mpr d) (sub_nonneg.mpr v)
  linarith [mul_le_mul_of_nonneg_right h hr.κ_pos.le]

section
variable [Device] [Playback] [Scale]

lemma shadow_jet [WakeOk] {s : Hy Plate} (h : AlivePlate s) {t o : Hy ℝ}
    (ht : Alive t) (e : Ev (t ≤ o)) (hr : Ev ((rates s).Valid invHalf))
    {z : Hy EndW} (g : Glint z) {a : Hy ℝ} (sa : Std YY a) (hz : ‖z‖ ≲[sub] hh ^ a) :
    Jet (kReader+1) 0 a (shadow s o z).2 t := by
  classical
  let := Fact.mk h.ok
  let wp : Hy (ℤ → EndW) := fun p => (rates s).move (cal.time p - o) z
  let w (q : Hy (ℝ → Prop)) : Hy (ℤ → EndW) := fun p => if q (cal.time p) then wp p else 0
  have half {q : Hy (ℝ → Prop)} {p : Hy ℝ} {k : Hy ℕ} (at' : WakeAt k p)
      (le : Ev (∀ u, q u → (u ≤ t ∧ p = 0) ∨ (t ≤ u ∧ 1 ≤ p))) :
      Jet (kReader+1) 0 a (wake s (w q)).2 t := by
    refine (at' _ _ _ _ h ht sa (fun j => ?_) (fun j => ?_)).ind
    · have d : Ev (invHalf + 1 ≤ senseDepth) := by upar
      exact filter_all _ => by
        dsimp only [w,wp]
        split
        · rw [Frame.Rates.depth_move, ← (show WOp.glint invHalf z = z from ¡g)]
          exact (WOp.depth_glint_le _ _ ¡head_large).trans ¡d
        · simp
    · refine Budget.Bound.norm_of_le ?_
        ((Budget.Bound.const 4).mul_left (hz.mul (.refl _)))
      exact filter_all _ => by
        dsimp only [w,wp]
        split
        · exact glint_light ¡hr ¡g ¡e _ _ ((¡le) _ ‹_›)
        · rw [norm_zero]; positivity
  let l : Hy (ℝ → Prop) := fun u => u ≤ t
  let d : Hy (ℝ → Prop) := fun u => ¬u ≤ t
  have p : Ev (1 ≤ (B : ℝ)) := by upar
  have a₁ := half (q := l) WakeOk.flat (.of_forall fun _ v => .inl ⟨v,rfl⟩)
  have a₂ := half (q := d) WakeOk.steep
    (filter_all _ => fun _ v => .inr ⟨le_of_not_ge v, ¡p⟩)
  have sum [UIdx] : w l + w d = wp := by
    funext j; dsimp [w,d,l]; split <;> simp
  change Jet _ _ _ (wake s wp).2 _
  simp_rw [← sum, map_add]
  exact a₁.add a₂

end

private lemma glint_shallow {z : Hy EndW} (g : Glint z) (t : Hy ℝ) :
    Shallow (fun _ => z) t :=
  ⟨invHalf + 1, by upar, filter_all _ => .of_forall fun _ => by
    change z.depth ≤ _
    rw [← (show WOp.glint invHalf z = z from ¡g)]
    exact WOp.depth_glint_le _ _ ¡head_large⟩

lemma glint_jet [Scale] [Fact Scale.Ok] {r : Hy Frame.Rates} {a t o : Hy ℝ} {k : Hy ℕ}
    (hr : Ev (r.Valid invHalf)) (b : ‖r‖ ≲[sub] 1)
    {z : Hy EndW} (g : Glint z) (hz : ‖z‖ ≲[sub] hh ^ a)
    (sk : Std YY k) (e : Ev (t ≤ o)) :
    Jet k 0 a (fun u => r.move (u - o) z) t := by
  suffices Jet k 0 (a+0) (fun u => r.move (u - o) z) t by simpa using this
  refine (Jet.const hz).word_move (glint_shallow g t) sk b ?_ ?_
  · simp_rw [sub_sub_sub_cancel_right]
    exact Jet.id_sub
  intro m _ n
  simp_rw [Real.rpow_zero]
  refine .of_le (.of_forall (Real.exp_pos _).le) ?_
  exact filter_all _ => by
    change r.moveFactor _ _ ≤ 1
    rw [(¡hr).moveFactor_eq, Real.exp_le_one_iff]
    obtain ⟨_, p⟩ := (¡n).exists
    exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ¡e) (¡hr).κ_pos.le)) (low_gain ¡hr ¡g m p).2

lemma stroke [Scale] [Fact Scale.Ok] {t o : Hy ℝ} {k : Hy ℕ} :
    Jet k 0 0 (fun u => o - u - (o - t)) t := by
  simpa using (Jet.id_sub (x := t) (p := 0) (k := k)).neg

lemma reserve_high : Ev (∀ q : ℝ, 0.5 ≤ q →
    10000 * (A : ℝ) ≤ -10 + q * reserve turf spurs) := by
  have a : Ev (10000 * (A : ℝ) ≤ -10 + 0.5 * reserve turf spurs) := by
    unfold reserve Turf.α; upar
  exact filter_all _ => fun _ h => (¡a).trans (by
    gcongr; exact (by norm_num : (0:ℝ) ≤ 100).trans (¡deep_spurs).large)

lemma before_origin [Scale] [Fact Scale.Ok] {o t k q : Hy ℝ} (hk : Ev (0 < k))
    (sq : Std YY q) (hq : Ev (0 < q)) (e : Real.exp ((o - t) * k) ≐[sub] hh ^ (-q)) :
    Ev (t ≤ o) := by
  have b := (scaleOk.rpow_lt_rpow (.const 0) (sq.map (- ·))).mpr
    (filter_all _ => neg_neg_of_pos ¡hq)
  simp_rw [Real.rpow_zero] at b
  have a := b.trans_bound e.2
  exact filter_all _ => by
    have l := ¡a.strict.lt
    rw [abs_one, Real.abs_exp, Real.one_lt_exp_iff] at l
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left l.le ¡hk)

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Device] [Engine]

section
variable [TransportAPI] [Scale]

lemma jet_lamp [Fact Scale.Ok] {s : Hy Plate} (h : FrameCase s) (t : Hy ℝ) :
    Jet (kReader+1) 0 0 (lamp s) t := (jet_center h t).word_cut _

variable [Cal.Program] [Built] [AnnualOK] [DrumClean]
  [Playback] [Tracks] [Play.Plant] [Play.PlayKey]
  [Play.Pure] [Geo] [SupportAPI] [WakeOk] [RatesOk]

lemma ward_at {s : Hy Plate} (h : AlivePlate s) {t o q : Hy ℝ} (ht : Alive t)
    {z : Hy EndW} (g : Glint z) (hz : ‖z‖ ≲[sub] hh ^ (-10 : ℝ))
    (sq : Std YY q) (hq : Ev (0.5 ≤ q))
    (e : Real.exp ((o - t) * (rates s).κ) ≐[sub] hh ^ (-q)) :
    WardAt s o z t := by
  let := Fact.mk h.ok
  have v := RatesOk.valid h
  have b := (RatesOk.bound h).mono level_le_sub
  have qp : Ev (0 < q) := filter_all _ => lt_of_lt_of_le (by norm_num) ¡hq
  have l := before_origin (filter_all _ => (¡v).κ_pos) sq qp e
  have p := physical h o g
  have j := shadow_jet h ht l v g (.const _) hz
  refine ⟨filter_all _ => ((¡p) t).1, filter_all _ => ((¡p) t).2.1,
    (j.of_le (by upar)).mono_cost (.of_forall (by norm_num)), ?_⟩
  have sk : Std YY (kReader+1) := by upar
  have sd : Std YY ellDepth := by upar
  let z' : Hy (ℝ → EndW) := fun u => (rates s).move (u-o) z
  let f : Hy (ℝ → Cusp.Word) := fun u => (shadow s o z).2 u + lamp s u * z' u
  have s₀ : Shallow (shadow s o z).2 t :=
    ⟨_, sd, filter_all _ => .of_forall fun u => ((¡p) u).1⟩
  have s₁ : Shallow (lamp s) t :=
    ⟨_, sd, filter_all _ => .of_forall fun _ => (¡depth_brief) _⟩
  have s₂ : Shallow z' t := (glint_shallow g t).move _ _
  have d : Jet (kReader+1) 0 (-10) f t := j.add (by
    simpa only [zero_add] using
      (jet_lamp (Geo.get h) t).word_mul (glint_jet v b g hz sk l) sk s₁ s₂)
  have c := d.word_moveIn (s₀.add (s₁.mul s₂)) sk b stroke
    (ScalePrice.gain scaleOk v e (filter_all _ => (¡qp).le)
      (filter_all _ => .of_forall fun u => ((¡p) u).2.2))
  refine ((c.mono_cost (filter_all _ => (¡reserve_high) _ ¡hq)).of_le (by upar)).congr ?_
  exact .of_forall (.of_forall fun u => by
    dsimp only [f,z']
    rw [map_add, Frame.Rates.moveIn_mul, ← neg_sub o u, Frame.Rates.move_move_neg]
    rfl)

lemma ward [DeviceOK] [DatesOk] [FlightOk] {i : Hy ℤ} {z : Hy EndW} {t : Hy ℝ}
    (h : AliveStack i) (g : Glint z) (hz : ‖z‖ ≲[sub] hh ^ (-10 : ℝ))
    (ht : Ev (t ∈ Set.Icc (start i - 4) (stop i + 2))) :
    WardAt (cal.labelStack i) (origin i) z t := by
  have d := DatesOk.dates h
  have e : Ev (t ∈ shortBand i) :=
    filter_all _ => by
      have m := Real.le_sqrt_of_sq_le (¡(h.plate.ok.hugeL _ (.const (1^2)))).le
      obtain ⟨l,r⟩ := ¡ht
      constructor
      · exact le_trans (by linarith) l
      · exact le_trans r (by linarith)
  obtain ⟨_, sq, w, q⟩ := (FlightOk.at_plate h.plate).stack h t e
  have a : Ev (0.5 ≤ 1 - 1.03 * δ) := by upar
  exact ward_at h.plate ((d.short t e).alive d.start_alive) g hz sq
    (filter_all _ => (¡a).trans (¡w).1) q

end

/-! ### Motor assembly -/

omit [Device] [Engine] in
lemma principal_base [UIdx] (s : Plate) (t : ℝ) (j) :
    Bridge.principal s j t = Indicial.base (ShellGeo.conn s t) j := by
  fin_cases j <;> rfl

variable [SupportAPI] [Playback] [Play.Plant] [Geo]

lemma calibrated [AlignAPI] [LocatorAPI] [TransportAPI] [Scale] {s : Hy Plate}
    (h : AlivePlate s) : Calibrated s where
  center_depth := filter_all _ => fun _ => (¡depth_brief) _
  center_high := by
    have e : Ev (0.01 * α ≤ 0.47 * turf.α) := by unfold Turf.α; upar
    exact filter_all _ => fun t => by
      unfold high
      rw [(¡place_rates) s]
      have c : brief spurs (WOp.C (Motor.lift s t)) = WOp.C (Motor.lift s t) :=
        (WOp.depth_le.mp (by simp)).cut_eq
      rw [← c]
      change WOp.On _ (brief spurs _ - brief spurs _)
      rw [← map_sub]
      exact ((((inp s).view t).gain_center.mono
        (fun _ g => (¡e).trans (g _ ¡(valid_rate (Geo.get h))).1))).cut _
  center_jet t :=
    letI := Fact.mk h.ok
    (jet_lamp (Geo.get h) t).of_le (by upar)
  base_depth := filter_all _ => fun _ _ => (¡stamp_depth) _ _ _ _
  base_high := ev_forall.mpr fun j => ev_forall.mpr fun t =>
    filter_all _ => by
      unfold high
      rw [principal_base, (¡place_rates) s]
      exact (¡(nominal_gain (Geo.get h) t)) j
  base_jet j t := (ink_act (Geo.get h) t).stamp (Geo.get h) j

lemma varies [Scale] {s : Hy Plate} {m : Hy Fld} {a t : Hy ℝ}
    (h : AlivePlate s) (p : SlopeInput m a t) : VariesAt s m a t where
  depth := filter_all _ => fun _ => (¡stamp_depth) _ _ _ _
  on := filter_all _ => fun j => by
    unfold high
    rw [(¡place_rates) s]
    exact (¡(slope_gain (Geo.get h) t m)) j
  jet := (ink_dab (Geo.get h) p).stamp (Geo.get h)

theorem motorOK [ShellGeo.Feed] [AlignAPI] [LocatorAPI] [TransportAPI]
    [Cal.Program] [Built] [AnnualOK] [DrumClean]
    [Tracks] [Play.PlayKey] [Play.Pure] [WakeOk] [RatesOk]
    [DeviceOK] [DatesOk] [FlightOk] : MotorOK where
  run := Feed.run lamp nominal slope
  calibrated := calibrated
  varies := varies
  ward := ward
  agrees h k d :=
    letI := Fact.mk h.ok
    let t := Geo.twin h k d
    let f := Geo.get h
    let g := Geo.get k
    ⟨lamp_twin f t, nominal_twin f g t, slope_twin f g t⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Flywheel.screen SmoothBranching.CPU.Flywheel.screenOk SmoothBranching.CPU.Flywheel.screenExec
  SmoothBranching.CPU.Flywheel.motor SmoothBranching.CPU.Flywheel.motorOK SmoothBranching.CPU.Flywheel.motorExec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Flywheel
