module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.HalfTerrain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorStep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave

/-!
# Slot rule through subprincipal order

We expand the price-preserving shift of a
fast-angle test; though second frequency derivatives can be big, they
are still controlled well enough that first-order Taylor suffices.
Only terms differentiating in the lifted angle variable matter.
`Look.slot` gives the resulting affordability statement.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division

set_option autoImplicit false

open scoped Dominance Est

open Semi
open Gauge
open Torus hiding Slow D
open scoped Accelerate
attribute [local instance] Run.curr
set_option synthInstance.maxSize 512 -- for the finite product spaces

local notation "I" => Complex.I

variable [Run]

/-! ### Taylor helper -/
section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Axes P ι] [Fintype ι]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {x : ℋ P} {f : ℋ (P → E)} {v u : ℋ (P → P)} {r t d : ℋ ℝ}

@[est] lemma fresh_df (hf : Fresh x f) (hv : Fresh x v) :
    Fresh x (fun y => fderiv ℝ f y (v y)) := by
  simp only [fderiv_eq_sum]
  exact Fresh.sum _ fun i => (hv.clm (Axes.coord i)).smul (hf.word [i])

/-- First-order difference in a nearly correct direction.
The step has size r, with t r² soft. After multiplying by t,
the step vector need only agree with d • u up to order one. -/
private lemma quick_taylor (hv : Air x r v) (hr : Soft r)
    (hf : ∀ s : ℋ ℝ, Ev (s ∈ Set.Icc 0 1) → Fresh (x + s • v x) f)
    (hu : Fresh x (fun y => t • v y - d • u y)) (ht : Soft (t*r^2)) :
    Fresh x (fun y => t • (f (y + v y) - f y) - d • fderiv ℝ f y (u y)) := by
  have hf0 : Fresh x f := by simpa using hf 0 (Ev.all (by simp))
  have hs := taylor_step 1 Drift.id hv (hv.mono hr).drift hf
  have herr := ((Sym.const (show N.g.Dom t t from Dom.refl)).smul hs).mono ht
  apply Air.repl (herr.add (fresh_df hf0 hu))
  evt []
  funext y
  rw [tape_evalAt_one, map_sub, map_smul, map_smul]
  module

end

/-! ### One shift -/

/-- Fast contribution to a derivative in Desk direction v:
change in F fed to derivative in auxiliary variable. -/
def probe (F : Desk → X 3) (a : Lift → Sheet) (q : Lift) (v : Desk) :=
  fderiv ℝ a q (0, fderiv ℝ F q.1 v)

def stepVec (F : Desk → X 3) (θ t : ℝ) (v : Desk) (z : Desk) : Lift :=
  (t⁻¹ • v, θ⁻¹ • (F (z + t⁻¹ • v) - F z))

def remainder (F : Desk → X 3) (θ t : ℝ) (v : Desk) (a : Lift → Sheet) (q : Lift) :=
  t • (a (q + stepVec F θ t v q.1) - a q) - θ⁻¹ • probe F a q v

variable {b : Board} {d : Prop} {F : ℋ (Desk → X 3)} {θ : ℋ ℝ}
  {a : ℋ (Lift → Sheet)}

namespace Look
variable (h : Look b d F θ)
include h

lemma room (i : Port) :
    Soft (b.t i)⁻¹ ∧ Soft (θ⁻¹ * (b.t i)⁻¹) ∧ Soft (θ⁻¹ * (b.t i)⁻¹ * θ⁻¹) := by
  unfold Soft
  refine ⟨?_, ?_, ?_⟩ <;> dominance only [h.lo, b.ht i, b.pos i, (b.bounds i).1]

section
variable (i : Port)
  {v : ℋ Desk} (hv : Soft v) (hv0 : Ev (v.1 = 0))
include hv hv0
local notation "t" => b.t i
local notation "δ" => (θ⁻¹ * (b.t i)⁻¹)

omit h in
private lemma move_small {z : ℋ Desk} (hz : Terrain d z)
    {s : ℋ ℝ} (hs : Soft s) : Terrain d (z + s • t⁻¹ • v) := by
  unfold Soft at *
  refine hz.add_small (neg_neg_of_pos (b.pos i)) ?_ ?_
  · dominance only [hv, hs, b.ht i]
  · evt [hv0]; simp [hv0]

private lemma data {z : ℋ Desk} (hz : Terrain d z) :
    Air z δ (stepVec F θ t v) ∧
    Fresh z (fun y =>
      t • stepVec F θ t v y - θ⁻¹ • (0, fderiv ℝ F y v)) := by
  have hv' : N.g.Dom (t⁻¹ • v) t⁻¹ := by
    unfold Soft at hv
    dominance only [hv]
  have ht := b.ht i
  have hp := b.pos i
  have hf (s : ℋ ℝ) (hs : Ev (s ∈ Set.Icc 0 1)) :=
    h.fresh _ (move_small (b := b) i hv hv0 hz (s := s) (by
      unfold Soft
      dominance only [hs.mono And.left, hs.mono And.right]))
  have hs := h.soft
  unfold Soft at hs
  have hu : Air z t⁻¹ (fun _ => t⁻¹ • v) := Sym.const hv'
  have hr := (h.room i).1
  constructor
  · have ha : Air z t⁻¹ (fun y => F (y + t⁻¹ • v) - F y) := by
      simpa only [tape_zero_evalAt, Nat.zero_add, pow_one] using!
        taylor_step 0 Drift.id hu (hu.mono hr).drift hf
    exact (hu.mono (by dominance only [hs, h.lo])).prodMk ((Sym.const Dom.refl).smul ha)
  have he : Fresh z (fun _ => (t*θ⁻¹) • t⁻¹ • v - θ⁻¹ • v) := by
    apply (Fresh.fixed (0 : Desk)).repl
    evt [ht.2.ne_zero] with hn
    simp [mul_comm t, mul_smul, hn]
  have herr := quick_taylor hu hr hf he (by
    unfold Soft; dominance only [h.lo, ht, hp, (b.bounds i).1])
  apply ((Fresh.const hv).pair herr).repl
  evt [ht.2.ne_zero] with hn
  funext y
  apply Prod.ext
  · simp [stepVec, hn]
  · rw [mul_smul]; rfl

/-- Taylor remainder after shift by v/t (with only fast derivative removed),
as a new lifted amplitude of expense zero. The support can move a bit,
but not out of the Base class. -/
lemma wide_rem (ha : Wide (Base d) a) : Wide (Base d) (remainder F θ t v a) := by
  apply Wide.of_nz
  · intro q hq
    by_cases hl : Live q a
    · exact ha.here hl
    have hw : Base d (q + stepVec F θ t v q.1) := by
      refine ha.here (live_of_nz ?_)
      evt [hq, Ev.not_iff.mpr hl] with hq hl
      intro h0
      apply hq
      simp [remainder, h0, image_eq_zero_of_notMem_tsupport hl,
        probe, fderiv_of_notMem_tsupport _ hl]
    have hz : Terrain d q.1 := by
      have hh : Terrain d (q.1 + t⁻¹ • v) := hw.1
      simpa using move_small (b := b) i hv hv0 hh (Dom.const (-1 : ℝ))
    have hv' := ((data h i hv hv0 hz).1.mono (h.room i).2.1).val
    exact ⟨hz, by simpa using! (hw.2.sub hv'.snd)⟩
  intro q hq
  obtain ⟨hv, hu⟩ := data h i hv hv0 hq.1
  have hl := fixed_fits (.fst ℝ Desk (X 3)) q
  apply quick_taylor (hv.comp (x := q) (f := Prod.fst) hl) (h.room i).2.1
    (fun _ _ => ha.fresh _) (hu.comp (x := q) (f := Prod.fst) hl)
  unfold Soft
  dominance only [h.lo, b.ht i, (b.bounds i).1]

end
end Look

/-! ### A slot with principal matrix E -/

def sample (i : Port) : Desk →L[ℝ] Stage :=
  (ContinuousLinearMap.fst ℝ _ _).prod (freqAtL i)

def ell (g : Met) (i : Port) (z : Desk) :=
  symbol g (sample i z)

def shove (i : Port) : X 4 →L[ℝ] Desk :=
  (0 : X 4 →L[ℝ] X 4).prod (ContinuousLinearMap.pi fun p =>
    if p.1 = i then .proj p.2 else 0)

def wind (F : Desk → X 3) (a : Lift → Sheet) (i : Port) (n : D) (q : Lift) :=
  probe F a q (shove i (axis (X 4) n))

/-- A put in slot i, including the angle subprincipal term. -/
def baton (F : Desk → X 3) (θ t : ℝ) (i : Port)
    (a : Lift → Sheet) (E : Desk → Op) (q : Lift) : Sheet :=
  t • put i (a q) (E q.1) +
    θ⁻¹ • (-I) • ∑ n, put i (wind F a i n q) (pd (.inl n) E q.1)

/-! Algebra: baton is additive in E; use its explicit form on an atom
E = wave × frequency coefficient. -/

section
omit [Run]

@[simp] lemma put_zero (i : Port) (A : Op) : put i 0 A = 0 := by
  funext p; simp [put]

def hook (i : Port) : Sheet →ₗ[ℂ] Op →ₗ[ℂ] Sheet := LinearMap.mk₂ ℂ (put i)
  (by intros; funext; simp [put, add_mul, Finset.sum_add_distrib])
  (by intros; funext; simp [put, mul_assoc, Finset.mul_sum])
  (by intros; funext; simp [put, mul_add, Finset.sum_add_distrib])
  (by intro c s A; funext; simp [put, mul_left_comm _ c, Finset.mul_sum])

lemma put_left (i : Port) (s : Sheet) (A : Op) :
    put i s A = hook i s A := rfl
lemma put_right (i : Port) (s : Sheet) (A : Op) :
    put i s A = (hook i).flip A s := rfl

variable (f : Desk → X 3) (r t : ℝ) (i : Port) (u : Lift → Sheet) (q : Lift)

lemma baton_over {J : Type} {S : Finset J} {E : J → Desk → Op} {H : Desk → Op}
    (he : ∀ j ∈ S, DifferentiableAt ℝ (E j) q.1)
    (hh : DifferentiableAt ℝ H q.1) :
    baton f r t i u (fun z => (∑ j ∈ S, E j z) - H z) q =
      (∑ j ∈ S, baton f r t i u (E j) q) - baton f r t i u H q := by
  simp only [baton, put_left, pd_sub _ (DifferentiableAt.fun_sum he) hh, pd_sum _ he,
    map_sub, map_sum, Finset.sum_sub_distrib, smul_sub,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  abel

def note (i : Port) (C : X 4 → Op) (k : X 4) (z : Desk) :=
  wave k z.1 • C (freqAt i z.2)

lemma probe_eq (k : X 4) :
    probe f u q (shove i k) = ∑ n, k n • wind f u i n q := by
  have hs : ∑ n, k n • axis (X 4) n = k := Axes.expansion _
  let L := (fderiv ℝ u q).comp ((0 : X 4 →L[ℝ] Desk).prod
    ((fderiv ℝ f q.1).comp (shove i)))
  change L k = ∑ n, k n • L _
  simp only [← map_smul, ← map_sum, hs]

lemma probe_zero (hq : q ∉ tsupport u) (v : Desk) : probe f u q v = 0 := by
  simp [probe, fderiv_of_notMem_tsupport _ hq]

lemma baton_zero (hq : q ∉ tsupport u) (E : Desk → Op) : baton f r t i u E q = 0 := by
  simp [baton, wind, probe_zero f u q hq, image_eq_zero_of_notMem_tsupport hq]

lemma baton_note (C : X 4 → Op) (k : X 4)
    (hd : q ∈ tsupport u → DifferentiableAt ℝ (note i C k) q.1) :
    baton f r t i u (note i C k) q =
      put i (t • u q + r⁻¹ • probe f u q (shove i k)) (note i C k q.1) := by
  by_cases hq : q ∈ tsupport u
  swap
  · simp [baton_zero _ _ _ _ _ _ hq, probe_zero _ _ _ hq,
      image_eq_zero_of_notMem_tsupport hq]
  have h (n : D) :
      pd (.inl n) (note i C k) q.1 = (I * ↑(k n)) • note i C k q.1 := by
    refine (pd_inl n (y := q.1.2) (x := q.1.1) (hd hq)).trans ?_
    dsimp only [note]
    rw [pd_smul _ ((contDiff_wave_right (k := 1) k).differentiable (by simp) _)
      (differentiableAt_const _)]
    simp [pd_wave, smul_smul]
  have hh (c : ℝ) (v : Sheet) : c • v = (c : ℂ) • v := by simp
  rw [baton, probe_eq]
  simp only [h, put_left, map_smul]
  simp only [← put_left, put_right, hh]
  simp only [map_add, map_smul, map_sum]
  rw [Finset.smul_sum (r := -I)]
  simp only [smul_smul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

def charge (f : Desk → X 3) (r t : ℝ) (i : Port)
    (M : Z 4 → X 4 → Op) (u : Lift → Sheet) (k : Z 4) (q : Lift) :=
  put i (remainder f r t (shove i (lat k)) u q) (note i (M k) (lat k) q.1)

lemma shove_eq (k : X 4) : shove i k = (0, move i k) := by
  refine Prod.ext rfl (funext fun p => ?_)
  simp [shove, move]
  split <;> rfl

lemma note_step (M : Z 4 → X 4 → Op) (k : Z 4) (z : Desk)
    (hd : (z, r⁻¹ • f z) ∈ tsupport u →
      DifferentiableAt ℝ (note i (M k) (lat k)) z) :
    run f r (baton f r t i u (note i (M k) (lat k))) z =
      t • wave (lat k) z.1 •
        put i (run f r u (z.1, z.2 + move i (t⁻¹ • lat k))) (M k (freqAt i z.2)) -
      run f r (charge f r t i M u k) z := by
  unfold run charge
  rw [eq_sub_iff_add_eq, baton_note _ _ _ _ _ _ _ _ hd,
    put_right, put_right, ← map_add, remainder]
  rw [add_comm (t • _) (r⁻¹ • _), add_comm (r⁻¹ • _ + _), ← add_assoc, sub_add_cancel,
    ← smul_add, sub_add_cancel]
  have he : (z, r⁻¹ • f z) + stepVec f r t (shove i (lat k)) z =
      ((z.1, z.2 + move i (t⁻¹ • lat k)), r⁻¹ • f (z.1, z.2 + move i (t⁻¹ • lat k))) := by
    rw [stepVec, ← map_smul, shove_eq, show z + (0, _) = (z.1, z.2 + _)
      from Prod.ext (add_zero _) rfl]
    refine Prod.ext (Prod.ext (add_zero _) rfl) ?_
    simp [smul_sub]
  rw [he, ← Complex.coe_smul t, map_smul, ← put_right, note, put_left, map_smul]
  rfl

def excess (S : Finset (Z 4)) (M : Z 4 → X 4 → Op) (g : Met)
    (i : Port) (z : Desk) :=
  (restore S M - symbol g) (sample i z)

/-- Express local baton (with true principal symbol) via shift,
less remainders and excess (Fourier restoration error). -/
lemma slot_eq (S : Finset (Z 4)) (M : Z 4 → X 4 → Op) (g : Met) (z : Desk)
    (hd : (z, r⁻¹ • f z) ∈ tsupport u →
      (∀ k ∈ S, DifferentiableAt ℝ (note i (M k) (lat k)) z) ∧
      DifferentiableAt ℝ (excess S M g i) z) :
    run f r (baton f r t i u (ell g i)) z =
      shift S M i t (run f r u) z -
      (∑ k ∈ S, run f r (charge f r t i M u k) z) -
      run f r (baton f r t i u (excess S M g i)) z := by
  rw [shift, Finset.smul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun k hk =>
    (note_step f r t i u M k z (fun h => (hd h).1 k hk)).symm)]
  unfold run
  by_cases h : (z, r⁻¹ • f z) ∈ tsupport u
  · rw [← baton_over f r t i u _ (hd h).1 (hd h).2]
    congr 1
    funext y
    exact (sub_sub_cancel _ _).symm
  · simp [baton_zero f r t i u _ h]

end

/-! ### Affordability -/

lemma Terrain.note_fresh {z : ℋ Desk} (hz : Terrain d z)
    (i : Port) {k : ℋ (Z 4)} (hk : Ev (k ∈ b.S)) :
    Fresh z (note i (b.M k) (lat k)) := by
  have hw : Fresh z.1 (wave (lat k)) := wave_unit (b.rest.low k hk) z.1
  exact Fresh.csmul
    ((Fresh.id hz.soft).fst.thenDo hw)
    (((Fresh.id hz.soft).clm (sample i)).thenDo
      ((b.rest.coeff k hk).unit _ (Scale.Bd.zero_iff.mp (hz.belt i).1)))

lemma Terrain.excess_jet {z : ℋ Desk} (hz : Terrain d z) (b : Board) (i : Port) (e : ℝ) :
    Breeze z e (excess b.S b.M b.g i) :=
  ((b.rest.err e).jet ((sample i) z) (Scale.Bd.zero_iff.mp (hz.belt i).1)).comp
    (f := ⇑(sample i)) (x := z)
    (fixed_fits (sample i) z)

@[est] lemma fresh_put {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Axes P ι]
    {x : ℋ P} {s : ℋ (P → Sheet)} {M : ℋ (P → Op)} (i : Port)
    (hs : Fresh x s) (hM : Fresh x M) :
    Fresh x (fun y => put i (s y) (M y)) :=
  Fresh.pi _ fun p => Fresh.sum _ fun k =>
    (hs.apply _).csmul ((hM.apply k).apply (p i))

namespace Look

variable (h : Look b d F θ) (ha : Wide (Base d) a) (i : Port)
include h ha

lemma wide_charge {k : ℋ (Z 4)} (hk : Ev (k ∈ b.S)) :
    Wide (Base d) (charge F θ (b.t i) i b.M a k) := by
  have hw := h.wide_rem i ((b.rest.low k hk).clm (shove i)) (Ev.all rfl) ha
  refine hw.maps (Ev.all fun q hq => by simp [charge, image_eq_zero_of_notMem_tsupport hq]) ?_
  intro q _ hs
  exact fresh_put i (hw.fresh _) ((Fresh.id hs.soft).fst.thenDo (hs.1.note_fresh i hk))

lemma fresh_wind {q : ℋ Lift} (hq : Base d q) (n : D) :
    Fresh q (wind F a i n) :=
  fresh_df (ha.fresh _) ((Fresh.fixed (0 : Desk)).pair
    ((Fresh.id hq.soft).fst.thenDo (fresh_df (h.fresh _ hq.1) (.fixed _))))

lemma wide_excess :
    Wide (Base d) (baton F θ (b.t i) i a (excess b.S b.M b.g i)) := by
  refine ha.maps (Ev.all fun q hq => baton_zero _ _ _ _ _ _ hq _) ?_
  intro q _ hs
  let E : ℋ (Desk → Op) := excess b.S b.M b.g i
  have herr : Air q.1 (N.val ^ (-b.p i)) E := hs.1.excess_jet b i _
  have h₁ : Fresh q.1 (fun y => b.t i • E y) :=
    ((Sym.const (b.ht i).1.dom).smul herr).mono (by dominance only)
  have h₂ (n : D) : Fresh q.1 (fun y => θ⁻¹ • pd (.inl n) E y) :=
    ((Sym.const (show N.g.Dom θ⁻¹ θ⁻¹ from Dom.refl)).smul (herr.word [.inl n])).mono
      (by dominance only [h.lo, b.pos i, (b.bounds i).1])
  have hx := (Fresh.id hs.soft).fst
  apply ((fresh_put i (ha.fresh _) (hx.thenDo h₁)).add
    ((Fresh.fixed (-I)).csmul (Fresh.sum _ fun n =>
      fresh_put i (h.fresh_wind ha i hs n) (hx.thenDo (h₂ n))))).repl
  evt []
  funext v
  change _ = baton _ _ _ _ _ E v
  simp only [baton, put_left, ← Complex.coe_smul (b.t i), ← Complex.coe_smul θ⁻¹,
    map_smul, ← Finset.smul_sum]
  rw [smul_comm (-I)]

/-- The slot relation, priced through the fast-angle derivative. -/
lemma slot :
    b.ok (fee b.p) (run F θ (baton F θ (b.t i) i a (ell b.g i))) := by
  have hc := Board.ok.finset
    (fun k => run F θ (charge F θ (b.t i) i b.M a k))
    b.rest.card fun _ hk => h.ok (h.wide_charge ha i hk)
  apply (((h.shift_ok ha i).sub hc).sub (h.ok (h.wide_excess ha i))).congr
  intro z
  have hd : Ev ((z, θ⁻¹ • F z) ∈ tsupport a →
      (∀ k ∈ b.S, DifferentiableAt ℝ (note i (b.M k) (lat k)) z) ∧
      DifferentiableAt ℝ (excess b.S b.M b.g i) z) := by
    refine Ev.imp_iff.mpr fun hz => ?_
    have hz' := (ha.here hz).1
    exact (Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk =>
      (hz'.note_fresh i hk).uc.diff le_top).and
      ((hz'.excess_jet b i 0).uc.diff le_top)
  evt [hd]
  exact (slot_eq _ _ _ _ _ _ _ _ _ hd).symm

end Look

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division
