module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardRA
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardMargin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Refract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileSynthesis

/-!
# L² separation and amplitude recovery

A quantitative version using just the first derivative on each modulated wave.
In a key application we work not with a single opening envelope size but to
recover *arbitrarily small* residuals represented by an envelope.

Argument: the waves at distinct charges are almost orthogonal. In fact the
complex cross-term between waves at k,l oscillates to first order according
to the difference of their momenta; the pairing with a probing vector is
normalized everywhere the waves overlap. Integrate by parts. Diagonal
energy flux controls boundary terms.

Then we show recovery at a hard charge from the symbol rows
(`Reentry`). And we put together separation, symbol recovery
and recovery by the retarded estimates of `Echo` to prove
`Rescue.improve_choir`: residual waves improve by a fixed amount.

Finally the two wave-level results are iterated for envelopes.
We obtain the providers for `SepAPI` and `RA`.

See ADS, atube (parametrix and recovery). Here we make recovery
for the parametrix independent of stability, using full L² separation
and the compatibility identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Size.Extensions
open scoped Extensions.Matrix Toll.Tactic DecArith FilterAll PolyFamily RealArith Ultra.Grow
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix
open Ultra

namespace Separation
open Tube.Extensions
open Lines MeasureTheory

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [Setup]

def scratch [UIdx] [Load] (k : Charge) (f : Fld (CX E)) (i : Fin 4) : Fld (CX E) :=
  fun x => w^2 • pd i f x - moment k x i • rotC (f x)

/-- A wave at a single charge: to leading order in L² it satisfies
w² ∂f = i (momentum) f. This notion is flexible: in particular,
slowly varying symbol coefficients acting on the wave preserve it. -/
structure Spin [Pick] (v : ℝ) (k : Hy Charge) (f : HF (CX E)) : Prop where
  sea : Sea v f
  defect (i : Fin 4) : Sea (1+v) (scratch k f i)
  carried : Ev (Carried k f)
  range : SmallCharge k ∨ Ev (f = 0)

variable {v r : ℝ} {k l : Hy Charge}

lemma peak_w : Peak slab 1 (fun _ => w) :=
  ⟨.of_forall (Fine.const _), fun _ => Size.width⟩

namespace Spin
variable [Pick] {f : HF (CX E)}

lemma null (z : Ev (f = 0)) : Spin v k f := by
  refine ⟨Surf.zero.congr (z.mono Eq.symm), fun i => Surf.zero.congr ?_,
    filter_all _ => by rw [¡z]; exact Carried.zero, .inr z⟩
  filter_upwards [z] with i zi
  funext x
  simp only [zi, scratch, pd_zero, Pi.zero_apply, rotC_lin.map_zero, smul_zero, sub_zero]

variable [FiniteDimensional ℝ E]

lemma lin (h : Spin v k f) {L : CX E → CX F} (hl : IsLinearMap ℝ L)
    (hc : ∀ x, rotC (L x) = L (rotC x)) :
    Spin v k (fun x => L (f x)) := by
  rcases h.range with hk|z
  · refine ⟨h.sea.map hl, fun i => ((h.defect i).map hl).congr ?_,
      filter_all _ => (¡h.carried).post fun x hx => by rw [hx, hl.map_zero],
      .inl hk⟩
    filter_upwards [h.sea.fine] with t ht
    funext x
    simp only [scratch, ht.pdMap hl, hl.map_sub, hl.map_smul, hc]
  · exact null (filter_all _ => by rw [¡z]; exact funext fun _ => hl.map_zero)

lemma map (h : Spin v k f) {L : E → F} (hl : IsLinearMap ℝ L) :
    Spin v k (fun x => mapC L (f x)) :=
  h.lin (mapC_lin hl) (rotC_map hl)

lemma rot (h : Spin v k f) : Spin v k (fun x => rotC (f x)) :=
  h.lin rotC_lin fun _ => rfl

lemma bi [FiniteDimensional ℝ F]
    (h : Spin v k f) {L : F → E → G} (hl : IsBilinearMap ℝ L)
    {a : HF F} (ha : Peak slab 0 a) (hd : ∀ i, Peak slab (-1) (pd i a)) :
    Spin v k (fun x => leftC L (a x) (f x)) := by
  have hb := leftC_bi hl
  have hr := linearRight hb
  rcases h.range with hk|z
  · refine ⟨(h.sea.bi hb ha).mono (zero_add _).ge, ?_,
      filter_all _ => (¡h.carried).post fun x hx => by rw [hx, (hr _).map_zero],
      .inl hk⟩
    intro i
    have hp : Peak slab 1 (fun x => w^2 • pd i a x) := by
      simp only [sq]
      toll [peak_w, hd i]
    refine ((h.sea.bi hb hp).add (((h.defect i).bi hb ha).mono (zero_add _).ge)).congr ?_
    have hc (x y) : rotC (leftC L x y) = leftC L x (rotC y) :=
      rotC_map (linearRight hl x) y
    filter_upwards [h.sea.fine, ha.fine] with t ht hat
    funext x
    rw [Pi.add_apply, scratch, scratch, hat.pdBi ht hb, Pi.add_apply, smul_add, hc,
      (hr _).map_sub, hb.smul_left, hb.smul_right, hb.smul_right, add_sub_assoc]
  · exact null (filter_all _ => by rw [¡z]; exact funext fun _ => (hr _).map_zero)

lemma smul (h : Spin v k f) {a : HF ℝ}
    (ha : Peak slab 0 a) (hd : ∀ i, Peak slab (-1) (pd i a)) :
    Spin v k (fun x => a x • f x) :=
  h.bi biSMul ha hd

end Spin

/-! ## Integrated estimates -/

/-- Signed integrated size on slab, with no localization. -/
structure Balance (r : ℝ) (f : HF ℝ) : Prop where
  fine : Ev (Fine f)
  avg : Size r (∫ x, f x ∂svol)

namespace Balance

variable {f g : HF ℝ}

lemma mono (h : Balance r f) (hle : v ≤ r) : Balance v f :=
  ⟨h.fine, h.avg.mono hle⟩

lemma congr (h : Balance r f) (e : Ev (f = g)) : Balance r g :=
  ⟨filter_all _ => ¡e ▸ ¡h.fine, h.avg.congr (filter_all _ => by rw [¡e])⟩

lemma eqOn (h : Balance r f) (hg : Ev (Fine g)) (e : Ev (slab.EqOn f g)) :
    Balance r g :=
  ⟨hg, h.avg.congr (filter_all _ => integral_congr_ae (ae_slab.mono ¡e))⟩

lemma zero : Balance r 0 :=
  ⟨.of_forall Fine.zero, Size.zero.congr (.of_forall (integral_zero _ _).symm)⟩

lemma add (h : Balance r f) (h' : Balance r g) : Balance r (f+g) :=
  ⟨filter_all _ => (¡h.fine).add ¡h'.fine, (h.avg.add h'.avg).congr
    (filter_all _ => (integral_add (¡h.fine).cont.integrable_svol
      (¡h'.fine).cont.integrable_svol).symm)⟩

lemma neg (h : Balance r f) : Balance r (-f) :=
  ⟨filter_all _ => (¡h.fine).neg, h.avg.neg.congr (.of_forall (integral_neg _).symm)⟩

lemma sub (h : Balance r f) (h' : Balance r g) : Balance r (f-g) := by
  simp only [sub_eq_add_neg]; exact h.add h'.neg

lemma sum {ι : Type} {I : Hy (Finset ι)} {f : Hy (ι → Fld ℝ)}
    (hI : Size 0 (Nat.cast (R := ℝ) I.card)) (h : ∀ i : Hy ι, Ev (i ∈ I) → Balance r (f i)) :
    Balance r (∑ i ∈ I, f i) := by
  have hf : Ev (∀ i ∈ I, Fine (f i)) := ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).fine
  refine ⟨filter_all _ => .sum ¡hf,
    (Size.hsum (f := fun i => ∫ x, f i x ∂svol) hI fun i hi => (h i hi).avg).congr ?_⟩
  filter_upwards [hf] with t ht
  simp only [Finset.sum_apply]
  exact (integral_finsetSum _ fun i hi => (ht i hi).cont.integrable_svol).symm

lemma add4 {f : Hy (Fin 4 → Fld ℝ)}
    (h : ∀ i, Balance r (f i)) :
    Balance r (∑ i, f i) := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

lemma mul (hf : Sea v f) (hg : Sea r g) :
    Balance (v+r) (f*g) := by
  refine ⟨filter_all _ => (¡hf.fine).bilin (ContinuousLinearMap.mul ℝ ℝ) ¡hg.fine,
    Size.real.mpr ?_⟩
  simp only [wp_add]
  refine .trans (.of_abs_le ?_) (hf.bound.mul hg.bound)
  filter_upwards [hf.fine, hg.fine] with t ht hu
  refine abs_integral_le_integral_abs.trans ?_
  apply le_trans _ (le_abs_self _)
  simpa only [Pi.mul_apply, abs_mul, Real.norm_eq_abs, wt_zero, one_pow, one_mul] using
    integral_cauchy (Λ := 0) ht.cont hu.cont

end Balance

/-! ## Energy pairings -/

abbrev C := CX ℝ

def ab (x y : C) : ℝ := x.1 * y.1 + x.2 * y.2

def pair (f g : Fld C) : Fld ℝ := fun x => ab (f x) (g x)

omit [Setup] in
lemma ab_bi : IsBilinearMap ℝ ab := by
  unfold ab
  constructor <;> intros <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> rarith

omit [Setup] in
lemma pair_fine {f g : Fld C} (hf : Fine f) (hg : Fine g) :
    Fine (pair f g) :=
  by unfold pair; exact Fine.bi ab_bi hf hg

variable {f g : HF C}

lemma pair_balance (hf : Sea v f) (hg : Sea r g) :
    Balance (v+r) (pair f g) :=
  (Balance.mul (hf.lin (.fst ℝ ℝ ℝ)) (hg.lin (.fst ℝ ℝ ℝ))).add
    (Balance.mul (hf.lin (.snd ℝ ℝ ℝ)) (hg.lin (.snd ℝ ℝ ℝ)))

lemma pair_lower (hf : Ev (Fine f)) (h : Balance (v+v) (pair f f)) :
    Sea v f := by
  refine ⟨hf, Size.real.mpr ?_⟩
  have ha := Size.real.mp h.avg
  simp only [wp_add] at ha
  have hb : mass 0 f ^ 2 ≲[loss] w^v * w^v := by
    refine .trans (.of_le (.of_forall (sq_nonneg _)) ?_) ha
    filter_upwards [hf] with t ht
    rw [mass_sq_zero]
    refine integral_mono ((ht.cont.norm.pow 2).integrable_svol)
      (pair_fine ht ht).cont.integrable_svol (fun x => ?_)
    rw [Prod.norm_def, pair, ab, Real.norm_eq_abs, Real.norm_eq_abs]
    cases le_total |(f x).1| |(f x).2| with
    | inl h => rw [max_eq_right h, sq_abs]; rarith [sq_nonneg (f x).1]
    | inr h => rw [max_eq_left h, sq_abs]; rarith [sq_nonneg (f x).2]
  change mass 0 f ≲[loss] _
  vgrow [hb]

def flux [UIdx] (f g : Fld C) (i : Fin 4) : Fld ℝ :=
  w^2 • pd i (pair f g)

def note [UIdx] [Load] (k l : Charge) (f g : Fld C) (i : Fin 4) : Fld ℝ :=
  fun x => moment (l-k) x i * ab (f x) (rotC (g x))

section
variable [Pick]

lemma gap (hf : Spin v k f) (hg : Spin v l g) (i : Fin 4) :
    Balance (1+v+v) (flux f g i - note k l f g i) := by
  refine ((pair_balance (hf.defect i) hg.sea).add
    ((pair_balance hf.sea (hg.defect i)).mono (by rarith))).congr ?_
  filter_upwards [hf.sea.fine,hg.sea.fine] with t h h'
  funext x
  simp only [Pi.add_apply, pair, scratch, Pi.sub_apply, flux, Pi.smul_apply,
    note, moment_sub,
    (linearLeft ab_bi _).map_sub, (linearRight ab_bi _).map_sub,
    ab_bi.smul_left, ab_bi.smul_right, smul_eq_mul]
  unfold pair
  have hr (a b : C) : ab (rotC a) b = -ab a (rotC b) := by simp only [ab, rotC]; rarith
  rw [h.pdBi h' ab_bi, Pi.add_apply, hr]
  rarith

lemma diag (hf : Spin v k f) (hg : Spin v k g) (i : Fin 4) :
    Balance (1+v+v) (flux f g i) := by
  apply (gap hf hg i).congr
  refine .of_forall (funext fun x => ?_)
  rw [Pi.sub_apply, note, moment_sub, sub_self, Pi.zero_apply, Pi.zero_apply, zero_mul, sub_zero]

end

/-- A bookkeeper for boundary traces; negative at initial time,
positive at final. -/
def bank : Fld ℝ := fun x => 100 * x 0 - 23

omit [Setup] in
lemma fine_bank : Fine bank :=
  ⟨(contDiff_const.mul (contDiff_apply ℝ ℝ 0)).sub contDiff_const,
    fun x k => by simp [bank, lat]⟩

lemma peak_of_fine [Ready] {m : Fld E} (hm : Fine m) : Peak slab 0 m := by
  let S : Set (V 4) := Set.Icc (tx (-0.05) 0) (tx topTime 1)
  obtain ⟨c,hc⟩ := (show IsCompact S from isCompact_Icc).exists_bound_of_continuousOn
    hm.cont.continuousOn
  refine ⟨.of_forall hm, fun {x} hx =>
    (Size.const c).smaller (.of_le (.of_forall (norm_nonneg _)) ?_)⟩
  filter_upwards [span, hx] with t h h'
  obtain ⟨k,hk⟩ := exists_cell h'
  rw [← hm.periodic x k]
  refine hc _ ⟨le_trans ?_ hk.1,hk.2⟩
  intro i
  cases i using Fin.cases with
  | zero => exact h.after.le
  | succ i => simp

def save (f : Fld C) : Fld C :=
  fun x => bank x • f x

lemma save_spin [Pick] [Ready] (hf : Spin v k f) :
    Spin v k (save f) :=
  hf.smul (peak_of_fine fine_bank)
    (fun i => (peak_of_fine (fine_bank.pd i)).mono (by rarith))

section
variable [UIdx]

omit [Setup] [UIdx] in
lemma ab_save (f g : Fld C) (x : V 4) :
    |pair f g x| ≤ pair f f x + pair g g x := by
  unfold pair ab
  have h (a b : ℝ) : |a*b| ≤ a*a + b*b := by
    rw [abs_le]
    constructor
    · rarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    · rarith [sq_nonneg (a-b), sq_nonneg a, sq_nonneg b]
  exact (abs_add_le ..).trans ((add_le_add (h ..) (h ..)).trans (by rarith))

def diff (a : Fld ℝ) : ℝ :=
  (∫ x, a (tx topTime x) ∂Micro.tvol) - ∫ x, a (tx firstTime x) ∂Micro.tvol

lemma diff_abs_le {a b : Fld ℝ} (ha : Continuous a) (hb : Continuous b)
    (ht : ∀ x, |a (tx topTime x)| ≤ b (tx topTime x))
    (hs : ∀ x, |a (tx firstTime x)| ≤ -b (tx firstTime x)) :
    |diff a| ≤ diff b := by
  refine (abs_sub _ _).trans (add_le_add
    (abs_integral_le_integral_abs.trans (integral_mono
      ((ha.integrable_slice _).abs) (hb.integrable_slice _) ht))
    (abs_integral_le_integral_abs.trans ?_))
  rw [← integral_neg]
  exact integral_mono (ha.integrable_slice _).abs (hb.integrable_slice _).neg hs

lemma diff_add {a b : Fld ℝ} (ha : Continuous a) (hb : Continuous b) :
    diff (a+b) = diff a + diff b := by
  simp only [diff, Pi.add_apply, integral_add (ha.integrable_slice _) (hb.integrable_slice _)]
  rarith

variable {f g : Fld C}

omit [Setup] [UIdx] in
lemma fine_save (hf : Fine f) : Fine (save f) :=
  fine_bank.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf

lemma bank_abs (h : Span) (hf : Fine f) (hg : Fine g) :
    |diff (pair f g)| ≤ diff (pair f (save f)) + diff (pair g (save g)) := by
  have cf := (pair_fine hf (fine_save hf)).cont
  have cg := (pair_fine hg (fine_save hg)).cont
  rw [← diff_add cf cg]
  have e (x : V 4) : (pair f (save f) + pair g (save g)) x =
      bank x * (pair f f x + pair g g x) := by
    unfold pair save
    simp only [Pi.add_apply, ab_bi.smul_right, smul_eq_mul, mul_add]
  refine diff_abs_le (pair_fine hf hg).cont (cf.add cg) ?_ ?_
  · intro x
    rw [e]
    have b : 1 ≤ bank (tx topTime x) := by rw [bank, tx_zero, topTime]; darith
    exact (le_mul_of_one_le_left (abs_nonneg _) b).trans
      (mul_le_mul_of_nonneg_left (ab_save ..) (by rarith [b]))
  · intro x
    rw [e, ← neg_mul]
    have b : 1 ≤ -bank (tx firstTime x) := by
      rw [bank, tx_zero]; darith [h.cross, crossing_after]
    exact (le_mul_of_one_le_left (abs_nonneg _) b).trans
      (mul_le_mul_of_nonneg_left (ab_save ..) (by rarith [b]))

lemma avg_flux (h : Span) (hf : Fine f) (hg : Fine g) (i : Fin 4) :
    (∫ x, flux f g i x ∂svol) = w^2 * (if i = 0 then diff (pair f g) else 0) := by
  simp only [flux, Pi.smul_apply, smul_eq_mul, integral_const_mul,
    (pair_fine hf hg).integral_pd h, diff]

end

variable [Pick] [Ready]

lemma balance_flux (hf : Spin v k f) (hg : Spin v l g) (i : Fin 4) :
    Balance (1+v+v) (flux f g i) := by
  have h := (diag hf (save_spin hf) i).avg.add (diag hg (save_spin hg) i).avg
  refine ⟨filter_all _ => ((pair_fine ¡hf.sea.fine ¡hg.sea.fine).pd i).smul _,
    h.smaller (.of_le (.of_forall (norm_nonneg _)) ?_)⟩
  filter_upwards [span,hf.sea.fine,hg.sea.fine] with t hs hf hg
  rw [avg_flux hs hf hg, avg_flux hs hf (fine_save hf), avg_flux hs hg (fine_save hg)]
  split
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg w), ← mul_add]
    exact mul_le_mul_of_nonneg_left (bank_abs hs hf hg) (sq_nonneg _)
  · simp

lemma moment_pair (hf : Spin v k f) (hg : Spin v l g) (i : Fin 4) :
    Balance (1+v+v) (fun x => moment (l-k) x i * pair f g x) := by
  refine ((balance_flux hf.rot hg i).sub (gap hf.rot hg i)).congr (.of_forall ?_)
  intro
  rw [sub_sub_cancel]
  funext x
  have e (a b : C) : ab (rotC a) (rotC b) = ab a b := by simp only [ab, rotC]; rarith
  rw [note, e, pair]

variable [SymAPI]

lemma cross_active (hf : Spin v k f) (hg : Spin v l g)
    (hne : Ev (l ≠ k)) (h : Ev (Band (l-k))) :
    Balance (1+v+v) (pair f g) := by
  have a (i : Fin 4) : Spin v l (fun x => probe (l-k) x i • g x) := by
    have p := (SymAPI.probe.spot h).lin (ContinuousLinearMap.proj i)
    exact hg.smul p.peak fun j => (p.pd j).peak.mono (by unfold q₀; darith)
  refine (Balance.add4
     (f := fun i x => moment (l-k) x i * pair f (fun z => probe (l-k) z i • g z) x)
     (fun i => moment_pair hf (a i) i)).eqOn
     (filter_all _ => pair_fine ¡hf.sea.fine ¡hg.sea.fine) ?_
  filter_upwards [SymAPI.rows, hne, h, hf.carried, hg.carried] with t hr hn hb hf hg
  intro x hx
  simp only [Finset.sum_apply, pair, ab_bi.smul_right, smul_eq_mul, ← mul_assoc,
    ← Finset.sum_mul]
  by_cases z : ab (f x) (g x) = 0
  · rw [z, mul_zero]
  have hf' : x ∈ joint k := by
    by_contra no
    exact z (by rw [hf x no, (linearLeft ab_bi _).map_zero])
  have hg' : x ∈ joint l := by
    by_contra no
    exact z (by rw [hg x no, (linearRight ab_bi _).map_zero])
  rw [Fin.sum_univ_four, add_assoc (_*_) (_*_) (_*_), add_assoc]
  change dot4 (moment (l-k) x) (probe (l-k) x) * _ = _
  rw [(hr _ (sub_ne_zero.mpr hn) hb _ ⟨hx, joint_sub ⟨hg', hf'⟩⟩).probe_dot, one_mul]

lemma cross (hf : Spin v k f) (hg : Spin v l g) (hne : Ev (l ≠ k)) :
    Balance (1+v+v) (pair f g) := by
  rcases hf.range with hk|z
  · rcases hg.range with hl|z
    · exact cross_active hf hg hne (hl.sub hk).band
    · exact Balance.zero.congr (filter_all _ => by
        rw [¡z]; exact funext fun _ => (linearRight ab_bi _).map_zero.symm)
  · exact Balance.zero.congr (filter_all _ => by
      rw [¡z]; exact funext fun _ => (linearLeft ab_bi _).map_zero.symm)

/-! ## Separation -/

omit [Setup] [Ready] [Pick] [SymAPI] in
lemma linear_sum {E F ι : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {L : E → F}
    (h : IsLinearMap ℝ L) (s : Finset ι) (f : ι → E) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) :=
  map_sum (IsLinearMap.mk' _ h) f s

omit [Pick] [SymAPI] in
lemma erase_cost (k : Hy Charge) : Size 0 (Nat.cast (R := ℝ) (roll.erase k).card) := by
  refine roll_cost.smaller (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_))
  intro
  simpa only [Real.norm_natCast] using
    Nat.cast_le (α := ℝ) |>.mpr (Finset.card_erase_le ..)

lemma separate_scalar {u : Hy (Hard ℝ)}
    (hu : ∀ j : Hy Charge, Spin v j (u j))
    (hr : r ≤ 1) (hs : Sea (r+v) (∑ j ∈ roll, u j)) (k : Hy Charge) :
    Sea (r/2+v) (u k) := by
  have hf := hu k
  rcases hf.range with hk|z
  swap
  · exact Surf.zero.congr (z.mono Eq.symm)
  have hm : Ev (k ∈ roll) := filter_all _ => mem_roll.mpr ¡hk.band
  have c := erase_cost k
  have t : Balance (1+v+v) (∑ j ∈ roll.erase k, pair (u k) (u j)) :=
    Balance.sum c fun j hj => cross hf (hu j) (filter_all _ => (Finset.mem_erase.mp ¡hj).1)
  have p := pair_balance hf.sea hs
  refine pair_lower hf.sea.fine (((p.sub (t.mono (by rarith [hr]))).mono (by rarith)).congr ?_)
  filter_upwards [hm] with i hi
  funext x
  simp only [Pi.sub_apply, pair, Finset.sum_apply, linear_sum (linearRight ab_bi _)]
  rw [← Finset.sum_erase_add _ _ hi, add_sub_cancel_left]

omit [Pick] [Ready] [SymAPI] in
lemma sea_of_linear [FiniteDimensional ℝ E] {u : HF E}
    (h : ∀ L : E →L[ℝ] ℝ, Sea v (fun x => L (u x))) :
    Sea v u := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have a : Sea v (fun x => e (u x)) :=
    Surf.pi (f := fun i x => e (u x) i)
      (fun i => h ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap))
  exact (a.lin e.symm).congr (.of_forall (funext fun _ => e.symm_apply_apply _))

lemma separate [FiniteDimensional ℝ E] {u : Hy (Hard E)}
    (hu : ∀ j : Hy Charge, Spin v j (u j))
    (hr : r ≤ 1) (hs : Sea (r+v) (∑ j ∈ roll, u j)) (k : Hy Charge) :
    Sea (r/2+v) (u k) := by
  have a (L : E →L[ℝ] ℝ) : Sea (r/2+v) (fun x => mapC L (u k x)) := by
    refine separate_scalar (u := fun j x => mapC L (u j x)) (fun j => (hu j).map L.isLinear)
      hr ((hs.map (mapC_lin L.isLinear)).congr (.of_forall ?_)) k
    intro
    funext x
    simp only [Finset.sum_apply, linear_sum (mapC_lin L.isLinear)]
    rfl
  have b : Sea (r/2+v) (fun x => (u k x).1) :=
    sea_of_linear fun L => (a L).lin (.fst ℝ ℝ ℝ)
  have c : Sea (r/2+v) (fun x => (u k x).2) :=
    sea_of_linear fun L => (a L).lin (.snd ℝ ℝ ℝ)
  exact b.pair c

end Separation

/-! ## Recovery by kinetic symbol rows

The kinetic component H (a current) is controlled by four linear tests:

* its compatibility rows: divergence (symbol), low slot.
* the complementary row and cokernel.

We use the result in L² on a hard charge. For the pointwise lower bound,
use compactness in the single-sheet case (just undo a scaling);
in the mixed case, use that the pole identity works also in the
size residue field. See `Refract` for that device.
-/

namespace Reentry
open Lines Refract CEFE.Wave Separation Rules

variable [Setup]

section Scalar
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
lemma gain_norm {u : Hy E} : Gain Size 0 u ↔ ‖u‖ ≺[loss] 1 := by
  rw [← real_gain]
  simp only [Gain, Size.norm_iff]

lemma from_test {u : HF E} (hu : Ev (Fine u)) {v : ℝ} {f : HF F} (hf : Sea v f)
    (test : ∀ x : Hy (V 4), Ev (x ∈ slab) → ∀ c : Hy ℝ, Ev (‖c • u x‖ = 1) →
      ¬ Gain Size 0 (c • f x)) :
    Sea v u := by
  refine Surf.ofLt fun r hr => ?_
  have p : Peak slab (r-v) (fun _ => w^(r-v)) :=
    ⟨.of_forall (Fine.const _), fun _ => Size.wp _⟩
  have h : Sea r (fun x => w^(r-v) • f x) :=
    (hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ) p).mono (by rarith)
  refine h.smaller hu (ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_)
  by_contra no
  have z : Ev (‖w^(r-v) • f x‖ < ‖u x‖) :=
    (ev_not.mpr no).mono fun a => lt_of_not_ge a
  refine test x hx ‖u x‖⁻¹ ?_ ⟨v-r,by rarith [hr],Size.of_le ?_⟩
  · filter_upwards [z] with i hi
    have n := ((norm_nonneg _).trans_lt hi).ne'
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n]
  · filter_upwards [z] with i hi
    have n := (norm_nonneg _).trans_lt hi
    rw [norm_smul, Real.norm_of_nonneg (wppos _).le] at hi
    rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ n]
    apply le_of_mul_le_mul_left _ (wppos (r-v))
    rw [mul_left_comm _ ‖_‖, ← wp_add, sub_add_sub_cancel, sub_self, Real.rpow_zero, mul_one]
    exact hi.le

omit [NormedSpace ℝ E] in
lemma compact_test {A : Type} [TopologicalSpace A] {S : Set A} (hs : IsCompact S)
    (f : A → E) (hc : ContinuousOn f S) (hn : ∀ x ∈ S, f x ≠ 0)
    {x : Hy A} (h : Ev (x ∈ S)) :
    ¬ Gain Size 0 (f x) := by
  rintro ⟨r,hpos,hg⟩
  obtain ⟨_,a⟩ := h.exists
  obtain ⟨z,hz,low⟩ := hs.exists_isMinOn ⟨_,a⟩ hc.norm
  have b := norm_pos_iff.mpr (hn z hz)
  obtain ⟨i,hi,small,big⟩ := (h.and ((wp_lt (half_pos hpos) b).and
    (hg.test (half_lt_self hpos)))).exists
  exact small.not_ge ((low hi).trans big)

lemma gain_pair {u : Hy E} {v : Hy F} :
    Gain Size 0 (u,v) ↔ Gain Size 0 u ∧ Gain Size 0 v := by
  constructor
  · rintro ⟨r,h,h'⟩
    exact ⟨⟨r,h,h'.lin (.fst ℝ E F)⟩, ⟨r,h,h'.lin (.snd ℝ E F)⟩⟩
  · rintro ⟨⟨r,h,a⟩,⟨s,g,b⟩⟩
    have x := (a.lin (.inl ℝ E F)).mono (min_le_left r s)
    have y := (b.lin (.inr ℝ E F)).mono (min_le_right r s)
    exact ⟨min r s, lt_min h g, (x.add y).congr (.of_forall
      (Prod.ext (add_zero _) (zero_add _)))⟩

end Scalar

lemma pure_test [KineticAPI] [LiftAPI]
    {d : Hy Sym.Prism} (h : Within Sym.Bright d)
    {u : Hy (Tri HP)} (hu : Ev (‖u‖ = 1))
    (hv : Gain Size 0 (contract4 d.p u)) (hl : Gain Size 0 (lowSlot (colegs d.m) u))
    (hc : Gain Size 0 (Sym.cmp d u)) (ho : Gain Size 0 (Sym.cok d u)) : False := by
  obtain ⟨S,hs,hb,hd⟩ := h
  refine compact_test (hs.prod (isCompact_sphere 0 1)) (fun z : Sym.Prism × Tri HP =>
    (contract4 z.1.p z.2, lowSlot (colegs z.1.m) z.2, Sym.cmp z.1 z.2, Sym.cok z.1 z.2))
    ?_ ?_ (x := (d,u)) ?_
    (gain_pair.mpr ⟨hv,gain_pair.mpr ⟨hl,gain_pair.mpr ⟨hc,ho⟩⟩⟩)
  · intro z hz
    obtain ⟨hm,ht,hq,hw,hp⟩ := bright_margin (hb _ hz.1)
    refine (ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞) ?_).continuousWithinAt
    poly_fam <;> assumption
  · intro z hz he
    have ha : contract4 z.1.p z.2 = 0 := congrArg Prod.fst he
    have he' : lowSlot (colegs z.1.m) z.2 = 0 := congrArg (fun a => a.2.1) he
    have hh : Sym.cmp z.1 z.2 = 0 := congrArg (fun a => a.2.2.1) he
    have hw : Sym.cok z.1 z.2 = 0 := congrArg (fun a => a.2.2.2) he
    have H := (hb _ hz.1).kin_cmp_eq he' ha hw
    rw [hh, (Sym.kinA ..).map_zero] at H
    simpa [← H] using hz.2
  · exact filter_all _ => ⟨¡hd, by simpa using ¡hu⟩

lemma mixed_test [KineticAPI]
    {m : Hy Mtx} {p v : Hy (V 4)} {u : Hy (Tri HP)}
    (hm : Size 0 m) (hp : Size 0 p) (hv : Size 0 v) (hu : Ev (‖u‖ = 1))
    (hd : ¬ Gain Size 0 m.det) (hq : ¬ Gain Size 0 (quad m p))
    (hlen : Gain Size 0 (contract4 p u)) (hl : Gain Size 0 (lowSlot (colegs m) u))
    (hc : Gain Size 0 (Sym.oblique m p v u)) : False := by
  have hsu : Size 0 u := Size.of_le (filter_all _ => by rw [¡hu, Real.rpow_zero])
  obtain ⟨m,hm',rfl⟩ := fill hm
  obtain ⟨p,hp',rfl⟩ := fill hp
  obtain ⟨v,hv',rfl⟩ := fill hv
  obtain ⟨u,hu',rfl⟩ := fill hsu
  have D : Seen (fun i => (m i).det) := by unfold Seen; poly_fam; assumption
  have md : Clear.lens.allows (fun i => (m i).det) := Or.inl (D.ne.mp hd)
  have Q : Seen (fun i => quad (m i) (p i)) := by unfold Seen; poly_fam <;> assumption
  have qd : Clear.lens.allows (fun i => quad (m i) (p i)) := Or.inl (Q.ne.mp hq)
  have V : Seen (fun i => contract4 (p i) (u i)) := by unfold Seen; poly_fam <;> assumption
  have L : Seen (fun i => lowSlot (colegs (m i)) (u i)) :=
    by unfold Seen; poly_fam <;> assumption
  have H : Seen (fun i => Sym.oblique (m i) (p i) (v i) (u i)) := by
    unfold Seen Sym.oblique
    poly_fam <;> assumption
  have hz : Gain Size 0 (Refract.raw u) := by
    apply hu'.gain.mpr
    filter_upwards [D.ne.mp hd, Q.ne.mp hq, V.gain.mp hlen, L.gain.mp hl, H.gain.mp hc]
      with t hd hq ha hl hc
    change Sym.oblique (dry m) (dry p) (dry v) (dry u) = 0 at hc
    exact (Sym.kin_oblique hd hq (dry v) hl ha).symm.trans
      ((congrArg _ hc).trans (Sym.kinA ..).map_zero)
  have a : Gain Size 0 ‖Refract.raw u‖ := real_gain.mpr (gain_norm.mp hz)
  obtain ⟨_,h,z⟩ := (hu.and (small a 1 one_pos)).exists
  simp [h] at z

lemma gain_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy ℝ} {u : Hy E}
    (ha : Size 0 a) (hu : Gain Size 0 u) : Gain Size 0 (a • u) := by
  obtain ⟨r,hr,h⟩ := hu
  exact ⟨r,hr,(ha.bilin (.lsmul ℝ ℝ) h).mono (zero_add _).ge⟩

variable [Ready] [Pick] {k : Hy Charge}

section
variable [EngineAPI] [KineticAPI] [LiftAPI] [SymAPI]

lemma hard_test (hk : Ev (k ≠ 0 ∧ Band k)) {x : Hy (V 4)} (hx : Ev (x ∈ slab ∩ joint k))
    {u : Hy (Tri HP)} (hu : Ev (‖u‖ = 1))
    (hv : Gain Size 0 (contract4 (moment k x) u))
    (hl : Gain Size 0 (lowSlot (colegs (frame x)) u))
    (hc : Gain Size 0 (cmpH k x u)) (ho : Gain Size 0 (Lines.cok k x u)) : False := by
  obtain ⟨hn,hb⟩ := ev_and.mp hk
  have hs := hx.mono (fun y => y.1)
  by_cases hm : Ev (Mixed k)
  · refine mixed_test (static_frame.spot.val hs) ((pricing_moment.spot hb).val hs)
      ((pricing_probe.spot hb).val hs) hu ?_ ?_ hv hl (adjust hc ?_)
    · obtain ⟨S,a,b,c⟩ := given.frameMargin x hs
      exact compact_test a Matrix.det (by fun_prop) (fun _ i => (b _ i).det) c
    · rw [real_gain]
      exact fun no => no (SymAPI.mixed (hm.and hb) hx).2
    · exact filter_all _ => ((¡lit) k ¡hn ¡hb x ¡hx).cmpH_mixed ¡hm _
  obtain ⟨s,he⟩ := ev_active_sheet hn
  have h : Ev (Single s k) := filter_all _ => (single_or_mixed ¡he).resolve_right ¡(ev_not.mpr hm)
  have hy : Ev (x ∈ slab ∩ collar s) :=
    filter_all _ => ⟨¡hs,(¡loaded).closure_tube (by darith [Setup.r_pos]) ((¡hx).2 _ ¡he)⟩
  have ha := band_beat hb he
  have hne : Ev (beat s k ≠ 0) := by ugrow [ha]
  have hi : Size 0 (beat s k)⁻¹ := by
    rw [Size.real]; simp only [Real.rpow_zero]; vgrow [ha]
  refine pure_test (SymAPI.within hy) hu (adjust (gain_smul hi hv) ?_)
    hl (adjust (gain_smul (beat_cost hb s) hc) ?_) (adjust ho ?_)
  · filter_upwards [h,hne] with _ h n
    rw [h.moment, Pi.smul_apply, (plin% (fun p => contract4 p u)).map_smul, inv_smul_smul₀ n]
    rfl
  · filter_upwards [SymAPI.shape,h,hne,SymAPI.illuminates,hy] with _ a h n b y
    rw [(a k).cmpH_single h, smul_inv_smul₀ n, (b _ _ y).clear_eq]
  · filter_upwards [SymAPI.shape,h,SymAPI.illuminates,hy] with _ a h b y
    rw [(a k).cok_single h, (b _ _ y).soundOut_eq]

lemma hard_sea (hk : Ev (k ≠ 0 ∧ Band k))
    {u : HF (Tri HP)} (hf : Ev (Fine u)) (ht : Ev (Carried k u)) {r : ℝ}
    (hv : Sea r (fun x => contract4 (moment k x) (u x)))
    (hl : Sea r (fun x => lowSlot (colegs (frame x)) (u x)))
    (hc : Sea r (fun x => cmpH k x (u x))) (ho : Sea r (fun x => Lines.cok k x (u x))) :
    Sea r u := by
  refine from_test hf (hv.pair (hl.pair (hc.pair ho))) ?_
  intro x hx c hn bad
  have hx' : Ev (x ∈ slab ∩ joint k) := by
    filter_upwards [hx,ht,hn] with i h t n
    refine ⟨h, ?_⟩
    by_contra no
    rw [t x no, smul_zero, norm_zero] at n
    exact zero_ne_one n
  simp only [Prod.smul_mk] at bad
  obtain ⟨a,z⟩ := gain_pair.mp bad
  obtain ⟨b,z⟩ := gain_pair.mp z
  obtain ⟨e,f⟩ := gain_pair.mp z
  exact hard_test hk hx' hn
    (adjust a (.of_forall ((plin% (@contract4 HP _ _ (moment k x))).map_smul _ _).symm))
    (adjust b (.of_forall (bi.lowSlot.smul_right ..).symm))
    (adjust e (.of_forall (map_smul ..).symm))
    (adjust f (.of_forall (map_smul ..).symm))

end

/-! ## All residual rows -/

section
omit [Setup] [Ready] [Pick]

/-- Divergence symbol on the residual. -/
def breach (p : V 4) (y : Res) : DivRes :=
  (wedgeK p y.E, wedge₂ p y.F, contract4 p y.G, contract4 p y.H)

lemma breach_div (p : V 4) (y : Res) :
    breach p y = divOf (long4 p y) := by
  have a : wedge₂ p y.F = d₂ (long4 p y.F) := by
    unfold wedge₂ w12 d₂ long4
    exact congrArg cyc (funext fun i => funext fun j => funext fun k =>
      ((plin% (fun z : Two TAlg => Two.get z j k)).map_smul _ _).symm)
  rw [breach, a]
  rfl

lemma bi_breach : IsBilinearMap ℝ breach := by unfold breach; poly_fam

/-- Forbidden row symbol. -/
def bar (m : Mtx) (y : Res) := lowSlot (colegs m) y.H

lemma bi_bar : IsBilinearMap ℝ bar := by unfold bar; poly_fam

abbrev Trip := Frm Tcr × Two TAlg × Tri LorAlg
def low (y : Res) : Trip := (y.E,y.F,y.G)

def invade (p : V 4) (u : Split) : Trip :=
  (long4 p u.I, wedgeK p u.U, wedge₂ p u.b)

def pull (v : V 4) (z : DivRes) : Trip :=
  (Sym.ctr₂ v z.dE, ctr₃ v z.dF, long4 v z.dG)

lemma lin_low : IsLinearMap ℝ low := by unfold low; poly_fam
lemma bi_invade : IsBilinearMap ℝ invade := by unfold invade; poly_fam
lemma bi_pull : IsBilinearMap ℝ pull := by unfold pull; poly_fam

end

omit [Ready] [Pick] in
lemma read_low [UIdx] [Load] {k : Charge} {x : V 4} (h : Shape k) (y : Res)
    (hy : y ≠ 0 → Rows k x) :
    invade (moment k x) (Lines.cmp k x y) +
      pull (probe k x) (breach (moment k x) y) = low y := by
  by_cases z : y = 0
  · rw [z, map_zero, (linearRight bi_invade _).map_zero,
      (linearRight bi_breach _).map_zero, (linearRight bi_pull _).map_zero, lin_low.map_zero,
      zero_add]
  rw [h.cmp_eq, h.cmpE_eq, h.cmpF_eq, h.cmpG_eq]
  simp only [invade, Split.I, Split.U, Split.b, pull, DivRes.dE, DivRes.dF, DivRes.dG,
    breach, Prod.mk_add_mk, Cartan.on_one, Cartan.on_two, Cartan.on_three,
    (hy z).probe_dot, one_smul, add_sub_cancel, sub_add_cancel, low]

/-- Readout conditions on a hard wave. Complexified slots are handled below. -/
structure Read (k : Hy Charge) (r : ℝ) (f : HF Res) : Prop where
  fine : Ev (Fine f)
  carried : Ev (Carried k f)
  breach : Sea r (fun x => breach (moment k x) (f x))
  front : Sea r (fun x => Lines.cmp k x (f x))
  back : Sea r (fun x => Lines.cok k x (f x).H)

variable [SymAPI] {r : ℝ} {f : HF Res}

lemma Read.trip (h : Read k r f) (hk : Ev (k ≠ 0 ∧ Band k)) :
    Sea r (fun x => low (f x)) := by
  have hb := (ev_and.mp hk).2
  have a := h.front.bi bi_invade (pricing_moment.spot hb).peak
  have b := h.breach.bi bi_pull (pricing_probe.spot hb).peak
  refine ((a.add b).mono (zero_add _).ge).eqOn
    (filter_all _ => (¡h.fine).map lin_low) ?_
  filter_upwards [hk,h.carried,SymAPI.shape,SymAPI.rows] with i hk hc a b
  intro x hx
  exact read_low (a k) _ (fun ne => b k hk.1 hk.2 x
    ⟨hx,by_contra fun no => ne (hc x no)⟩)

lemma Read.sea [EngineAPI] [KineticAPI] [LiftAPI]
    (h : Read k r f) (hk : Ev (k ≠ 0 ∧ Band k))
    (hb : Sea r (fun x => bar (frame x) (f x))) :
    Sea r f := by
  have hh : Sea r (fun x => (f x).H) :=
    hard_sea hk (filter_all _ => (¡h.fine).map linear.Res.H)
      (filter_all _ => (¡h.carried).post fun x z => by rw [z]; rfl)
      (without_expected_type h.breach.map linear.DivRes.dH) hb
      ((h.front.map linear.Split.a).congr
        (filter_all _ => funext fun x => by rw [((¡SymAPI.shape) k).cmp_eq]; rfl))
      h.back
  let L (z : Trip × Tri HP) : Res := (z.1.1,z.1.2.1,z.1.2.2,z.2)
  exact without_expected_type ((h.trip hk).pair hh).map
    (show IsLinearMap ℝ L by unfold L; poly_fam)

end Reentry

/-! ## Recovery of waves -/

namespace Separation

open Reentry Rescue Lines Rules CEFE.Wave

variable [Setup]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A wave decomposition (zero charge included). -/
structure Choir [Pick] (v : ℝ) (s : HF E) (f : Hy (Hard E)) : Prop where
  sum : Ev (∑ k ∈ roll, f k = fun x => embedC (s x))
  spins (k : Hy Charge) : Spin v k (f k)

namespace Choir

variable [Pick] [Ready] {v : ℝ} {s : HF E} {f : Hy (Hard E)}

lemma sea (h : Choir v s f) : Sea v s :=
  ((Surf.hsum roll_cost (fun k _ => (h.spins k).sea)).congr h.sum).lin (.fst ℝ E E)

lemma gain [FiniteDimensional ℝ E] [SymAPI] (h : Choir v s f)
    {d : ℝ} (hd : d ≤ 1) (hs : Sea (d+v) s) (k : Hy Charge) :
    Sea (d/2+v) (f k) :=
  separate h.spins hd ((hs.map embedC_lin).congr (h.sum.mono Eq.symm)) k

lemma rest {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (h : Choir v s f) {r : ℝ} {y : HF E}
    (hz : Sea r (fun x => (f 0 x).1 - y x))
    {L : E → F} (hl : IsLinearMap ℝ L)
    (hk : ∀ k : Hy Charge, Ev (k ≠ 0 ∧ Band k) → Sea r (fun x => L (f k x).1)) :
    Sea r (fun x => L ((s-y) x)) := by
  have ha : Sea r (∑ k ∈ roll.erase 0, fun x => L (f k x).1) :=
    Surf.hsum (erase_cost 0) fun k b => hk k (by
      filter_upwards [b] with _ i
      rw [Finset.mem_erase, mem_roll] at i; exact i)
  refine (ha.add (hz.map hl)).congr ?_
  filter_upwards [h.sum] with i hi
  funext x
  have e : ∑ k ∈ roll, (f k x).1 = s x := by
    simpa [Finset.sum_apply, Prod.fst_sum, embedC] using congrArg Prod.fst (congrFun hi x)
  rw [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, ← e,
    ← Finset.sum_erase_add _ _ (mem_roll.mpr band_zero), add_sub_assoc, hl.map_add,
    linear_sum hl]

end Choir
end

/-! ### Reading compatibility on waves -/

def rel (z : Frm (CX Res)) : CX DivRes :=
  (divOf (fun i => (z i).1), divOf (fun i => (z i).2))

omit [Setup] in
lemma lin_rel : IsLinearMap ℝ rel := by unfold rel; poly_fam

def shout [UIdx] [Load] (k : Charge) (f : Fld (CX Res)) : Fld (CX DivRes) :=
  fun x => leftC breach (moment k x) (rotC (f x))

omit [Setup] in
lemma rel_long (p : V 4) (y : CX Res) :
    rel (long4 p y) = leftC breach p y := by
  unfold leftC mapC
  rw [breach_div, breach_div]
  rfl

omit [Setup] in
lemma rel_zero (p : Frm Res) :
    rel (fun i => embedC (p i)) = embedC (divOf p) :=
  Prod.ext rfl linear.divOf.map_zero

lemma shout_eq [UIdx] [Load]
    {s : Fld Res} (hs : Fine s)
    {f : Hard Res} (hf : ∀ k, Fine (f k))
    (e : ∑ k ∈ roll, f k = fun x => embedC (s x)) (x : V 4) :
    embedC (w^2 • divRes s x) -
      rel (fun i => ∑ k ∈ roll, scratch k (f k) i x) =
      ∑ k ∈ roll, shout k (f k) x := by
  let j (k : Charge) := long4 (moment k x) (rotC (f k x))
  have h : (fun i => ∑ k ∈ roll, scratch k (f k) i x) =
      w^2 • (fun i => embedC (parts s x i)) - ∑ k ∈ roll, j k := by
    funext i
    unfold scratch
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← pd_sum (fun k _ => (hf k).diff x),
      e, hs.pdMap embedC_lin, Pi.sub_apply, Finset.sum_apply]
    simp only [j, long4, Pi.smul_apply, parts]
  rw [h, lin_rel.map_sub, lin_rel.map_smul, rel_zero, divRes,
    embedC_lin.map_smul, sub_sub_cancel, linear_sum lin_rel]
  simp only [j, rel_long, shout]

variable [Pick] [Ready] {v : ℝ} {s : HF Res} {f : Hy (Hard Res)}

lemma spin_shout {k : Hy Charge} {a : HF (CX Res)}
    (h : Spin v k a) : Spin v k (shout k a) := by
  rcases h.range with hk|z
  · have p := pricing_moment.spot hk.band
    unfold shout
    exact h.rot.bi bi_breach p.peak
      (fun i => (p.pd i).peak.mono (by unfold q₀; darith))
  · refine .null ?_
    filter_upwards [z] with _ hz
    funext x
    rw [shout, hz, Pi.zero_apply, rotC_lin.map_zero]
    exact (linearRight (leftC_bi bi_breach) _).map_zero

variable [SymAPI]

/-- Use the divergence identity on the total, then separate to
read the divergence symbol on each wave. -/
lemma Choir.div (h : Choir v s f) (hd : Sea v (divRes s)) (k : Hy Charge) :
    Sea (1/2+v) (fun x => breach (moment k x) (f k x).1) := by
  have a : Sea (1+v) (fun x i => ∑ k ∈ roll, scratch k (f k) i x) := by
    refine Surf.pi (f := fun i x => ∑ k ∈ roll, scratch k (f k) i x) (fun i => ?_)
    exact (Surf.hsum (f := fun k => scratch k (f k) i)
      roll_cost (fun k _ => (h.spins k).defect i)).congr
        (.of_forall (funext fun _ => Finset.sum_apply ..))
  have b : Sea (1+v) (fun x => embedC (w^2 • divRes s x)) := by
    simp only [sq]
    toll [hd, peak_w]
  have hf : Ev (∀ k, Fine (f k)) := ev_forall.mpr fun k => (h.spins k).sea.fine
  have t : Sea (1+v) (∑ k ∈ roll, shout k (f k)) :=
    (b.sub (a.map lin_rel)).congr (filter_all _ => funext fun x => by
      rw [Pi.sub_apply, Finset.sum_apply]
      exact shout_eq ¡h.sea.fine ¡hf ¡h.sum x)
  exact without_expected_type (separate (u := fun k => shout k (f k))
    (fun k => spin_shout (h.spins k)) le_rfl t k).lin (.snd ℝ _ _)

lemma Choir.bar_gain (h : Choir v s f) {d : ℝ} (hd : d ≤ 1)
    (hs : Sea (d+v) (fun x => bar (frame x) (s x))) (k : Hy Charge) :
    Sea (d/2+v) (fun x => bar (frame x) (f k x).1) := by
  let g : Hy (Hard LorAlg) := fun k x => leftC bar (frame x) (f k x)
  have c : Choir v (fun x => bar (frame x) (s x)) g := by
    have p := static_frame.spot
    refine ⟨?_, fun k => (h.spins k).bi bi_bar p.peak
      (fun i => (p.pd i).peak.mono (by unfold q₀; darith))⟩
    filter_upwards [h.sum] with _ e
    funext x
    rw [Finset.sum_apply]
    unfold g
    rw [← linear_sum (linearRight (leftC_bi bi_bar) _), ← Finset.sum_apply, e]
    exact Prod.ext rfl (linearRight bi_bar _).map_zero
  exact without_expected_type (c.gain hd hs k).lin (.fst ℝ _ _)

end Separation

/-! ### Soft-wave recovery step -/

namespace Rescue
open Reentry Separation Lines Rules CEFE.Wave

variable [Setup] [Pick] [Ready] {v : ℝ} {s y : HF Res}

lemma quiet_flag (hs : Ev (Quiet s)) : Ev (Quiet (flag frame s)) :=
  filter_all _ => quiet_wash (weave.quiet ¡temper_frame.fine ¡hs)

lemma flag_sub (hs : Ev (Quiet s)) (hy : Ev (Quiet y)) :
    Ev (flag frame (s-y) = flag frame s - flag frame y) := by
  filter_upwards [hs,hy,temper_frame.fine] with _ hs hy hm
  exact (congrArg wash ((weave.run_lin _).map_sub _ _)).trans
    (wash_sub (weave.fine hm hs.toFine) (weave.fine hm hy.toFine))

variable [SlabAPI]

lemma sea_flag (hq : Ev (Quiet s)) (hs : Sea v s) : Sea v (flag frame s) :=
  sea_wash (filter_all _ => weave.quiet ¡temper_frame.fine ¡hq)
    (weave.surf (weave.paid temper_frame) hs)

omit [Pick] [Ready] [SlabAPI] in
lemma flag_F [UIdx] {m : Fld Mtx} {z : Fld Res}
    (t : Span) (hm : Fine m) (hq : Quiet z) {x} (hx : x ∈ slab) :
    (flag m z x).F = edge₁ (H₂.send (Res.F ∘ z)) x :=
  congrArg Res.F (project_eq t hm hq hx).symm

omit [Pick] [Ready] [SlabAPI] in
lemma flag_F_eq [UIdx] {m : Fld Mtx} {z z' : Fld Res}
    (t : Span) (hm : Fine m) (hq : Quiet z) (hq' : Quiet z') {x} (hx : x ∈ slab)
    (e : Res.F ∘ z = Res.F ∘ z') :
    (flag m z x).F = (flag m z' x).F :=
  (flag_F t hm hq hx).trans
    ((congrArg (fun f => edge₁ (H₂.send f) x) e).trans (flag_F t hm hq' hx).symm)

lemma sea_f_flag (hq : Ev (Quiet s)) (hs : Sea v (fun x => (s x).F)) :
    Sea v (fun x => (flag frame s x).F) := by
  let i (a : Two TAlg) : Res := (0,a,0,0)
  have l : IsLinearMap ℝ i := by unfold i; poly_fam
  have q : Ev (Quiet (fun x => i (s x).F)) :=
    filter_all _ => ((¡hq).map linear.Res.F).map l
  refine ((sea_flag q (hs.map l)).map linear.Res.F).eqOn
    (filter_all _ => (¡(quiet_flag hq)).toFine.map linear.Res.F) ?_
  filter_upwards [hq,q,temper_frame.fine,span] with _ h q m t
  intro x hx
  exact flag_F_eq t m q h hx rfl

variable [EngineAPI] [KineticAPI] [LiftAPI] [SymAPI] [LocAPI]

/-- Tests on all charges. At zero use a field y equal to the soft amplitude
(modulo negligible differences) that is quiet. -/
structure Listening (s y : HF Res) (u : HF Split) (f : Hy (Hard Res)) : Prop where
  rough : Rough u
  quiet : Ev (Quiet s)
  err : Ghost Sea (dErr u s)
  lawEst : Ghost Sea (law.run u s)
  soft : Ev (Quiet y)
  matchSoft : Ghost Sea (fun x => (f 0 x).1 - y x)
  flagEst : Ghost Sea (flag frame y)
  front (k : Hy Charge) : Ev (k ≠ 0 ∧ Band k) →
    Ghost Sea (fun x => Lines.cmp k x (f k x).1)
  back (k : Hy Charge) : Ev (k ≠ 0 ∧ Band k) →
    Ghost Sea (fun x => Lines.cok k x (f k x).1.H)

/-- Improve residuals. First one component at the hard charges is recovered;
then this lets us fire the forbidden-row symbol on all waves. -/
lemma improve_choir {u : HF Split} {f : Hy (Hard Res)}
    (a : Listening s y u f) (c : Choir v s f) (k : Hy Charge) :
    Sea (d₀/4 + v) (f k) := by
  have surf {d} (hd : 0 < d) (le : d ≤ d₀) : Surface d v u s :=
    ⟨hd,le,a.rough,a.quiet,c.sea,a.err _,a.lawEst _⟩
  have su := surf d₀_pos le_rfl
  have d₁ : d₀ ≤ 1/2 := by unfold d₀; norm_num
  have subq : Ev (Quiet (s-y)) := filter_all _ => (¡a.quiet).sub ¡a.soft
  have sub : Ev (flag frame (s-y) + flag frame y = flag frame s) :=
    (flag_sub a.quiet a.soft).mono fun e => by rw [e, sub_add_cancel]
  have read (j : Hy Charge) (hj : Ev (j ≠ 0 ∧ Band j)) (r) (hr : r ≤ d₀) :
      Read j (r+v) (fun x => (f j x).1) :=
    ⟨filter_all _ => (¡(c.spins j).sea.fine).lin (.fst ℝ _ _),
      filter_all _ => (¡(c.spins j).carried).post fun _ e => congrArg Prod.fst e,
      (c.div su.sea_div j).mono (by rarith [hr,d₁]), a.front j hj _, a.back j hj _⟩
  have low : Sea (d₀+v) (nick.run frame s) := by
    have fie := c.rest (a.matchSoft (d₀+v)) linear.Res.F fun j hj =>
      without_expected_type ((read j hj _ le_rfl).trip hj).map (plin% (fun z : Trip => z.2.1))
    have de := sea_f_flag subq fie
    apply su.f_stage
    refine (de.add ((a.flagEst _).map linear.Res.F)).congr ?_
    exact sub.mono fun e => funext fun x => congrArg (fun f : Fld Res => (f x).F) e
  have le : d₀/2 ≤ d₀ := by rarith [d₀_pos]
  have good : Sea (d₀/2+v) (s-y) :=
    without_expected_type c.rest (a.matchSoft _) (plin% (fun z : Res => z)) fun j hj =>
      (read j hj _ le).sea hj (c.bar_gain (by rarith [d₁]) low j)
  have surf₂ := surf (half_pos d₀_pos) le
  have hs := surf₂.improve_ref (((sea_flag subq good).add (a.flagEst _)).congr sub)
  exact (c.gain (by rarith [d₁]) hs k).mono (by rarith)

end Rescue

/-! ## Passing from envelopes to oscillating waves

Importantly, given a coarse envelope bound and an amplitude Sea v bound at
*any* order, we still get the Spin condition at that order. This lets us
iterate both separation and recovery.
-/

namespace Separation

variable [Setup]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {v r : ℝ}

lemma transfer_spin {f g : HF (CX E)} (h : Sea v f)
    (hg : Ev (Fine g))
    (e : Ev (∀ x, ∃ t : ℝ, g x = spinC t (f x))) :
    Sea v g := by
  let L := (scaleC_bi (E := E)).toContinuousBilinearMap
  refine (h.lin (‖L‖ • ContinuousLinearMap.id ℝ (CX E))).smaller hg ?_
  filter_upwards [e] with i hi
  intro x _
  obtain ⟨t,ht⟩ := hi x
  rw [ht]
  change ‖L _ _‖ ≤ ‖‖L‖ • f x‖
  rw [norm_smul]
  erw [Real.norm_of_nonneg (norm_nonneg L)]
  exact (L.le_opNorm₂ ..).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (norm_unitC_le _)) (norm_nonneg _))

variable [Pick] [Ready] {k : Hy Charge} {c : Hy Chord}

lemma sea_swirl {f : HF (CX E)} (h : Sea v f) (hc : Tune c)
    (hs : Ev (Carried k f)) :
    Sea v (swirl c k f) :=
  transfer_spin h (hc.swirl_fine hs h.fine) (.of_forall fun _ => ⟨_,rfl⟩)

omit [Ready] in
lemma of_swirl {f : HF (CX E)} (h : Sea v (swirl c k f)) (hf : Ev (Fine f)) :
    Sea v f :=
  transfer_spin h hf (.of_forall fun x =>
    ⟨-angle c k x,by rw [swirl, ← spinC_add, neg_add_cancel, spinC_zero]⟩)

lemma spin_wave {f : HF (CX E)} (hc : Tune c) (hk : SmallCharge k)
    (hs : Ev (Carried k f)) (hf : Spot slab 1 r f) (h : Sea v f) :
    Spin v k (swirl c k f) := by
  have hu := sea_swirl h hc hs
  refine ⟨hu, fun i => ?_, filter_all _ => (¡hs).swirl c, .inl hk⟩
  have dif : Sea (v-1) (pd i f) := by
    simpa [pds_cons] using h.sharp zero_le_one hf [i]
  have p := sea_swirl dif hc (filter_all _ => (¡hs).pd i)
  have b := hc.kickSpot k hk.band
  have est : Sea (1+v) (fun x => w^2 •
      (swirl c k (pd i f) x + kick c k x i • rotC (swirl c k f x))) := by
    simp only [sq]
    toll [peak_w, p, b, hu]
  refine est.congr ?_
  filter_upwards [hc.swirl_pd hs h.fine i] with _ e
  funext x
  rw [scratch, e]
  simp only [swirl, twist, (spinC_lin _).map_add, (spinC_lin _).map_smul, spinC_rot,
    tone, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, add_smul]
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ wpos.ne')]
  abel

/-- Assemble including charge zero. -/
def slot (y : Fld E) (a : Hard E) : Hard E :=
  fun j => if j = 0 then fun x => embedC (y x) else a j

def play [UIdx] [Load] (c : Chord) (y : Fld E) (a : Hard E) : Hard E :=
  fun j => swirl c j (slot y a j)

omit [FiniteDimensional ℝ E] [Pick] [Ready] in
lemma play_zero [UIdx] [Load] (c : Chord) (y : Fld E) (a : Hard E) :
    play c y a 0 = fun x => embedC (y x) := by
  funext x
  simp only [play, slot, ite_true, swirl, angle_zero, spinC_zero]

variable {s y : HF E} {a : Hy (Hard E)}

omit [Ready] in
lemma slot_spot (ha : Envelope r y a) (k : Hy Charge) :
    Spot slab 1 r (slot y a k) := by
  by_cases hz : Ev (k = 0)
  · exact (ha.soft.map embedC_lin).congr
      (filter_all _ => by rw [slot, ite_eq_left ¡hz])
  · exact (ha.hard k).congr (filter_all _ => by rw [slot, ite_eq_right ¡(ev_not.mpr hz)])

omit [Ready] [FiniteDimensional ℝ E] in
lemma slot_carried (ha : Fair a) (k : Hy Charge) :
    Ev (Carried k (slot y a k)) := by
  filter_upwards [ha.carried k] with _ h
  unfold slot
  split
  · intro x hx
    rename_i e
    exact (hx (fun _ n => (n (by rw [e]; rfl)).elim)).elim
  · exact h

omit [Ready] [FiniteDimensional ℝ E] in
lemma play_sum (ha : Fair a) (e : Ev (y + perform c a = s)) :
    Ev (∑ j ∈ roll, play c y a j = fun x => embedC (s x)) := by
  filter_upwards [e,ha.embed_perform c,ha.mean] with _ e h z
  have hm := mem_roll.mpr band_zero
  rw [← Finset.sum_erase_add _ _ hm, z, swirl_zero, add_zero] at h
  have h' : ∑ j ∈ roll.erase 0, play c y a j = embedC ∘ perform c a := by
    rw [h]
    exact Finset.sum_congr rfl fun j hj => by rw [play, slot, ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add _ _ hm, h', play_zero, ← e, add_comm]
  exact funext fun _ => (embedC_lin.map_add _ _).symm

lemma play_choir (ha : Envelope r y a) (hc : Tune c) (e : Ev (y + perform c a = s))
    (h : ∀ j : Hy Charge, Sea v (slot y a j)) :
    Choir v s (play c y a) := by
  refine ⟨play_sum ha.toFair e, fun j => ?_⟩
  by_cases hj : SmallCharge j
  · exact spin_wave hc hj (slot_carried ha.toFair j) (slot_spot ha j) (h j)
  · refine .null ?_
    have nz : Ev (j ≠ 0) := ev_not.mpr fun z => hj (by
      have q := SmallCharge.zero
      unfold SmallCharge at *
      vgrow [z,q])
    filter_upwards [nz,ha.little.vanish hj] with _ n z
    rw [play, slot, ite_eq_right n, z, swirl_zero]

lemma all_choir (ha : Envelope r y a) (hc : Tune c) (e : Ev (y + perform c a = s))
    {d : ℝ} (hd : 0 < d)
    (step : ∀ v : ℝ, Choir v s (play c y a) → ∀ j : Hy Charge, Sea (d+v) (play c y a j))
    (v : ℝ) :
    Choir v s (play c y a) := by
  have steps (n : ℕ) : ∀ j : Hy Charge, Sea (r+n*d) (slot y a j) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact fun j => (slot_spot ha j).peak.surf
    | succ n ih =>
      intro j
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_comm]
      exact of_swirl (k := j) (c := c)
        (step _ (play_choir ha hc e ih) j) (slot_spot ha j).fine
  obtain ⟨n,hn⟩ := exists_nat_gt ((v-r)/d)
  exact play_choir ha hc e fun j => (steps n j).mono (by rarith [(div_lt_iff₀ hd).mp hn])

omit [Pick] in
lemma sea_to_spot {p : ℝ} (hp : 0 ≤ p) {g : HF E} (hs : Spot slab p r g)
    (h : Ghost Sea g) :
    Ghost (Spot slab p) g := by
  intro v
  have z (k : ℕ) (w : ℝ) : Size w (burden k g) :=
    h.tiny_burden ⟨_,hs.size_burden hp (k+1)⟩ (Nat.lt_succ_self k) w
  refine ⟨hs.fine, fun l _ hx =>
    (peak_pds_of_burden hs.fine (z _ _) le_rfl).val hx⟩

end Separation

open Separation in
theorem separation [SymAPI] : SepAPI where
  ghost := by
    intro _ _ _ E _ _ _ c hc r y a ha h
    let s : HF E := y + perform c a
    have w (v : ℝ) : Choir v s (play c y a) :=
      all_choir ha hc (.of_forall rfl) (half_pos (show (0:ℝ) < 1 by norm_num))
        (fun z ch => ch.gain le_rfl (h _).peak.surf) v
    constructor
    · refine sea_to_spot zero_le_one ha.soft fun v => ?_
      have z := ((w v).spins 0).sea
      simp only [play_zero] at z
      exact z.lin (.fst ℝ E E)
    · intro k
      refine sea_to_spot zero_le_one (ha.hard k) fun v => ?_
      by_cases hk : Ev (k = 0)
      · exact Surf.zero.congr (filter_all _ => by rw [¡hk, ¡ha.toFair.mean])
      · exact (of_swirl (k := k) (c := c) ((w v).spins k).sea
          (slot_spot ha k).fine).congr (filter_all _ => by rw [slot, ite_eq_right ¡(ev_not.mpr hk)])

namespace Rescue
open Lines Separation Rules

variable [Setup] [Ready] [Pick]

lemma testWave {c : Hy Chord} (hc : Tune c) {k : Hy Charge} (hk : Ev (k ≠ 0))
    {a : Hy (Hard Res)} (ha : Fair a) (y : HF Res)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : HF (Res →L[ℝ] F))
    (h : Ghost (Spot slab 2) (fun x => playC (L x) (a k x))) :
    Ghost Sea (fun x => L x (play c y a k x).1) := by
  have s : Ev (Carried k (fun x => playC (L x) (a k x))) :=
    filter_all _ => (¡(ha.carried k)).post fun x z => by
      rw [z]; exact (linearRight playC_bi _).map_zero
  intro v
  refine ((sea_swirl ((h v).peak.surf) hc s).lin (.fst ℝ _ _)).congr ?_
  exact filter_all _ => funext fun x => by
    rw [play, slot, ite_eq_right ¡hk]
    exact congrArg Prod.fst (spinC_map (L x).isLinear _ _)

end Rescue

open Rescue Separation Rules CEFE.Wave in
theorem recovery [EngineAPI] [DivAPI] [KineticAPI] [LiftAPI] [SymAPI]
    [SlabAPI] [LocAPI] : RA where
  recover := by
    intro _ _ _ u hu huK c hc r y a ha hap hy hP hcmp hcok
    let s : HF Res := T u - target
    let z : HF Res := (s - (y + perform c a)) + y
    -- Move the negligible error into the soft amplitude for separation.
    -- For quiet recovery of course we use y itself.
    have env : Envelope r z a :=
      ⟨ha.toFair, (hap.rate 1 r).add ha.soft, ha.hard⟩
    have e : Ev (z + perform c a = s) :=
      .of_forall (by intro; unfold z; rw [add_assoc, sub_add_cancel])
    -- Compatibility of the actual residual.
    have us : Shallow 6 u := Shallow.spot (by norm_num) (pad_spot hu)
    have eq : Ev (known.EqOn s 0) := filter_all _ => mismatch ¡sound ¡us.fine ¡huK
    have q : Ev (Quiet s) := filter_all _ => quiet_error ¡sound ¡us.fine ¡huK
    have err : Ghost (Spot active 2) (s - (1:ℝ) • T u) := by
      have a := given.targetTiny.ghost (filter_all _ => (¡loaded).targetFine) 2
      exact fun v => (a v).neg.congr (.of_forall (by
        intro
        unfold s
        rw [one_smul, sub_right_comm (T u) target, sub_self, zero_sub]))
    have cp := compatible le_rfl us (q.mono fun h => h.toFine) eq err
    -- Tests.
    have hear : Listening s y u (play c z a) := by
      refine ⟨pad_rough hu, q, fun v => (cp.1 v).coarse, fun v => (cp.2 v).coarse,
        hy, ?_, ?_, ?_, ?_⟩
      · intro v
        refine (hap v).peak.surf.congr (.of_forall ?_)
        intro
        funext x
        rw [play_zero]
        exact (add_sub_cancel_right _ _).symm
      · intro v
        exact (hP v).peak.surf.eqOn ((quiet_flag hy).mono fun h => h.toFine)
          (filter_all _ => project_eq ¡span ¡temper_frame.fine ¡hy)
      · intro k hk
        exact testWave hc (ev_and.mp hk).1 ha.toFair z (Lines.cmp k) (hcmp k hk)
      · intro k hk
        exact without_expected_type testWave hc (ev_and.mp hk).1 ha.toFair z
          (fun x => (Lines.cok k x).comp linear.Res.H.tubeCL) (hcok k hk)
    -- Recover at all orders.
    have coarse : Spot slab 2 r s := (env.spot hc).congr e
    exact sea_to_spot (by norm_num) coarse fun v =>
      (all_choir env hc e (show 0 < d₀/4 by rarith [d₀_pos])
        (fun _ => improve_choir hear) v).sea

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.separation SmoothBranching.ADS.Tube.recovery

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
