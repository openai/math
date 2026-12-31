module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.Weight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Quiet.QuietTree -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcDomPow

-- internal

/-!
# Cancellation estimate [V] F3

Suppression of local residual for any word signal with budgeted sizes.
The scale d is arbitrary; S absorbs the typical d^m and costs of
profile derivatives and rate variations. No restriction on mask for
parameters, which can have arbitrary costs. Input spacetime costs B
for coefficients, slot histories, etc., and output costs arbitrary
above B and natural comoving costs.

We work in aligned coordinates here. Eulerian form follows by chain
rule on the operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance EO Est

open Cyl ER Filter Topology Gauge
open Kernel -- internal

open scoped EstAuto -- internal

section
variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Axes P ι]
    {c : Config} {G : Gauge} {k : ℕ∞} {M : Mask ι}
    {p : ℋ P} {cost : ℋ (ι → ℝ)}

/-! Column tameness by periodicity and affinity. -/

-- begin internal

namespace Quiet

lemma column_change (g : Ten ℝ) (z : Pose c) (x : ℝ) (k : ℤ)
    (w : Voices c) :
    let Z := (z, x + k * (2 * Real.pi))
    Source.column g ((z, x), w) = Kernel.column g (Z, w) := by
  intro Z
  have he : (Frame.screen (z, x) g) = Frame.screen Z g := by
    simp [Frame.screen, Frame.axes, Z]
  rw [column_eq]
  funext n
  unfold Kernel.column
  split
  · unfold lead; rw [he]; rfl
  · rfl

def affine (p : Ten ℝ × Frame c) :=
  let f w := Kernel.column p.1 (p.2, w)
  (f 0, fderiv ℝ f 0)

lemma affine_reg {g : Ten ℝ} {z : Frame c}
    (ht : Temporal (unpack g)) (hz : z.Valid) :
    CAt ⊤ affine (g, z) := by
  let f (p : Ten ℝ × Frame c) (w) := Kernel.column p.1 (p.2, w)
  have he : CAt ⊤ (Function.uncurry f) ((g, z), 0) :=
    (show CAt ⊤ (fun x => (x.1.1, x.1.2, x.2)) ((g, z), (0 : Voices c)) by est).thenPost
      (smooth_col ht hz)
  exact he.left.prodMk (he.fderiv contDiffAt_const (by simp))

end Quiet
open Quiet

-- end internal

-- Compactify the spin by periodicity. Affine dependence on voices:
-- both coefficients are smooth in the remaining inputs, so estimated
-- on safe sets even when the voices are not.

/-- Column coefficients are symbol-controlled at safe poses and metrics. -/
public theorem sym_column {s : ℋ (P → Slots c)} {g : ℋ (P → Ten ℝ)}
    (hp : G.Safe {z | Pose.Valid z} (Slots.pose (s p)))
    (ht : G.Safe {b | Temporal (unpack b)} (g p))
    (hs : G.Sym k s p cost 1 M)
    (hg : G.Sym k g p cost 1 M) :
    G.Sym k (fun q => Source.column (g q) (s q)) p cost 1 M := /-impl-/ by
  have hn [Cur] := (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (s p).1.2 0).exists
  let n : ℋ ℤ := hn.choose
  let spin : ℋ (P → ℝ) := fun q => (s q).1.2 + n * (2 * Real.pi)
  have hspin : G.Safe (Set.Icc 0 (2*Real.pi)) (spin p) :=
    Safe.of_compact isCompact_Icc (Ev.all (by
      intro; apply Set.Ico_subset_Icc_self; simpa [spin, n] using hn.choose_spec))
  have hd : G.Drift k spin p cost 1 M := hs.fst.snd.drift.add (Drift.const _)
  let Z : ℋ (P → Frame c) := fun q => ((s q).pose, spin q)
  have hz : G.Drift k Z p cost 1 M := hs.fst.fst.drift.prodMk hd
  have hj : G.Sym k (fun q => affine (g q, Z q)) p cost 1 M :=
    (hg.drift.prodMk hz).smooth
      (fun _ h => (affine_reg h.1 h.2.1).lower le_top) (ht.prod (hp.prod hspin))
  refine (hj.fst.add ((hj.snd.eval hs.snd).mono (by dominance))).congr ?_
  evt []
  refine Eventually.of_forall fun q => ?_
  exact (column_change _ _ _ n _).trans (affine_eq (f := fun w => Kernel.column (g q) (Z q, w))
    (blend_column _ _) _)

-- begin internal

namespace Quiet

/-! Factors from the expansion. In particular `sym_shift` does not
individually bound gains via differentiating 1/κ (κ may be small):
the relevant products with κ are affine. -/

section
variable {a b : ℋ ℝ}

lemma sym_act {A : ℋ (P → Mixer)} {y : ℋ (P → Ten ℝ)}
    (hA : G.Sym k A p cost a M) (hy : G.Sym k y p cost b M) :
    G.Sym k (fun q => act (A q) (y q)) p cost (a*b) M := by
  change G.Sym k (fun q => mixVector (A q) (y q)) p cost (a*b) M
  unfold mixVector; est

lemma sym_apply {z : ℋ (P → Column)} {y : ℋ (P → X 2)}
    (hz : G.Sym k z p cost a M) (hy : G.Sym k y p cost b M) :
    G.Sym k (fun q => col (z q) (y q)) p cost (b*a) M := by
  change G.Sym k (fun q => applyCol (z q) (y q)) p cost (b*a) M
  unfold applyCol; est

lemma sym_shift {v : ℋ (P → Rates)} {z : ℋ (P → Column)}
    (hv : G.Sym k v p cost 1 M) (hz : G.Sym k z p cost a M)
    (hg : Ev (∀ᶠ q in 𝓝 p, Good c (v q))) (w : Word) :
    G.Sym k (fun q => shift (v q) w (z q)) p cost a M := by
  apply Sym.pi; intro i
  have hs (y : X 2) : G.Sym k (fun q => gen (v q) (w.gain (v q)) y) p cost 1 M := by
    obtain ⟨b, L, h⟩ := Radio.Weight.m.add (Radio.Weight.gain w)
    refine Sym.congr (f := fun q => (b + L (v q)) • y + (2 * (v q).ω) • turn y)
      (by unfold Rates.ω; est) ?_
    evt [hg]; filter_upwards [hg] with q hq; rw [gen, h _ hq.pos.ne']
  exact (sym_apply hz (hs (Pi.single i 1))).mono (by dominance)

lemma sym_diag {z : ℋ (P → ℝ)} (hz : G.Sym k z p cost a M) :
    G.Sym k (fun q => diag (z q)) p cost a M :=
  hz.clm Mute.diagL

lemma sym_weight {A : ℋ (P → Wave.Coeff IdS)} {v : ℋ (P → Rates)} {x : ℋ (P → X 3)}
    (hA : G.Sym k A p cost 1 M) (hv : G.Sym k v p cost 1 M)
    (hx : G.Sym k x p cost 1 M) (o : Op) :
    G.Sym k (fun q => weightMatrix (A q) (v q) (x q) o) p cost 1 M := by
  have hb : G.Sym k (fun q => X.cons (v q).κ (v q).b) p cost 1 M := by
    unfold Rates.κ Rates.b; est
  have hd : G.Sym k (fun q => dilator (v q) (x q)) p cost 1 M := by
    unfold dilator; est
  cases o <;> simp only [weightMatrix, Wave.Coeff.p, Wave.Coeff.low, Wave.WP.c, Wave.WP.d] <;>
    est [@sym_diag]

end

lemma pds_fiber {y : ℋ (X 3)} {b : ℋ ℝ}
    {F : ℋ (P → X 3 → Mixer)} {l : ℕ∞}
    (hf : G.Sym l (Function.uncurry F) (p, y) (Sum.elim cost (fun _ => b)) 1 M.left)
    (w : List (Fin 3)) (hle : k + w.length ≤ l) :
    G.Sym k (fun q => pds w (F q.1) q.2)
      (p, y) (Sum.elim cost (fun _ => b)) (b ^ w.length) M.left := by
  induction w generalizing k with
  | nil => simpa using! hf.lower (l := k) (by simpa using hle)
  | cons i w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hle
    have hs := (ih (k := k+1) (by enat_omega)).pd_fiber i le_rfl
    simpa only [List.length_cons, pow_succ] using! hs

def walk (t : ℝ) (x : X 4) := focus + t • (X.tail x - focus)

lemma walk_mem {t : ℝ} (ht : t ∈ Set.Icc 0 1) (x : X 4) :
    walk t x ∈ segment ℝ focus (X.tail x) :=
  ⟨1-t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel .., by unfold walk; module⟩

lemma dom_t {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) : G.Dom t 1 :=
  (Safe.of_compact isCompact_Icc ht).dom

end Quiet

-- end internal

end

/-! ## The cancellation estimate

The proof is organized with helper lemmas in the scope of the common
hypotheses (the `where` block).

* `hit_sym`, `sym_hit`: columns with up to two transports. Each beat
  costs one time derivative.
* `joint` adds an independent spatial variable to move along the
  focus segment. The symbol scale there can be B, not U. Thus we can
  comfortably pay for all the Taylor derivatives (`piece_sym`,
  `rem_sym`); the remainder gains from the smallness of the segment.
* Estimate the expansion's surviving terms (`dry`, `wet`); in the
  wet terms word gains pay, in dry terms we use the Taylor remainder.
  Finally this controls the residual by `QuietTree`'s germ identity.
-/

open Quiet -- internal

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Axes P ι] [Fintype ι]
    {c : Config} {G : Gauge} {k : ℕ∞} {M : Mask ι}
    {p : ℋ P} {x : ℋ (X 4)} {cost : ℋ (ι → ℝ)} {B : ℋ ℝ} {U : ℋ (Fin 4 → ℝ)}
    {d a S : ℋ ℝ}
    {r : ℋ (P → Conductor c)} {f : ℋ (P → Signal)} {A : ℋ (P → Wave.LinearEq IdS)}

-- begin internal

local notation "T" => (p, x 0)
local notation "C" => Sum.elim cost (fun _ => B)
local notation "R" => (p, x)
local notation "K" => Sum.elim cost U
local notation "L" => (k + c.D + 1)
local notation "K'" => Sum.elim (Sum.elim cost U) (fun _ => B)
local notation "gainOut" => (c.α * c.D / 20)
local notation "volume" => (a*S*B^(c.D+3)*d^gainOut)

-- end internal

-- False positive for the finite axes instance used in the `where` lemmas.

set_option linter.unusedSectionVars false in
/-- Aligned cancellation estimate.

Assume actual velocity and signal laws locally, and the working coefficients
match the requisite spatial jet. These assumptions are germs here, though
one can pass estimates to domain boundaries by continuity.

Need bounds on coefficients along the spatial segment to the focus only.
Safety is needed on pose and metric at the focus only.
-/
public theorem sym_quiet
    (he : Ev (∀ᶠ q in 𝓝 (p, x 0), (r q.1).Plays q.2 ∧ (r q.1).Matches (A q.1) q.2))
    (hf : Ev (∀ᶠ q in 𝓝 (p, x), Signal.Law c (r q.1).v (f q.1) q.2))
    (hd : Ev (0 < d)) (hsmall : G.Dom d 1)
    (hB : G.Dom (1 : ℋ ℝ) B) (hU : ∀ i, G.Dom B (U i))
    (hcoord : ∀ i : Fin 3, G.Dom (d ^ (-(c.α/4))) (U i.succ))
    (hnear : G.Dom (X.tail x - focus) (d ^ (c.α/4)))
    (hp : G.Safe {z | Pose.Valid z} ((r p).pose (x 0)))
    (ht : G.Safe {b | Temporal (unpack b)} ((r p).metric (x 0)))
    (hv : G.Sym (k+c.D+1) (fun q => (r q).v) p cost 1 M)
    (hs : G.Sym (k+2) (fun q => (r q.1).s q.2)
      (p, x 0) (Sum.elim cost (fun _ => B)) 1 M.left)
    (hg : G.Sym (k+2) (fun q => (r q.1).metric q.2)
      (p, x 0) (Sum.elim cost (fun _ => B)) 1 M.left)
    (ha : G.Sym (k+2) (fun q => (r q.1).amp q.2)
      (p, x 0) (Sum.elim cost (fun _ => B)) a M.left)
    (hA : ∀ y : ℋ (X 3), Ev (y ∈ segment ℝ focus (X.tail x)) →
      G.Sym (k+c.D+1) (fun q => A q.1 q.2)
        (p, X.cons (x 0) y) (Sum.elim cost (fun _ => B)) 1 M.left)
    (hsig : ∀ w : Word, w.Small c →
      G.Sym k (fun q => f q.1 w q.2) (p, x) (Sum.elim cost U)
        (S * d ^ w.gain (r p).v) M.left) :
    G.Sym k (fun q => op (A q.1) ((r q.1).emit (f q.1)) q.2) (p, x)
      (Sum.elim cost U) (a * S * B ^ (c.D+3) * d ^ (c.α * c.D / 20)) M.left := /-impl-/ by
  apply error_sym.congr
  have hr := ((hA focus (Ev.all (left_mem_segment ..))).uc.lower
    (l := ↑c.D) (by enat_omega)).ev_nat
  have hz : Ev (∀ n, CAt 2 (fun q => setter (r q.1) n q.2) T) :=
    eventually_all.mpr (fun n => ((setter_sym n).uc.lower (l := ↑(2:ℕ)) (by enat_omega)).ev_nat)
  evt [he, hf, hr, hz]
    with he hf hqr hqp
  exact quiet_germ he hf hqr hqp
-- begin internal
where
  good : Ev (∀ᶠ q in 𝓝 (p, x 0), Good c (r q.1).v) := by
    evt [he] with he; exact he.mono (fun q hq => hq.1.usable.good)

  /-- Good for standard gain comparisons; no assumption on the microscopic scale. -/
  standard : ∃ v, Good c v := by
    have hh : Ev (∃ v, Good c v) := good.mono (fun he => ⟨_, he.self_of_nhds⟩)
    exact Ev.const_iff.mp hh

  setter_sym (n : Node c) :
      G.Sym (k+2) (fun q => setter (r q.1) n q.2) T C a M.left := by
    have hc := sym_column (p := T) (s := fun q => (r q.1).s q.2)
      (g := fun q => (r q.1).metric q.2) hp ht hs hg
    unfold setter; est [ha]

  beat_sym (w : Word) {z : ℋ (P → ℝ → Column)} {l : ℕ∞} {b : ℋ ℝ}
      (hl : l ≤ k+1) (hz : G.Sym (l+1) (Function.uncurry z) T C b M.left) :
      G.Sym l (fun q => beat (r q.1).v w (z q.1) q.2) T C (b*B) M.left := by
    have hv := (hv.lower (l := l) (by enat_omega)).extra (x 0) (fun _ => B)
    have hs := sym_shift hv (hz.lower (by enat_omega)) good w
    exact (hz.pd_fiber () le_rfl).add (hs.mono (by dominance [hB]))

  hit_sym (o : Op) (n : Node c) :
      G.Sym k (fun q => hit (r q.1).v (setter (r q.1)) o n q.2) T C (a*B*B) M.left := by
    have hz : G.Sym (k+1+1) (fun q => setter (r q.1) n q.2) T C a M.left :=
      (setter_sym n).lower (by enat_omega)
    have h1 := beat_sym n.word (z := fun p => setter (r p) n) le_rfl hz
    have h2 := beat_sym n.word (z := fun p => beat (r p).v n.word (setter (r p) n))
      (l := k) (by enat_omega) h1
    have h0 := (hz.lower (l := k) (by enat_omega)).mono (by dominance [hB] : G.Dom a (a*B*B))
    have h1 := (h1.lower (l := k) (by enat_omega)).mono (by dominance [hB] : G.Dom (a*B) (a*B*B))
    cases o with
    | time2 => exact h2
    | mixed _ | time => exact h1
    | _ => exact h0

  sym_hit (o : Op) (n : Node c) :
      G.Sym k (fun q => hit (r q.1).v (setter (r q.1)) o n (q.2 0)) R K (a*B*B) M.left := by
    have ht : G.Drift k (fun q => q.2 0) R K B⁻¹ M.left :=
      Drift.coord_self (x := R) (.inr 0) (by simp only [Sum.elim_inr]; dominance only [hU 0, hB])
    exact (hit_sym o n).fiber (ht.fits (fun _ => by dominance))

  tail :
      G.Sym k (fun q => X.tail q.2 - focus) R K (d ^ (c.α/4)) M.left := by
    refine Drift.sym (.sub (.pi fun i => Drift.coord_self (x := R) (.inr i.succ) ?_) (.const _)) hnear
    simp only [Sum.elim_inr]; dominance only [hcoord i, hd]

  tiny : G.Dom (d ^ (c.α/4)) 1 := by
    have := c.α_pos; dominance [hsmall, hd]

  dom_walk {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) : G.Dom (walk t x) 1 := by
    unfold walk; est [hnear.trans tiny, dom_t (G := G) ht]

  fits_walk {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) :
      G.Fits k (fun q => walk t q.2) R K (fun _ => B) M.left := by
    have hx : G.Drift k (fun q => X.tail q.2 - focus) R K B⁻¹ M.left := by
      refine .sub (.pi fun i => Drift.coord_self (x := R) (.inr i.succ) ?_) (.const _)
      simp only [Sum.elim_inr]; dominance only [hU i.succ, hB]
    have hs : G.Dom (t • ContinuousLinearMap.id ℝ (X 3)) 1 := by est [dom_t (G := G) ht]
    exact ((Drift.const focus).add (hx.map hs)).fits (fun _ => by dominance)

  joint (o : Op) {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) :
      G.Sym L (fun q => segmentWeight (A q.1.1) (r q.1.1).v (q.1.2 0) o q.2)
        (R, walk t x) K' 1 M.left.left := by
    have ht' : G.Drift L (fun q => q.1.2 0) (R, walk t x) K' B⁻¹ M.left.left := by
      refine Drift.coord_self (x := (R, walk t x)) (.inl (.inr 0)) ?_
      simp only [Sum.elim_inl, Sum.elim_inr]; dominance only [hU 0, hB]
    have hy : G.Drift L (fun q => q.2) (R, walk t x) K' B⁻¹ M.left.left := by
      refine .pi fun i => Drift.coord_self (x := (R, walk t x)) (.inr i) ?_
      simp only [Sum.elim_inr]; dominance only [hB]
    have hs : G.Drift L (fun q => X.cons (q.1.2 0) q.2) (R, walk t x) K' B⁻¹ M.left.left := by
      refine .pi fun i => ?_
      cases i using Fin.cases
      · simpa only [X.cons_zero] using ht'
      · rename_i i; simpa only [X.cons_succ] using hy.apply i
    have hw := hA _ (ht.mono fun ht => walk_mem ht x)
    have hcoeff := (hw.insert x U).fiber (hs.fits (fun _ => by dominance))
    exact sym_weight hcoeff ((hv.extra x U).extra (walk t x) (fun _ => B))
      ((hy.mono (by dominance only [hB])).sym (dom_walk ht)) o

  joint_pds (o : Op) {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1))
      (w : List (Fin 3)) (hw : w.length ≤ c.D+1) :
      G.Sym k (fun q => pds w (segmentWeight (A q.1) (r q.1).v (q.2 0) o) (walk t q.2))
        R K (B ^ (c.D+1)) M.left := by
    have ha := pds_fiber (p := R) (F := fun q => segmentWeight (A q.1) (r q.1).v (q.2 0) o)
      (joint o ht) w (k := k) (by enat_omega)
    refine (ha.graph (fits_walk ht)).mono ?_
    dominance [hB]

  piece_sym (i : Term c) :
      G.Sym k (fun q => piece (A q.1) (r q.1).v (q.2 0) i) R K (B ^ (c.D+1)) M.left := by
    have hp := joint_pds i.1 (t := 0) (Ev.all (by simp)) i.vars (Nat.le_succ_of_le i.2.property)
    simp only [walk, zero_smul, add_zero] at hp
    unfold piece taylorMatrix Wave.slice
    unfold segmentWeight at hp
    est

  rem_sym (o : Op) :
      G.Sym k (fun q => rem c (A q.1) (r q.1).v q.2 o) R K
        ((d ^ (c.α/4))^(c.D+1)*B ^ (c.D+1)) M.left := by
    have ht := sym_taylor (x := R)
      (f := fun q => segmentWeight (A q.1) (r q.1).v (q.2 0) o) (b := fun _ => focus)
      (n := c.D) (k := k) (s := B ^ (c.D+1)) (v := fun q => X.tail q.2 - focus)
      (fun _ ht => ((joint o ht).lower (by enat_omega)).uc)
      (UCAt.const _) tail
      (fun _ ht w hw => joint_pds o ht w hw.le)
    simpa only [add_sub_cancel] using! ht

  sig (w : Word) (lo : ℝ)
      (hw : ∀ {v}, Good c v → w.Small c ∧ lo ≤ w.gain v) :
      G.Sym k (fun q => f q.1 w q.2) R K (S*d^lo) M.left := by
    obtain ⟨v, hv⟩ := standard
    have hlo := (hw hv).2.trans (abs_le.mp (gain_length hv w)).2
    refine (hsig w (hw hv).1).mono (Dom.refl.mul ?_)
    have hi : G.Dom (d^(w.length:ℝ)) (d^lo) := by dominance [hsmall, hd]
    apply (Dom.refl.add hi).mono_left
    evt [good, hd] with hg hd
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hh := hg.self_of_nhds
    rcases le_total d 1 with hle|hge
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hd hle (hw hh).2) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hge (abs_le.mp (gain_length hh w)).2)

  dry_sym (o : Op) (n : Node c) :
      G.Sym k (fun q =>
        dry (A q.1) (r q.1).v (setter (r q.1)) (f q.1) q.2 o n) R K volume M.left := by
    have hs := sig (strike o n) (gainOut - (c.α/4)*(c.D+1))
      (fun hv => ⟨strike_small hv o n, sub_le_iff_le_add.mpr (dry_gain hv o n)⟩)
    exact (sym_act (rem_sym o) (sym_apply (sym_hit o n) hs)).mono (by dominance [hd])

  wet_sym (p' : Outside c) :
      G.Sym k (fun q =>
        wet (A q.1) (r q.1).v (setter (r q.1)) (f q.1) q.2 p'.val.2.val p'.val.1) R K volume M.left := by
    have hs := sig _ gainOut (fun hv => ⟨ring_small hv _ _, wet_gain hv p'⟩)
    exact (sym_act (piece_sym p'.val.2.val)
      (sym_apply (sym_hit p'.val.2.val.1 p'.val.1) hs)).mono (by dominance)

  error_sym :
      G.Sym k (fun q => error (A q.1) (r q.1) (f q.1) q.2) R K volume M.left := by
    unfold error
    exact (Sym.sum _ (fun o _ => Sym.sum _ (fun n _ => dry_sym o n))).add
      (Sym.sum _ (fun p' _ => wet_sym p'))

-- end internal

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
