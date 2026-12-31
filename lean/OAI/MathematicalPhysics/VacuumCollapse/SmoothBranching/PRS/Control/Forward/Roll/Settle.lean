module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll.Channel.Freight

/-!
# Applying the criterion

## First part: Rolling

From compact packets to twisted strands by periodizing in time. We use
this both ways:

* a packet, paid for upstairs as a solution to a wave equation, is also
  paid for downstairs;
* to pay for a twisted source, we can split into packets upstairs,
  before or *after* applying the wave operator.

We give algebraic, calculus, and cost rules. The subpower number of echoes
on a time cell, with subpower amplitudes, is important throughout.

## Second part: The payment criterion suffices

We now specify how to pay: solve on the chamber to small `X` and small
error, only charging a very cheap price for total energy. We prove all
the rules of payment. The important one, testing with the contrast source,
uses the two polished comparison waves on a rolled input.

Finally apply the criterion after removing low frequencies. A saturation
argument gets the precise formulation of the rough conclusion (cost
inverse log rather than a power, and residual tame through all standard
jet orders).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

/-! ## First part -/

section
namespace Channel
open scoped Ultra.JGrow

open Filter MeasureTheory
open WJ Stab.Laser Ultra Stab.Laser.Focus
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Storm

variable {I E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {T a : ℝ} {x : X} {z : ℂ} {f g : X → E}

/-- Only these shifts can contribute, locally. -/
def Ticket (T : ℝ) (f : X → E) (x : X) (s : Finset ℤ) :=
  ∀ᶠ y in 𝓝 x, ∀ n, y + τ T n ∈ tsupport f → n ∈ s

lemma Ticket.over {s : Finset ℤ} {p : X → F} (t : Ticket T f x s)
    (h : tsupport p ⊆ tsupport f) : Ticket T p x s :=
  t.mono fun _ k n hn => k n (h hn)

lemma ticket_interval {a b m : ℤ} (pos : 0 < T)
    (h : ∀ y ∈ tsupport f, a*T ≤ y 0 ∧ y 0 ≤ b*T)
    (k : |x 0| < m*T) : Ticket T f x (Finset.Icc (a-m) (b+m)) := by
  filter_upwards [(continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds k)] with y hy n hn
  have p := h _ hn
  rw [τ_time] at p
  have u := abs_le.mp hy.le
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have e : (a:ℝ)-m ≤ n := le_of_mul_le_mul_right (by linarith only [p.1, u.2]) pos
    exact_mod_cast e
  · have e : (n:ℝ) ≤ b+m := le_of_mul_le_mul_right (by linarith only [p.2, u.1]) pos
    exact_mod_cast e

lemma ticket (h : HasCompactSupport f) (pos : 0 < T) (x : X) :
    ∃ s, Ticket T f x s := by
  obtain ⟨C, c⟩ := (IsCompact.isBounded h).exists_norm_le
  obtain ⟨m, k⟩ := exists_int_gt (max C |x 0| / T)
  obtain ⟨sub, w⟩ := max_lt_iff.mp ((div_lt_iff₀ pos).mp k)
  refine ⟨_, ticket_interval (a := -m) (b := m) pos ?_ w⟩
  intro y hy
  rw [Int.cast_neg, neg_mul]
  exact abs_le.mp ((norm_le_pi_norm _ _).trans ((c y hy).trans sub.le))

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ F]

section

def copy (T : ℝ) (z : ℂ) (L : E →L[ℝ] F) (f : X → E) (n : ℤ) (x : X) : F :=
  z^(-n) • L (f (x + τ T n))

/-- Periodize in time, using a fixed map into the complex space
(to be used both for fields and currents). -/
def spool (T : ℝ) (z : ℂ) (L : E →L[ℝ] F) (f : X → E) (x : X) : F :=
  ∑' n, copy T z L f n x

variable {s : Finset ℤ} (z) (L : E →L[ℝ] F)

omit [NormedSpace ℝ E] in
lemma Ticket.empty (h : Ticket T f x s) {n : ℤ} (hn : n ∉ s) :
    f (x + τ T n) = 0 :=
  of_not_not fun k => hn (h.self_of_nhds n (subset_tsupport _ k))

lemma Ticket.germ (h : Ticket T f x s) :
    spool T z L f =ᶠ[𝓝 x] ∑ n ∈ s, copy T z L f n := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  rw [Finset.sum_apply]
  exact tsum_eq_sum fun _ hn => by rw [copy, Ticket.empty hy hn, map_zero, smul_zero]

lemma Ticket.eq (h : Ticket T f x s) : spool T z L f x = ∑ n ∈ s, copy T z L f n x := by
  rw [(h.germ z L).self_of_nhds, Finset.sum_apply]

lemma copy_sum (p : 0 < T) (h : HasCompactSupport f) (x : X) :
    Summable (fun n => copy T z L f n x) := by
  obtain ⟨s, t⟩ := ticket h p x
  exact summable_of_ne_finset_zero fun _ hn => by rw [copy, t.empty hn, map_zero, smul_zero]

lemma spool_add (p : 0 < T) (h : HasCompactSupport f) (k : HasCompactSupport g) :
    spool T z L (f+g) = spool T z L f + spool T z L g := by
  funext x
  rw [Pi.add_apply, spool, spool, spool, ← (copy_sum z L p h x).tsum_add (copy_sum z L p k x)]
  simp only [copy, Pi.add_apply, map_add, smul_add]

lemma spool_sub (p : 0 < T) (h : HasCompactSupport f) (k : HasCompactSupport g) :
    spool T z L (f-g) = spool T z L f - spool T z L g := by
  funext x
  rw [Pi.sub_apply, spool, spool, spool, ← (copy_sum z L p h x).tsum_sub (copy_sum z L p k x)]
  simp only [copy, Pi.sub_apply, map_sub, smul_sub]

lemma spool_sum {ι : Type} {t : Finset ι} {G : ι → X → E}
    (p : 0 < T) (h : ∀ i ∈ t, HasCompactSupport (G i)) :
    spool T z L (∑ i ∈ t, G i) = ∑ i ∈ t, spool T z L (G i) := by
  funext x
  rw [Finset.sum_apply]
  unfold spool
  rw [← Summable.tsum_finsetSum (fun i hi => copy_sum z L p (h i hi) x)]
  simp only [copy, Finset.sum_apply, map_sum, Finset.smul_sum]

lemma spool_rim (h : Rim a f) : Rim a (spool T z L f) := by
  intro x hx
  by_contra k
  have e (n : ℤ) : f (x + τ T n) = 0 := of_not_not fun d =>
    k (by simpa only [radius, τ_sp] using h _ d)
  exact hx (by simp [spool, copy, e])

variable {m : ℕ∞ω}

lemma copy_cd (d : ContDiff ℝ m f) (n : ℤ) : ContDiff ℝ m (copy T z L f n) :=
  (L.contDiff.comp (d.comp (contDiff_id.add contDiff_const))).const_smul _

lemma spool_cd (p : 0 < T) (h : HasCompactSupport f) (d : ContDiff ℝ m f) :
    ContDiff ℝ m (spool T z L f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨s, t⟩ := ticket h p x
  refine ContDiffAt.congr_of_eventuallyEq ?_ (t.germ z L)
  rw [Finset.sum_fn]
  exact (ContDiff.sum fun _ _ => copy_cd z L d _).contDiffAt

variable {z}

lemma spool_turn (p : 0 < T) (h : HasCompactSupport f) (nz : z ≠ 0) :
    Turn T z (spool T z L f) := by
  intro x
  rw [spool, spool, ← (copy_sum z L p h x).tsum_const_smul,
    ← (Equiv.addLeft (-1:ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  have a : x + tx T 0 + τ T (-1+n) = x + τ T n := by
    rw [add_assoc, show tx T 0 = τ T 1 by simp [τ], ← τ_add, add_neg_cancel_left]
  rw [Equiv.coe_addLeft, copy, copy, a, show -(-1+n) = 1 + -n by omega,
    zpow_add₀ nz, zpow_one, smul_smul]

lemma spool_strand (p : 0 < T) (nz : z ≠ 0)
    (h : HasCompactSupport f) (d : ContDiff ℝ m f) (b : Rim a f) :
    Strand a T z m (spool T z L f) :=
  ⟨spool_rim _ _ b, spool_turn _ p h nz, spool_cd _ _ p h d⟩

end

/-! ## Operators -/

omit [NormedSpace ℝ E] in
lemma inner_support {G : Type} [Zero G] {v : X → G}
    (h : ∀ x, (f =ᶠ[𝓝 x] 0) → v x = 0) : tsupport v ⊆ tsupport f :=
  closure_minimal (fun _ hx => of_not_not fun k =>
    hx (h _ (notMem_tsupport_iff_eventuallyEq.mp k))) (isClosed_tsupport _)

lemma grad_support : tsupport (grad f) ⊆ tsupport f :=
  inner_support fun _ k => (grad_congr k).trans (funext fun i => pds_zero (l := [i]))

section

variable (T z) (L : E →L[ℝ] F)

def along : Current E →L[ℝ] Current F :=
  .pi fun i => L.comp (.proj i)

lemma grad_copy (d : ContDiff ℝ 1 f) (n : ℤ) :
    grad (copy T z L f n) x = copy T z (along L) (grad f) n x := by
  funext i
  calc
    _ = z^(-n) • pd i (fun y => L (f (y + τ T n))) x :=
      congrFun (pds_complex_smul _ _ [i]) _
    _ = z^(-n) • pd i (L ∘ f) (x + τ T n) := congrArg _
      (congrFun (pds_translate (τ T n) (L ∘ f) [i]) x)
    _ = z^(-n) • L (pd i f (x + τ T n)) := congrArg _
      (pd_clm_comp _ (d.differentiable (by decide) _))
    _ = _ := rfl

variable {T}

lemma grad_spool (p : 0 < T) (h : HasCompactSupport f) (d : ContDiff ℝ 1 f) :
    grad (spool T z L f) = spool T z (along L) (grad f) := by
  funext x i
  obtain ⟨s, t⟩ := ticket h p x
  rw [grad_congr (t.germ z L), (t.over (grad_support (f := f))).eq, Finset.sum_apply]
  have dh (n) : DifferentiableAt ℝ (copy T z L f n) x :=
    (copy_cd z L d _).differentiable (by decide) x
  rw [grad, pd_sum (fun n _ => dh n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact congrFun (grad_copy (x := x) T z L d n) i

lemma div_spool {J : X → Current E} (p : 0 < T) (h : HasCompactSupport J)
    (d : ContDiff ℝ 1 J) :
    divg (spool T z (along L) J) = spool T z L (flux J) := by
  funext x
  obtain ⟨s,t⟩ := ticket h p x
  have g := t.over (grad_support (f := J))
  have w : Ticket T (flux J) x s := g.over (inner_support fun _ e => by
    rw [flux, e.self_of_nhds, Pi.zero_apply, map_zero])
  change ∑ i, grad (spool T z (along L) J) x i i = _
  rw [← divFlux_apply, grad_spool _ _ p h d, w.eq, g.eq, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [divFlux_apply, copy, copy, flux, divFlux_apply, map_sum, Finset.smul_sum]
  rfl

end

section
variable [Fintype I] {f : X → I → ℝ} {L : X → LC I ℝ}

def embed : (I → ℝ) →L[ℝ] (I → ℂ) :=
  .pi fun i => Complex.ofRealCLM.comp (.proj i)

lemma fuse_parts (v : I → ℂ) :
    embed (project 1 v) + Complex.I • embed (project (-Complex.I) v) = v := by
  funext i
  change (((1*v i).re:ℝ) : ℂ) + Complex.I * ((-Complex.I * v i).re:ℝ) = v i
  simp [mul_comm Complex.I]

variable (z)

lemma project_copy (f : X → I → ℝ) (w : ℂ) (n : ℤ) (x : X) :
    project w (copy T z embed f n x) = (w * z^(-n)).re • f (x + τ T n) := by
  funext i
  change (w * (z^(-n) * (_ : ℝ))).re = (w * z^(-n)).re * _
  rw [← mul_assoc]
  simp

lemma project_spool (p : 0 < T) (h : HasCompactSupport f) (w : ℂ) (x : X) :
    project w (spool T z embed f x) = ∑' n, (w * z^(-n)).re • f (x + τ T n) := by
  have s := copy_sum z embed p h x
  rw [spool, (project (I := I) w).map_tsum s]
  exact tsum_congr fun n => project_copy ..

lemma wc_shift (per : Per T L) (f : X → I → ℝ) (n : ℤ) (x : X) :
    wc L (fun y => f (y + τ T n)) x = wc L f (x + τ T n) := by
  rw [wc, wc, per.shift]
  exact congrArg (L x).resid (Prod.ext
    (Prod.ext rfl (funext fun i => congrFun (pds_translate _ f [i]) x))
    (funext fun i => funext fun j => congrFun (pds_translate _ f [i,j]) x))

lemma chime_copy (per : Per T L) (d : ContDiff ℝ 2 f) (n : ℤ) :
    chime L (copy T z embed f n) = copy T z embed (wc L f) n := by
  funext x
  refine project_ext fun w => ?_
  have e : project w ∘ copy T z embed f n =
      (w * z^(-n)).re • (fun y => f (y + τ T n)) :=
    funext (project_copy z f w n)
  rw [project_chime _ _ (copy_cd z embed d n), project_copy, e, wc_const_smul, wc_shift per]

lemma chime_spool (p : 0 < T) (per : Per T L) (h : HasCompactSupport f)
    (d : ContDiff ℝ 2 f) :
    chime L (spool T z embed f) = spool T z embed (wc L f) := by
  funext x
  obtain ⟨s,t⟩ := ticket h p x
  have v : Ticket T (wc L f) x s :=
    t.over (inner_support fun _ e => (wc_congr rfl e).trans (wc_zero _))
  rw [(chime_congr L (t.germ z embed)).self_of_nhds,
    chime_sum L (fun _ _ => copy_cd z embed d _), v.eq, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => congrFun (chime_copy z per d _) x

end

lemma spool_mul (p : 0 < T) (z : ℂ) (L : E →L[ℝ] F)
    (h : HasCompactSupport f) {R : X → ℝ} (per : Per T R) :
    spool T z L (R • f) = R • spool T z L f := by
  funext x
  rw [Pi.smul_apply', spool, spool, ← (copy_sum z L p h x).tsum_const_smul]
  refine tsum_congr fun n => ?_
  rw [copy, Pi.smul_apply', map_smul, per.shift, copy, smul_comm]

/-! ## Costs -/

variable {c : Channel I} {f : Hy (X → E)} {a A : Hy ℝ} {z : Hy ℂ}
variable {m : ℕ∞ω} {b : Budget}

section
variable {s : Hy (Finset ℤ)}

lemma few_sum {G : Hy (ℤ → ℝ)} (few : ↑s.card ≲[b] 1)
    (h : ∀ n : Hy ℤ, Ev (n ∈ s) → G n ≲[b] A) :
    (∑ n ∈ s, G n) ≲[b] A := by
  obtain ⟨C, d, -, q⟩ := GRel.uniform (R := b.Bound) (· ∈ s) G (fun _ => A) h
  have k : Ev (|(∑ n ∈ s, G n)| ≤ s.card * (C * |A|)) :=
    q.mono fun t => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul _ _ _ t |>.trans
      (nsmul_eq_mul ..).le)
  ugrow [few, d, k]

lemma jet_sum {x : Hy X} {k : Hy ℕ} {G : Hy (ℤ → X → E)}
    (few : ↑s.card ≲[b] 1) (h : ∀ n : Hy ℤ, Ev (n ∈ s) → JetAt b k A (G n) x) :
    JetAt b k A (∑ n ∈ s, G n) x := by
  have d : Ev (∀ n ∈ s, ContDiffAt ℝ k (G n) x) :=
    ev_forall.mpr fun n => ev_imp.mpr fun hn => (h n hn).cd
  refine ⟨d.mono (fun t => by rw [Finset.sum_fn]; exact .sum t), ?_⟩
  have e : Ev (|jnorm k (∑ n ∈ s, G n) x| ≤ ∑ n ∈ s, jnorm k (G n) x) := by
    filter_upwards [d] with _ d
    rw [abs_of_nonneg (jnorm_nonneg ..)]
    exact jnorm_sum d
  have t := few_sum (G := fun n => jnorm k (G n) x) few fun n hn => (h n hn).bound
  ugrow [t, e]

end

abbrev Stored (c : Channel I) (a : Hy ℝ) (m : ℕ∞ω) (f : Hy (X → E)) :=
  Loc (c.Local a) m f

lemma Stored.rim (h : c.Stored a m f) : Ev (Rim a f) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h.loc (active hx)).1

lemma Rates.Tpos (r : c.Rates) : Ev (0 < c.T) := r.time.mono fun t => zero_lt_one.trans_le t

lemma Rates.ticket (r : c.Rates) (h : c.Stored a m f) :
    ∃ (k : ℤ) (s : Hy (Finset ℤ)), (↑s.card ≲[c.W.sub] 1) ∧
      Ev (∀ n ∈ s, k ≤ n) ∧ Ev (∀ x ∈ cell c.T, Ticket c.T f x s) := by
  obtain ⟨N, U, u, p, y⟩ := r.yard_of (fun _ hx => h.loc (active hx))
  let M : Hy ℕ := ⌈U⌉₊
  let k : ℤ := -N - 2
  let s : Hy (Finset ℤ) := Finset.Icc k (M + 2)
  have card : Ev (s.card = M + N + 5) := by
    unfold s k
    exact .of_forall (fun [_] => by rw [Int.card_Icc]; omega)
  refine ⟨k, s, ?_, .of_forall (fun _ hn => (Finset.mem_Icc.mp hn).1), ?_⟩
  · have e : Ev ((s.card:ℝ) ≤ U + N + 6) := by
      filter_upwards [card, p] with _ t p
      rw [t]
      push_cast
      have a : (M:ℝ) < U + 1 := Nat.ceil_lt_add_one p.le
      linarith only [a]
    have nn : Ev (0 ≤ (s.card:ℝ)) := .of_forall (Nat.cast_nonneg _)
    ugrow [e, u, nn]
  · filter_upwards [y, r.time, r.Tpos] with _ y time pos x hx
    refine ticket_interval (a := -N) (m := 2) (b := M) pos ?_ ?_
    · intro z hz
      push_cast
      rw [neg_mul]
      exact ⟨neg_le.mp (y hz).2.1, (le_abs_self _).trans <| (y hz).2.2.trans <|
        (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) time)⟩
    · rw [abs_of_nonneg hx.1.1]
      push_cast
      linarith only [hx.1.2, pos]

variable [Fintype I]

namespace Link

variable (l : c.Link z)
include l

lemma spool_line (h : c.Stored a m f) (L : E →L[ℝ] F) :
    Ev (Strand a c.T z m (spool c.T z L f)) :=
  filter_all _ => spool_strand _ ¡l.Tpos ¡l.nz ¡h.cp ¡h.sm ¡(Stored.rim h)

lemma spool_clear [IsScalarTower ℝ ℂ F] (h : c.Stored a m f)
    {j : Hy ℕ} (le : c.W.sub ≤ b) (t : ∀ x : Hy X, JetAt b j A f x)
    (L : E →L[ℝ] F) :
    c.Clear b j A (spool c.T z L f) := by
  obtain ⟨k, s, few, bound, ticket⟩ := l.ticket h
  intro x hx
  have g : Ev (spool c.T z L f =ᶠ[𝓝 x] ∑ n ∈ s, copy c.T z L f n) :=
    filter_all _ => ((¡ticket) _ ¡hx).germ ..
  refine (jet_sum (few.mono le) ?_).congr g
  intro n hn
  have kn : Ev (k ≤ n) := filter_all _ => (¡bound) _ ¡hn
  have normL : ‖L‖ ≲[b] 1 := by ugrow []
  have v := shift_jet (t (x + τ c.T n))
  exact jet_spin ((v.clm_comp normL).mono (by ugrow [])) ((l.cost_shift k kn).mono le)

lemma spool_track (h : c.Stored a m f) {j : ℕ} (t : c.Track j f A)
    (L : E →L[ℝ] F) :
    c.Rings fun x M => c.Cabin x →
      c.R x ^ j * ‖spool c.T z L f x‖ ≲[c.W.sub] M * A := by
  obtain ⟨k, s, few, bound, ticket⟩ := l.ticket h
  roll_maj [Rings.shifts t l.toRates l.perR few] with x M p hx
  have b : Ev (|c.R x ^ j * ‖spool c.T z L f x‖| ≤
      ∑ n ∈ s, c.R x ^ j * ‖copy c.T z L f n x‖) := by
    filter_upwards [hx, ticket, l.pos x] with _ hx ts pos
    rw [(ts x hx).eq, abs_of_nonneg (by positivity), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)
  have q : (∑ n ∈ s, c.R x ^ j * ‖copy c.T z L f n x‖) ≲[c.W.sub] M * A := by
    apply few_sum few
    intro n hn
    have kn : Ev (k ≤ n) := filter_all _ => (¡bound) _ ¡hn
    have e : Ev (c.R x ^ j = c.R (x + τ c.T n) ^ j) :=
      (l.R_shift x n).mono fun w => by rw [w]
    obtain ⟨N, d, i⟩ := p n hn
    unfold copy
    vgrow [l.cost_shift k kn, e, d, i]
  ugrow [q, b]

lemma spool_d (h : c.Stored a m f) (L : E →L[ℝ] F) :
    c.dc (spool c.T z L f) ≲[c.W.sub] c.D f := by
  apply l.dc_of
  apply l.spool_track h
  roll_maj [l.d_major h] with x M p
  ugrow [p]

lemma spool_x (h : c.Stored a m f) (L : E →L[ℝ] F) :
    c.xc (spool c.T z L f) ≲[c.W.sub] c.Xn f := by
  have t : c.Track 1 f (c.Xn f) := by
    roll_maj [l.x_major h] with x M p
    ugrow [p]
  apply l.xc_of
  simpa only [pow_one] using (l.spool_track h t L)

lemma spool_z (h : c.Stored a ∞ f) (en : c.Energy f A) (L : E →L[ℝ] F) :
    c.zc (spool c.T z L f) ≲[c.W.sub] A := by
  obtain ⟨v, g⟩ := energy_track.mp en
  apply l.zc_of
  roll_maj [l.spool_track h v L, l.spool_track h.grad g (along L)] with x M p q hx
  have e : Ev (grad (spool c.T z L f) x = spool c.T z (along L) (grad f) x) :=
    filter_all _ => congrFun (grad_spool z L ¡l.Tpos ¡h.cp ((¡h.sm).of_le (by decide))) x
  vgrow [p hx, q hx, e]

end Link

/-- The field case, taking real packets to twisted fields. -/
abbrev roll (c : Channel I) (z : Hy ℂ) : Hy ((X → I → ℝ) → X → I → ℂ) :=
  spool c.T z embed

variable {f : Hy (X → I → ℝ)}

namespace Link

variable (l : c.Link z)
include l

lemma line (h : c.Comp m f) : c.Line z m (c.roll z f) :=
  l.spool_line h _

lemma commute (h : c.Comp ∞ f) {L : Hy (X → LC I ℝ)} (per : Ev (Per c.T L)) :
    Ev (chime L (c.roll z f) = c.roll z (wc L f)) :=
  filter_all _ => chime_spool _ ¡l.Tpos ¡per ¡h.cp ((¡h.sm).of_le (by decide))

omit [Fintype I] l in
lemma flux_cont {J : X → Current E} (a : ContDiff ℝ 1 J) : Continuous (flux J) :=
  divFlux.continuous.comp (Inhale.grad_cont a)

lemma brief (h : c.Comp ∞ f) (sh : c.Short f A) : c.Brief z (c.roll z f) A := by
  obtain ⟨J, j, t⟩ := sh
  have w : c.Wide 0 (flux J) :=
    j.over (fun x _ => j.sm.mono fun a =>
        (contDiff_zero.mpr (flux_cont a)).contDiffAt)
      (fun x k => (quiet k).mono fun b => (flux_congr b).trans flux_zero)
  have hf : c.Wide 0 f := l.wide (h.lower (by decide))
  have d : c.Wide 0 (f - flux J) := hf.sub w
  let g : Hy (X → I → ℝ) := c.R • (f - flux J)
  have r : c.Wide 0 g := d.smul (fun _ _ => l.cont.mono fun k => (contDiff_zero.mpr k).contDiffAt)
  have a : c.D J ≺₀[c.W.sub] A := by
    apply l.d_little
    roll_maj [t] with x M p
    exact p.1
  have b : c.D g ≺₀[c.W.sub] A := by
    apply l.d_little
    roll_maj [t] with x M p
    simp only [g, Pi.smul_apply', Pi.sub_apply]
    vgrow [p]
  let s : Hy (X → Fin 4 → I → ℂ) := spool c.T z (along embed) J
  have e : Ev (c.dc (c.R • (c.roll z f - divg s)) = c.dc (c.roll z g)) := by
    filter_upwards [l.Tpos, j.cp, j.sm, l.perR, d.cp, hf.cp, w.cp] with _ p jc jd per dc fc wc
    rw [div_spool _ _ p jc jd]
    unfold roll
    rw [← spool_sub _ _ p fc wc, ← spool_mul p _ _ dc per]
  refine ⟨s, l.spool_line j _, ?_⟩
  have u : c.dc s ≲[c.W.sub] c.D J := l.spool_d j _
  have v : c.dc (c.roll z g) ≲[c.W.sub] c.D g := l.spool_d r _
  ugrow [u, v, e, a, b]

end Link

/-! ## Time partition -/

def flap (T : ℝ) (x : X) :=
  Real.smoothTransition (T⁻¹ * x 0 + 1) - Real.smoothTransition (T⁻¹ * x 0)

lemma flap_time (p : 0 < T) (h : flap T x ≠ 0) : |x 0| < T := by
  rw [abs_lt]
  constructor
  · by_contra! k
    have a : T⁻¹ * x 0 ≤ -1 := (inv_mul_le_iff₀ p).mpr (by simpa using k)
    exact h (by
      rw [flap, Real.smoothTransition.zero_of_nonpos (by linarith only [a]),
        Real.smoothTransition.zero_of_nonpos (by linarith only [a]), sub_self])
  · by_contra! k
    have a : 1 ≤ T⁻¹ * x 0 := (le_inv_mul_iff₀ p).mpr (by simpa using k)
    exact h (by
      rw [flap, Real.smoothTransition.one_of_one_le (by linarith only [a]),
        Real.smoothTransition.one_of_one_le a, sub_self])

lemma flap_loc (p : 0 < T) (h : x ∈ tsupport (flap T)) : |x 0| ≤ T :=
  closure_minimal (t := {x : X | |x 0| ≤ T}) (fun _ he => (flap_time p he).le)
    (isClosed_le (continuous_apply 0).abs continuous_const) h

lemma flap_cover (p : 0 < T) (x : X) :
    ∃ s : Finset ℤ, (∀ n ∉ s, flap T (x + τ T n) = 0) ∧
      ∑ n ∈ s, flap T (x + τ T n) = 1 := by
  obtain ⟨k,h⟩ := (existsUnique_add_zsmul_mem_Ico p (x 0) 0).exists
  rw [zsmul_eq_mul, zero_add] at h
  refine ⟨{k, k-1}, ?_, ?_⟩
  · intro n hn
    by_contra e
    have b := flap_time p e
    rw [τ_time, abs_lt] at b
    have lo : k - 2 < n := by
      have a : (k:ℝ)-2 < n := lt_of_mul_lt_mul_right
        (show ((k:ℝ)-2)*T < n*T by linarith only [b.1, h.2]) p.le
      exact_mod_cast a
    have hi : n < k+1 := by
      have a : (n:ℝ) < k+1 := lt_of_mul_lt_mul_right
        (show (n:ℝ)*T < (k+1)*T by linarith only [b.2, h.1]) p.le
      exact_mod_cast a
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  · rw [Finset.sum_pair (by omega), flap, flap, τ_time, τ_time, Int.cast_sub, Int.cast_one]
    have b : 0 ≤ T⁻¹ * (x 0 + k*T) := mul_nonneg (inv_nonneg.mpr p.le) h.1
    have d : T⁻¹ * (x 0 + (k-1)*T) ≤ 0 :=
      (inv_mul_le_iff₀ p).mpr (by linarith only [h.2])
    have eq : T⁻¹ * (x 0 + (k-1)*T) + 1 = T⁻¹ * (x 0 + k*T) := by field_simp; ring
    rw [eq, Real.smoothTransition.one_of_one_le (by linarith only [b]),
      Real.smoothTransition.zero_of_nonpos d]
    abel

lemma flap_cd (T : ℝ) : ContDiff ℝ ∞ (flap T) := by
  have d : ContDiff ℝ ∞ (fun x : X => T⁻¹ * x 0) :=
    contDiff_const.mul (contDiff_apply ℝ ℝ 0)
  exact (Real.smoothTransition.contDiff.comp (d.add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp d)

omit [Fintype I] in
lemma Rates.flap_mag (r : c.Rates) {s : Hy ℝ} (q : s ≲[c.W.sub] 1) (x : Hy X) :
    Magnify c.W.sub s s x 1 (flap c.T) := by
  have t (d : ℝ) : Magnify c.W.sub s s x 1
      (fun y => Real.smoothTransition (c.T⁻¹ * y 0 + d)) := by
    apply sj_transition
    · refine .of_forall (fun [_] => ?_)
      exact (continuousAt_const.mul
        ((continuous_apply 0).comp (cd_zoom (n := ∞) ..).continuous).continuousAt).add
        continuousAt_const
    intro k
    simp only [zoom_zero, Set.mem_Icc] at k
    have le : x 0 ≲[c.W.sub] 1 := by
      have a : c.T⁻¹ * x 0 + d ≲[c.W.sub] 1 := by ugrow [k.left, k.right]
      ugrow [a, r.size, r.time]
    simp only [zoom_apply, show ∀ s, factor s s 0 = s from fun _ => rfl]
    jgrow [sj_id_zero X, le, q, r.time]
  have hd := t 0
  simp only [add_zero] at hd
  unfold flap
  jgrow [hd, t 1]

omit [Fintype I] in
lemma Rates.flap_sj (r : c.Rates) (x : Hy X) : SmoothJetAt c.W.sub 1 (flap c.T) x :=
  (r.flap_mag (s := 1) (by ugrow []) x).sj (by ugrow []) (by ugrow [])

/-- A real probe after cutting by the time partition. -/
def sample (T : ℝ) (w : ℂ) (g : X → I → ℂ) :=
  flap T • (project w ∘ g)

lemma sample_zero (w : ℂ) {g : X → I → ℂ} (h : flap T x = 0) : sample T w g x = 0 := by
  rw [sample, Pi.smul_apply', h, zero_smul]

lemma sample_fuse (T : ℝ) (g : X → I → ℂ) (x : X) :
    embed (sample T 1 g x) + Complex.I • embed (sample T (-Complex.I) g x) =
      flap T x • g x := by
  rw [sample, sample, Pi.smul_apply', Pi.smul_apply', map_smul, map_smul,
    smul_comm Complex.I, ← smul_add, Function.comp_apply, Function.comp_apply, fuse_parts]

lemma rebuild {z : ℂ} (p : 0 < T) (nz : z ≠ 0) {g : X → I → ℂ} (h : Turn T z g) :
    spool T z embed (sample T 1 g) +
      Complex.I • spool T z embed (sample T (-Complex.I) g) = g := by
  funext x
  obtain ⟨s, away, one⟩ := flap_cover p x
  have e (w) : spool T z embed (sample T w g) x =
      ∑ n ∈ s, copy T z embed (sample T w g) n x :=
    tsum_eq_sum fun _ hn => by rw [copy, sample_zero _ (away _ hn), map_zero, smul_zero]
  rw [Pi.add_apply, Pi.smul_apply, e, e, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Eq.trans (b := ∑ n ∈ s, flap T (x + τ T n) • g x) (Finset.sum_congr rfl ?_) ?_
  · intro n _
    rw [copy, copy, smul_comm Complex.I, ← smul_add, sample_fuse, smul_comm,
      τ, h.int nz n, zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ nz)]
  · rw [← Finset.sum_smul, one, one_smul]

variable {u : Hy (X → I → ℂ)}

lemma sample_support (r : c.Rates) (h : c.Line z m u) (w : ℂ) :
    Ev (∀ x ∈ tsupport (sample c.T w u), radius x ≤ c.r ∧ |x 0| ≤ c.T) := by
  filter_upwards [r.Tpos, h] with _ pos h x hx
  have rim : Rim c.r (sample c.T w u) :=
    h.rim.over fun _ e => by
      rw [sample, Pi.smul_apply', Function.comp_apply, e, map_zero, smul_zero]
  exact ⟨rim.loc hx, flap_loc pos (tsupport_smul_subset_left _ (project w ∘ u) hx)⟩

lemma sample_deck (r : c.Rates) (h : c.Line z m u) (w : ℂ) {x : Hy X}
    (hx : Focus.Active (sample c.T w u) x) : c.Deck x := by
  filter_upwards [sample_support r h w, hx, r.Tpos, r.width] with _ s hx pos width
  exact ⟨(s x hx).2.trans (by linarith only [pos]),
    Ha.mem_cube_of_rad ((s x hx).1.trans (width.trans (by norm_num)))⟩

lemma sample_window (r : c.Rates) (h : c.Line z m u) (w : ℂ) :
    c.Window (sample c.T w u) (3/2) := by
  filter_upwards [r.Tpos, sample_support r h w] with _ pos s x hx
  exact (s x hx).2.trans (by linarith only [pos])

lemma sample_comp (r : c.Rates) (h : c.Line z ∞ u) (w : ℂ) :
    c.Comp ∞ (sample c.T w u) := by
  refine r.make_comp (filter_all _ =>
    (flap_cd _).smul ((project w).contDiff.comp (¡h).cd)) ?_
  intro x hx
  have e : Ev (radius x ≤ c.r ∧ |x 0| ≤ c.T) :=
    filter_all _ => (¡(sample_support r h w)) x (subset_tsupport _ ¡hx)
  exact ⟨e.left, r.ahead (by ugrow [e.right])⟩

namespace Link

variable (l : c.Link z)
include l

lemma sample_rebuild (h : c.Line z m u) :
    Ev (c.roll z (sample c.T 1 u) + Complex.I • c.roll z (sample c.T (-Complex.I) u) = u) :=
  filter_all _ => rebuild ¡l.Tpos ¡l.nz (¡h).turn

lemma sample_d (h : c.Line z m u) (w : ℂ) :
    c.D (sample c.T w u) ≲[c.W.sub] c.dc u := by
  apply l.d_of
  roll_maj [l.dc_deck h] with x M p
  by_cases hx : Ev (sample c.T w u x ≠ 0)
  · simp only [sample, Pi.smul_apply', Function.comp_apply]
    vgrow [p (sample_deck l.toRates h w (active hx)), (l.flap_sj x).val]
  · have a : Ev (sample c.T w u x = 0) := by simpa using ev_not.mpr hx
    vgrow [a]

lemma sample_x (h : c.Line z m u) (w : ℂ) :
    c.Xn (sample c.T w u) ≲[c.W.sub] c.xc u := by
  apply l.x_of
  roll_maj [l.xc_deck h] with x M p
  by_cases hx : Ev (sample c.T w u x ≠ 0)
  · simp only [sample, Pi.smul_apply', Function.comp_apply]
    vgrow [p (sample_deck l.toRates h w (active hx)), (l.flap_sj x).val]
  · have a : Ev (sample c.T w u x = 0) := by simpa using ev_not.mpr hx
    vgrow [a]

lemma sample_graph (h : c.Line z ∞ u) (w : ℂ)
    (e : c.zc u ≲[c.W.sub] A) (d : c.dc (chime c.Q u) ≲[c.W.sub] A) :
    c.Graph (sample c.T w u) A := by
  roll_maj [l.zc_deck h, l.dc_deck (h.wave l.perQ l.contQ)] with x M en den
  by_cases hx : Focus.Active (sample c.T w u) x
  swap
  · exact .quiet hx
  have deck := sample_deck l.toRates h w hx
  have rad := ((sample_comp l.toRates h w).loc hx).1
  have cd : Ev (ContDiff ℝ 2 u) := (h.thread 2).cd
  have g : Ev (grad (project w ∘ u) x = along (project w) (grad u x)) :=
    cd.mono fun t => grad_clm _ (t.differentiable (by decide) x)
  have a : Ev (wc c.Q (project w ∘ u) x = project w (chime c.Q u x)) :=
    cd.mono fun t => (project_chime _ _ t x).symm
  have p : c.Profile (project w ∘ u) x (M*A) := by
    apply Profile.of_wave l.toMild rad
    · simp only [Function.comp_apply]
      vgrow [en deck, e]
    · vgrow [g, en deck, e]
    · vgrow [a, den deck, d]
  refine p.mul l.toRates l.toMild rad ?_ (l.flap_mag (by ugrow [l.bound x]) x)
  exact cd.mono fun t => ((project w).contDiff.comp t).contDiffAt

lemma probe (h : c.Line z ∞ u) (w : ℂ)
    (le : c.W.sub ≤ b) (t : c.Crisp b 1 u)
    {x : Hy X} (hx : Ev (x 0 ≤ 3*c.T)) :
    SmoothJetAt b 1 (project w ∘ u) x := by
  refine ⟨fun k => ?_, fun _ => h.cd.mono fun d => ((project w).contDiff.comp d).contDiffAt⟩
  have p : ‖project (I := I) w‖ ≲[b] 1 := by ugrow []
  exact ((l.reach h le (t k) hx).clm_comp p).mono (by ugrow [])

lemma returns {v : Hy (X → I → ℂ)} (hf : c.Comp ∞ f)
    (s : c.Relay z (c.roll z f) A (c.D f) u v) (w : ℂ) :
    c.Returns f A (sample c.T w u) := by
  have g := l.sample_graph s.line w s.energy s.wave
  have k := sample_comp l.toRates s.line w
  refine ⟨k, sample_window l.toRates s.line w, g.energy,
    by ugrow [l.sample_x s.line w, s.small], g.wave l.toRates l.toMild k, ?_⟩
  intro pf
  have pv := s.poly (fun n => l.spool_clear hf c.W.sub_le (fun x => (pf x).jet n) embed)
  have line : c.Line z ∞ (chime c.Q₀ v - c.roll z f) :=
    filter_all _ => ((¡s.echo).chime ¡l.perQ₀ ¡l.smoothQ₀ (by decide)).sub ¡(l.line hf)
  refine ⟨project w ∘ v, flap c.T, project w ∘ (chime c.Q₀ v - c.roll z f),
    fun n => (w * z^(-n)).re,
    s.echo.cd.mono (fun t => (project w).contDiff.comp t), ?_, ?_, l.flap_sj, ?_, ?_,
    fun _ hx => l.probe line w le_rfl s.slow hx, ?_, ?_⟩
  · filter_upwards [s.echo] with _ e x hx
    exact (e.rim.over (g := project w ∘ v)
      (fun _ t => by rw [Function.comp_apply, t, map_zero])).loc hx
  · filter_upwards [l.Tpos] with _ pos x hx
    exact (flap_loc pos hx).trans (by linarith only [pos])
  · have e : Ev (c.Xn (sample c.T w u - flap c.T • (project w ∘ v)) =
        c.Xn (sample c.T w (u-v))) := by
      filter_upwards with _
      refine congrArg _ (funext fun x => ?_)
      simp only [sample, Pi.sub_apply, Pi.smul_apply', Function.comp_apply, map_sub, smul_sub]
    ugrow [e, l.sample_x (s.line.sub s.echo) w, s.close]
  · intro x hx
    have d := (l.probe s.echo w c.W.sub_le pv hx).jet 1
    unfold j1
    vgrow [d.val, grad_jet d]
  · filter_upwards [l.Tpos, hf.cp, (s.echo.thread 2).cd] with _ pos cp cd x
    rw [← project_chime _ _ cd, Function.comp_apply, Pi.sub_apply, map_sub,
      roll, project_spool _ pos cp]
    exact (sub_add_cancel _ _).symm
  · intro m n h
    have a : Ev (|(w*z^(-n)).re| ≤ ‖w*z^(-n)‖) := .of_forall (Complex.abs_re_le_norm _)
    vgrow [a, l.cost_shift m h]

end Link

end Channel
end

/-! ## Second part -/

section
namespace Channel
open SmoothBranching.Extensions

open _root_.Filter MeasureTheory
open WJ Stab.Laser Ultra
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Storm
open Stab.Laser.Focus (X radius Loc active Magnify)

variable {I : Type} [Fintype I]

/-! ## Cost of a response -/

section

local notation "Vf" => X → I → ℂ

/-- A common bound on three costs. `G` is the very high energy threshold. -/
def Covers (r T G : ℝ) (R : X → ℝ) (z : ℂ) (P : X → LC I ℝ) (f : Vf) (a : ℝ) :=
  Continuous f ∧
  ∃ u : Vf, Strand r T z ∞ u ∧ xn (cell T) R u ≤ a ∧ zn (cell T) R u ≤ a * G ∧
    dn (cell T) R (chime P u - f) ≤ a

variable {r T G : ℝ} {R : X → ℝ} {z : ℂ} {P : X → LC I ℝ}

-- response fields

variable {f g : X → I → ℂ} {a b : ℝ}

lemma dn_neg (f : Vf) : dn (cell T) R (-f) = dn (cell T) R f := by simp [dn]

namespace Covers
local notation "C" => Covers r T G R z P

lemma zero : C 0 0 :=
  ⟨continuous_const, 0, .zero, by rw [xn_zero], by rw [zn_zero, zero_mul],
    by rw [chime_zero, sub_zero, dn_zero]⟩

lemma nonneg (h : C f a) : 0 ≤ a := by
  obtain ⟨_, _, _, x, _⟩ := h
  exact (xn_nonneg ..).trans x

lemma mono (h : C f a) (p : 0 ≤ G) (le : a ≤ b) : C f b := by
  obtain ⟨c,u,l,x,y,d⟩ := h
  exact ⟨c,u,l,x.trans le,y.trans (mul_le_mul_of_nonneg_right le p),d.trans le⟩

lemma spin (h : C f a) {w : ℂ} (hw : ‖w‖ = 1) : C (w • f) a := by
  obtain ⟨c,u,l,x,y,d⟩ := h
  refine ⟨c.const_smul _, _, l.smul w, by rwa [xn_rot hw], by rwa [zn_rot hw], ?_⟩
  rwa [chime_smul, ← smul_sub, dn_rot hw]

lemma add (h : C f a) (k : C g b) (cont : Continuous P) (s : Soil R) : C (f+g) (a+b) := by
  obtain ⟨c,u,l,x,y,d⟩ := h
  obtain ⟨c',v,l',x',y',d'⟩ := k
  have cu := chime_cd (contDiff_zero.mpr cont) l.cd (by decide)
  have cv := chime_cd (contDiff_zero.mpr cont) l'.cd (by decide)
  refine ⟨c.add c', _, l.add l',
    (s.xn_add l.cd.continuous l'.cd.continuous).trans (add_le_add x x'), ?_, ?_⟩
  · rw [add_mul]
    exact (s.zn_add (l.cd.of_le (by decide)) (l'.cd.of_le (by decide))).trans (add_le_add y y')
  · rw [chime_add _ (l.cd.of_le (by decide)) (l'.cd.of_le (by decide)), add_sub_add_comm]
    exact (s.dn_add (cu.continuous.sub c) (cv.continuous.sub c')).trans (add_le_add d d')

variable {ι : Type} {t : Finset ι} {F : ι → X → I → ℂ}

lemma sum (cont : Continuous P) (s : Soil R) (h : ∀ i ∈ t, C (F i) a) :
    C (∑ i ∈ t, F i) (t.card * a) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using (zero : C (0 : Vf) 0)
  | @insert i t hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ a]
    exact h.1.add (ih h.2) cont s

lemma worst (p : 0 ≤ G) (he : t.Nonempty) : ∃ j ∈ t, ∀ a, C (F j) a → ∀ i ∈ t, C (F i) a := by
  let U : ι → UpperSet ℝ := fun i => ⟨{a | C (F i) a}, fun _ _ le h => mono h p le⟩
  obtain ⟨j, jmem, top⟩ := t.exists_max_image U he
  exact ⟨j, jmem, fun _ h i hi => top i hi h⟩

end Covers
end

variable {c : Channel I} {z : Hy ℂ}

local notation "CF" => Hy (X → I → ℂ)
local notation "RF" => Hy (X → I → ℝ)

abbrev lid (c : Channel I) : Hy ℝ := c.W.K^21

omit [Fintype I] in
lemma lid_pos (c : Channel I) : Ev (0 < c.lid) :=
  c.W.K_pos.mono fun p => pow_pos p _

/-- Solvable at small cost (`X + K⁻²¹ Z` of the solution and
`D` of the residual, each with a power saving). -/
def Accept (c : Channel I) (z : Hy ℂ) (f : CF) :=
  ∃ a : Hy ℝ, a ≺[c.W.sub] 1 ∧ Ev (Covers c.r c.T c.lid c.R z c.P f a)

/-- Packet that can be written off when we return to the twisted cylinder. -/
def Paid (c : Channel I) (z : Hy ℂ) (f : RF) :=
  c.Comp 0 f ∧ c.Accept z (c.roll z f)

variable {f g u : Hy (X → I → ℂ)}

namespace Accept

lemma zero : c.Accept z 0 :=
  ⟨0, by ugrow [], .of_forall Covers.zero⟩

lemma congr (h : c.Accept z f) (e : Ev (f = g)) : c.Accept z g := by
  obtain ⟨a,s,k⟩ := h
  refine ⟨a,s, ?_⟩
  filter_upwards [e, k] with _ e h
  rwa [← e]

lemma tiny (cf : Ev (Continuous f)) (d : c.dc f ≺[c.W.sub] 1) : c.Accept z f := by
  refine ⟨_,d, ?_⟩
  filter_upwards [cf, c.dc_nonneg f, c.lid_pos] with _ cf nn p
  exact ⟨cf, 0, .zero, (le_of_eq xn_zero).trans nn,
    (le_of_eq zn_zero).trans (mul_nonneg nn p.le),
    by rw [chime_zero, zero_sub, dn_neg]⟩

lemma spin (h : c.Accept z f) (w : ℂ) (hw : ‖w‖ = 1) : c.Accept z (w • f) := by
  obtain ⟨a,d,h⟩ := h
  exact ⟨a,d,h.mono fun t => t.spin hw⟩

lemma neg (h : c.Accept z f) : c.Accept z (-f) := by
  simpa using h.spin (-1) (by simp)

lemma add (h : c.Accept z f) (k : c.Accept z g) (l : c.Link z) : c.Accept z (f + g) := by
  obtain ⟨a,d,h⟩ := h
  obtain ⟨b,e,k⟩ := k
  exact ⟨a+b, by ugrow [d, e], filter_all _ => (¡h).add ¡k ¡l.continuousP ¡l.soil⟩

lemma sub (h : c.Accept z f) (k : c.Accept z g) (l : c.Link z) : c.Accept z (f - g) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg l

end Accept

namespace Link

variable (l : c.Link z)
include l

lemma sum {ι : Type} {t : Hy (Finset ι)} {F : Hy (ι → X → I → ℂ)}
    (few : ↑t.card ≲[c.W.sub] 1)
    (h : ∀ i : Hy ι, Ev (i ∈ t) → c.Accept z (F i)) :
    c.Accept z (∑ i ∈ t, F i) := by
  by_cases he : Ev (t = ∅)
  · exact Accept.zero.congr (he.mono fun e => by rw [e, Finset.sum_empty])
  let C : Hy ((X → I → ℂ) → ℝ → Prop) := Covers c.r c.T c.lid c.R z c.P
  have w : Ev (∃ j ∈ t, ∀ a, C (F j) a → ∀ i ∈ t, C (F i) a) :=
    filter_all _ => Covers.worst (¡c.lid_pos).le (Finset.nonempty_iff_ne_empty.mpr ¡(ev_not.mpr he))
  obtain ⟨j, k⟩ := ev_exists.mp w
  obtain ⟨a,d,p⟩ := h j k.left
  exact ⟨t.card * a, by ugrow [few, d],
    filter_all _ => Covers.sum ¡l.continuousP ¡l.soil ((¡k).2 a ¡p)⟩

lemma free (h : c.Line z ∞ u) (x : c.xc u ≺[c.W.sub] 1)
    (e : c.zc u ≲[c.W.sub] c.W.K^20) : c.Accept z (chime c.P u) := by
  have line := h.wave l.perP l.continuousP
  refine ⟨c.xc u + c.zc u / c.lid, ?_, ?_⟩
  · unfold lid
    ugrow [c.W.K_sub, x, e]
  filter_upwards [line.cont, h, c.xc_nonneg u, c.zc_nonneg u, c.lid_pos] with _ cont h x e p
  have t := div_nonneg e p.le
  refine ⟨cont, u, h, le_add_of_nonneg_right t,
    (div_le_iff₀ p).mp (le_add_of_nonneg_left x), ?_⟩
  rw [sub_self, dn_zero]; exact add_nonneg x t

lemma pair (h : c.Accept z f) (k : c.Accept z g) :
    c.Accept z (f + Complex.I • g) :=
  h.add (k.spin _ Complex.norm_I) l

lemma free_contrast (h : c.Line z ∞ u) {L : Hy (X → LC I ℝ)}
    (per : Ev (Per c.T L))
    (paid : ∀ w : ℂ, c.Paid z (wc L (sample c.T w u))) :
    c.Accept z (chime L u) := by
  have part (w : ℂ) : c.Accept z (chime L (c.roll z (sample c.T w u))) :=
    (paid w).2.congr ((l.commute (sample_comp l.toRates h w) per).mono fun e => e.symm)
  have line (w : ℂ) := l.line (sample_comp l.toRates h w)
  refine (l.pair (part 1) (part (-Complex.I))).congr ?_
  filter_upwards [line 1, line (-Complex.I), l.sample_rebuild h] with _ p q e
  rw [← chime_smul, ← chime_add _ (p.cd.of_le (by decide))
    ((q.smul Complex.I).cd.of_le (by decide)), e]

lemma perDiff : Ev (Per c.T (c.P - c.Q)) := by
  filter_upwards [l.perP, l.perQ] with _ h k
  exact ⟨fun t ht y n => congrArg₂ (· - ·) (h.1 t ht y n) (k.1 t ht y n), h.2.sub k.2⟩

/-! ## Concrete payment -/

variable {f g : Hy (X → I → ℝ)}

lemma pay_tiny (h : c.Comp 0 f) (d : c.D f ≺[c.W.sub] 1) :
    c.Paid z f := by
  have k : c.dc (c.roll z f) ≲[c.W.sub] c.D f := l.spool_d h _
  exact ⟨h, Accept.tiny (l.line h).cont (by ugrow [k, d])⟩

lemma pay_wave (h : c.Comp ∞ f) (x : c.Xn f ≺[c.W.sub] 1)
    (e : c.Energy f (c.W.K ^ 20)) : c.Paid z (wc c.P f) := by
  have k : c.xc (c.roll z f) ≲[c.W.sub] c.Xn f := l.spool_x h _
  exact ⟨wave0 l.continuousP h,
    (l.free (l.line h) (by ugrow [k, x]) (l.spool_z h e _)).congr (l.commute h l.perP)⟩

lemma pay_sum {ι : Type} {t : Hy (Finset ι)} {F : Hy (ι → X → I → ℝ)}
    (few : ↑t.card ≲[c.W.sub] 1)
    (h : ∀ i : Hy ι, Ev (i ∈ t) → c.Paid z (F i)) :
    c.Paid z (∑ i ∈ t, F i) := by
  have sm : Ev (∀ i ∈ t, ContDiff ℝ 0 (F i)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi => (h _ hi).1.sm
  have cp : Ev (∀ i ∈ t, HasCompactSupport (F i)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi => (h _ hi).1.cp
  constructor
  · refine l.make_comp (sm.mono fun d => by rw [Finset.sum_fn]; exact .sum d) ?_
    intro x hx
    have hit : Ev (∃ i ∈ t, F i x ≠ 0) := by
      filter_upwards [hx] with _ hx
      by_contra! w
      rw [Finset.sum_apply, Finset.sum_eq_zero w] at hx
      exact hx rfl
    obtain ⟨i,hi⟩ := ev_exists.mp hit
    exact (h i hi.left).1.loc (active hi.right)
  · refine (l.sum (F := fun i => c.roll z (F i)) few (fun i hi => (h i hi).2)).congr ?_
    exact filter_all _ => (spool_sum _ _ ¡l.Tpos ¡cp).symm

lemma pay_test {A : Hy ℝ} (hf : c.Comp ∞ f)
    (fee : c.D f ≺[c.W.sub] (c.W.a^2)⁻¹)
    (pos : Ev (0 < A)) (ale : A ≲[c.W.sub] 1) (sh : c.Short f A)
    (test : ∀ v : RF, c.Returns f A v → c.Paid z (wc (c.P - c.Q) v)) :
    c.Paid z f := by
  have cf : c.Comp 0 f := hf.lower (by decide)
  by_cases p : Ev (0 < c.D f)
  swap
  · have q : Ev (c.D f = 0) :=
      filter_all _ => le_antisymm (le_of_not_gt ¡(ev_not.mpr p)) ¡(c.D_nonneg f)
    exact l.pay_tiny cf (by ugrow [q])
  have m := l.line hf
  obtain ⟨u,v,s⟩ := l.relay m (l.brief hf sh) pos ale (l.spool_d hf _) p (by ugrow [fee])
  have a := l.free_contrast s.line l.perDiff (fun w => test _ (l.returns hf s w))
  have b := l.free s.line (by ugrow [s.small, ale])
    (by ugrow [s.energy, fee, c.W.a_pow, c.W.a_pos, c.W.K_sub])
  have e := Accept.tiny (z := z)
    ((s.line.wave l.perQ l.contQ).sub (m.lower (by decide))).cont s.mist
  refine ⟨cf, ((b.sub a l).sub e l).congr ?_⟩
  filter_upwards with _
  rw [sub_chime]
  abel

lemma pay : c.Pay (c.Paid z) where
  rates := l.toRates
  loc h := h.1
  add h k := ⟨h.1.add k.1, (h.2.add k.2 l).congr
    (filter_all _ => (spool_add _ _ ¡l.Tpos ¡h.1.cp ¡k.1.cp).symm)⟩
  sub h k := ⟨h.1.sub k.1, (h.2.sub k.2 l).congr
    (filter_all _ => (spool_sub _ _ ¡l.Tpos ¡h.1.cp ¡k.1.cp).symm)⟩
  congr h e := ⟨h.1.congr e, h.2.congr (e.mono fun t => congrArg _ t)⟩
  sum _ _ := l.pay_sum
  tiny := l.pay_tiny
  wave := l.pay_wave
  test := l.pay_test
  short := l.short_test
  melt _ := l.melt l.toMild
  buffer _ := Inhale.buffer l.toRates

end Link

/-! ## Leaving only slow forces -/

/-- Removing a magnification, at finite order. -/
lemma mag_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {x : Hy X} {f : Hy (X → E)} {s B W : Hy ℝ}
    (h : Magnify b s s x B f) (p : Ev (s ≠ 0))
    (w : s⁻¹ ≲[b] W) (one : 1 ≲[b] W) (k : ℕ) :
    JetAt b k (B * W^k) f x := by
  have cd := h.cd p p
  refine ⟨cd.mono (fun d => d.of_le (by
    rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)), ?_⟩
  clear cd
  induction k generalizing f B with
  | zero => simpa only [jnorm_zero, pow_zero, mul_one] using h.value
  | succ k ih =>
    have t : Ev (|jnorm (k+1) f x| ≤ ‖f x‖ + ∑ i, jnorm k (pd i f) x) := by
      filter_upwards [h.cd p p] with _ cd
      rw [abs_of_nonneg (jnorm_nonneg ..)]
      apply (jnorm_succ_le_of_pd (fun i => cd.pd i ?_)).trans
      · exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => jnorm_nonneg ..))
          (le_add_of_nonneg_left (norm_nonneg _))
      · rw [← Nat.cast_add_one, ← WithTop.coe_natCast]
        exact WithTop.coe_le_coe.mpr le_top
    have i (j) := ih (h.pd_le p p (by ugrow []) j)
    simp only [Fin.sum_univ_four] at t
    have k1 : 1 ≲[b] W^k := by simpa only [one_pow] using one.pow k
    simp only [pow_succ]
    ugrow [t, h.value, i 0, i 1, i 2, i 3, w, one, k1]

/-- It remains to solve a tame problem: `f` is paid modulo `g`
with a `k`-jet bound. -/
abbrev YieldAt (c : Channel I) (z : Hy ℂ) (f : CF) (k : ℕ) (A : Hy ℝ) :=
  ∃ g : CF, c.Line z ∞ g ∧ c.Clear c.W.sub k A g ∧ c.Accept z (g - f)

namespace Link

variable (l : c.Link z) (crit : c.Criterion)
variable {s A : Hy ℝ} {k : ℕ}
include l

lemma yield_pair (p : c.YieldAt z f k A) (q : c.YieldAt z g k A)
    (e : Ev (f + Complex.I • g = u)) :
    c.YieldAt z u k A := by
  obtain ⟨v, tv, cv, pv⟩ := p
  obtain ⟨w, tw, cw, pw⟩ := q
  refine ⟨v + Complex.I • w, tv.add (tw.mono fun h => h.smul _),
    fun x hx => ?_, (l.pair pv pw).congr ?_⟩
  · exact (cv x hx).add (jet_spin (cw x hx) (by ugrow []))
  · filter_upwards [e] with _ e
    rw [← e, smul_sub, sub_add_sub_comm]

include crit

lemma clean {f : RF} (h : c.Comp ∞ f) (d : c.D f ≲[c.W.sub] 1)
    (ss : c.Saving s)
    (a : ((s^9)^3)⁻¹ * ((s^9)⁻¹)^k ≲[c.W.sub] A) :
    c.YieldAt z (c.roll z f) k A := by
  obtain ⟨g, t, le, sh, mag⟩ := l.split ss h d
  have cf : c.Comp ∞ (f-g) := h.sub t
  have hi := crit _ l.pay s ss (f-g) cf le sh
  refine ⟨_, l.line t, l.spool_clear t le_rfl ?_ embed, hi.2.neg.congr ?_⟩
  · intro x
    refine (mag_jet (W := (s^9)⁻¹) (mag x) ?_ (by ugrow []) ?_ k).mono a
    · exact ss.pos.mono fun p => pow_ne_zero _ p.ne'
    · ugrow [ss.small, ss.pos]
  · filter_upwards [h.cp, t.cp, l.Tpos] with _ cp cp' pos
    unfold roll
    rw [spool_sub _ _ pos cp cp', neg_sub]

lemma run (h : c.Thread z f) (d : c.dc f ≲[c.W.sub] 1)
    (ss : c.Saving s) (a : ((s^9)^3)⁻¹ * ((s^9)⁻¹)^k ≲[c.W.sub] A) :
    c.YieldAt z f k A := by
  obtain ⟨v,p⟩ := l.polish h c.P c.W.a_pos
  have dv : c.dc v ≲[c.W.sub] 1 := by
    ugrow [l.dc_after (h 0).cont p.line.cont, d, p.dcost, c.W.a_sub]
  have part (w : ℂ) := l.clean crit (sample_comp l.toRates p.line w)
    ((l.sample_d p.line w).trans dv) ss a
  obtain ⟨w, t, cw, pw⟩ := l.yield_pair (part 1) (part (-Complex.I)) (l.sample_rebuild p.line)
  have pv : c.Accept z (v-f) := Accept.tiny (((p.line.thread 0).sub (h 0)).cont)
    (by ugrow [p.dcost, c.W.a_sub])
  exact ⟨w, t, cw, (pw.add pv l).congr (.of_forall (sub_add_sub_cancel ..))⟩

end Link

/-! ## Saturating the exponent of the tame loss -/

omit [Fintype I] in
lemma saving_choice (c : Channel I) (k : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ s A : Hy ℝ, c.Saving s ∧
      ((s^9)^3)⁻¹ * ((s^9)⁻¹)^k ≲[c.W.sub] A ∧ A ≺[c.W.sub] c.W.K^ε := by
  obtain ⟨d,p,lt⟩ := exists_between
    (show 0 < min (1/400) (ε / (27+9*k)) by positivity)
  let s : Hy ℝ := c.W.K ^ (-d)
  let A : Hy ℝ := ((s^9)^3)⁻¹ * ((s^9)⁻¹)^k
  refine ⟨s, A, ⟨?_,?_,?_⟩, by unfold A; ugrow [], ?_⟩
  · exact c.W.K_pos.mono fun t => Real.rpow_pos_of_pos t _
  · simpa only [Real.rpow_zero] using c.W.Krpow_sub (neg_lt_zero.mpr p)
  · have e : Ev (s^100 = c.W.K ^ (-d * 100)) := by
      filter_upwards [c.W.K_pos] with _ t
      unfold s
      rw [← Real.rpow_mul_natCast t.le]
      norm_num
    have a : (-1/4 : ℝ) < -d*100 := by linarith only [(lt_min_iff.mp lt).1]
    ugrow [c.W.Krpow_sub a, c.W.a_eq, e]
  · have e : Ev (A = c.W.K ^ (d * (27+9*k))) := by
      filter_upwards [c.W.K_pos] with _ t
      unfold A s
      rw [← Real.rpow_mul_natCast t.le, ← Real.rpow_mul_natCast t.le,
        ← Real.rpow_neg t.le, ← Real.rpow_neg t.le,
        ← Real.rpow_mul_natCast t.le, ← Real.rpow_add t]
      congr 1
      push_cast
      ring
    have a := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp lt).2
    ugrow [e, c.W.Krpow_sub a]

local notation "Pair" => (X → I → ℂ) × (X → I → ℂ)

/-- Internal finite conditions for the desired conclusion, with `k` controlling
both jet order and allowed losses. -/
def ticketEnd (c : Channel I) (z : Hy ℂ) (f : CF) : Hy (ℕ → Pair → Prop) :=
  fun k a => Strand c.r c.T z ∞ a.1 ∧ Strand c.r c.T z ∞ a.2 ∧
    c.zc a.1 ≤ c.lid ∧
    c.xc a.1 + c.dc (chime c.P a.1 + a.2 - f) ≤ (Real.log c.W.K)⁻¹ ∧
    ∀ x ∈ cell c.T, jnorm k a.2 x ≤ c.W.K ^ ((k+1:ℝ)⁻¹)

lemma ticket_mono (c : Channel I) (z : Hy ℂ) (f : CF) :
    Ev (∀ k i : ℕ, i ≤ k → ∀ t, c.ticketEnd z f k t → c.ticketEnd z f i t) := by
  filter_upwards [c.W.huge.one_lt] with _ h k i le t a
  obtain ⟨p,q,d,r,b⟩ := a
  exact ⟨p,q,d,r,fun x hx => (jnorm_mono le).trans ((b x hx).trans
    (Real.rpow_le_rpow_of_exponent_le h.le (by gcongr)))⟩

lemma ticket_of_yield {k : ℕ} {A : Hy ℝ}
    (y : c.YieldAt z f k A)
    (b : A ≺[c.W.sub] c.W.K ^ ((k+1:ℝ)⁻¹)) :
    Ev (∃ t, c.ticketEnd z f k t) := by
  obtain ⟨g,hg,clear,y⟩ := y
  obtain ⟨a,fee,p⟩ : c.Accept z (f-g) := y.neg.congr (.of_forall (neg_sub ..))
  have j : Ev (∀ x ∈ cell c.T, jnorm k g x ≤ c.W.K ^ ((k+1:ℝ)⁻¹)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have nn : Ev (0 < c.W.K ^ ((k+1:ℝ)⁻¹)) :=
      c.W.K_pos.mono fun h => Real.rpow_pos_of_pos h _
    ugrow [(clear x hx).bound, b, nn]
  have le : Ev (a ≤ 1) := by ugrow [fee]
  have loss : Ev (a+a ≤ (Real.log c.W.K)⁻¹) := by
    ugrow [fee, c.W.log_slim, c.W.slim_le, c.W.log_pos]
  filter_upwards [j, le, loss, p, hg, c.lid_pos] with _ j le loss p hg pos
  obtain ⟨_,u,h,x,e,d⟩ := p
  refine ⟨(u,g), h, hg, e.trans (mul_le_of_le_one_left pos.le le), ?_, j⟩
  change c.xc u + c.dc (chime c.P u + g - f) ≤ _
  rw [← sub_sub_eq_add_sub]
  exact (add_le_add x d).trans loss

lemma ticket_crisp {a : Hy Pair}
    (h : ∀ k : ℕ, Ev (c.ticketEnd z f k a)) : c.Crisp c.W.sub 1 a.2 := by
  intro k x hx
  have g : c.Line z ∞ a.2 := (h 0).mono fun t => t.2.1
  refine ⟨(g.thread k).cd.mono (fun t => t.contDiffAt), c.W.sub_iff.mpr fun ε pos => ?_⟩
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt pos
  rw [one_div] at lt
  filter_upwards [hx, h (max k n), c.W.huge.one_lt] with _ hx hn big
  rw [abs_of_nonneg (jnorm_nonneg ..), abs_one, mul_one]
  refine (jnorm_mono (le_max_left k n)).trans ((hn.2.2.2.2 x hx).trans
    (Real.rpow_le_rpow_of_exponent_le big.le (le_trans ?_ lt.le)))
  gcongr
  exact le_max_right ..

lemma ticket_poly {a : Hy Pair} (h : Ev (c.ticketEnd z f 0 a)) :
    c.zc a.1 ≲[c.W.poly] 1 := by
  have le : Ev (c.zc a.1 ≤ c.W.K^21) := h.mono fun t => t.2.2.1
  ugrow [le, c.zc_nonneg a.1, c.W.K_poly]

lemma Link.rough (l : c.Link z) (crit : c.Criterion) :
    Rough c.W.K c.T z c.r c.R (Ground.curry c.P) := by
  apply l.harvest
  intro f h fee
  have d : c.dc f ≲[c.W.sub] 1 := by ugrow [fee, c.dc_nonneg f]
  obtain ⟨a,q⟩ := sat (c.ticketEnd z f) (by
    intro k
    obtain ⟨s,A,ss,le,b⟩ := c.saving_choice k (show 0 < (k+1:ℝ)⁻¹ by positivity)
    have t := ticket_of_yield (l.run crit h d ss le) b
    filter_upwards [t, c.ticket_mono z f] with _ t m
    obtain ⟨a,ta⟩ := t
    exact ⟨a, fun i hi => m k i hi a ta⟩)
  exact ⟨a.1, a.2, (q 0).mono (fun t => t.1), (q 0).mono (fun t => t.2.1),
    ticket_crisp q, ticket_poly (q 0), (q 0).mono (fun t => t.2.2.2.1)⟩

end Channel
end

theorem provide : API where
  rough := Channel.Link.rough

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Forward.Roll.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll
