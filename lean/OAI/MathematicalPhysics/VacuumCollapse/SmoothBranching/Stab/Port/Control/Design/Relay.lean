module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Design.Echo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.ControlLoop

/-!
# Implementing the wires

Relay design, as in Hi4, Hk, V I.

Use three nodes A, B, C for each wire with signed weight f. The intended
effect is to feed the reading at A into the send at C with gain f. We can
only have **diagonal**, **one-sign** gain in reality; moreover we later
need local self-interactions at nodes to be small. Use small diagonal
gains and two huge transfers along the chain A → B → C, so this law
emerges after eliminating the two huge terms. Incidental couplings and
gain errors are handled via open stability, on an entire disk.

`design`: obtain arbitrarily long periods with successful design,
an open set of configurations (`Built`), robust to complex gain errors
covering the expected effects of local self-interactions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Design

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cal Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Rig Peg Metric

/-! ## Open stability -/

section

variable {X : Type} [TopologicalSpace X]

lemma open_stable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [ProperSpace V]
    (g : X → V → V) {x : X} (h : ∀ v, v = g x v → v = 0)
    (hc : ∀ v, ContinuousAt (Function.uncurry g) (x,v))
    (hs : ∀ y c v, g y ((c : ℂ) • v) = c • g y v) :
    ∀ᶠ y in 𝓝 x, ∀ v, v = g y v → v = 0 := by
  have ev : ∀ᶠ y in 𝓝 x, ∀ v ∈ sphere 0 1, v ≠ g y v := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun v hv => ?_
    refine ((continuousAt_snd.sub (hc v)).eventually_ne ?_).mono fun _ => sub_ne_zero.mp
    intro e
    rw [h v (sub_eq_zero.mp e)] at hv
    simp at hv
  filter_upwards [ev] with y hy v hv
  by_contra ne
  apply hy ((‖v‖ : ℂ)⁻¹ • v)
  · simp [norm_smul, ne]
  · rw [hs, ← hv]

variable [Rig] {I : Type} [Fintype I] {P : ℕ}

/-- Port readings in a scalar plant with general transfer entries. -/
def receiver (b : I → Node) (M : I → I → ℂ)
    (x : State) (u : I → ℂ) (i : I) :=
  hear (b i) x + ∑ j, M j i * u j

/-- Stable closed loop with specified sends, reads, transfers and feedback. -/
def Stable (P : ℕ) (q : ℂ) (a b : I → Node)
    (M : I → I → ℂ) (F : (I → ℂ) → I → ℂ) :=
  ∀ x u, x = advance P q a x u →
    (∀ i, u i = F (receiver b M x u) i) → x = 0 ∧ u = 0

variable [OK] [Node.Theory]

lemma stable_near
    {z : X} {q : X → ℂ} {a b : X → I → Node}
    {M : X → I → I → ℂ} {F : X → (I → ℂ) → I → ℂ}
    (h : Stable P (q z) (a z) (b z) (M z) (F z))
    (ha : ∀ i, Admitted shell O (a z i)) (hb : ∀ i, Admitted shell O (b z i))
    (cq : ContinuousAt q z)
    (ca : ∀ i, ContinuousAt (fun v => a v i) z)
    (cb : ∀ i, ContinuousAt (fun v => b v i) z)
    (cm : ∀ i j, ContinuousAt (fun v => M v i j) z)
    (cf : Continuous (Function.uncurry F))
    (sf : ∀ v (c : ℂ) y, F v (c • y) = c • F v y) :
    ∀ᶠ v in 𝓝 z, Stable P (q v) (a v) (b v) (M v) (F v) := by
  let g (v : X) (xu : State × (I → ℂ)) :=
    (advance P (q v) (a v) xu.1 xu.2, F v (receiver (b v) (M v) xu.1 xu.2))
  have equiv (v : X) : Stable P (q v) (a v) (b v) (M v) (F v) ↔
      ∀ p, p = g v p → p = 0 := by
    constructor
    · rintro k ⟨x,u⟩ e
      obtain ⟨ex,eu⟩ := k x u (congrArg Prod.fst e) (congrFun (congrArg Prod.snd e))
      exact Prod.ext ex eu
    · intro k x u ex eu
      have e := k (x,u) (Prod.ext ex (funext eu))
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  simp only [equiv]
  apply open_stable g ((equiv z).mp h)
  · intro p
    have tz := continuous_fst.tendsto (z,p)
    have tx := continuous_snd.fst.tendsto (z,p)
    have tu := tendsto_pi_nhds.mp (continuous_snd.snd.tendsto (z,p))
    refine Tendsto.prodMk_nhds ?_ ((cf.tendsto _).comp (tz.prodMk_nhds ?_))
    · exact (cq.tendsto.comp tz).smul (((act P).continuous.tendsto _).comp
        (tx.add (tendsto_finsetSum _ fun i _ => (tu i).smul
          ((cd_post (ha i)).continuousAt.tendsto.comp ((ca i).tendsto.comp tz)))))
    · apply tendsto_pi_nhds.mpr
      intro i
      exact ((cd_hear (hb i) _).continuousAt.tendsto.comp
        (((cb i).tendsto.comp tz).prodMk_nhds tx)).add
        (tendsto_finsetSum _ fun j _ => ((cm j i).tendsto.comp tz).mul (tu j))
  · rintro v c ⟨x,u⟩
    refine Prod.ext ?_ ?_
    · change advance P _ _ (c • x) (c • u) = c • advance P _ _ x u
      simp only [advance, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, ← smul_add,
        map_smul, smul_comm _ c]
    · have er : receiver (b v) (M v) (c • x) (c • u) =
          c • receiver (b v) (M v) x u := by
        funext i
        simp only [receiver, Pi.smul_apply, map_smul, mul_add,
          Finset.mul_sum, smul_eq_mul, mul_left_comm _ c]
      exact (congrArg (F v) er).trans (sf v c _)

def Safe (P : ℕ) (q : ℂ) (a b : I → Node) (g : I → ℂ) :=
  ∀ x u, x = advance P q a x u →
    (∀ i, u i = g i * readout P q a x u (b i)) → x = 0 ∧ u = 0

lemma safe_near
    {z : X} {q : X → ℂ} {a b : X → I → Node} {g : X → I → ℂ}
    (h : Safe P (q z) (a z) (b z) (g z))
    (hP : 0 < P) (hq : Disk P (q z))
    (ha : ∀ i, Admitted shell O (a z i)) (hb : ∀ i, Admitted shell O (b z i))
    (later : ∀ i j, Later shell O P (a z i).ray (b z j).ray)
    (pair : ∀ i j, Quiet shell O (a z i).ray (b z j).ray ∨ ∀ w, a w i = b w j)
    (cq : ContinuousAt q z)
    (ca : ∀ i, ContinuousAt (fun v => a v i) z)
    (cb : ∀ i, ContinuousAt (fun v => b v i) z)
    (cg : ∀ i, Continuous (fun v => g v i)) :
    ∀ᶠ v in 𝓝 z, Safe P (q v) (a v) (b v) (g v) := by
  refine stable_near (P := P) (M := fun v i j => pass P (q v) (a v i) (b v j))
    (F := fun v y i => g v i * y i) h ha hb cq ca cb ?_ ?_ ?_
  · intro i j
    have ab := (ca i).prodMk (cb j)
    have d : ContinuousAt (fun v => direct (a v i) (b v j)) z := by
      rcases pair i j with hp|eq
      · simpa only [Function.comp_def, Function.uncurry_apply_pair] using
          (cd_direct (ha i) (hb j) hp).continuousAt.comp_of_eq ab rfl
      · simp_rw [eq, direct_zero le_rfl]
        exact continuousAt_const
    simpa only [Function.comp_def, pass, ContinuousAt] using
      d.ofReal.add ((cd_ringBack hP (ha i) (hb j) (later i j)
        (hq.wide hP)).continuousAt.comp_of_eq (cq.prodMk ab) rfl)
  · exact continuous_pi fun i =>
      ((cg i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  · exact fun v c y => funext fun i => mul_left_comm _ c _

omit [OK] [Node.Theory] in
lemma compact_disk (P : ℕ) : IsCompact {q | Disk P q} := by
  simpa only [closedBall, dist_zero_right, Disk] using
    (isCompact_closedBall (0:ℂ) (growth (2*γ) P))

lemma Charted.near {v : I → Trip} {f : I → ℝ} (h : Charted P v f) (hP : 0 < P) :
    ∀ᶠ v' in 𝓝 v, Wired P v' f := by
  suffices ∀ᶠ v' in 𝓝 v, ∀ q ∈ {q | Disk P q},
    Safe P q (fun i => v' i C) (fun i => v' i A) (fun i => f i) from by
    simpa only [Safe, Wired, Set.mem_ofPred_eq] using this
  apply (compact_disk P).eventually_forall_of_forall_eventually
  intro q hq
  have adm (i j) := ((h.slate.each i).ready j).toAdmitted
  have ct (i j) : ContinuousAt (fun z : (I → Trip) × ℂ => z.1 i j) (v,q) :=
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).continuousAt
  refine safe_near ?_ hP hq (fun i => adm i C) (fun i => adm i A)
    (fun i j => (h.apart i j).next) (fun i j => Or.inl (h.apart i j).here)
    continuousAt_snd (fun i => ct i C) (fun i => ct i A) (fun _ => continuous_const)
  simpa only [Safe] using h.wired q hq

end

/-! ## The elimination

Plugging in A → B and B → C, with reciprocal knobs tracking the
large transfers. No large quantities in the resulting feedback `relay`.
-/

section

abbrev JackID (I : Type) := I × Peg
abbrev Bus (I : Type) := JackID I → ℂ

/-- Common gain t for A and C; multipliers m,n per wire. A→B and B→C
transfers are the reciprocals of tm and tn. -/
abbrev Knobs (I : Type) := ℝ × (I → ℝ) × (I → ℝ)

variable {I : Type}

def bare (f : I → ℝ) (k : Knobs I) (i : JackID I) : ℝ :=
  match i.2 with
  | A => k.1
  | B => f i.1 * k.2.1 i.1 * k.2.2 i.1
  | C => k.1

lemma bare_origin (f : I → ℝ) (i : JackID I) : bare f 0 i = 0 := by
  rcases i with ⟨e, _|_|_⟩ <;> simp [bare]

lemma continuous_bare (f : I → ℝ) : Continuous (bare f) := by
  refine continuous_pi ?_
  rintro ⟨e, _|_|_⟩
  · exact continuous_fst
  · exact ((continuous_const (y := f e)).mul
      ((continuous_apply e).comp continuous_snd.fst)).mul
      ((continuous_apply e).comp continuous_snd.snd)
  · exact continuous_fst

def boost (f : I → ℝ) (k : Knobs I) (w y : Bus I) (e : I) : ℂ :=
  f e * w (e,B) * (w (e,A) * y (e,A) + k.2.1 e * y (e,B))

/-- Feedback after elimination; w are the disturbances to gains. -/
def relay (f : I → ℝ) (k : Knobs I) (w y : Bus I) (i : JackID I) : ℂ :=
  match i.2 with
  | A => w i * k.1 * y i
  | B => k.2.2 i.1 * boost f k w y i.1
  | C => w i * k.1 * y i + w i * boost f k w y i.1

lemma relay_smul (f : I → ℝ) (k : Knobs I) (w y : Bus I) (c : ℂ) :
    relay f k w (c • y) = c • relay f k w y := by
  have b (e : I) : boost f k w (c • y) e = c * boost f k w y e := by
    simp only [boost, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_add]
  funext ⟨e,j⟩
  cases j <;>
    simp only [relay, Pi.smul_apply, b, smul_eq_mul, mul_left_comm _ c, ← mul_add]

lemma continuous_relay {X : Type} [TopologicalSpace X] (f : I → ℝ)
    {k : X → Knobs I} {w y : X → Bus I}
    (hk : Continuous k) (hw : Continuous w) (hy : Continuous y) :
    Continuous fun v => relay f (k v) (w v) (y v) := by
  have t := Complex.continuous_ofReal.comp hk.fst
  have w' := continuous_pi_iff.mp hw
  have y' := continuous_pi_iff.mp hy
  refine continuous_pi ?_
  rintro ⟨e,j⟩
  have m := Complex.continuous_ofReal.comp (continuous_pi_iff.mp hk.snd.fst e)
  have n := Complex.continuous_ofReal.comp (continuous_pi_iff.mp hk.snd.snd e)
  have b : Continuous fun v => boost f (k v) (w v) (y v) e :=
    ((continuous_const (y := (f e : ℂ))).mul (w' (e,B))).mul
      (((w' (e,A)).mul (y' (e,A))).add (m.mul (y' (e,B))))
  cases j
  · exact ((w' (e,A)).mul t).mul (y' (e,A))
  · exact n.mul b
  · exact (((w' (e,C)).mul t).mul (y' (e,C))).add ((w' (e,C)).mul b)

variable [Rig]

open Classical in
def cut (v : I → Trip) (i j : JackID I) : ℝ :=
  if Designated i j then direct (allNodes v i) (allNodes v j) else 0

def incidental (P : ℕ) (q : ℂ) (v : I → Trip) (i j : JackID I) : ℂ :=
  pass P q (allNodes v i) (allNodes v j) - cut v i j

structure Matched (v : I → Trip) (k : Knobs I) : Prop where
  ab (e : I) : k.2.1 e * direct (v e A) (v e B) * k.1 = 1
  bc (e : I) : k.2.2 e * direct (v e B) (v e C) * k.1 = 1

variable [Fintype I] {P : ℕ} {v : I → Trip} {f : I → ℝ}

/-- Contributions we cut out. -/
def directLink (v : I → Trip) (u : Bus I) (j : JackID I) : ℂ :=
  ∑ i, cut v i j * u i

lemma directLink_A (u : Bus I) (e : I) : directLink v u (e,A) = 0 := by
  simp [directLink, cut, Designated]

lemma directLink_single (u : Bus I) (i j : JackID I) (h : Designated i j) :
    directLink v u j = direct (allNodes v i) (allNodes v j) * u i := by
  rw [directLink, Finset.sum_eq_single i]
  · rw [cut, ite_eq_left h]
  · intro l _ ne
    have nd : ¬Designated l j := by
      intro d
      refine ne (Prod.ext (d.1.trans h.1.symm) ?_)
      rcases d.2 with ⟨a,b⟩|⟨a,b⟩ <;> rcases h.2 with ⟨c,p⟩|⟨c,p⟩
        <;> rw [a,c] <;> cases p.symm.trans b
    rw [cut, ite_eq_right nd, Complex.ofReal_zero, zero_mul]
  · simp

lemma directLink_B (u : Bus I) (e : I) :
    directLink v u (e,B) = direct (v e A) (v e B) * u (e,A) :=
  directLink_single (v := v) u (e,A) (e,B) ⟨rfl, .inl ⟨rfl,rfl⟩⟩

lemma directLink_C (u : Bus I) (e : I) :
    directLink v u (e,C) = direct (v e B) (v e C) * u (e,B) :=
  directLink_single (v := v) u (e,B) (e,C) ⟨rfl, .inr ⟨rfl,rfl⟩⟩

omit [Rig] in
lemma chain_B (f m n t w z a b d : ℂ) (h : m*d*t = 1) :
    z * (f*m*n) * (b + d*(w*t*a)) = n * (f*z * (w*a + m*b)) := by
  have e : w*a + m*b = m * (b + d*(w*t*a)) := by
    rw [mul_add, add_comm (w*a)]
    congr 1
    rw [mul_comm w t, mul_assoc t, ← mul_assoc m d, ← mul_assoc _ t, h, one_mul]
  rw [e]
  ac_rfl

omit [Rig] in
lemma chain_C (t n d w y z : ℂ) (h : n*d*t = 1) :
    w*t*(y + d*(n*z)) = w*t*y + w*z := by
  rw [mul_add, mul_assoc w _ (d*_),
    show t * (d * (n*z)) = n*d*t*z by ac_rfl, h, one_mul]

lemma chain {k : Knobs I} (h : Matched v k)
    (w u y : Bus I)
    (eq : ∀ i, u i = w i * bare f k i * (y i + directLink v u i)) :
    ∀ i, u i = relay f k w y i := by
  rintro ⟨e,j⟩
  have a : u (e,A) = w (e,A) * k.1 * y (e,A) := by
    rw [eq, directLink_A, add_zero]; rfl
  have b : u (e,B) = k.2.2 e * boost f k w y e := by
    rw [eq, directLink_B, a]
    simp only [bare, boost, Complex.ofReal_mul]
    apply chain_B
    simpa only [Complex.ofReal_mul, Complex.ofReal_one] using congrArg Complex.ofReal (h.ab e)
  cases j
  · exact a
  · exact b
  · rw [eq, directLink_C, b]
    simp only [bare, relay]
    apply chain_C
    simpa only [Complex.ofReal_mul, Complex.ofReal_one] using congrArg Complex.ofReal (h.bc e)

/-- Stability in the eliminated system. -/
def Clear (P : ℕ) (q : ℂ) (v : I → Trip) (f : I → ℝ) (k : Knobs I) (w : Bus I) :=
  Stable P q (allNodes v) (allNodes v) (incidental P q v) (relay f k w)

lemma restore {q : ℂ} {k : Knobs I} {w : Bus I}
    (h : Matched v k) (g : Clear P q v f k w) :
    Safe P q (allNodes v) (allNodes v) (fun i => w i * bare f k i) := by
  intro x u ex eu
  refine g x u ex (chain h _ _ _ fun i => ?_)
  simpa only [readout, receiver, incidental, directLink, sub_mul, Finset.sum_sub_distrib,
    add_assoc, sub_add_cancel] using eu i

/-! ## Stability of the eliminated system -/

omit [Rig] in
lemma sum_pegs {G : Type} [AddCommMonoid G] (f : JackID I → G)
    (ha : ∀ e, f (e,A) = 0) (hb : ∀ e, f (e,B) = 0) :
    ∑ i, f i = ∑ e, f (e,C) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => Fintype.sum_eq_single C ?_
  rintro (_|_|_) ne
  · exact ha e
  · exact hb e
  · exact (ne rfl).elim

/-- At zero knobs the eliminated law keeps only the endpoints. -/
lemma clear_limit {q : ℂ} (h : Wired P v f) (hq : Disk P q) :
    Clear P q v f 0 1 := by
  intro x u ex eu
  have za (e) : u (e,A) = 0 := (eu _).trans (by simp [relay])
  have zb (e) : u (e,B) = 0 := (eu _).trans (by simp [relay])
  let c : I → ℂ := fun e => u (e,C)
  have state : x = advance P q (fun e => v e C) x c := by
    refine ex.trans ?_
    unfold advance
    rw [sum_pegs _ (by simp [za]) (by simp [zb])]
    rfl
  have read (e) :
      receiver (allNodes v) (incidental P q v) x u (e,A) =
        readout P q (fun j => v j C) x c (v e A) := by
    rw [receiver, sum_pegs _ (by simp [za]) (by simp [zb])]
    simp [incidental, cut, Designated, readout, c, allNodes]
  have feed (e) : c e = f e * readout P q (fun j => v j C) x c (v e A) := by
    refine (eu _).trans ?_
    simp [relay, boost, read]
  obtain ⟨x0,c0⟩ := h q hq x c state feed
  refine ⟨x0, funext ?_⟩
  rintro ⟨e, _|_|_⟩
  · exact za e
  · exact zb e
  · exact congrFun c0 e

omit [Rig] [Fintype I] in
lemma ct_nodes (i : JackID I) : Continuous (fun v => allNodes v i) :=
  (continuous_apply i.2).comp (continuous_apply i.1)

variable [OK] [Node.Theory]

omit [Fintype I] in
lemma Choreo.ct_direct (h : Choreo P v) {i j : JackID I} (hn : ¬ Designated i j) :
    ContinuousAt (fun w => direct (allNodes w i) (allNodes w j)) v := by
  rcases eq_or_ne i j with rfl|ne
  · simp_rw [direct_zero le_rfl]
    exact continuousAt_const
  rcases h.lineup.pairs ne with q|d|d
  · have adm (i) := (h.lineup.ready i).toAdmitted
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (cd_direct (adm i) (adm j) q).continuousAt.comp_of_eq
        (x := v) ((ct_nodes i).prodMk (ct_nodes j)).continuousAt rfl
  · exact (hn d).elim
  · have ev := (isOpen_lt (time_cts.comp (ct_nodes j)) (time_cts.comp (ct_nodes i))).eventually_mem
      (x := v) (h.hits d).earlier.lt
    exact (continuousAt_const (y := (0:ℝ))).congr
      (ev.mono fun _ lt => (direct_zero (le_of_lt lt)).symm)

omit [Fintype I] in
lemma Choreo.ct_incidental {X : Type} [TopologicalSpace X] {x : X} {a : X → I → Trip}
    {q : X → ℂ} (h : Choreo P (a x)) (hP : 0 < P) (hq : Disk P (q x))
    (ca : ContinuousAt a x) (cq : ContinuousAt q x)
    (i j : JackID I) : ContinuousAt (fun z => incidental P (q z) (a z) i j) x := by
  have adm (l) := (h.lineup.ready l).toAdmitted
  have ca' (l) : ContinuousAt (fun z => allNodes (a z) l) x :=
    (ct_nodes l).continuousAt.comp ca
  have c : ContinuousAt (fun z => ringBack P (q z) (allNodes (a z) i) (allNodes (a z) j)) x := by
    simpa only [Function.comp_def] using
      (cd_ringBack hP (adm i) (adm j) (h.lineup.later i j) (hq.wide hP)).continuousAt.comp_of_eq
        (cq.prodMk ((ca' i).prodMk (ca' j))) rfl
  by_cases d : Designated i j
  · simpa only [incidental, pass, cut, ite_eq_left d, add_sub_cancel_left] using c
  · simpa only [incidental, pass, cut, ite_eq_right d, Complex.ofReal_zero, sub_zero,
      Function.comp_def, ContinuousAt] using
      ((h.ct_direct d).comp ca).ofReal.add c.tendsto

lemma clear_near (hP : 0 < P) (h : Choreo P v) (g : Wired P v f) :
    ∀ᶠ p : ((I → Trip) × Knobs I) × Bus I in 𝓝 ((v, 0), 1),
      ∀ q ∈ {q | Disk P q}, Clear P q p.1.1 f p.1.2 p.2 := by
  apply (compact_disk P).eventually_forall_of_forall_eventually
  intro q hq
  let z := (((v, (0:Knobs I)), (1:Bus I)), q)
  have ad (i) := (h.lineup.ready i).toAdmitted
  have ca (i) : ContinuousAt (fun w => allNodes w.1.1.1 i) z :=
    ((ct_nodes i).comp continuous_fst.fst.fst).continuousAt
  unfold Clear
  refine stable_near (clear_limit g hq) ad ad continuousAt_snd ca ca ?_ ?_ ?_
  · exact Choreo.ct_incidental (a := fun w => w.1.1.1)
      (x := z) (q := Prod.snd) h hP hq continuousAt_fst.fst.fst continuousAt_snd
  · exact continuous_relay f continuous_fst.fst.fst.snd continuous_fst.fst.snd continuous_snd
  · exact fun _ _ _ => relay_smul ..

/-- Diagonal gain with multiplicative complex errors. -/
def disturbed (g : I → ℝ) (H : ℝ) (w : I → ℂ) (i : I) : ℂ :=
  w i * ↑(H * g i)

def Robust (P : ℕ) (a : I → Node) (g : I → ℝ) (ε : ℝ) :=
  ∀ w ∈ closedBall (1:I → ℂ) ε, ∀ q, Disk P q →
    Safe P q a a (disturbed g 1 w)

lemma robust_near (hP : 0 < P) (h : Choreo P v) (g : Wired P v f) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧
      ∀ᶠ p in 𝓝 (v, 0), Matched p.1 p.2 → Robust P (allNodes p.1) (bare f p.2) ε := by
  obtain ⟨u,hu,_,hw,e⟩ := mem_nhds_prod_iff.mp (clear_near hP h g)
  obtain ⟨r,rp,sub⟩ := nhds_basis_closedBall.mem_iff.mp hw
  refine ⟨min r 1, lt_min rp one_pos, min_le_right ..,
    mem_of_superset hu fun p hp m w hw q hq => ?_⟩
  have c : Clear P q p.1 f p.2 w :=
    e (a := (p,w)) ⟨hp, sub (closedBall_subset_closedBall (min_le_left r 1) hw)⟩ q hq
  rw [show disturbed (bare f p.2) 1 w = _ from funext fun i => by
    rw [disturbed, one_mul]]
  exact restore m c

end

/-! ## Keeping self interactions weak -/

section

variable [Rig]

/-- Extension of the self kernel to both sides of zero delay. -/
def SelfKernel (a : Node) (S : Loop.Cross) :=
  ∀ᶠ p in 𝓝 (0,0), ContDiffAt ℝ ∞ S p ∧
    (p.2.1 < p.1.1 → S p = K (a.spot shell.i p.2) (a.spot shell.i p.1))

/-- Smallness for self-interaction. Factor covers strength variations. -/
def Mild (ε : ℝ) (a : Node) (g : ℝ) :=
  ∃ S : Loop.Cross, SelfKernel a S ∧
    ‖Loop.testBoth S * g‖ ≤ ε / 16384

omit [Rig] in
lemma smooth_testBoth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → Loop.Cross} {x : X}
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) (x, 0, 0)) :
    ContDiffAt ℝ ∞ (fun y => Loop.testBoth (F y)) x := by
  apply cd_mixed
  have d : ContDiffAt ℝ ∞ (Function.uncurry fun p : X × V 2 =>
      fun w => F p.1 ((0,p.2), (0,w))) ((x, 0),0) :=
    cdComp h (contDiffAt_fst.fst.prodMk
      ((contDiffAt_const.prodMk contDiffAt_fst.snd).prodMk
        (contDiffAt_const.prodMk contDiffAt_snd)))
  exact cd_mixed d

lemma mild_near [OK] {a : Node} (ha : Admitted shell O a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (a,0), Mild ε p.1 p.2 := by
  obtain ⟨F,hF⟩ := OK.sound.extends_self ha
  let S : Node → Loop.Cross := fun b p => F (b,p.2,p.1)
  have j : ContDiffAt ℝ ∞ (Function.uncurry S) (a,0,0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffAt (a,0,0) (cdComp hF.self_of_nhds.1
      (contDiffAt_fst.prodMk (contDiffAt_snd.snd.prodMk contDiffAt_snd.fst)))
  have sk : ∀ᶠ b in 𝓝 a, SelfKernel b (S b) := by
    obtain ⟨_, hu, _, hv, sub⟩ := mem_nhds_prod_iff.mp hF
    filter_upwards [hu] with b hb
    filter_upwards [(continuous_swap.tendsto (0,0)) hv] with p hp
    obtain ⟨d,e⟩ := sub (a := (b,p.2,p.1)) ⟨hb,hp⟩
    refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffAt p
      (f := fun p => F (b,p.2,p.1)) ?_, fun lt => congrArg Complex.ofReal (e lt)⟩
    exact cdComp d (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))
  have c : ContinuousAt (fun p : Node × ℝ => ‖Loop.testBoth (S p.1) * p.2‖) (a,0) :=
    (((smooth_testBoth j).continuousAt.comp_of_eq continuousAt_fst rfl).mul
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt).norm
  have lt : ‖Loop.testBoth (S a) * ((0 : ℝ) : ℂ)‖ < ε / 16384 := by
    rw [Complex.ofReal_zero, mul_zero, norm_zero]
    exact div_pos he (by norm_num)
  filter_upwards [continuousAt_fst.eventually sk, c.eventually (gt_mem_nhds lt)] with p hp b
  exact ⟨_,hp,le_of_lt b⟩

end

/-! ## Tuning -/

section

variable [Rig] [OK] [Node.Theory]
variable {I : Type} [Fintype I] {P : ℕ} {v : I → Trip}

/-- Exact tuning. -/
lemma matched_frequently (h : Choreo P v) (f : I → ℝ) :
    ∃ᶠ p in 𝓝 (v,0), Matched p.1 p.2 ∧
      (∀ i, bare f p.2 i ≤ 0) ∧ GroupReady shell O P (allNodes p.1) := by
  intro hn
  obtain ⟨_,hu,_,hk,sub⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨r,hr,ball⟩ := nhds_basis_closedBall.mem_iff.mp hk
  let σ : I → ℝ := fun e => if 0 ≤ f e then -1 else 1
  have sn (e) : σ e ≠ 0 := by unfold σ; split <;> simp
  have sa (e) : |σ e| = 1 := by unfold σ; split <;> simp
  have sf (e) : f e * σ e ≤ 0 := by
    unfold σ
    split
    · simpa
    · rename_i ne; simpa using (not_le.mp ne).le
  obtain ⟨w, hw, group, a, b⟩ := frequently_iff.mp (h.tune (r⁻¹/r) sn) hu
  have mk (d : ℝ) (hd : r⁻¹/r < d) : ∃ m, m ≤ 0 ∧ ‖m‖ ≤ r ∧ m*d*(-r) = 1 := by
    have dpos := lt_trans (by positivity) hd
    have pos := mul_pos dpos hr
    refine ⟨-(d*r)⁻¹, by simpa using (inv_pos.mpr pos).le, ?_, ?_⟩
    · rw [norm_neg, Real.norm_of_nonneg (inv_pos.mpr pos).le]
      exact inv_le_of_inv_le₀ hr ((div_lt_iff₀ hr).mp hd).le
    · rw [neg_mul, neg_mul_neg, mul_assoc, inv_mul_cancel₀ pos.ne']
  choose m am bm em using fun e => mk _ (a e)
  choose n an bn en using fun e => mk _ (b e)
  let k : Knobs I := (-r, m, fun e => σ e * n e)
  have small : k ∈ closedBall 0 r := by
    simp only [k, mem_closedBall, dist_zero_right, Prod.norm_def, norm_neg,
      max_le_iff, pi_norm_le_iff_of_nonneg hr.le, norm_mul]
    exact ⟨(Real.norm_of_nonneg hr.le).le, bm, fun e => by rw [Real.norm_eq_abs, sa, one_mul]; exact bn e⟩
  have match' : Matched w k :=
    ⟨em, fun e => by simp only [k, mul_comm (σ e) (n e), mul_assoc (n e) (σ e)]; exact en e⟩
  have rn : -r ≤ 0 := neg_nonpos.mpr hr.le
  have sign (i) : bare f k i ≤ 0 := by
    rcases i with ⟨e, _|_|_⟩
    · exact rn
    · change f e * _ * _ ≤ _
      rw [mul_mul_mul_comm]
      exact mul_nonpos_of_nonpos_of_nonneg (sf e)
        (mul_nonneg_of_nonpos_of_nonpos (am e) (an e))
    · exact rn
  exact sub (a := (w,k)) ⟨hw, ball small⟩ ⟨match',sign,group⟩

/-- Before choosing the outer radius. -/
structure SetUp (P : ℕ) (a : I → Node) (g : I → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ 1
  ready : GroupReady shell O P a
  sign (i : I) : g i ≤ 0
  mild (i : I) : ∀ᶠ b in 𝓝 (a i), Mild ε b (g i)
  robust : Robust P a g ε

lemma charted_relay {f : I → ℝ} (hP : 0 < P) (chart : Charted P v f) :
    ∃ (a : JackID I → Node), ∃ g ε, SetUp P a g ε := by
  obtain ⟨w,h,g⟩ := (chart.slate.split.and_eventually (chart.near hP)).exists
  obtain ⟨ε,he,hle,rob⟩ := robust_near hP h g
  have calm (i : JackID I) :
      ∀ᶠ p in 𝓝 (w,0), ∀ᶠ b in 𝓝 (allNodes p.1 i), Mild ε b (bare f p.2 i) := by
    have m := eventually_eventually_nhds.mpr
      (mild_near (h.lineup.ready i).toAdmitted he)
    have t : Tendsto (fun k => bare f k i) (𝓝 0) (𝓝 0) := by
      simpa only [bare_origin] using (continuous_pi_iff.mp (continuous_bare f) i).tendsto 0
    have ta := ((ct_nodes i).comp continuous_fst).tendsto (w, (0 : Knobs I))
    filter_upwards [(ta.prodMk_nhds (t.comp (continuous_snd.tendsto (w,0)))).eventually m] with p hp
    exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hp
  obtain ⟨_, ⟨m,s,r⟩, safe, mild⟩ :=
    ((matched_frequently h f).and_eventually (rob.and (eventually_all.mpr calm))).exists
  exact ⟨_,_,ε,he,hle,r,s,mild,safe m⟩

end

section

/-! ## Reindexing, and finishing the diagonal design -/

variable [Rig]
variable {I : Type} [Fintype I] {P : ℕ}
variable {a : I → Node} {g : I → ℝ} {ε : ℝ}

lemma SetUp.reindex (h : SetUp P a g ε) {J : Type} [Fintype J] (e : J ≃ I) :
    SetUp P (a ∘ e) (g ∘ e) ε := by
  refine ⟨h.pos, h.le,
    ⟨fun _ => h.ready.ready _, fun _ _ => h.ready.later _ _,
      fun ne => h.ready.quiet (e.injective.ne ne)⟩,
    fun _ => h.sign _, fun _ => h.mild _, ?_⟩
  intro w hw q hq x u ex eu
  have wn : w ∘ e.symm ∈ closedBall (1:I → ℂ) ε :=
    (dist_pi_le_iff h.pos.le).mpr fun _ => (dist_pi_le_iff h.pos.le).mp hw _
  have ec : x = advance P q a x (u ∘ e.symm) := by
    refine ex.trans ?_
    rw [advance, advance]
    congr 3
    simpa using (e.sum_comp (fun i => u (e.symm i) • post (a i)))
  have read (b : Node) : readout P q a x (u ∘ e.symm) b =
      readout P q (a ∘ e) x u b := by
    rw [readout, readout, ← e.sum_comp]
    simp
  obtain ⟨xz,uz⟩ := h.robust _ wn q hq x _ ec (fun i => by
    simpa only [read, disturbed, Function.comp_apply, Equiv.apply_symm_apply] using eu (e.symm i))
  exact ⟨xz, funext fun i => by simpa using congrFun uz (e i)⟩

variable [OK]

/-- At zero reciprocal parameter any diagonal loop works by causality. -/
lemma safe_zero (d : I → ℂ) : Safe P 0 a a d := by
  intro x u ex eu
  have x0 : x = 0 := by simpa only [advance, zero_smul] using ex
  subst x
  refine ⟨rfl, funext fun i => ?_⟩
  by_contra ne
  obtain ⟨j, nz, least⟩ := (Set.toFinite {j | u j ≠ 0}).exists_minimalFor
    (fun j => (a j).time) _ ⟨i,ne⟩
  apply nz
  rw [eu, readout, map_zero, zero_add, Finset.sum_eq_zero, mul_zero]
  intro k _
  by_cases z : u k = 0
  · rw [z, mul_zero]
  · have le : (a j).time ≤ (a k).time :=
      le_of_not_gt (fun lt => lt.not_ge (least z lt.le))
    rw [pass_zero, direct_zero le, Complex.ofReal_zero, zero_mul]

variable [Node.Theory]

lemma persist
    {X : Type} [TopologicalSpace X] {z : X} {b : X → I → Node}
    {w : X → I → ℂ} {q : X → ℂ} {H : X → ℝ}
    (hP : 0 < P) (hd : Disk P (q z)) (r : GroupReady shell O P (b z))
    (s : Safe P (q z) (b z) (b z) (disturbed g (H z) (w z)))
    (cb : Continuous b) (cq : Continuous q) (cH : Continuous H) (cw : Continuous w) :
    ∀ᶠ v in 𝓝 z, Safe P (q v) (b v) (b v) (disturbed g (H v) (w v)) := by
  have adm (i) := (r.ready i).toAdmitted
  have c (i) := (continuous_pi_iff.mp cb i).continuousAt (x := z)
  refine safe_near s hP hd adm adm r.later ?_ cq.continuousAt c c ?_
  · intro i j
    rcases eq_or_ne i j with rfl|ne
    · exact Or.inr fun _ => rfl
    · exact Or.inl (r.quiet ne)
  · exact fun i => (continuous_pi_iff.mp cw i).mul
      (Complex.continuous_ofReal.comp (cH.mul continuous_const))

lemma SetUp.normal (h : SetUp P a g ε) (hP : 0 < P) :
    ∀ᶠ b in 𝓝 a, Robust P b g ε := by
  have ev : ∀ᶠ b in 𝓝 a, ∀ z ∈ closedBall 1 ε ×ˢ {q | Disk P q},
      Safe P z.2 b b (disturbed g 1 z.1) := by
    apply ((isCompact_closedBall ..).prod (compact_disk P)).eventually_forall_of_forall_eventually
    rintro ⟨w,q⟩ ⟨hw,hq⟩
    exact persist hP hq h.ready (h.robust w hw q hq)
      continuous_fst continuous_snd.snd continuous_const continuous_snd.fst
  exact ev.mono fun _ s w hw q hq => s (w,q) ⟨hw,hq⟩

lemma SetUp.outer (h : SetUp P a g ε) (hP : 0 < P) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ᶠ b in 𝓝 a, ∀ q : ℂ, ‖q‖ ≤ r⁻¹ →
      ∀ H ∈ Icc (0:ℝ) 1, ∀ w ∈ closedBall 1 ε, Safe P q b b (disturbed g H w) := by
  have h0 : Disk P 0 := norm_zero.trans_le (growth_pos ..).le
  have ev : ∀ᶠ p in 𝓝 (a,0), ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closedBall 1 ε,
      Safe P p.2 p.1 p.1 (disturbed g z.1 z.2) := by
    apply (isCompact_Icc.prod (isCompact_closedBall ..)).eventually_forall_of_forall_eventually
    intro z _
    exact persist hP h0 h.ready (safe_zero _)
      continuous_fst.fst continuous_fst.snd continuous_snd.fst continuous_snd.snd
  obtain ⟨_,hu,_,hv,e⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨d,dp,sub⟩ := nhds_basis_closedBall.mem_iff.mp hv
  refine ⟨max 1 d⁻¹, le_max_left .., mem_of_superset hu fun b hb q hq H hH w hw => ?_⟩
  have qd : q ∈ closedBall 0 d := mem_closedBall_zero_iff.mpr
    (hq.trans (inv_le_of_inv_le₀ dp (le_max_right ..)))
  exact e (a := (b,q)) ⟨hb, sub qd⟩ (H,w) ⟨hH,hw⟩

/-- Successful diagonal design. No contact issues between devices
including through echoes; the scalar stability property with self
feedback covered by a complex error margin; allows varying strength
for small reciprocal twist parameter (outer test). -/
structure Built (P : ℕ) (a : I → Node) (g : I → ℝ) (r ε : ℝ) : Prop where
  pos : 0 < P
  ready : GroupReady shell O P a
  sign (i : I) : g i ≤ 0
  radius : 1 ≤ r
  margin : 0 < ε
  le : ε ≤ 1
  mild (i : I) : Mild ε (a i) (g i)
  safe {q : ℂ} (hq : Disk P q) (H : ℝ) (hH : H ∈ Icc (0:ℝ) 1)
    (test : H = 1 ∨ ‖q‖ ≤ r⁻¹)
    (w : I → ℂ) (hw : ∀ i, ‖w i - 1‖ ≤ ε) :
    Safe P q a a (disturbed g H w)

lemma SetUp.finish (h : SetUp P a g ε) (hP : 0 < P) :
    ∃ r, ∀ᶠ b in 𝓝 a, Built P b g r ε := by
  obtain ⟨r,hr,small⟩ := h.outer hP
  refine ⟨r, ?_⟩
  filter_upwards [OK.dance.group_nhds h.ready, h.normal hP, small,
    eventually_all.mpr fun i => ((continuous_apply i).tendsto a).eventually (h.mild i)]
    with b ready n s m
  refine ⟨hP,ready,h.sign,hr,h.pos,h.le,m,?_⟩
  intro q hq H hH test w hw
  have d : w ∈ closedBall 1 ε :=
    (dist_pi_le_iff h.pos.le).mpr fun i => (dist_eq_norm _ _).trans_le (hw i)
  rcases test with rfl|lt
  · exact n w d q hq
  · exact s q lt H hH w d

/-- The controller can be designed successfully; even with
arbitrarily long periods, and open room in the node positions. -/
theorem design :
    ∃ᶠ P in atTop, ∃ (n : ℕ) (a : Fin n → Node), ∃ g r ε,
      ∀ᶠ b in 𝓝 a, Built P b g r ε := by
  refine (design_ideal.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro P ⟨⟨E, _, _, _, chart⟩, hp⟩
  obtain ⟨_, _, _, start⟩ := charted_relay hp chart
  obtain ⟨r, fin⟩ := (start.reindex (Fintype.equivFin _).symm).finish hp
  exact ⟨_, _, _, r, _, fin⟩

end

/-! ## Preparing actual play: scalar robustness gap

It's convenient to use the total state s, i.e. initial x plus
current contributions, in the finite-dimensional equations used
for smooth play. Then x must be `carry P q s`.
-/

variable [Rig]

def tests (P : ℕ) (r : ℝ) : Set (ℂ × ℝ) :=
  {z | Disk P z.1 ∧ z.2 ∈ Icc (0:ℝ) 1} ∩ {z | z.2 = 1 ∨ ‖z.1‖ ≤ r⁻¹}

lemma tests_compact (P : ℕ) (r : ℝ) : IsCompact (tests P r) :=
  ((compact_disk P).prod isCompact_Icc).inter_right
    ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_le continuous_fst.norm continuous_const))

def carry (P : ℕ) (q : ℂ) : State →L[ℂ] State := q • act P

lemma carry_apply (P : ℕ) (q : ℂ) (s : State) : carry P q s = q • act P s := rfl

variable {I : Type} [Fintype I]

def inject (g : I → ℝ) (H : ℝ) (y : I → ℂ) (i : I) : ℂ :=
  ↑(H * g i) * y i

def level (P : ℕ) (q : ℂ) (a : I → Node)
    (s : State) (u : I → ℂ) (i : I) : ℂ :=
  readout P q a (carry P q s) u (a i)

def debt (P : ℕ) (q : ℂ) (a : I → Node) (s : State) (u : I → ℂ) :=
  s - carry P q s - ∑ i, u i • post (a i)

def Fails (P : ℕ) (a : I → Node) (g : I → ℝ) (ε τ : ℝ) (z : ℂ × ℝ)
    (y : I → ℂ) (s : State) :=
  let u := inject g z.2 y
  ‖debt P z.1 a s u‖ ≤ τ ∧
    ∀ i, ‖y i - level P z.1 a s u i‖ ≤ ε * ‖level P z.1 a s u i‖ + τ

variable {P : ℕ} {a : I → Node} {g : I → ℝ} {r ε : ℝ}

omit [Rig] in
lemma error_factor {y x : ℂ} (hp : 0 ≤ ε) (h : ‖y - x‖ ≤ ε * ‖x‖) :
    ∃ w : ℂ, ‖w - 1‖ ≤ ε ∧ y = w*x := by
  by_cases hx : x = 0
  · refine ⟨1, by simpa, ?_⟩
    simpa [hx] using h
  · refine ⟨y/x, ?_, (div_mul_cancel₀ y hx).symm⟩
    rw [div_sub_one hx, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr h

lemma Built.no_fail (h : Built P a g r ε)
    {z : ℂ × ℝ} (hz : z ∈ tests P r)
    {y : I → ℂ} {s : State} (hn : ‖(y,s)‖ = 1) :
    ¬ Fails P a g ε 0 z y s := by
  simp only [Fails, debt, add_zero, norm_le_zero_iff, sub_eq_iff_eq_add']
  rintro ⟨e,m⟩
  choose w hw ew using fun i => error_factor h.margin.le (m i)
  let u := inject g z.2 y
  have law (i) : u i = disturbed g z.2 w i * level P z.1 a s u i := by
    change ↑(z.2*g i) * y i = _
    rw [ew i, ← mul_assoc, mul_comm _ (w i)]
    rfl
  have loop : carry P z.1 s = advance P z.1 a (carry P z.1 s) u :=
    congrArg (carry P z.1) e
  obtain ⟨c0,u0⟩ := h.safe hz.1.1 _ hz.1.2 hz.2 w hw _ _ loop law
  have s0 : s = 0 := e.trans (by simp [show inject g z.2 y = 0 from u0, c0])
  have y0 : y = 0 := by
    funext i
    rw [ew i, level, c0, show inject g z.2 y = 0 from u0]
    simp [readout]
  rw [s0, y0, Prod.mk_zero_zero, norm_zero] at hn
  exact zero_ne_one hn

lemma Built.ct_pass [OK] [Node.Theory] (h : Built P a g r ε)
    {q : ℂ} (hq : Disk P q) (i j : I) :
    ContinuousAt (fun z => pass P z (a i) (a j)) q := by
  have adm (i) := (h.ready.ready i).toAdmitted
  have c := (cd_ringBack h.pos (adm i) (adm j) (h.ready.later i j)
    (hq.wide h.pos)).continuousAt
  simpa only [pass, Function.comp_def, id_eq] using
    (continuousAt_const (y := (direct (a i) (a j) : ℂ))).fun_add
      (c.comp_of_eq (x := q) (continuousAt_id.prodMk continuousAt_const) rfl)

lemma Built.fail_near [OK] [Node.Theory]
    {X : Type} [TopologicalSpace X] {p : X}
    {z : X → ℂ × ℝ} {τ : X → ℝ} {y : X → I → ℂ} {s : X → State}
    (h : Built P a g r ε) (hd : Disk P (z p).1)
    (f : ¬ Fails P a g ε (τ p) (z p) (y p) (s p))
    (ct : Continuous τ) (cz : Continuous z) (cy : Continuous y) (cs : Continuous s) :
    ∀ᶠ v in 𝓝 p, ¬ Fails P a g ε (τ v) (z v) (y v) (s v) := by
  let u := fun v => inject g (z v).2 (y v)
  have cc : Continuous (fun v => carry P (z v).1 (s v)) :=
    cz.fst.smul ((act P).continuous.comp cs)
  have yi := continuous_pi_iff.mp cy
  have cu (i) : Continuous (fun v => u v i) :=
    (Complex.continuous_ofReal.comp (cz.snd.mul continuous_const)).mul (yi i)
  simp only [Fails, not_and_or, not_le, not_forall] at f ⊢
  rcases f with f|⟨i,f⟩
  · have c : Continuous (fun v => debt P (z v).1 a (s v) (u v)) :=
      (cs.sub cc).sub (continuous_finsetSum _ fun i _ => (cu i).smul continuous_const)
    exact ((ct.continuousAt (x := p)).eventually_lt c.norm.continuousAt f).mono fun _ => Or.inl
  · have c : ContinuousAt (fun v => level P (z v).1 a (s v) (u v) i) p := by
      unfold level readout
      refine (((hear (a i)).continuous.comp cc).continuousAt).fun_add ?_
      exact tendsto_finsetSum _ fun j _ =>
        ((h.ct_pass hd j i).tendsto.comp (cz.fst.tendsto p)).mul ((cu j).tendsto p)
    exact ((((continuousAt_const (y := ε)).fun_mul c.norm).fun_add
      ct.continuousAt).eventually_lt (((yi i).continuousAt).fun_sub c).norm f).mono
      fun _ hp => Or.inr ⟨i,hp⟩

def Margin (P : ℕ) (a : I → Node) (g : I → ℝ) (r ε τ : ℝ) : Prop :=
  ∀ z ∈ tests P r, ∀ y s, ‖(y,s)‖ = 1 → ¬ Fails P a g ε τ z y s

theorem Built.gap [OK] [Node.Theory] (h : Built P a g r ε) :
    ∃ τ, 0 < τ ∧ Margin P a g r ε τ := by
  have ev : ∀ᶠ τ in 𝓝 0, ∀ w ∈ tests P r ×ˢ sphere (0 : (I → ℂ) × State) 1,
      ¬ Fails P a g ε τ w.1 w.2.1 w.2.2 := by
    apply ((tests_compact P r).prod (isCompact_sphere ..)).eventually_forall_of_forall_eventually
    rintro ⟨z,y,s⟩ ⟨hz,hys⟩
    exact h.fail_near hz.1.1 (h.no_fail hz (mem_sphere_zero_iff_norm.mp hys))
      continuous_fst continuous_snd.fst continuous_snd.snd.fst continuous_snd.snd.snd
  obtain ⟨τ,hτ,n⟩ := ((show ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨τ,hτ,fun z hz y s hn => n (z,y,s) ⟨hz,mem_sphere_zero_iff_norm.mpr hn⟩⟩

/-! ## Smooth loop coefficients (as germs) -/

abbrev Machine (I : Type) := Loop.Board I (Fin d)

def unit (j : Fin d) : State := Pi.single j 1

def memMat (P : ℕ) (q : ℂ) (i j : Fin d) : ℂ :=
  (unit j - carry P q (unit j)) i

/-- Coefficient from state to port. -/
def takeIn (P : ℕ) (q : ℂ) (b : Node) (j : Fin d) (l : Desk) : ℂ :=
  look (R.C (b.spot shell.i l)) (carry P q (unit j))

/-- Coefficient from port to state. -/
def giveOut (b : Node) (j : Fin d) (l : Desk) : ℂ :=
  R.S (b.spot shell.i l) j

open Classical in
/-- Kernel from port to port, besides current-period self-interaction. -/
def between (P : ℕ) (q : ℂ) (a : I → Node) (i k : I) : Loop.Cross :=
  fun p =>
    let tx := (a k).spot shell.i p.2
    let rx := (a i).spot shell.i p.1
    (if i = k then 0 else (K tx rx : ℂ)) + tail P q (tx,rx)

/-- Agreement necessary for the actual and scalar couplings. -/
structure Fitted (P : ℕ) (q : ℂ) (a : I → Node)
    (g : I → ℝ) (ε H : ℝ) (m : Machine I) : Prop where
  active : m.active = Finset.univ
  gain (i : I) : (m.jack i).g = H * g i
  bias (i : I) : 2 * ‖(m.jack i).bias‖ ≤ ε
  cross (i k : I) : m.K i k =ᶠ[𝓝 0] between P q a i k
  take (i : I) (j : Fin d) : m.C i j =ᶠ[𝓝 0] takeIn P q (a i) j
  give (i : I) (j : Fin d) : m.E j i =ᶠ[𝓝 0] giveOut (a i) j
  mat : m.D = memMat P q

omit [Rig] in
lemma eye_congr {f g : Loop.Strip} (h : f =ᶠ[𝓝 0] g) :
    Loop.eye f = Loop.eye g :=
  mixed_congr (h.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))

omit [Rig] in
lemma both_congr {f g : Loop.Cross} (h : f =ᶠ[𝓝 0] g) :
    Loop.testBoth f = Loop.testBoth g := by
  obtain ⟨_,hu,_,hv,sub⟩ := mem_nhds_prod_iff.mp h
  exact eye_congr (mem_of_superset hu fun l hl =>
    eye_congr (mem_of_superset hv fun p hp => sub (a := (l,p)) ⟨hl,hp⟩))

lemma resolve (s : State) : ∑ j, s j • unit j = s := by
  funext i
  simp [Finset.sum_apply, unit, Pi.single_apply]

lemma expand (f : State →L[ℂ] ℂ) (s : State) :
    ∑ j, f (unit j) * s j = f s := by
  simp_rw [mul_comm (f _), ← smul_eq_mul, ← map_smul, ← map_sum, resolve]

lemma takeIn_sum (P : ℕ) (q : ℂ) (b : Node) (l : Desk) (s : State) :
    ∑ j, takeIn P q b j l * s j = look (R.C (b.spot shell.i l)) (carry P q s) :=
  expand ((look _).comp (carry P q)) s

def seen (x : State) : V d →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => look y x
    map_add' := fun y z => by simp [look_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := fun c y => by simp [look_apply, mul_assoc, Finset.mul_sum]
  }

section Fitted

variable {q : ℂ} {H : ℝ} {m : Machine I}

lemma Fitted.row (h : Fitted P q a g ε H m) (s : State) (j : Fin d) :
    m.row s j = (s - carry P q s) j := by
  rw [Loop.Board.row, h.mat]
  exact expand ((ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.id ℂ State) - carry P q)) s

variable [OK] [Node.Theory]

lemma Fitted.test_C (h : Fitted P q a g ε H m) {i : I}
    (ha : Admitted shell O (a i)) (j : Fin d) :
    Loop.eye (m.C i j) = hear (a i) (carry P q (unit j)) :=
  (eye_congr (h.take i j)).trans
    (fixed_map ha (OK.regC.smooth (admitted_port ha)) (seen (carry P q (unit j))))

lemma Fitted.test_E (h : Fitted P q a g ε H m) {i : I}
    (ha : Admitted shell O (a i)) (j : Fin d) :
    Loop.eye (m.E j i) = post (a i) j :=
  (eye_congr (h.give i j)).trans
    (fixed_map ha (OK.regS.smooth (admitted_port ha))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)))

lemma Fitted.test_K (h : Fitted P q a g ε H m)
    (ok : Built P a g r ε) (hq : Disk P q) (i k : I) :
    Loop.testBoth (m.K i k) = pass P q (a k) (a i) := by
  have ha := (ok.ready.ready k).toAdmitted
  have hb := (ok.ready.ready i).toAdmitted
  have later := OK.dance.later_origin ha hb (ok.ready.later k i)
  have ct := cd_tail (p := (port (a k) 0,port (a i) 0)) ok.pos later (hq.wide ok.pos)
  have t : ContDiffAt ℝ ∞ (tail P q) (port (a k) 0,port (a i) 0) :=
    cdComp ct (contDiffAt_const.prodMk contDiffAt_id)
  rw [both_congr (h.cross i k), pass]
  rcases eq_or_ne i k with rfl|ne
  · rw [direct_zero le_rfl, Complex.ofReal_zero, zero_add]
    unfold between
    simp only [↓reduceIte, zero_add]
    rfl
  · have quiet := OK.dance.quiet_origin ha hb (ok.ready.quiet ne.symm)
    have c := cd_kernel quiet
    unfold between
    simp only [ite_eq_right ne]
    exact (pair_add ha hb (Complex.ofRealCLM.contDiff.comp_contDiffAt _ c) t).trans
      (congrArg (· + ringBack P q (a k) (a i)) (pair_map ha hb c Complex.ofRealCLM))

lemma Fitted.signal (h : Fitted P q a g ε H m)
    (ok : Built P a g r ε) (hq : Disk P q)
    (y : I → ℂ) (s : State) (i : I) :
    m.signal y s i = level P q a s (inject g H y) i := by
  simp only [Loop.Board.signal, h.active, h.test_C (ok.ready.ready i).toAdmitted,
    h.test_K ok hq, h.gain, level, readout, inject]
  congr 1
  exact expand ((hear (a i)).comp (carry P q)) s

lemma Fitted.debt_le {τ : ℝ} (h : Fitted P q a g ε H m)
    (ok : Built P a g r ε)
    {y : I → ℂ} {s : State} (ht : 0 ≤ τ) (ap : m.Approx τ 0 y s) :
    ‖debt P q a s (inject g H y)‖ ≤ τ := by
  have cc (j : Fin d) (i : I) :
      (inject g H y i • post (a i)) j =
        Loop.eye (m.E j i) * ((m.jack i).g * y i) := by
    rw [Pi.smul_apply, smul_eq_mul, h.test_E (ok.ready.ready i).toAdmitted, h.gain, mul_comm]
    rfl
  refine (pi_norm_le_iff_of_nonneg ht).mpr fun j => ?_
  simpa only [debt, Pi.sub_apply, Finset.sum_apply, cc, h.row, h.active, Pi.zero_apply, sub_zero]
    using ap.edge j

/-- Actual devices may be played via `Loop.API`, given its regularity
and collapse hypotheses. -/
theorem Fitted.strong (h : Fitted P q a g ε H m) (ok : Built P a g r ε)
    (hz : (q,H) ∈ tests P r)
    {τ : ℝ} (ht : 0 ≤ τ) (hm : Margin P a g r ε τ) :
    m.Strong τ := by
  intro y s hy ap
  have mem (i) : i ∈ m.active := by simp [h.active]
  have yn : ‖fun i : {i // i ∈ m.active} => y i‖ = ‖y‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      norm_le_pi_norm y i) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    exact norm_le_pi_norm (fun i : {i // i ∈ m.active} => y i) ⟨i,mem i⟩
  refine hm _ hz y s (by simpa only [Prod.norm_def, Loop.Board.size, yn] using hy)
    ⟨h.debt_le ok ht ap, fun i => ?_⟩
  change ‖y i - level P q a s (inject g H y) i‖ ≤ ε * ‖level P q a s (inject g H y) i‖ + τ
  rw [← h.signal ok hz.1.1]
  exact (ap.loop i (mem i)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (h.bias i) (norm_nonneg _)) _)

end Fitted

/-! ## Smoothness of the germs -/

variable [OK] [Node.Theory] {b : Node}

lemma cd_spot (h : Admitted shell O b) :
    ∀ᶠ l in 𝓝 0, ContDiffAt ℝ ∞ (b.spot shell.i) l ∧ b.spot shell.i l ∈ O := by
  have rad0 : rad (0 : V 2) < 1 := by simp
  filter_upwards [((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (OK.dance.spot_mem h)),
    (continuous_fst.tendsto (0:Desk)).eventually h.good.axis,
    ((continuous_rad.comp continuous_snd).tendsto (0:Desk)).eventually (gt_mem_nhds rad0)]
    with l m hx hl
  exact ⟨cdComp (hx.cd_spot hl) (contDiffAt_const.prodMk contDiffAt_id), m⟩

lemma cd_giveOut (h : Admitted shell O b) (j : Fin d) :
    ∀ᶠ l in 𝓝 0, ContDiffAt ℝ ∞ (giveOut b j) l := by
  filter_upwards [cd_spot h] with l hl
  exact Complex.ofRealCLM.contDiff.comp_contDiffAt l
    (contDiffAt_pi.mp (cdComp (OK.regS.smooth hl.2) hl.1) j)

lemma cd_takeIn (h : Admitted shell O b) (P : ℕ) (q : ℂ) (j : Fin d) :
    ∀ᶠ z in 𝓝 (q,0), ContDiffAt ℝ ∞ (fun p : ℂ × Desk => takeIn P p.1 b j p.2) z := by
  filter_upwards [(continuous_snd.tendsto (q,0)).eventually (cd_spot h)] with z hz
  have c : ContDiffAt ℝ ∞ (fun p : ℂ × Desk => carry P p.1 (unit j)) z :=
    contDiffAt_fst.smul (contDiffAt_const (c := act P (unit j)))
  simpa only [takeIn, Function.comp_def] using
    cd_look.comp_contDiffAt z
      ((cdComp (OK.regC.smooth hz.2) (cdComp hz.1 contDiffAt_snd)).prodMk c)

lemma Built.cd_between (h : Built P a g r ε) {q : ℂ} (hq : Disk P q) (i k : I) :
    ∀ᶠ z in 𝓝 (q,0), ContDiffAt ℝ ∞
      (fun p : ℂ × Desk × Desk => between P p.1 a i k p.2) z := by
  let w (v : ℂ × Desk × Desk) :=
    ((a k).spot shell.i v.2.2, (a i).spot shell.i v.2.1)
  have ha := (h.ready.ready k).toAdmitted
  have hb := (h.ready.ready i).toAdmitted
  have cw : ∀ᶠ z in 𝓝 (q,0), ContDiffAt ℝ ∞ w z := by
    filter_upwards [(continuous_snd.snd.tendsto (q, (0:Desk × Desk))).eventually (cd_spot ha),
      (continuous_snd.fst.tendsto (q, (0:Desk × Desk))).eventually (cd_spot hb)] with z za zb
    exact (cdComp za.1 contDiffAt_snd.snd).prodMk (cdComp zb.1 contDiffAt_snd.fst)
  have t := cw.self_of_nhds.continuousAt
  have c : ∀ᶠ z in 𝓝 (q, (0:Desk × Desk)),
      ContDiffAt ℝ ∞ (fun p => tail P p.1 (w p)) z := by
    have l := OK.dance.later_origin ha hb (h.ready.later _ _)
    filter_upwards [cw, t.eventually (OK.dance.later_nhds l),
      (continuous_fst.norm.tendsto (q, (0:Desk × Desk))).eventually (gt_mem_nhds (hq.wide h.pos))]
      with z cz l lt
    exact cdComp (cd_tail (p := w z) h.pos l lt) (contDiffAt_fst.prodMk cz)
  rcases eq_or_ne i k with rfl|ne
  · simpa only [between, ↓reduceIte, zero_add, w] using c
  have q0 := OK.dance.quiet_origin ha hb (h.ready.quiet ne.symm)
  filter_upwards [cw, c, t.eventually (OK.dance.quiet_nhds q0)] with z cz ct qu
  simpa only [between, ite_eq_right ne, Function.comp_def, Function.uncurry_apply_pair, w] using!
    (Complex.ofRealCLM.contDiff.comp_contDiffAt z (cdComp (cd_kernel qu) cz)).add ct

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Design
