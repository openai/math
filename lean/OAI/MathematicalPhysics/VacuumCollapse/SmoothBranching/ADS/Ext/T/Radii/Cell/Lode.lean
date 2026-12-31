module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell.Joint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell.Symmetry
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Selection and low-weight inverses

Combine the symmetric construction and joint IFT. Avoid the locally
analytic action and scalar resonance loci by the extreme-ratio tests
and Baire, and impose two additional elementary generic conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology

/-- A locally analytic condition not identically satisfied is false
on a dense open. -/
theorem avoidable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (op : IsOpen U) (pc : IsPreconnected U)
    {P : E → Prop}
    (local_zero : ∀ x ∈ U, ∃ f : E → ℝ, AnalyticAt ℝ f x ∧
      ∀ᶠ y in 𝓝 x, P y ↔ f y = 0)
    (proper : ∃ x ∈ U, ¬ P x) :
    IsOpen {x : U | ¬ P x} ∧ Dense {x : U | ¬ P x} := by
  constructor
  · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨f,a,e⟩ := local_zero x x.property
    have n : f x ≠ 0 := fun z => hx (e.self_of_nhds.mpr z)
    have v : ∀ᶠ y in 𝓝 (x:E), ¬ P y := (e.and (a.continuousAt.eventually_ne n)).mono
      fun _ h p => h.2 (h.1.mp p)
    exact continuous_subtype_val.continuousAt.eventually v
  let G := {x : U | ¬ P x}
  have := isPreconnected_iff_preconnectedSpace.mp pc
  have start : G.Nonempty := let ⟨x,m,n⟩ := proper; ⟨⟨x,m⟩,n⟩
  rw [dense_iff_closure_eq]
  refine IsClopen.eq_univ ⟨isClosed_closure, isOpen_iff_mem_nhds.mpr ?_⟩
    (start.mono subset_closure)
  intro x hx
  obtain ⟨f,a,e⟩ := local_zero x x.property
  obtain ⟨r,p,b⟩ := Metric.eventually_nhds_iff.mp (a.eventually_analyticAt.and e)
  obtain ⟨w,gw,rw⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (Metric.ball_mem_nhds x p)).exists
  refine mem_of_superset (Metric.ball_mem_nhds x p) ?_
  intro y ry
  by_contra no
  have v : ∀ᶠ z : U in 𝓝 y, f z = 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds no,Metric.isOpen_ball.mem_nhds ry] with z n rz
    exact (b (show dist (z:E) x < r from rz)).2.mp (by_contra fun g => n (subset_closure g))
  have t : f =ᶠ[𝓝 (y:E)] 0 := by
    filter_upwards [op.isOpenMap_subtype_val.image_mem_nhds v]
    rintro _ ⟨z,h,rfl⟩; exact h
  have an : AnalyticOnNhd ℝ f (Metric.ball x.val r) := fun _ z => (b z).1
  exact gw ((b (show dist (w:E) x < r from rw)).2.mpr
    (an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball ..).isPreconnected ry t rw))

theorem everywhere {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (op : IsOpen U) (pc : IsPreconnected U) (ne : U.Nonempty)
    (f : E → ℝ) (an : ∀ x, AnalyticAt ℝ f x) (p : ∃ x, f x ≠ 0) :
    IsOpen {x : U | f x ≠ 0} ∧ Dense {x : U | f x ≠ 0} := by
  refine avoidable op pc (P := fun x => f x = 0)
    (fun x _ => ⟨f,an x,Eventually.of_forall fun _ => Iff.rfl⟩) ?_
  by_contra! n
  obtain ⟨x,xu⟩ := ne
  obtain ⟨y,g⟩ := p
  exact g (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun _ _ => an _) isPreconnected_univ (mem_univ x)
    (mem_of_superset (op.mem_nhds xu) (fun z zu => n z zu)) (mem_univ y))

theorem sheet_joined : IsPreconnected {p : Params | Sheet p} := by
  apply Convex.isPreconnected
  intro p hp q hq a b u v s
  change Sheet p at hp
  change Sheet q at hq
  refine ⟨fun i => ?_,?_,?_⟩
  · change 1 ≤ a * Q p i + b * Q q i
    linarith [mul_le_mul_of_nonneg_left (hp.large i) u,mul_le_mul_of_nonneg_left (hq.large i) v]
  · change a * p.2.1 + b * q.2.1 = _
    rw [hp.half,hq.half, ← add_mul,s,one_mul]
  · change a * center p + b * center q = _
    rw [hp.centered,hq.centered]; ring

theorem basin :
    ∃ U : Set Params, IsOpen U ∧ IsPreconnected U ∧ U.Nonempty ∧
      (∀ p ∈ U, Active p ∧ 1/12 < a p 0 * a p 1) ∧
      ∀ p, Sheet p → p ∈ U := by
  let B := {p | Active p ∧ 1/12 < a p 0 * a p 1}
  have o : IsOpen B := isOpen_iff_mem_nhds.mpr fun p h =>
    h.1.near.and (((analytic_a p 0).mul (analytic_a p 1)).continuousAt.eventually
      (eventually_gt_nhds h.2))
  let x : Params := (fun _ => 1,1/2,0)
  have s : Sheet x := ⟨fun _ => le_rfl,rfl,rfl⟩
  have sub : {p | Sheet p} ⊆ B := by
    intro p (h : Sheet p)
    obtain ⟨_,g⟩ := h.solve
    exact ⟨⟨_,g.toGround⟩, by norm_num [a,h.half]⟩
  have j := sheet_joined.subset_connectedComponentIn s sub
  exact ⟨_,o.connectedComponentIn,isPreconnected_connectedComponentIn,⟨x,j s⟩,
    fun _ h => connectedComponentIn_subset B x h,fun _ h => j h⟩

theorem resonant_mode {p} (h : Active p) (i) (k : ℝ) (kp : 0 < k)
    (r : Resonates (k^2 * Q p i) (W p (twin p) i)) :
    Mode p (twin p) i k := by
  obtain ⟨y,d,t,n⟩ := r
  have a := mul_pos (pow_pos kp 2) (h.ground.qpos i)
  have b := d.hom a.ne' t
  exact ⟨y,b,((h.ground.grows i).scale a).hom_fleeting b (d.small.mono (by decide)),n⟩

def freq (p : Params) (i) := √(Q p i / 2)

theorem Valid.fpos {p} (h : Valid p) (i) : 0 < freq p i :=
  Real.sqrt_pos.mpr (half_pos (h.qpos i))

theorem Valid.freq_sq {p} (h : Valid p) (i) : 2 * freq p i ^ 2 = Q p i := by
  rw [freq,Real.sq_sqrt (half_pos (h.qpos i)).le]
  ring

structure Chosen (p : Params) : Prop where
  active : Active p
  prod : 1/12 < a p 0 * a p 1
  ne : a p 0 ≠ a p 1
  loss (i) : Irrational (Action.loss p i / Real.pi)
  misses (i) (k : ℕ) : 1 < k → ¬Resonates ((k:ℝ)^2 * Q p i) (W p (twin p) i)

theorem select {J : Type} [Countable J] (s : J → Hand2 → ℝ)
    (pos : ∀ j i, 0 < s j i) :
    ∃ p, Chosen p ∧ ∀ j, Irrational ((freq p 0 / s j 0) / (freq p 1 / s j 1)) := by
  obtain ⟨U,o,c,n,w,r⟩ := basin
  have : BaireSpace U := o.baireSpace
  have : Nonempty U := n.to_subtype
  let good : Option ((Hand2 × {k : ℕ // 1 < k}) ⊕ ((Hand2 ⊕ J) × ℚ)) → Set U
    | none => {p | a p 0 - a p 1 ≠ 0}
    | some (.inl (i,k)) => {p | ¬Resonates ((k.val:ℝ)^2 * Q p i) (W p (twin p) i)}
    | some (.inr (.inl i,t)) => {p | Action.loss p i - t * Real.pi ≠ 0}
    | some (.inr (.inr j,t)) => {p | Q p 0 / s j 0 ^2 - (t:ℝ)^2 * (Q p 1 / s j 1 ^2) ≠ 0}
  have od (k) : IsOpen (good k) ∧ Dense (good k) := by
    match k with
    | none =>
      exact everywhere o c n (fun p => a p 0 - a p 1)
        (fun p => ((analytic_a p 0).sub (analytic_a p 1)).analyticAt)
        ⟨(0,0,0),by norm_num [a]⟩
    | some (.inl (i,k)) =>
      have kp : (1:ℝ) < k.val := by exact_mod_cast k.property
      have kh := zero_lt_one.trans kp
      obtain ⟨p,L,b,g,m⟩ := misses i kp
      exact avoidable o c (fun t u => (w t u).1.locus i _ kh)
        ⟨p,r _ b,fun hz => m (g.twin_eq ▸ resonant_mode ⟨L,g⟩ i _ kh hz)⟩
    | some (.inr (.inl i,t)) =>
      obtain ⟨p,L,b,g,m⟩ := varies i (t * Real.pi)
      refine avoidable o c (P := fun p => Action.loss p i - t * Real.pi = 0)
        (fun p u => ⟨_, (Action.analytic (w p u).1 i).sub
          (analyticAt_const (v := t*Real.pi)), Eventually.of_forall fun _ => Iff.rfl⟩)
        ⟨p,r _ b,?_⟩
      unfold Action.loss Action.field
      rw [sub_eq_zero,g.twin_eq]
      exact m
    | some (.inr (.inr j,t)) =>
      refine everywhere o c n (fun p => Q p 0 / s j 0 ^2 - (t:ℝ)^2 * (Q p 1 / s j 1 ^2))
        (fun p => (((analytic_Q p 0).div_const _).sub
          (contDiffAt_const.mul ((analytic_Q p 1).div_const _))).analyticAt)
        ⟨(fun i => if i = 0 then 1 else 0,0,0),?_⟩
      simp [Q,(pos j 0).ne']
  obtain ⟨x,h⟩ := (dense_iInter_of_isOpen (fun k => (od k).1) (fun k => (od k).2)).nonempty
  rw [mem_iInter] at h
  obtain ⟨v,b⟩ := w x x.property
  refine ⟨x, ⟨v,b,sub_ne_zero.mp (h none),?_,
    fun i k hk => h (some (.inl (i,⟨k,hk⟩)))⟩, ?_⟩
  · rintro i ⟨t,e⟩
    exact h (some (.inr (.inl i,t))) (sub_eq_zero.mpr ((div_eq_iff Real.pi_pos.ne').mp e.symm))
  · rintro j ⟨t,e⟩
    have valid := v.ground.toValid
    have r := (div_eq_iff (div_pos (valid.fpos 1) (pos j 1)).ne').mp e.symm
    apply h (some (.inr (.inr j,t)))
    rw [← valid.freq_sq, ← valid.freq_sq,
      mul_div_assoc,mul_div_assoc, ← div_pow, ← div_pow,r]
    ring

/-! ## Inverse mappings on low weights -/

def shadow (L : Data) (i : Hand2) (k : ℕ) : Line := if k = 1 then L.f i else 0

structure Solo (p : Params) (L : Data) (i : Hand2) (k : ℕ) (T : Line →ₗ[ℝ] Line) : Prop where
  dom (y) : Dom (T y)
  eqn (y) : Tame 2 y →
    ham ((k:ℝ)^2 * Q p i) (W p L i) (T y) =
      fun x => y x - money (fun t => shadow L i k t * y t) * shadow L i k x
  unit_ball (B : ℝ) : ∃ C, ∀ y : Line, Tame 2 y → Cost 2 y B → Cost 2 (T y) C

theorem Chosen.solo {p} (h : Chosen p) (i) (k : ℕ) (kp : 1 ≤ k) :
    ∃ T, Solo p (twin p) i k T := by
  have g := h.active.ground
  have k0 : 0 < (k:ℝ) := by exact_mod_cast Nat.succ_le_iff.mp kp
  let l : Lens := ⟨_,_,mul_pos (pow_pos k0 2) (g.qpos i),g.wall i,g.grows i⟩
  let s := shadow (twin p) i k
  have b : l.Probe s ∧ (s = 0 ∨ mass s = 1) := by
    rcases kp.eq_or_lt with e|e
    · have w : s = (twin p).f i := by simp [s,shadow,e.symm]
      rw [w]
      exact ⟨⟨g.dom i, by simpa [l,e.symm] using g.ham_zero i, fun _ => g.ne i⟩,.inr (g.normed i)⟩
    · rw [show s = 0 by simp [s,shadow,e.ne']]
      exact ⟨l.probe_zero (h.misses i k e),.inl rfl⟩
  let A := l.resolver s
  refine ⟨l.line ∘ₗ A.toLinearMap ∘ₗ pack 2,fun _ => l.dom _,b.1.solves b.2,fun B => ?_⟩
  refine ⟨‖l.low.comp A‖ * B,fun y t c => ?_⟩
  change Cost 2 (l.run (A (pack 2 y))) _
  rw [← l.see_low,cost_see]
  exact ((l.low.comp A).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (c.pack t.ct) (norm_nonneg _))

abbrev Input := (Hand2 → Line) × (Hand2 → ℝ)
abbrev Output := (Hand2 → Line) × (Hand2 → ℝ) × ℝ

def record (o : Output) : Data := ⟨o.1,o.2.1⟩

structure Duet (p : Params) (L : Data) (T : Input →ₗ[ℝ] Output) : Prop where
  dom (u : Input) (i) : Dom ((T u).1 i)
  eqn (u : Input) : (∀ i, Tame 2 (u.1 i)) →
    linear p L (record (T u)) (T u).2.2 = u.1
  pay (u : Input) : weight L (record (T u)) = u.2
  control (B : ℝ) : ∃ C, ∀ u : Input, (∀ i, Tame 2 (u.1 i)) →
    (∀ i, Cost 2 (u.1 i) B) → ‖u.2‖ ≤ B →
    (∀ i, Cost 2 ((T u).1 i) C) ∧ ‖(T u).2‖ ≤ C

def encode : Input →ₗ[ℝ] StateSpace where
  toFun u := (fun i => pack 2 (u.1 i),u.2,0)
  map_add' u v := Prod.ext (funext fun i => map_add (pack 2) (u.1 i) (v.1 i)) (Prod.ext rfl (add_zero 0).symm)
  map_smul' r u := Prod.ext (funext fun i => map_smul (pack 2) r (u.1 i)) (Prod.ext rfl (smul_zero r).symm)

def Atlas.readout (c : Atlas) : StateSpace →ₗ[ℝ] Output where
  toFun z := ((c.state z).f,z.2)
  map_add' u v := Prod.ext (funext fun i => map_add (c.l i).line (u.1 i) (v.1 i)) rfl
  map_smul' r u := Prod.ext (funext fun i => map_smul (c.l i).line r (u.1 i)) rfl

theorem Ground.duet {p L} (h : Ground p L) : ∃ T, Duet p L T := by
  obtain ⟨c,x,g⟩ := Atlas.chart h
  let A := Ring.inverse (fderiv ℝ (c.F p) x)
  let T := c.readout ∘ₗ A.toLinearMap ∘ₗ encode
  have j u : c.step p x (A (encode u)) = encode u := by
    rw [← c.deriv_step h.toValid g.extra]
    exact undo (g.unit h) _
  have X := g.state
  refine ⟨T,fun _ => c.dom _,fun u t => ?_,fun u => ?_,fun B => ?_⟩
  · rw [← X]
    funext i
    exact (c.see_step p x (A (encode u)) i).symm.trans (by rw [j]; exact (t i).see_pack)
  · rw [← X]
    exact (c.step_mass p x (A (encode u))).symm.trans (by rw [j]; rfl)
  · obtain ⟨K,b⟩ := Finite.exists_le (fun i => ‖(c.l i).low‖*(‖A‖*B))
    refine ⟨max K (‖A‖*B),fun u t s v => ?_⟩
    have e : ‖encode u‖ ≤ B := by
      have n := (norm_nonneg _).trans v
      rw [Prod.norm_def]
      apply max_le
      · exact (pi_norm_le_iff_of_nonneg n).mpr fun i => (s i).pack (t i).ct
      · rw [Prod.norm_def]
        exact max_le v ((norm_zero (E := ℝ)).trans_le n)
    have m := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))
    refine ⟨fun i => ?_,(norm_snd_le (A (encode u))).trans (m.trans (le_max_right ..))⟩
    change Cost 2 ((c.state (A (encode u))).f i) _
    rw [← c.see_low,cost_see]
    exact ((c.l i).low.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm _ i).trans ((norm_fst_le _).trans m)) (norm_nonneg _)).trans
        ((b i).trans (le_max_left ..)))

/-! ## Decay class calculus

For families indexed by any filtered set. Each putative bound must hold
(with some constant) for every index, and must be uniform eventually. -/

variable {I : Type}

structure Soft (l : Filter I) (k : ℤ) (y : I → Line) : Prop where
  tame (s : I) : Tame k (y s)
  fee : ∃ B, ∀ᶠ s in l, Cost k (y s) B

def Flash (l : Filter I) (y : I → Line) := ∀ k, Soft l k y

abbrev Light (l : Filter I) (a : I → ℝ) := ∃ B, ∀ᶠ s in l, |a s| ≤ B

variable {l : Filter I} {k j : ℤ} {y z : I → Line}

theorem Light.fixed (l : Filter I) (a : ℝ) : Light l (fun _ => a) :=
  ⟨|a|, Eventually.of_forall fun _ => le_rfl⟩

namespace Soft

theorem fixed (l : Filter I) {f : Line} (t : Tame k f) : Soft l k (fun _ => f) :=
  let ⟨B,b⟩ := t.bound
  ⟨fun _ => t, B, Eventually.of_forall fun _ => b⟩

theorem flat {a : I → ℝ} (w : Light l a) : Soft l 0 (fun s _ => a s) :=
  let ⟨B,b⟩ := w
  ⟨fun _ => .const _,B,b.mono fun _ h => (Cost.const _).le h⟩

theorem mono (h : Soft l k y) (e : j ≤ k) : Soft l j y :=
  let ⟨B,b⟩ := h.fee
  ⟨fun s => (h.tame s).mono e, B, b.mono fun _ r => r.mono e⟩

theorem neg (h : Soft l k y) : Soft l k (fun s t => -y s t) :=
  let ⟨B,b⟩ := h.fee
  ⟨fun s => (h.tame s).neg, B, b.mono fun _ r => r.neg⟩

theorem add (h : Soft l k y) (g : Soft l k z) :
    Soft l k (fun s t => y s t + z s t) :=
  let ⟨B,b⟩ := h.fee
  let ⟨C,c⟩ := g.fee
  ⟨fun s => (h.tame s).add (g.tame s), B+C, (b.and c).mono fun _ r => r.1.add r.2⟩

theorem sub (h : Soft l k y) (g : Soft l k z) :
    Soft l k (fun s t => y s t - z s t) := h.add g.neg

theorem mul (h : Soft l k y) (g : Soft l j z) :
    Soft l (k+j) (fun s t => y s t * z s t) :=
  let ⟨B,b⟩ := h.fee
  let ⟨C,c⟩ := g.fee
  ⟨fun s => (h.tame s).mul (g.tame s), B*C, (b.and c).mono fun _ r => r.1.mul r.2⟩

theorem cash (h : Soft l k y) (e : 2 ≤ k := by decide) :
    Light l (fun s => money (y s)) :=
  let ⟨_,b⟩ := h.fee
  ⟨_, b.mono fun s j => j.cash (h.tame s).ct e⟩

theorem pit (h : Soft l k y) (e : 3 ≤ k := by decide) :
    Soft l (-1) (fun s => Cell.pit (y s)) :=
  let ⟨_,b⟩ := h.fee
  ⟨fun s => (h.tame s).pit_tame e, _, b.mono fun s j => j.pit_cost (h.tame s).ct e⟩

theorem cumul (h : Soft l k y) (e : 2 ≤ k := by decide) :
    Soft l 0 (fun s => Cell.cumul (y s)) :=
  let ⟨_,b⟩ := h.fee
  ⟨fun s => (h.tame s).cumul_tame e, _,
    b.mono fun _ j => Cost.of_bounded fun x => j.cumul_le x e⟩

theorem deriv (h : Soft l k y) (g : Soft l k z)
    (d : ∀ s, Bend (y s) (z s)) (e : 0 ≤ k) :
    Soft l k (fun s => _root_.deriv (y s)) :=
  let ⟨_,b⟩ := h.fee
  let ⟨_,c⟩ := g.fee
  ⟨fun s => (d s).tame_d (h.tame s) (g.tame s) e, _,
    (b.and c).mono fun s j => (d s).cost_d e j.1 j.2⟩

end Soft

theorem Grows.flash {V : Line} (h : Grows V) (f : Flash l z)
    (b : Soft l 0 y) (d : ∀ s, Sol V (y s) (z s)) : Flash l y := by
  intro k
  obtain ⟨B,r⟩ := b.fee
  obtain ⟨C,t⟩ := (f k.toNat).fee
  obtain ⟨D,g⟩ := h.advance k.toNat (max C B)
  exact ⟨fun s => h.fleeting (d s) (fun j => (f j).tame s) (b.tame s) k, D,
    (t.and r).mono fun s j =>
      (g (d s) (j.1.le (le_max_left ..)) (j.2.le (le_max_right ..))).mono (by omega)⟩

def Mesh (l : Filter I) : ℕ → ℤ → (I → Line) → Prop
  | 0, k, y => Soft l k y
  | n+1, k, y => Soft l k y ∧ (∀ s, Differentiable ℝ (y s)) ∧
      Mesh l n k (fun s => deriv (y s))

variable {n : ℕ}

namespace Mesh

theorem value (h : Mesh l n k y) : Soft l k y :=
  match n with
  | 0 => h
  | _+1 => h.1

theorem diff (h : Mesh l (n+1) k y) : ∀ s, Differentiable ℝ (y s) := h.2.1

theorem d (h : Mesh l (n+1) k y) : Mesh l n k (fun s => deriv (y s)) := h.2.2

theorem of (v : Soft l k y) (r : ∀ s x, HasDerivAt (y s) (z s x) x)
    (m : Mesh l n k z) : Mesh l (n+1) k y := by
  have e : (fun s => deriv (y s)) = z := funext fun s => funext fun x => (r s x).deriv
  exact ⟨v,fun s x => (r s x).differentiableAt, by rwa [e]⟩

theorem drop (h : Mesh l (n+1) k y) : Mesh l n k y := by
  induction n generalizing y with
  | zero => exact h.value
  | succ n ih => exact ⟨h.value,h.diff,ih h.d⟩

theorem mono (h : Mesh l n k y) (e : j ≤ k) : Mesh l n j y := by
  induction n generalizing y with
  | zero => exact h.value.mono e
  | succ n ih => exact ⟨h.value.mono e,h.diff,ih h.d⟩

theorem add (h : Mesh l n k y) (g : Mesh l n k z) :
    Mesh l n k (fun s t => y s t + z s t) := by
  induction n generalizing y z with
  | zero => exact h.value.add g.value
  | succ n ih =>
    exact of (h.value.add g.value)
      (fun s x => (h.diff s x).hasDerivAt.add (g.diff s x).hasDerivAt)
      (ih h.d g.d)

theorem neg (h : Mesh l n k y) :
    Mesh l n k (fun s t => -y s t) := by
  induction n generalizing y with
  | zero => exact h.value.neg
  | succ n ih =>
    exact of h.value.neg (fun s x => (h.diff s x).hasDerivAt.neg) (ih h.d)

theorem sub (h : Mesh l n k y) (g : Mesh l n k z) :
    Mesh l n k (fun s t => y s t - z s t) := h.add g.neg

theorem mul (h : Mesh l n k y) (g : Mesh l n j z) :
    Mesh l n (k+j) (fun s t => y s t * z s t) := by
  induction n generalizing y z with
  | zero => exact h.value.mul g.value
  | succ n ih =>
    exact of (h.value.mul g.value)
      (fun s x => (h.diff s x).hasDerivAt.mul (g.diff s x).hasDerivAt)
      ((ih h.d g.drop).add (ih h.drop g.d))

theorem flat {a : I → ℝ} (w : Light l a) :
    Mesh l n 0 (fun s _ => a s) := by
  induction n generalizing a with
  | zero => exact Soft.flat w
  | succ n ih =>
    exact of (Soft.flat w) (fun _ x => hasDerivAt_const x _) (ih (Light.fixed l 0))

theorem const (a : ℝ) : Mesh l n 0 (fun _ _ => a) := flat (Light.fixed l a)

theorem arg : Mesh l n (-1) (fun _ t => t) := by
  cases n with
  | zero => exact Soft.fixed l Tame.arg
  | succ _ =>
    exact of (Soft.fixed l Tame.arg) (fun _ => hasDerivAt_id')
      ((const 1).mono (by decide))

theorem cumul (h : Mesh l n k y) (e : 2 ≤ k := by decide) :
    Mesh l n 0 (fun s => Cell.cumul (y s)) := by
  cases n with
  | zero => exact h.value.cumul e
  | succ _ =>
    exact of (h.value.cumul e) (fun s t => (h.value.tame s).cumul_d t e)
      (h.drop.mono (by omega))

theorem pit (h : Mesh l n k y) (e : 3 ≤ k := by decide) :
    Mesh l n (-1) (fun s => Cell.pit (y s)) := by
  cases n with
  | zero => exact h.value.pit e
  | succ _ =>
    exact of (h.value.pit e) (fun s t => (h.value.tame s).pit_d t e)
      ((h.drop.cumul (by omega)).mono (by decide))

end Mesh

def Swift (l : Filter I) (n) (y) := ∀ k, Mesh l n k y

namespace Swift

theorem value (h : Swift l n y) : Flash l y := fun k => (h k).value

theorem change (h : Swift l n y) (e : ∀ s t, y s t = z s t) : Swift l n z :=
  (funext fun s => funext (e s)) ▸ h

theorem add (h : Swift l n y) (g : Swift l n z) :
    Swift l n (fun s t => y s t + z s t) := fun k => (h k).add (g k)

theorem sub (h : Swift l n y) (g : Swift l n z) :
    Swift l n (fun s t => y s t - z s t) := fun k => (h k).sub (g k)

theorem left (h : Swift l n y) (g : Mesh l n k z) :
    Swift l n (fun s t => z s t * y s t) := fun j =>
  (g.mul (h (j-k))).mono (by omega)

theorem scale (h : Swift l n y) (r : ℝ) :
    Swift l n (fun s t => r*y s t) := h.left (Mesh.const r)

theorem zero : Swift l n (fun _ _ => 0) := by
  intro k
  induction n with
  | zero => exact Soft.fixed l (.zero k)
  | succ _ ih => exact Mesh.of (Soft.fixed l (.zero k)) (fun _ x => hasDerivAt_const x _) ih

theorem gain (v : Flash l y) (h : Swift l n z)
    (d : ∀ s, Bend (y s) (z s)) : Swift l (n+1) y := by
  intro k
  let r := max k 0
  have a := (v r).deriv (h.value r) d (le_max_right ..)
  have b := Mesh.of (a.mono (le_max_left ..)) (fun s => (d s).sec) (h k)
  exact ⟨v k,fun s => (d s).diff,b.drop⟩

end Swift

/-! ## Bootstraps on the equipment -/

variable {p : Params} {L : Data}

theorem mesh_potential (p : Params) (L : Data) (i : Hand2)
    (g : Swift l n (fun _ => L.f i.rev)) :
    Mesh l n (-1) (fun _ => W p L i) :=
  let d : Mesh l n 4 (fun _ x => L.f i.rev x ^ 2) := by
    simp only [sq]
    exact (g 2).mul (g 2)
  (d.pit.sub ((Mesh.const _).mul Mesh.arg)).sub ((Mesh.const _).mono (by decide))

namespace Ground

variable (h : Ground p L) (l : Filter I)
include h

theorem swift (n) (i) : Swift l n (fun _ => L.f i) := by
  induction n generalizing i with
  | zero => exact fun k => Soft.fixed l (h.fleeting i k)
  | succ n ih =>
    have c := (Mesh.const (Q p i)).mul (mesh_potential p L i (ih _))
    exact Swift.gain (ih i).value ((ih i).left c) (fun _ => h.hom i)

theorem potential (n i) : Mesh l n (-1) (fun _ => W p L i) :=
  mesh_potential _ _ _ (h.swift l n _)

theorem free_swift (n i) : Swift l n (fun _ => free p i (L.f i)) := by
  let v := h.swift l n i
  have m := v.left ((Mesh.const (Q p i)).mul (h.potential l n i))
  have b := v.left ((Mesh.const (a p i)).mul Mesh.arg).neg
  refine ((m.scale (-1/Q p i)).add b).change fun _ x => ?_
  rw [free,ham,(h.hom i).dd]
  ring

theorem shadow_swift (n i k) : Swift l n (fun _ => shadow L i k) := by
  unfold shadow; split
  · exact h.swift l n i
  · exact Swift.zero

end Ground

/-- Rewrite as forced ODE. -/
theorem as_sol {q : ℝ} (ne : q ≠ 0) {V f u : Line} (d : Dom u)
    (h : ham q V u = f) :
    Sol (fun x => q * V x) u (fun x => q * f x) := by
  rw [← h]
  refine d.bend.change fun x => ?_
  unfold ham
  field_simp
  ring

theorem swift_solo {i : Hand2} {a : ℕ} {T} (g : Ground p L) (ha : 1 ≤ a)
    (s : Solo p L i a T) (v : ∀ n, Swift l n y) (n) :
    Swift l n (fun t => T (y t)) := by
  let q := (a:ℝ)^2 * Q p i
  have pos : 0 < q :=
    mul_pos (pow_pos (by exact_mod_cast Nat.succ_le_iff.mp ha) _) (g.qpos i)
  let u := shadow L i a
  let m t := money (fun x => u x * y t x)
  have light : Light l m :=
    ((g.shadow_swift l 0 i a).value 1 |>.mul ((v 0).value 1)).cash
  let f t x := q * (y t x - m t * u x)
  have rhs n : Swift l n f :=
    ((v n).sub ((g.shadow_swift l n i a).left (Mesh.flat light))).scale _
  have d t : Sol (fun x => q * W p L i x) (T (y t)) (f t) :=
    as_sol pos.ne' (s.dom _) (s.eqn _ (((v 0).value 2).tame _))
  induction n with
  | zero =>
    obtain ⟨B,b⟩ := ((v 0).value 2).fee
    obtain ⟨C,c⟩ := s.unit_ball B
    have k : Soft l 2 (fun t => T (y t)) :=
      ⟨fun t => (s.dom _).small,C,b.mono fun t => c _ (((v 0).value 2).tame _)⟩
    exact ((g.grows i).scale pos).flash (rhs 0).value (k.mono (by decide)) d
  | succ n ih =>
    have r := ih.left ((Mesh.const q).mul (g.potential l n i))
    exact Swift.gain ih.value (r.sub (rhs n)) d

theorem duet_rhs (g : Ground p L) {u : I → Input} {Z : I → Output}
    (v : ∀ i, Swift l n (fun t => (u t).1 i))
    (s : ∀ i, Mesh l n 2 (fun t => (Z t).1 i))
    (c : ∃ B, ∀ᶠ t in l, ‖(Z t).2‖ ≤ B) (i) :
    Swift l n (fun t x => Q p i *
      ((u t).1 i x - bump L (record (Z t)) i x * L.f i x -
        (Z t).2.2 * free p i (L.f i) x)) := by
  obtain ⟨B,b⟩ := c
  have e : Light l (fun t => (record (Z t)).E i) :=
    ⟨B,b.mono fun _ h => (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans h)⟩
  have d : Light l (fun t => (Z t).2.2) :=
    ⟨B,b.mono fun _ h => (norm_snd_le _).trans h⟩
  have r : Mesh l n (-1) (fun t => bump L (record (Z t)) i) :=
    (((Mesh.const 2).mul (g.swift l n i.rev 2)).mul (s i.rev)).pit.sub
      ((Mesh.flat e).mono (by decide))
  exact (((v i).sub ((g.swift l n i).left r)).sub
    ((g.free_swift l n i).left (Mesh.flat d))).scale _

theorem swift_duet {T} (g : Ground p L) (s : Duet p L T) {u : I → Input}
    (v : ∀ n i, Swift l n (fun t => (u t).1 i))
    (b : ∃ B, ∀ᶠ t in l, ‖(u t).2‖ ≤ B) :
    (∀ n i, Swift l n (fun t => (T (u t)).1 i)) ∧
      ∃ C, ∀ᶠ t in l, ‖(T (u t)).2‖ ≤ C := by
  choose D h using fun i => ((v 0 i).value 2).fee
  obtain ⟨A,a⟩ := Finite.exists_le D
  obtain ⟨B,b⟩ := b
  obtain ⟨C,c⟩ := s.control (max A B)
  let Z t := T (u t)
  have small t i := ((v 0 i).value 2).tame t
  have t : ∀ᶠ t in l, (∀ i, Cost 2 ((Z t).1 i) C) ∧ ‖(Z t).2‖ ≤ C := by
    filter_upwards [eventually_all.mpr h,b] with t h b
    exact c _ (small t) (fun i => (h i).le ((a i).trans (le_max_left ..)))
      (b.trans (le_max_right ..))
  have fin : ∃ C, ∀ᶠ t in l, ‖(Z t).2‖ ≤ C := Exists.intro C (t.mono fun _ j => j.2)
  have b i : Soft l 2 (fun t => (Z t).1 i) :=
    ⟨fun t => (s.dom _ i).small,C,t.mono fun _ j => j.1 i⟩
  let rhs i t x := Q p i *
      ((u t).1 i x - bump L (record (Z t)) i x * L.f i x -
        (Z t).2.2 * free p i (L.f i) x)
  have d i t : Sol (fun x => Q p i * W p L i x) ((Z t).1 i) (rhs i t) := by
    refine as_sol (g.qpos i).ne' (s.dom _ i) (funext fun x => ?_)
    rw [← s.eqn _ (small t)]
    simp only [linear,record,Z]
    ring
  refine ⟨fun n i => ?_,fin⟩
  induction n generalizing i with
  | zero =>
    have w : Swift l 0 (rhs i) := duet_rhs g (v 0) b fin i
    exact ((g.grows i).scale (g.qpos i)).flash w.value ((b i).mono (by decide)) (d i)
  | succ n ih =>
    have w : Swift l n (rhs i) := duet_rhs g (v n) (fun j => ih j 2) fin i
    have p := (ih i).left ((Mesh.const (Q p i)).mul (g.potential l n i))
    exact Swift.gain (ih i).value (p.sub w) (d i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell
