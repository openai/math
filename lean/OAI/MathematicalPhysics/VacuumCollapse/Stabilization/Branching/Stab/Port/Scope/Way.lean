module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Clock
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Receipts
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Getting out

Geometric propagation criterion for port testers.

The obstruction potentially singular at an incoming ray is passed
without trouble if transverse, away from its endpoint. We state an
open query predicate; this gives uniformity in nearby receivers.
The reduction cuts the path at a sheet crossing if necessary,
and propagates from:
*just before*, if the crossing is red (red launch hypothesis);
*just after*, otherwise (support).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.EAlg SmoothBranching.EAlg SmoothBranching.Bichar
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Cal.Env} {n : ℕ} (b : Scope e n)

/-- Test covector is transverse even if we are on the incoming ray,
and off the endpoint. `R` flags whether we have this incoming receiver. -/
def Skew (R : Prop) (z : Sky) (x q : V 4) : Prop :=
  R → ∀ t ≤ z.t, b.vertex z t = x →
    t < z.t ∧ q ⬝ᵥ deriv (b.vertex z) t ≠ 0

def Miss (R : Prop) (z : Sky) (x : V 4) : Prop :=
  R → ∀ t ≤ z.t, b.vertex z t ≠ x

def Exit (R : Prop) (z y : Sky) : Prop :=
  ∃ T, y.t < T ∧ y.ThroughTo b.g room T ∧ b.vertex y T ∈ b.exterior ∧
    (R → z.t ∈ Icc y.t T → b.vertex y z.t ≠ z.1)

def Null (x q : V 4) : Prop := bil (b.g x)⁻¹ q q = 0

def Facing (x q : V 4) : Prop := b.Null x q ∧ ((b.g x)⁻¹ *ᵥ q) 0 ≤ 0

def Ticket (R : Prop) (z : Sky) (x q : V 4) : Prop :=
  b.Facing x q → b.Exit R z (x, sp q)

structure Free (R : Prop) (z : Sky) (x q : V 4) : Prop where
  warm : x ∈ b.warm
  recv : R → z ∈ b.recv
  ne : q ≠ 0
  miss : b.Miss R z x
  plus : b.Ticket R z x q
  minus : b.Ticket R z x (-q)

variable {b} {R : Prop} {x q : V 4} {z y : Sky} {T t : ℝ}

/-- The orientation chosen by the sky Hamiltonian. -/
lemma facing_or (h : b.Null x q) : b.Facing x q ∨ b.Facing x (-q) := by
  refine (le_total (((b.g x)⁻¹ *ᵥ q) 0) 0).imp (fun le => ⟨h, le⟩) fun le => ⟨?_, ?_⟩
  · simpa [Null, bil, Matrix.mulVec_neg] using h
  · simpa [Matrix.mulVec_neg]

variable [Cal.SiteCore]
namespace Hut

variable (p : b.Hut)
include p

lemma oriented (hx : x ∈ b.warm) (hn : b.Facing x q) :
    (Sky.cov b.g (x, sp q)) = q :=
  (wav_eq ..).trans ((p.warm_reg hx).sliced.minCov_sp_of_null hn.1 hn.2)

lemma later (g : b.Escapes y) :
    ∃ T, y.t < T ∧ y.ThroughTo b.g room T ∧ b.vertex y T ∈ b.exterior := by
  obtain ⟨T, le, th, out⟩ := g
  change Sky.ThroughTo _ _ _ _ at th
  apply Filter.Eventually.exists (f := 𝓝[>] T)
  have ev := (continuousAt_const.prodMk continuousAt_id).eventually
    ((th.eventually room_open).and (th.livesTo.continuousAt.fst.eventually
      (p.exterior_open.mem_nhds out)))
  filter_upwards [self_mem_nhdsWithin, ev.filter_mono nhdsWithin_le_nhds] with _ ht h
  exact ⟨le.trans_lt ht, h⟩

lemma free (hx : x ∈ b.warm) (ne : q ≠ 0) (nt : ¬ b.Trapped x q)
    (hr : R → z ∈ b.recv ∧ ¬ b.Lit z x q) : b.Free R z x q := by
  have aux v (nv : v ≠ 0) (s : ℝ) (e : q = s • v) : b.Ticket R z x v := by
    intro f
    have nv' := (p.warm_reg hx).sliced.sp_ne_zero_of_null f.1 nv
    rw [← p.oriented hx f] at e
    obtain ⟨T, lt, th, out⟩ := p.later (y := (x,sp v)) (by
      by_contra h
      exact nt ⟨_, rfl, nv', ⟨_, e⟩, h⟩)
    exact ⟨T, lt, th, out, fun r m a => (hr r).2
      (.inr ⟨_, rfl, nv', ⟨_, e⟩, m.1, th.sub (Icc_subset_uIcc m), a⟩)⟩
  exact ⟨hx, fun r => (hr r).1, ne,
    fun r t le a => (hr r).2 (.inl ⟨_, le, a⟩),
    aux _ ne 1 (by simp), aux _ (neg_ne_zero.mpr ne) (-1) (by simp)⟩

section
open SmoothBranching.Extensions
variable {A : Type*} [TopologicalSpace A] {a : A}
variable {z y : A → Sky} {x q : A → V 4}

omit p [Cal.SiteCore] in
lemma apart_near (hx : ContinuousAt x a) (hq : ContinuousAt q a)
    (ne : x a ≠ q a) : ∀ᶠ u in 𝓝 a, x u ≠ q u :=
  ((hx.sub hq).eventually_ne (sub_ne_zero.mpr ne)).mono fun _ h => sub_ne_zero.mp h

omit p [Cal.SiteCore] in
lemma miss_near (hz : ContinuousAt z a) (hx : ContinuousAt x a)
    (rec' : R → z a ∈ b.recv) (m : b.Miss R (z a) (x a)) :
    ∀ᶠ u in 𝓝 a, b.Miss R (z u) (x u) := by
  by_cases h : R
  · have ct := (continuous_apply 0).continuousAt.comp hx
    have ev : ∀ᶠ u in 𝓝 a, x u 0 ≤ (z u).t → b.vertex (z u) (x u 0) ≠ x u := by
      rcases le_or_gt (x a 0) (z a).t with le | lt
      · have c := (recv_lives (rec' h) le).continuousAt.fst.comp (f := fun u => (z u, x u 0))
          (hz.prodMk ct)
        exact (apart_near c hx (m h _ le)).mono fun _ n _ => n
      · exact ((Sky.continuous_t.continuousAt.comp hz).eventually_lt ct lt).mono
          fun _ lt le => False.elim (lt.not_ge le)
    filter_upwards [ev] with u hu
    intro _ t le eq
    have e : t = x u 0 := congrArg (· 0) eq
    subst t
    exact hu le eq
  · exact .of_forall fun _ f => False.elim (h f)

lemma exit_near (hz : ContinuousAt z a) (hy : ContinuousAt y a)
    (m : b.Exit R (z a) (y a)) :
    ∀ᶠ u in 𝓝 a, b.Exit R (z u) (y u) := by
  have ct := Sky.continuous_t.continuousAt.comp hy
  have cz := Sky.continuous_t.continuousAt.comp hz
  obtain ⟨T, lt, thru, out, h⟩ := m
  have en : ∀ᶠ u in 𝓝 a, R → (z u).t ∈ Icc (y u).t T → b.vertex (y u) (z u).t ≠ (z u).1 := by
    by_cases e : (z a).t ∈ Icc (y a).t T
    · by_cases r : R
      · have c := (thru.sub (Icc_subset_uIcc e)).livesTo.continuousAt.fst.comp
          (f := fun u => (y u, (z u).t)) (hy.prodMk cz)
        exact (apart_near c hz.fst (h r e)).mono fun _ n _ _ => n
      · exact .of_forall fun _ f => False.elim (r f)
    simp only [mem_Icc, not_and_or, not_le] at e
    rcases e with l | l
    · exact (cz.eventually_lt ct l).mono fun _ f _ g => False.elim (f.not_ge g.1)
    · exact (continuousAt_const.eventually_lt cz l).mono fun _ f _ g => False.elim (f.not_ge g.2)
  filter_upwards [en, ct.eventually_lt continuousAt_const lt,
    (hy.prodMk continuousAt_const).eventually ((thru.eventually room_open).and
      (thru.livesTo.continuousAt.fst.eventually (p.exterior_open.mem_nhds out)))]
    with _ h l g
  exact ⟨T, l, g.1, g.2, h⟩

lemma ticket_near (hz : ContinuousAt z a) (hx : ContinuousAt x a) (hq : ContinuousAt q a)
    (warm : x a ∈ b.warm) (m : b.Ticket R (z a) (x a) (q a)) :
    ∀ᶠ u in 𝓝 a, b.Ticket R (z u) (x u) (q u) := by
  by_cases f : b.Facing (x a) (q a)
  · exact (p.exit_near hz (hx.prodMk (continuous_sp.continuousAt.comp hq)) (m f)).mono
      fun _ g _ => g
  have c := (p.inv_cd warm.2.1).continuousAt.comp hx
  rcases not_and_or.mp f with n | n
  · exact ((c.bil hq hq).eventually_ne n).mono fun _ g h => False.elim (g h.1)
  · exact (continuousAt_const.eventually_lt
      ((continuous_apply 0).continuousAt.comp (c.matrix_mulVec hq))
      (not_le.mp n)).mono fun _ g h => False.elim (g.not_ge h.2)

end
end Hut

lemma Hut.free_near (p : b.Hut) (op : IsOpen b.recv)
    {A : Type*} [TopologicalSpace A] {a : A}
    {Z : A → Sky} {X Q : A → V 4}
    (hz : ContinuousAt Z a) (hx : ContinuousAt X a) (hq : ContinuousAt Q a)
    (h : b.Free R (Z a) (X a) (Q a)) :
    ∀ᶠ u in 𝓝 a, b.Free R (Z u) (X u) (Q u) := by
  have ev : ∀ᶠ u in 𝓝 a, R → Z u ∈ b.recv := by
    by_cases r : R
    · exact (hz.eventually (op.mem_nhds (h.recv r))).mono fun _ m _ => m
    · exact .of_forall fun _ f => False.elim (r f)
  filter_upwards [hx (p.warm_open.mem_nhds h.warm), ev, hq.eventually_ne h.ne,
    Hut.miss_near hz hx h.recv h.miss,
    p.ticket_near hz hx hq h.warm h.plus, p.ticket_near hz hx hq.neg h.warm h.minus]
    with u w r n m l g
  exact ⟨w, r, n, m, l, g⟩

section
omit [Cal.SiteCore]

lemma align_cov {H} (h : Sliced H) {m n' : V 3} (hm : m ≠ 0) (hn : n' ≠ 0)
    (dot : wav H m ⬝ᵥ tang H n' = 0) :
    ∃ c : ℝ, 0 < c ∧ m = c • n' := by
  rw [wav_dot h hm] at dot
  have nc : tang H m ≠ 0 := fun e =>
    one_ne_zero (by rw [← tang_time H m, e]; rfl)
  obtain ⟨c, eq⟩ := h.collinear (tang_null h hm).le nc (tang_null h hn).le
    ((mul_eq_zero.mp dot).resolve_left (aff_neg h hm).ne)
  have : (1:ℝ) = c := by simpa using congrFun eq 0
  subst c
  rw [one_smul] at eq
  have f : wav H m = (aff H m / aff H n') • wav H n' := by
    rw [lower_tang h hm, lower_tang h hn, smul_smul,
      div_mul_cancel₀ _ (aff_neg h hn).ne, eq]
  exact ⟨_, div_pos_of_neg_of_neg (aff_neg h hm) (aff_neg h hn), by simpa [sp_smul] using congrArg sp f⟩

lemma exit_skew (recv' : R → z ∈ b.recv) (miss : b.Miss R z y.1)
    (th : y.ThroughTo b.g room T) (endpt : R → z.t ∈ Icc y.t T → b.vertex y z.t ≠ z.1)
    (ht : t ∈ Icc y.t T) :
    b.Skew R z (b.vertex y t) (b.momentum y t) := by
  intro r u hu eq
  have e : u = t := congrArg (· 0) eq
  subst u
  constructor
  · exact hu.lt_of_ne (by
      rintro rfl
      exact endpt r ht (eq.symm.trans vertex_self))
  intro dot
  have l := (th.sub (Icc_subset_uIcc ht)).livesTo
  have m := recv_lives (recv' r) hu
  rw [(vertex_deriv m).deriv, eq] at dot
  obtain ⟨c, pos, ec⟩ := align_cov l.finish.1.sliced l.finish.2 m.finish.2 dot
  have d : y.atTime b.g t = (z.atTime b.g t).dilate c := Prod.ext eq.symm ec
  apply miss r y.t (ht.1.trans hu)
  have k := recv_lives (recv' r) (ht.1.trans hu)
  refine Eq.trans ?_ (congrArg Prod.fst l.back)
  rw [d, Sky.atTime_dilate pos, m.comp k]
  rfl

end

local notation "Signals" => Hy (Sq (V 4 → Ten ℝ))

variable {u : Signals}

section
omit [Cal.SiteCore]

structure Needs (b : Scope e n) (u : Signals) (R : Prop) (z : Sky) : Prop where
  wave {x q : V 4} : x ∈ b.warm → q ≠ 0 → b.Skew R z x q →
    WaveAt b.quad (ladj b.lc) u x q
  out {x q : V 4} : x ∈ b.exterior → q ≠ 0 → PClean u x (dotDual q)
  red {y : Sky} {t : ℝ} : b.Crossing y t → b.vertex y t ∉ b.punctured → y.t < t →
    ∃ s ∈ Ico y.t t, PClean u (b.vertex y s) (dotDual (b.momentum y s))

lemma momentum_ne (l : y.LivesTo b.g t) : b.momentum y t ≠ 0 :=
  (Sky.cov_wav l.finish.1.sliced l.finish.2).ne

end

namespace Needs

variable (p : b.Hut) (h : b.Needs u R z)
include p h

/-- A point of cleanliness on the warm part of this path. -/
lemma cut (w : y.1 ∈ b.warm) (lt : y.t < T) (th : y.ThroughTo b.g room T)
    (out' : b.vertex y T ∈ b.exterior) :
    ∃ s ∈ Icc y.t T, y.ThroughTo b.g b.warm s ∧
      PClean u (b.vertex y s) (dotDual (b.momentum y s)) := by
  by_cases hx : y.1 ∈ b.closedInside
  · obtain ⟨t, hs, c⟩ := p.crossing hx th.livesTo lt.le out'
    have pre r (m : r ∈ uIcc y.t t) (l : r < t) : b.vertex y r ∈ b.warm :=
      p.warm (p.inside_heart (c.pre (c.lives.sub m) l))
    by_cases red : b.vertex y t ∉ b.punctured
    · have ne : y.t ≠ t := fun e => red (by rw [← e, vertex_self]; exact w.1)
      obtain ⟨s, m, cl⟩ := h.red c red (c.le.lt_of_ne ne)
      rw [mem_Ico] at m
      refine ⟨s, ⟨m.1, (m.2.trans hs).le⟩, ⟨c.lives.sub (mem_uIcc_of_le m.1 m.2.le), ?_⟩, cl⟩
      intro r hr
      rw [uIcc_of_le m.1] at hr
      exact pre _ (mem_uIcc_of_le hr.1 (hr.2.trans m.2.le)) (hr.2.trans_lt m.2)
    have g := c.extends p.warm_open fun r m => by
      rcases ((uIcc_of_le c.le ▸ m : r ∈ Icc y.t t).2).eq_or_lt with rfl | l
      · exact p.warm ⟨c.before m, not_not.mp red⟩
      · exact pre _ m l
    obtain ⟨s, ⟨l, tw, ext⟩, m⟩ := (g.and (Ioo_mem_nhdsGT hs)).exists
    exact ⟨s, ⟨l.le, m.2.le⟩, tw, h.out ext (momentum_ne tw.livesTo)⟩
  · have tw : y.ThroughTo b.g b.warm y.t :=
      y.throughTo_self th.livesTo.start.1 th.livesTo.start.2 w
    exact ⟨_, left_mem_Icc.mpr lt.le, tw, h.out (by rwa [vertex_self, exterior_eq])
      (momentum_ne tw.livesTo)⟩

variable [Propagation]

lemma ray (w : y.1 ∈ b.warm) (recv' : R → z ∈ b.recv) (miss : b.Miss R z y.1)
    (ex : b.Exit R z y) : PClean u y.1 (dotDual (y.cov b.g)) := by
  obtain ⟨T, lt, th, out', ep⟩ := ex
  obtain ⟨s, m, tw, cl⟩ := h.cut p w lt th out'
  obtain ⟨f, k, g⟩ := p.dial m.1 (th.sub (Icc_subset_uIcc m))
  suffices PClean u ((b.vertex y ∘ k) (f y.t)) (dotDual ((b.momentum y ∘ k) (f y.t))) by
    simpa [g.left _]
  have le := g.mono.monotone m.1
  refine Propagation.propagate (l := ladj b.lc) ?_ isPreconnected_Icc
    (right_mem_Icc.mpr le) (left_mem_Icc.mpr le) (.inr rfl) g.traj ?_
  · simpa only [Function.comp_apply, g.left s]
  intro r hr
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc m.1 g.cont.continuousOn hr
  have tr := tw.sub (Icc_subset_uIcc ht)
  simp only [Function.comp_apply, g.left t]
  exact h.wave tr.finish (momentum_ne tr.livesTo)
    (exit_skew recv' miss th ep ⟨ht.1, ht.2.trans m.2⟩)

lemma at_free (hq : b.Free R z x q) : PClean u x (dotDual q) := by
  by_cases nul : b.Null x q
  · have go v (t : b.Ticket R z x v) (f : b.Facing x v) : PClean u x (dotDual v) := by
      rw [← p.oriented hq.warm f]
      exact h.ray p hq.warm hq.recv hq.miss (t f)
    rcases facing_or nul with g | g
    · exact go q hq.plus g
    · simpa using (go (-q) hq.minus g).reverse
  · apply Propagation.elliptic (h.wave hq.warm hq.ne
      (fun r t le eq => (hq.miss r t le eq).elim))
    change bil (b.quad x) q q ≠ 0
    have hx : x ∈ room := hq.warm.2.1
    rw [p.quad_eq hx, smul_bil]
    exact mul_ne_zero (p.weight_pos hx).ne' nul

end Needs

variable [Propagation]

lemma Hut.solve (p : b.Hut) (op : IsOpen b.recv)
    {F : Hy (Sky → Sq (V 4 → Ten ℝ))}
    (h : ∀ᶠ y in 𝓝 z, ∀ a : Hy Sky, Near (𝓝 y) a → b.Needs (F a) R y)
    (hx : x ∈ b.warm) (ne : q ≠ 0) (nt : ¬ b.Trapped x q)
    (hr : R → z ∈ b.recv ∧ ¬ b.Lit z x q) :
    ParamClean F z x (dotDual q) := by
  have f := p.free hx ne nt hr
  have f' : ∀ᶠ a in 𝓝 (z,x,dotDual q),
      b.Free R a.1 a.2.1 (dotDual.symm a.2.2) :=
    p.free_near op continuousAt_fst continuousAt_snd.fst
      (dotDual.symm.continuous.continuousAt.comp continuousAt_snd.snd) (by simpa)
  filter_upwards [f', continuousAt_fst.eventually h] with a g r
  intro y hy
  simpa using (r y hy).at_free p g

lemma Hut.single (p : b.Hut) (op : IsOpen b.recv) (h : b.Needs u R z)
    (hx : x ∈ b.warm) (ne : q ≠ 0) (nt : ¬ b.Trapped x q)
    (hr : R → z ∈ b.recv ∧ ¬ b.Lit z x q) :
    HClean u x (dotDual q) := by
  have f := p.free hx ne nt hr
  have f' : ∀ᶠ a in 𝓝 (x,dotDual q), b.Free R z a.1 (dotDual.symm a.2) :=
    p.free_near op continuousAt_const continuousAt_fst
      (dotDual.symm.continuous.continuousAt.comp continuousAt_snd) (by simpa)
  apply HClean.of_pclean
  filter_upwards [f'] with a g
  simpa using h.at_free p g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
