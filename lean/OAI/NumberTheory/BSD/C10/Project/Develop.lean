module
public import OAI.NumberTheory.BSD.C10.Project.Drift
public import OAI.NumberTheory.BSD.C10.Project.Film
public import OAI.NumberTheory.BSD.C10.Project.Tangent
import OAI.NumberTheory.BSD.C10.Outer.Visible
import OAI.NumberTheory.BSD.Prob.Penalty.Approx
import OAI.NumberTheory.BSD.C10.Loss.Stage
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-!
# Finite snapshots suffice to recover vertical degrees

For working beam B, it suffices to produce finite-tolerance recovery
data per cube, per probe list (`Shots`). On standard basis lists,
the finite recovery is requested with sharp templates.
-/

set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Transport OAI.NumberTheory.HeckeWeil.AR Filter Topology
open scoped Matrix Quaternion Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10.Outer

open Project QHerm

variable {e : Engine} {Ω : Sample} {X : XSystem e Ω}
  {M : Stage} [M.Tensor] [M.Full] {P : Carrier e.L M}

@[expose] public def WantSharp (O : Outer X P) (I : Idx) (E : e.External)
    (b : (P.base I E).Cut) (Q : QHerm I) : Prop :=
  ∃ (s : X.Sel) (V : X.Tpl s I E), O.embed s V = b ∧ (X.space s I).Sharp V Q

public structure HasShots (O : Outer X P) (B : P.Beam) : Prop where
  list (I J : Idx) [Nonempty I] [Nonempty J] (E : e.External)
      (Y : Matrix I J ℍ) :
    Shots (B.W I E.lim) Y (fun _ _ => True) (O.image I E) E.lim.vol
  sharp (I : Idx) [Nonempty I] (E : e.External) :
    Shots (B.W I E.lim) 1 (O.WantSharp I E) (O.image I E) E.lim.vol

variable {O : Outer X P} [O.Good] {I : Idx} [Nonempty I] {E : e.External}

theorem can {B : P.Beam} (h : O.Works B) (hs : O.HasShots B)
    (I : Idx) [Nonempty I] (A : e.L.Obj) :
    CanRecover (B.W I A) (O.Visible I A) where
  pressure := h.pressure I A
  bot := O.visible_bot I A
  top := O.visible_top I A
  inf := Visible.inf
  sup := Visible.sup
  glance := by
    intro a ha J _ _ _ Y hf ε he
    obtain ⟨_,Q,_,_,hQ⟩ := (hs.list I (.of J) (.ofLim e.ultra A) Y).glance
      (h.pressure I A) ha.vis hf he
    exact ⟨Q,hQ⟩

structure Developing (O : Outer X P) (π : P.Profile) : Prop extends O.Works π.toBeam where
  shots : O.HasShots π.toBeam
  records (I : Idx) [Nonempty I] (A : e.L.Obj) :
    Records (π.W I A) (O.Visible I A) (π.D I A)

namespace Developing

variable [e.Good] [e.N.Master] [e.Queryable] [QueryAPI] [DSL] [Decouple]
variable {π : P.Profile} (d : O.Developing π)
include d

theorem reg (s : X.Sel) (V : X.Tpl s I E) : (π.D I E.lim).reg (O.embed s V) := by
  rw [(d.records I E.lim).reg]
  refine ⟨O.visible_embed s V, fun i => ?_⟩
  change ∃ c, ∀ u, 0 ≤ u → π.F I E.lim (QCol.e i) (O.embed s V) u u ≤ c
  simp_rw [d.toWorks.F_embed]
  exact (X.space s I).capFinite (X.space s I).legal_zero V _

theorem visible (I : Idx) [Nonempty I] (A : e.L.Obj) (a) :
    O.Visible I A a ↔ π.Visible I A a := by
  let E : e.External := .ofLim e.ultra A
  constructor
  · intro ha
    refine closure_mono (s := O.image I E) ?_ (ha.vis (E := E))
    intro b hb
    obtain ⟨s,V,rfl⟩ := Set.mem_iUnion.mp hb
    exact d.reg s V
  · exact fun ha => closure_minimal (fun b hb => ((d.records I A).reg b |>.mp hb).1)
      (O.isClosed_visible I A) ha

theorem cont (I : Idx) [Nonempty I] (E : e.External)
    (p : Penalty (P.cube I E.lim).Cut) (hp : ∀ a ∈ p, π.Visible I E.lim a) :
    Continuous (fun z : QCol I × ℝ => π.W I E.lim z.1 z.2 p) := by
  refine PressureAx.continuous_closure (s := O.image I E)
    (fun (z : QCol I × ℝ) => (d.pressure I E.lim z.1).toPressureAx) ?_ p
    (fun a ha => ((d.visible I E.lim a).mpr (hp a ha)).vis)
  intro q hq
  obtain ⟨s,R,rfl⟩ := (O.exists_penalty q hq).exists
  simp_rw [d.W_embed]
  have hc : Continuous (fun z : QCol I × ℝ => ((0 : QHerm I), z)) := by fun_prop
  have hb := ((X.space s I).W_continuousOn R).comp_continuous hc
    (fun _ => (X.space s I).legal_zero)
  exact hb

theorem scale (I : Idx) [Nonempty I] (E : e.External) (x : QCol I) (t : ℝ)
    (p : Penalty (P.cube I E.lim).Cut) (hp : ∀ a ∈ p, π.Visible I E.lim a)
    {r : ℝ} (hr : 0 < r) :
    π.W I E.lim (r • x) (r ^ 2 * t) (p.scale (r ^ 2)) = r ^ 2 * π.W I E.lim x t p := by
  obtain ⟨f,hf,ht⟩ := Penalty.seq_closure (s := O.image I E) (p := p)
    (fun a ha => ((d.visible I E.lim a).mpr (hp a ha)).vis)
  have h₁ := (d.pressure I E.lim (r • x)).tendsto_push_id (r ^ 2 * t)
    (p.scale (r ^ 2)) (f := f) (by simpa using ht)
  have h₂ := ((d.pressure I E.lim x).tendsto_push_id t p ht).const_mul (r ^ 2)
  apply tendsto_nhds_unique (h₁.congr _) h₂
  intro n
  obtain ⟨s,R,hR⟩ := (O.exists_penalty _ (hf n)).exists
  rw [Penalty.scale_push, ← hR, ← Penalty.scale_push, d.W_embed, d.W_embed]
  exact (X.space s I).W_scale (X.space s I).legal_zero x hr t R

theorem sound : π.Sound where
  pressure := d.pressure
  reg I _ A a := by rw [(d.records I A).reg, d.visible]
  cap I _ A x a ha := by
    rw [(d.records I A).eval ha x, neg_neg]
    exact ((d.records I A).finite ha x).tendsto (d.pressure I A x)
  scale I _ A := d.scale I (.ofLim e.ultra A)
  cont I _ A := d.cont I (.ofLim e.ultra A)

/-- Derivative bound on any stage modeling lengths and caps of its image. -/
theorem rate_of {Ω' : Sample} (r : XStage I Ω') {G : e.External}
    (V : Formula e r.cfg G) {a} (ha : (π.D I E.lim).reg a)
    (hF : ∀ x t u, π.F I E.lim x a t u = r.F 0 x V t u)
    {Z} (hZ : 0 ≤ Z) {b : ℝ} (hb : ⟪(π.D I E.lim).d a,Z⟫ < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, r.rho (t • Z) V - r.rho 0 V < t * b := by
  obtain ⟨u,rfl⟩ := exists_sum_rankOne hZ
  have he (x) :
      ((π.D I E.lim).d a).eval x = -capSup (r.rho 0) (r.W 0 x) V := by
    rw [d.sound.eval I E.lim x ha]
    exact congrArg (fun f => -sSup (Set.range f)) (funext fun _ => hF x ..)
  simp only [inner_sum, inner_rankOne, he] at hb
  filter_upwards [r.eventually_div_lt r.legal_zero V u hb, self_mem_nhdsWithin] with t ht ht'
  rw [div_lt_iff₀' ht', zero_add] at ht
  exact ht

theorem sharp_le (s : X.Sel) (V : X.Tpl s I E) {Q}
    (h : (X.space s I).Sharp V Q) : Q ≤ (π.D I E.lim).d (O.embed s V) := by
  apply QHerm.le_iff.mpr
  intro x
  rw [d.sound.eval I E.lim x (d.reg s V)]
  exact (h.eval_le x).trans_eq (congrArg (fun f => -sSup (Set.range f))
    (funext fun _ => (d.toWorks.F_embed s x V ..).symm))

omit [Decouple] [DSL] [O.Good] in
theorem start_W {s : X.Sel} {r : XStage .unit Ω} (j : r.Emb (X.stage s))
    (x : QCol I) (t : ℝ) (p : Penalty (Formula e (r.pow I).cfg E)) :
    π.W I E.lim x t (p.push (O.start j)) = (r.pow I).W 0 x t p := by
  unfold start
  rw [← Penalty.push_push, d.W_embed]
  unfold XSystem.startTpl
  rw [← Penalty.push_push, (X.space s I).W_grow (X.space s I).legal_zero _ _ (r := 1),
    mul_one]
  · exact (j.pow I).W_tr (X.space s I).legal_zero x t p
  · exact (X.total_vol s I E).trans (mul_one _).symm

theorem film : O.Film π where
  toSound := d.sound
  W_embed := d.W_embed
  W_start := d.start_W
  vis I _ E a := O.vis_iff_visible.trans (d.visible I E.lim a)
  reg_embed s _ _ _ V := d.reg s V
  rate s _ _ _ V := d.rate_of (X.space s _) V (d.reg s V) (fun x => d.toWorks.F_embed s x V)
  rate_start := by
    intro I _ E s r j V
    exact d.rate_of (r.pow I) V (a := O.start j V) (E := E) (d.reg s _)
      (fun x => capCost_transport _ (O.len_start j) (d.start_W j x) V)
  approx s₀ I _ E a ha ε hε := by
    have hr := d.records I E.lim
    have hc := can d.toWorks d.shots I E.lim
    obtain ⟨hv,hf⟩ := (hr.reg a).mp ha
    obtain ⟨δ,⟨hp,hδ⟩,hne⟩ := hr.exists_small hc ha hε
    obtain ⟨_,Q,⟨s,V,rfl,hV⟩,hnear,hQ⟩ := (d.shots.sharp I E).glance
      (d.pressure I E.lim) (hv.vis (E := E)) (by simpa using hf) hp
    obtain ⟨j,h₁,h₂⟩ := exists_ge_ge s₀ s
    refine ⟨j,h₁,_,Q,X.sharp_lift h₂ hV,?_⟩
    rw [O.embed_lift]
    exact ⟨hnear.trans_lt hδ, hne Q hQ, hne _ (hr.glance_of_le hc hQ
      (d.reg s V) hnear (d.sharp_le s V hV))⟩

end Developing

public theorem Works.develop
    [e.Good] [e.N.Master] [e.Queryable] [QueryAPI] [DSL] [Decouple]
    {B : P.Beam} (h : O.Works B) (hs : O.HasShots B) :
    ∃ D, O.Film ⟨B, D⟩ := by
  choose D hD using fun (I : Idx) [Nonempty I] (A : e.L.Obj) =>
    (can h hs I A).exists_records
  exact ⟨D, Developing.film ⟨h,hs,hD⟩⟩

end OAI.NumberTheory.BSD.C10.Outer
