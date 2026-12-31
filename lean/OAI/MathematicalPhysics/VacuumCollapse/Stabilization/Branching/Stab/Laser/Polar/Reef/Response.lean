module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Response and replay

Accuracy and source traces at both faces of a focusing expansion.
At times we are only targeting certain components (eikonal; mean;
oscillatory); in particular we allow matching up to a purely oscillatory
remainder.

We prove replay rules:

* Linearity in the linearized equations.
* Superposition with the nonlinear problem through order n, for
  corrections of order n.
* Mixing polynomial parameter families.

We also make tempered approximations to the residuals, and pass
accuracy at both faces through division to obtain estimates at
evaluation. This also prepares for extracting traces.

These are all used in order-correction games at one focus.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

/-! ## The two faces -/

inductive Face where
  | ext
  | int
  deriving DecidableEq

variable {s : Face} {d d' : ℝ} {z : V 4} {n m : ℕ} {R R' : ℝ → Res}

namespace Face

/-- Sampling path. -/
def path : Face → V 4 → ℝ → V 4
  | ext, z, _ => z
  | int, z, b => sh (b^4) z

def Site : Face → ℝ → V 4 → Prop
  | ext => punct
  | int => slab

def Rim : Face → ℝ → V 4 → Prop
  | ext => punct
  | int => fringeZone

lemma Site.mono (hz : s.Site d z) (hd : d ≤ d') : s.Site d' z := by
  cases s
  · exact punct.mono hz hd
  · exact slab.mono hz hd

lemma Rim.site (hz : s.Rim d z) : s.Site d z := by
  cases s
  · exact hz
  · exact hz.1

lemma Rim.mono (hz : s.Rim d z) (hd : d ≤ d') : s.Rim d' z := by
  cases s
  · exact punct.mono hz hd
  · exact ⟨hz.site.mono hd, hz.2.trans_le (by unfold Shop.guard; gcongr)⟩

lemma Site.dia (hz : s.Site d z) : ∀ᶠ b in 𝓝[≠] (0:ℝ), diamond d (s.path z b) := by
  cases s
  · exact .of_forall fun _ => hz.1
  · exact (slab.eventually_inner hz).filter_mono nhdsWithin_le_nhds

def size : Face → ℝ → V 4 → ℝ
  | ext => rho
  | int => fun _ => kap 1

lemma Site.size_pos (hz : s.Site d z) (b) : 0 < s.size b z := by
  cases s
  · exact hz.2.trans_le (rz_le_rho ..)
  · exact kap_one_pos _

lemma Site.smooth (hz : s.Site d z) : ContDiffAt ℝ ∞ (fun b => s.size b z) 0 := by
  cases s
  · exact (contDiffAt_rho (hz.size_pos 0)).comp (f := fun b => (b,z)) _
      (contDiffAt_id.prodMk contDiffAt_const)
  · exact contDiffAt_const

/-- Wave sampling. -/
def sample : Face → V 4 → ℝ → ℝ → Res →ₗ[ℝ] Ten ℝ
  | ext, z, θ, _ => ⟨⟨fun r => r.2 (z,θ), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | int, z, θ, b =>
      ⟨⟨fun r => b^8 • r.2 (sh (b^4) z,θ), fun _ _ => smul_add ..⟩,
        fun a r => smul_comm (b^8) a (r.2 (sh (b^4) z,θ))⟩

lemma weigh_wave (s h z θ b r) :
    (weigh h b (path s z b) θ r).2 = s.size b z ^ 2 • s.sample z θ b r := by
  cases s
  · rfl
  · let w := r.2 (sh (b^4) z,θ)
    change rho b (sh (b^4) z) ^ 2 • w = kap 1 z ^ 2 • b^8 • w
    rw [rho_inner, smul_smul]; congr 1; ring

end Face

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma trace_cd {f : ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) :
    Trace 0 f (fun _ => f 0) :=
  (Trace.const _).of_sub (Weak.comp (by simpa using Weak.id) hf)

lemma trace_smul {k l : ℝ → ℝ} {f t : ℝ → E}
    (a : Trace 0 k l) (b : Trace n f t) :
    Trace n (fun b => k b • f b) (fun L => l L • t L) := zero_add n ▸ a.smul b

lemma weak_smul {k : ℝ → ℝ} {f : ℝ → E} (a : Weak 0 k) (b : Weak n f) :
    Weak n (fun b => k b • f b) := zero_add n ▸ a.smul b

/-! ### Accuracy at one or both faces -/

structure At (d : ℝ) (s : Face) (n : ℕ) (R : ℝ → Res) : Prop where
  eik (h z) : s.Rim d z → Weak n (fun b => (R b).1 h (s.path z b))
  wave (z θ) : s.Site d z → Weak n (fun b => s.sample z θ b (R b))

def Order (d : ℝ) (n : ℕ) (R : ℝ → Res) := ∀ s, At d s n R

namespace At

lemma mono (u : At d s n R) (hd : d' ≤ d) : At d' s n R :=
  ⟨fun _ _ hz => u.eik _ _ (hz.mono hd), fun _ _ hz => u.wave _ _ (hz.mono hd)⟩

lemma down (u : At d s n R) (h : m ≤ n) : At d s m R :=
  ⟨fun _ _ hz => (u.eik _ _ hz).mono h, fun _ _ hz => (u.wave _ _ hz).mono h⟩

lemma zero : At d s n 0 :=
  ⟨fun _ _ _ => .zero, fun _ _ _ => by simp; exact .zero⟩

lemma add (u : At d s n R) (v : At d s n R') : At d s n (R+R') where
  eik h z hz := (u.eik h z hz).add (v.eik h z hz)
  wave z θ hz := by simpa using (u.wave z θ hz).add (v.wave z θ hz)

lemma scale (u : At d s n R) {k : ℝ → ℝ} (hk : Weak 0 k) :
    At d s n (fun b => k b • R b) where
  eik h z hz := weak_smul hk (u.eik h z hz)
  wave z θ hz := by simpa using weak_smul hk (u.wave z θ hz)

lemma weigh_wave (u : At d s n R) (h θ) (hz : s.Site d z) :
    Weak n (fun b => (weigh h b (s.path z b) θ (R b)).2) := by
  simp only [Face.weigh_wave]
  exact weak_smul (trace_cd (hz.smooth.pow 2)).weak (u.wave z θ hz)

lemma of_weight (u : ∀ z, s.Site d z → ∀ h θ,
    Weak n (fun b => weigh h b (s.path z b) θ (R b))) :
    At d s n R where
  eik h z hz := (u _ hz.site h 0).clm (.fst ..)
  wave z θ hz := by
    have hw : Weak n (fun b => (weigh .out b (s.path z b) θ (R b)).2) :=
      (u _ hz .out θ).clm (.snd ..)
    refine (weak_smul (trace_cd ((hz.smooth.pow 2).inv (pow_ne_zero _ (hz.size_pos _).ne'))).weak
      hw).congr' fun b => ?_
    rw [Face.weigh_wave, Pi.inv_apply, inv_smul_smul₀ (pow_ne_zero _ (hz.size_pos _).ne')]

end At

namespace Order

lemma mono (u : Order d n R) (hd : d' ≤ d) : Order d' n R := fun s => (u s).mono hd

lemma down (u : Order d n R) (h : m ≤ n) : Order d m R := fun s => (u s).down h

lemma zero : Order d n 0 := fun _ => .zero

lemma add (u : Order d n R) (v : Order d n R') : Order d n (R+R') :=
  fun s => (u s).add (v s)

lemma smul (u : Order d n R) (k : ℝ) : Order d n (k • R) :=
  fun s => (u s).scale (.const k)

lemma sum {ι : Type*} {f : ι → ℝ → Res} {a : Finset ι}
    (u : ∀ i ∈ a, Order d n (f i)) : Order d n (∑ i ∈ a, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero u

lemma of_sub (u : Order d n R) (v : Order d n (R'-R)) :
    Order d n R' := sub_add_cancel R' R ▸ v.add u

end Order

/-! ### Trace goals -/

/-- Oscillatory slack in a wave slot (at a given point). -/
structure Slack (spare : Prop) (f : ℝ → Ten ℝ) : Prop where
  continuous : Continuous f
  mean : circleMean f = 0
  vanishes : ¬spare → ∀ θ, f θ = 0

variable {P P' : Prop}

namespace Slack

variable {f g : ℝ → Ten ℝ}

lemma mono (h : Slack P f) (hp : P → P') : Slack P' f :=
  ⟨h.continuous, h.mean, fun k => h.vanishes (k ∘ hp)⟩

lemma zero : Slack P (fun _ => 0) := ⟨continuous_const, circleMean_zero, fun _ _ => rfl⟩

lemma add (h : Slack P f) (k : Slack P g) : Slack P (fun θ => f θ + g θ) :=
  ⟨h.continuous.add k.continuous,
    by rw [circleMean_add h.continuous k.continuous, h.mean, k.mean, add_zero],
    fun h' θ => by rw [h.vanishes h', k.vanishes h', add_zero]⟩

lemma smul (h : Slack P f) (a : ℝ) : Slack P (fun θ => a • f θ) :=
  ⟨h.continuous.const_smul a, by rw [circleMean_smul, h.mean, smul_zero],
    fun h' θ => by rw [h.vanishes h', smul_zero]⟩

end Slack

/-- Match a face trace, potentially leaving oscillatory errors. -/
structure Hit (d : ℝ) (s : Face) (spare : Prop) (n : ℕ) (R S : ℝ → Res) : Prop where
  eik (h z) : s.Rim d z →
    Trace n (fun b => (R b).1 h (s.path z b)) (fun L => (S L).1 h z)
  residual (z : V 4) : s.Site d z → ∃ M : ℝ → ℝ → Ten ℝ, (∀ L, Slack spare (M L)) ∧
    ∀ θ, Trace n (fun b => s.sample z θ b (R b)) (fun L => (S L).2 (z,θ) + M L θ)

/-- Full face trace. -/
abbrev Image (d : ℝ) (s : Face) (n : ℕ) (R S : ℝ → Res) := Hit d s False n R S

namespace Hit

variable {S S' : ℝ → Res}

lemma mono (u : Hit d s P n R S) (hd : d' ≤ d) : Hit d' s P n R S :=
  ⟨fun _ _ hz => u.eik _ _ (hz.mono hd), fun _ hz => u.residual _ (hz.mono hd)⟩

lemma relax (u : Hit d s P n R S) (hp : P → P') : Hit d s P' n R S :=
  ⟨u.eik, fun z hz => (u.residual z hz).imp fun _ a => ⟨fun L => (a.1 L).mono hp, a.2⟩⟩

lemma wave (u : Image d s n R S) (z θ) (hz : s.Site d z) :
    Trace n (fun b => s.sample z θ b (R b)) (fun L => (S L).2 (z,θ)) := by
  obtain ⟨M,a,b⟩ := u.residual z hz
  exact (b θ).congr' (fun _ => rfl) fun L => by rw [(a L).vanishes id, add_zero]

lemma full (eik : ∀ h z, s.Rim d z →
      Trace n (fun b => (R b).1 h (s.path z b)) (fun L => (S L).1 h z))
    (wave : ∀ z θ, s.Site d z →
      Trace n (fun b => s.sample z θ b (R b)) (fun L => (S L).2 (z,θ))) :
    Hit d s P n R S :=
  ⟨eik, fun z hz => ⟨_, fun _ => .zero, fun θ => by simpa using wave z θ hz⟩⟩

lemma through (u : At d s (n+1) R) : Hit d s P n R 0 :=
  .full (fun _ _ hz => Trace.trace_zero_iff.mpr (u.eik _ _ hz))
    (fun _ _ hz => Trace.trace_zero_iff.mpr (u.wave _ _ hz))

lemma next (u : Image d s n R 0) : At d s (n+1) R :=
  ⟨fun _ _ hz => Trace.trace_zero_iff.mp (u.eik _ _ hz),
    fun _ _ hz => Trace.trace_zero_iff.mp (u.wave _ _ hz)⟩

lemma weak (u : Hit d s P n R S) : At d s n R :=
  ⟨fun _ _ hz => (u.eik _ _ hz).weak,
    fun z θ hz => (u.residual z hz).elim fun _ k => (k.2 θ).weak⟩

lemma add (u : Hit d s P n R S) (v : Hit d s P n R' S') :
    Hit d s P n (R + R') (S + S') where
  eik h z hz := (u.eik h z hz).add (v.eik h z hz)
  residual z hz := by
    obtain ⟨M,a,b⟩ := u.residual z hz
    obtain ⟨M',a',b'⟩ := v.residual z hz
    refine ⟨_, fun L => (a L).add (a' L), fun θ => ?_⟩
    simpa [add_add_add_comm ((S _).2 _) (M _ _)] using (b θ).add (b' θ)

lemma scale (u : Hit d s P n R S) {k l : ℝ → ℝ} (h : Trace 0 k l) :
    Hit d s P n (fun b => k b • R b) (fun L => l L • S L) where
  eik i z hz := trace_smul h (u.eik i z hz)
  residual z hz := by
    obtain ⟨M,a,b⟩ := u.residual z hz
    refine ⟨_, fun L => (a L).smul (l L), fun θ => ?_⟩
    simpa [smul_add] using trace_smul h (b θ)

/-- A partial hit at zero constrains the full trace. -/
lemma eik_zero (u : Hit d s P n R 0) (v : Image d s n R S)
    (L h) (hz : s.Rim d z) : (S L).1 h z = 0 :=
  congrFun ((v.eik h z hz).unique (u.eik h z hz)) L

lemma slack (u : Hit d s P n R 0) (v : Image d s n R S)
    (L) (hz : s.Site d z) : Slack P (fun θ => (S L).2 (z,θ)) := by
  obtain ⟨M,a,b⟩ := u.residual z hz
  have e : (fun θ => (S L).2 (z,θ)) = M L := funext fun θ => by
    simpa using congrFun ((v.wave z θ hz).unique (b θ)) L
  rw [e]
  exact a L

end Hit

/-- A pair of traces. -/
abbrev Frames := Face → Res

variable {I I' : Prop} {S S' : ℝ → Frames}

/-- Goals for replay at different stages. -/
structure Aim (d : ℝ) (internal spare : Prop) (n : ℕ) (R : ℝ → Res)
    (S : ℝ → Frames) : Prop where
  outer : Hit d .ext spare n R (fun L => S L .ext)
  inner : At d .int n R
  full : internal → Image d .int n R (fun L => S L .int)

namespace Aim

lemma mono (u : Aim d I P n R S) (hd : d' ≤ d) : Aim d' I P n R S :=
  ⟨u.outer.mono hd, u.inner.mono hd, fun h => (u.full h).mono hd⟩

lemma relax (u : Aim d I P n R S) (hi : I' → I) (hp : P → P') :
    Aim d I' P' n R S :=
  ⟨u.outer.relax hp, u.inner, fun h => u.full (hi h)⟩

lemma order (u : Aim d I P n R S) : Order d n R
  | .ext => u.outer.weak
  | .int => u.inner

lemma next (u : Aim d True False n R 0) : Order d (n+1) R
  | .ext => Hit.next u.outer
  | .int => Hit.next (u.full trivial)

lemma through (u : Order d (n+1) R) : Aim d I P n R 0 :=
  ⟨Hit.through (u _), u.down (Nat.le_succ _) _, fun _ => Hit.through (u _)⟩

lemma add (u : Aim d I P n R S) (v : Aim d I P n R' S') :
    Aim d I P n (R+R') (S+S') :=
  ⟨u.outer.add v.outer, u.inner.add v.inner, fun h => (u.full h).add (v.full h)⟩

lemma scale (u : Aim d I P n R S) {k l : ℝ → ℝ} (h : Trace 0 k l) :
    Aim d I P n (fun b => k b • R b) (fun L => l L • S L) :=
  ⟨u.outer.scale h, u.inner.scale h.weak, fun hi => (u.full hi).scale h⟩

lemma of_sub (u : Aim d I P n R S) (v : Order d (n+1) (R'-R)) :
    Aim d I P n R' S := by
  simpa using (through v).add u

end Aim

/-! ## Running tapes -/

set_option synthInstance.maxSize 2048

open scoped DeckInstances

namespace Cove

variable {c : Cove}

def Soft (c : Cove) (d : ℝ) (H : Story) : Prop :=
  ∀ (s : Face) z, s.Site d z →
    ∀ᶠ b in 𝓝[≠] (0:ℝ), c.Smooth b (s.path z b) (H b)

structure Runs (c : Cove) (d : ℝ) (n : ℕ) (H : Story) : Prop where
  soft : c.Soft d H
  weak {s : Face} {z : V 4} : s.Site d z → ∀ h θ, Weak n (fun b => c.feed h b (s.path z b) θ (H b))

end Cove

namespace Pier

variable {c : Pier}

namespace Reg

variable {H : Hy Story} (g : c.Hall d)
include g

lemma soft (u : c.Reg d H) : Ev (c.c.Soft d H) := by
  filter_upwards [u.smooth g, c.a_pos] with i e ha s z hz
  filter_upwards [eventually_bOK ha, hz.dia] with b hb hz
  exact e b hb _ hz

lemma runs_zero (u : c.Reg d H) : Ev (c.c.Runs d 0 H) := by
  have v : Ev (∀ h θ, BShape d (fun b z => c.c.feed h b z θ (H b))) := by
    exact eventually_all.mpr fun h => ev_forall.mpr fun θ =>
      ((u.temper_feed g h).slice θ).shape c.a_pos
  filter_upwards [u.soft g, v] with i a v
  refine ⟨a, ?_⟩
  intro s z hz h θ
  cases s
  · exact ((v h θ).outside_trace_zero hz).weak
  · exact ((v h θ).inside_trace_zero hz).weak

lemma runs (u : c.Reg d (lower n H)) : Ev (c.c.Runs d n H) := by
  filter_upwards [u.unweight.soft g, u.runs_zero g] with i a v
  refine ⟨a, ?_⟩
  intro s z hz h θ
  refine ((Weak.mon n).smul (v.weak hz h θ)).congr ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : b ≠ 0)
  rw [lower, Cove.feed_smul, smul_inv_smul₀ (pow_ne_zero _ hb)]

end Reg

end Pier

namespace Cove

variable {c : Cove}

variable {H T U : Story}

namespace Soft

lemma zero : c.Soft d 0 := fun _ _ _ => .of_forall fun _ => .zero

lemma add (u : c.Soft d H) (v : c.Soft d T) : c.Soft d (H+T) :=
  fun _ _ hz => ((u _ _ hz).and (v _ _ hz)).mono fun _ k => k.1.add k.2

lemma scale (u : c.Soft d H) (k : ℝ → ℝ) : c.Soft d (fun b => k b • H b) :=
  fun _ _ hz => (u _ _ hz).mono fun _ a => a.smul _

end Soft

variable (g : c.Shell d)
include g

lemma Soft.tape (u : c.Soft d H) (hz : s.Site d z) (h θ) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), c.tape h b (s.path z b) θ (H b) =
      c.pureTape h b (s.path z b) + c.feed h b (s.path z b) θ (H b) := by
  filter_upwards [self_mem_nhdsWithin, hz.dia, u _ _ hz] with b hb hz u
  exact u.tape_eq g.core (g.dia hz) hb h θ

lemma Shell.pure_limit (hz : s.Site d z) (h : Half) :
    ∃ x ∈ playable, Weak 1 (fun b => c.pureTape h b (s.path z b) - x) := by
  let w : Scale := ⟨_,huge_fresh⟩
  have t : (c.fixed 1 w).Hall d := ⟨g.core.fixed ⟨one_pos,le_rfl⟩ w, g.range⟩
  cases s
  · obtain ⟨_,p⟩ := (t.clean_pure h).outer.exists
    exact p z hz
  · obtain ⟨_,p⟩ := (t.clean_pure h).inner.exists
    exact p z hz

lemma Runs.tape_weak (u : c.Runs d 1 H) (hz : s.Site d z) {h x}
    (k : Weak 1 (fun b => c.pureTape h b (s.path z b) - x)) (θ) :
    Weak 1 (fun b => c.tape h b (s.path z b) θ (H b) - x) := by
  refine (k.add (u.weak hz h θ)).congr ?_
  filter_upwards [u.soft.tape g hz h θ] with b e
  rw [e, add_sub_right_comm]

lemma Soft.tape_add (u : c.Soft d H) (v : c.Soft d T) (hz : s.Site d z) (h θ) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), c.tape h b (s.path z b) θ (H b + T b) =
      c.tape h b (s.path z b) θ (H b) + c.feed h b (s.path z b) θ (T b) := by
  filter_upwards [self_mem_nhdsWithin, hz.dia, u _ _ hz, v _ _ hz] with b hb hz u v
  simpa using u.tape_line g.core (g.dia hz) hb v h θ 1

namespace Runs

variable (u : c.Runs d 1 H)
include u

lemma limit (hz : s.Site d z) (h θ) :
    ∃ x ∈ playable, Weak 1 (fun b => c.tape h b (s.path z b) θ (H b) - x) := by
  obtain ⟨x,hx,k⟩ := g.pure_limit hz h
  exact ⟨x,hx,u.tape_weak g hz k θ⟩

variable [Reduced.ReducedAPI]

lemma linearize (v : c.Soft d T) (hz : s.Site d z) (f h θ) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), weigh h b (s.path z b) θ (c.dResidual f H T b) =
      fderiv ℝ play (c.tape h b (s.path z b) θ (H b))
        (c.feed h b (s.path z b) θ (T b)) - c.push b (s.path z b) f := by
  obtain ⟨x,hx,k⟩ := u.limit g hz h θ
  filter_upwards [self_mem_nhdsWithin, hz.dia, u.soft _ _ hz, v _ _ hz,
    k.tendsto_of_sub.eventually (playable_open.mem_nhds hx)] with b hb hz u v hp
  exact Cove.weigh_dError g.core (g.dia hz) hb u v hp f

lemma linear (v : c.Soft d T) (hz : s.Site d z) (h θ) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), weigh h b (s.path z b) θ (c.dResidual 0 H T b) =
      fderiv ℝ play (c.tape h b (s.path z b) θ (H b))
        (c.feed h b (s.path z b) θ (T b)) := by
  filter_upwards [u.linearize g v hz 0 h θ] with b e
  rw [e, show c.push b (s.path z b) 0 = 0 from Prod.ext rfl (by simp [push]), sub_zero]

lemma variation_add (v : c.Soft d T) (w : c.Soft d U) (f) (k : ℕ) :
    Order d k (c.dResidual f H (T+U) - (c.dResidual f H T + c.dResidual 0 H U)) := by
  refine fun s => .of_weight fun z hz h θ => Weak.zero.congr ?_
  filter_upwards [u.linearize g (v.add w) hz f h θ, u.linearize g v hz f h θ,
    u.linear g w hz h θ, v _ _ hz, w _ _ hz] with b e p q v w
  rw [Pi.sub_apply, Pi.add_apply, map_sub, map_add, e, p, q, Pi.add_apply,
    v.feed_add w, map_add, add_sub_right_comm, sub_self]

lemma variation_scale (v : c.Soft d T) (l : ℝ → ℝ) (k : ℕ) :
    Order d k (c.dResidual 0 H (fun b => l b • T b) -
      (fun b => l b • c.dResidual 0 H T b)) := by
  refine fun s => .of_weight fun z hz h θ => Weak.zero.congr ?_
  filter_upwards [u.linear g (v.scale l) hz h θ, u.linear g v hz h θ] with b e p
  rw [Pi.sub_apply, map_sub, map_smul, e, p, Cove.feed_smul, map_smul, sub_self]

end Runs

omit g in
section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E → F} {x : E} {y v : ℝ → E}

lemma differential_weak (hf : ContDiffAt ℝ ∞ f x)
    (hy : Weak 1 (fun b => y b - x)) (hv : Weak n v) :
    Weak n (fun b => fderiv ℝ f (y b) (v b)) :=
  hv.bilinear (Weak.of_tendsto <| (hf.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp
    hy.tendsto_of_sub) (.apply ℝ F)

lemma remainder_weak (hf : ContDiffAt ℝ ∞ f x) (hn : 1 ≤ n)
    (hy : Weak 1 (fun b => y b - x)) (hv : Weak n v) :
    Weak (n+1) (fun b => f (y b + v b) - (f (y b) + fderiv ℝ f (y b) (v b))) := by
  have k : Weak n (fun b => y b + v b - y b) := by simpa
  have hx : Weak 1 (fun b => y b + v b - x) :=
    (hy.add (hv.mono hn)).congr' fun _ => by abel
  refine ((k.comp_sub_remainder hf hx hy).sub
    (hv.bilinear (hy.comp (hf.fderiv_right (by simp))) (.apply ℝ F))).congr' fun b => ?_
  simp only [ContinuousLinearMap.apply_apply, sub_apply, add_sub_cancel_left]
  abel

end

/-! ## Linearized and nonlinear replay -/

variable [Reduced.ReducedAPI]

namespace Runs

variable (u : c.Runs d 1 H)
include u

lemma variation (v : c.Runs d n T) : Order d n (c.dResidual 0 H T) := by
  refine fun s => .of_weight fun z hz h θ => ?_
  obtain ⟨x,hx,k⟩ := u.limit g hz h θ
  exact (differential_weak (play_cd hx) k (v.weak hz h θ)).congr
    (EventuallyEq.symm (u.linear g v.soft hz h θ))

lemma remainder (hn : 1 ≤ n) (v : c.Runs d n T) :
    Order d (n+1) (c.residual (H+T) - (c.residual H + c.dResidual 0 H T)) := by
  refine fun s => .of_weight fun z hz h θ => ?_
  obtain ⟨x,hx,k⟩ := u.limit g hz h θ
  refine (remainder_weak (play_cd hx) hn k (v.weak hz h θ)).congr ?_
  filter_upwards [self_mem_nhdsWithin, u.linear g v.soft hz h θ,
    u.soft.tape_add g v.soft hz h θ] with b hb e a
  rw [Pi.sub_apply, Pi.add_apply, map_sub, map_add, e]
  unfold residual
  rw [Cove.weigh_error hb, Cove.weigh_error hb, Pi.add_apply, a]

lemma replay (hn : 1 ≤ n) (v : c.Runs d n T)
    (a : Aim d I P n (c.residual H) S)
    (w : Aim d I P n (c.dResidual 0 H T) (-S)) :
    Aim d I P n (c.residual (H+T)) 0 := by
  simpa using (a.add w).of_sub (u.remainder g hn v)

lemma replay_linear {f} (v : c.Soft d T) (k : c.Soft d U)
    (a : Aim d I P n (c.dResidual f H T) S)
    (w : Aim d I P n (c.dResidual 0 H U) (-S)) :
    Aim d I P n (c.dResidual f H (T+U)) 0 := by
  simpa using (a.add w).of_sub (u.variation_add g v k f _)

end Runs

/-- Solution of a one-step response problem. -/
structure Solves (c : Cove) (d : ℝ) (I P : Prop) (n : ℕ)
    (H T : Story) (S : ℝ → Frames) : Prop where
  soft : c.Soft d T
  aim : Aim d I P n (c.dResidual 0 H T) S

namespace Solves

variable (u : c.Runs d 1 H)
include u

lemma zero : c.Solves d I P n H 0 0 := by
  refine ⟨.zero, .through ?_⟩
  apply u.variation g
  exact ⟨.zero, fun _ _ _ => by simp [feed_zero]; exact .zero⟩

lemma add (h : c.Solves d I P n H T S) (k : c.Solves d I P n H U S') :
    c.Solves d I P n H (T+U) (S+S') :=
  ⟨h.soft.add k.soft, (h.aim.add k.aim).of_sub (u.variation_add g h.soft k.soft 0 _)⟩

lemma scale (h : c.Solves d I P n H T S)
    {k l : ℝ → ℝ} (hk : Trace 0 k l) :
    c.Solves d I P n H (fun b => k b • T b) (fun L => l L • S L) :=
  ⟨h.soft.scale _, (h.aim.scale hk).of_sub (u.variation_scale g h.soft _ _)⟩

lemma sum {ι : Type*} (a : Finset ι) {T : ι → Story} {S : ι → ℝ → Frames}
    (h : ∀ i, c.Solves d I P n H (T i) (S i)) :
    c.Solves d I P n H (∑ i ∈ a, T i) (∑ i ∈ a, S i) := by
  classical
  induction a using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero g u
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add g u ih

lemma mix (p : P1 m S) {T : Fin (m+1) → Story}
    (h : ∀ i, c.Solves d I P n H (T i) (fun _ => S i.val)) :
    c.Solves d I P n H (logmix T) S := by
  have w (i : Fin (m+1)) :
      Trace 0 (fun b => P1.pw m i (Real.log b)) (P1.pw m i) := by
    simpa using Trace.monomial 0 (P1.pw_poly (Nat.lt_succ_iff.mp i.isLt))
  convert! sum g u Finset.univ (fun i => (h i).scale g u (w i)) using 1
  · exact funext fun b => by rw [Finset.sum_apply]; rfl
  · exact funext fun L => by rw [Finset.sum_apply]; exact (pmix_eq p L).symm

end Solves

/-! ## Grid mixing -/

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {G J : Grid P}

omit g [Reduced.ReducedAPI] in
lemma Smooth.mix {b : ℝ} {x : G.Idx → State}
    (hx : ∀ i, c.Smooth b z (x i)) (p : P) (h θ) :
    c.Smooth b z (G.mix x p) ∧
    c.feed h b z θ (G.mix x p) = G.mix (fun i => c.feed h b z θ (x i)) p := by
  unfold Grid.mix
  generalize (Finset.univ : Finset G.Idx) = a
  induction a using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨.zero, feed_zero ..⟩
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨((hx i).smul _).add ih.1, ?_⟩
    rw [((hx i).smul _).feed_add ih.1, Cove.feed_smul, ih.2]

omit [Reduced.ReducedAPI] in
lemma Soft.mix {x : G.Idx → Story} (hx : ∀ i, c.Soft d (x i)) (p : P) :
    c.Soft d (G.mix x p) ∧ ∀ {s : Face} {z}, s.Site d z → ∀ h θ, ∀ᶠ b in 𝓝[≠] (0:ℝ),
      c.tape h b (s.path z b) θ (G.mix x p b) =
      G.mix (fun i => c.tape h b (s.path z b) θ (x i b)) p := by
  constructor
  · intro s z hz
    filter_upwards [eventually_all.mpr (fun i => hx i _ _ hz)] with b a
    rw [Grid.mix_apply]
    exact (Smooth.mix a p .out 0).1
  · intro s z hz h θ
    filter_upwards [self_mem_nhdsWithin, hz.dia, eventually_all.mpr (fun i => hx i _ _ hz)]
      with b hb hz a
    obtain ⟨ha,e⟩ := Smooth.mix a p h θ
    rw [Grid.mix_apply, ha.tape_eq g.core (g.dia hz) hb, e]
    simp only [fun i => (a i).tape_eq g.core (g.dia hz) hb h θ, Grid.mix_add, Grid.mix_const]

lemma mix_residual (hn : 1 ≤ n) (hnx : G.Next n J)
    {x : G.Idx → Story} {y : J.Idx → Story}
    (hx : ∀ i, c.Runs d 1 (x i)) (hy : ∀ j, c.Soft d (y j))
    (ord : ∀ j, Order d (n+1) (c.residual (y j)))
    (hshift : ∀ j, c.Runs d n (y j - G.mix x (J.node j))) (p : P) :
    Order d (n+1) (c.residual (J.mix y p)) := by
  have h0 : Order d (n+1) (J.mix (fun j => c.residual (y j)) p) :=
    Order.sum (fun j _ => (ord j).smul _)
  refine h0.of_sub fun s => .of_weight fun z hz h θ => ?_
  obtain ⟨w,hw,k⟩ := g.pure_limit hz h
  have hstep (j : J.Idx) :
      Weak n (fun b => c.tape h b (s.path z b) θ (y j b) -
        G.mix (fun i => c.tape h b (s.path z b) θ (x i b)) (J.node j)) := by
    obtain ⟨a,t⟩ := Soft.mix g (fun i => (hx i).soft) (J.node j)
    refine ((hshift j).weak hz h θ).congr ?_
    filter_upwards [a.tape_add g (hshift j).soft hz h θ, t hz h θ] with b e t
    rw [Pi.sub_apply, add_sub_cancel, t] at e
    rw [e, add_sub_cancel_left]; rfl
  refine (hnx.smooth_mix (x := fun i b => c.tape h b (s.path z b) θ (x i b))
    (y := fun j b => c.tape h b (s.path z b) θ (y j b)) hn (play_cd hw)
    ?_ ?_ p).congr ?_
  -- Limit unfolding of the tape subtraction (performance).
  · intro i
    with_reducible_and_instances exact (hx i).tape_weak g hz k θ
  · with_reducible_and_instances exact hstep
  filter_upwards [self_mem_nhdsWithin, (Soft.mix g hy p).2 hz h θ] with b hb e
  rw [Pi.sub_apply, Grid.mix_apply, map_sub, Grid.map_mix]
  simp only [residual, Cove.weigh_error hb, e]

end

end Cove

/-!
## The joint two-face estimate

We approximate normalized residual values in B to arbitrarily high
order. Errors are controlled weakly at both faces and also at evaluation
(the actual scale). For this we Taylor expand the smooth computation on
the tape about its clean part. In particular we don't need the residuals
themselves to be trigonometric.

We can then use two-face division in B, to write normalized responses of
order n as b^n times tempered profiles plus smaller errors.
-/

namespace Pier

variable {c : Pier}

lemma a_small (c : Pier) : c.a ≺[c.cost] 1 := c.ω.a_sub

lemma a_near (c : Pier) : Near (𝓝 0) c.a := near_zero_iff.mpr c.a_small.strict

lemma a_ok (c : Pier) : Ev (bOK c.a c.a) := by
  filter_upwards [c.a_pos, c.a_near.ev (gt_mem_nhds zero_lt_one)] with i ha hb
  exact ⟨ha.ne', by rw [abs_of_pos ha]; exact le_min le_rfl hb.le⟩

lemma transfer {β : Budget} {x y z : Hy ℝ} (h : x ≲[β] z) (e : Ev (x = y)) :
    y ≲[β] z :=
  (β.of_bound (Bound.rfl.congr e (.of_forall rfl))).trans h

lemma log_a (c : Pier) : Real.log c.a ≲[c.cost] 1 := by
  have h : -1/4 ≲[c.cost] 1 := .const _
  have k := h.mul (c.ω.log_slim.1.mono c.ω.slim_le)
  simp only [mul_one] at k
  refine transfer k ?_
  exact c.ω.K_pos.mono fun h => (Real.log_rpow h _).symm

omit [NormedSpace ℝ E] in
lemma near_of_small {v : Hy E} (hv : ‖v‖ ≲[c.cost] c.a) :
    Near (𝓝 0) v := by
  have h : ‖v‖ ≺[c.cost] 1 := fun e => c.a_small (e.trans hv)
  simpa [near_nhds_iff] using h.strict

lemma pow_bound (c : Pier) (h : m ≤ n) : c.a^n ≲[c.cost] c.a^m := by
  apply Budget.Bound.of_le (c.a_pos.mono fun e => (pow_pos e _).le)
  filter_upwards [c.a_pos, c.a_near.ev (gt_mem_nhds zero_lt_one)] with i ha hb
  exact pow_le_pow_of_le_one ha.le hb.le h

lemma eval_bound {w : Hy (ℝ → V 4 → E)} (h : B c.cost c.a d w)
    {z : Hy (V 4)} (hz : Ev (diamond d z)) :
    ‖w c.a z‖ ≲[c.cost] 1 := by
  refine transfer (h.eval c.a_ok hz c.log_a).val ?_
  exact c.a_pos.mono fun e => by rw [sh_base e.ne']

abbrev Reel (E : Type) := ℝ → V 4 → ℝ → E

def PathOrder (d : ℝ) (n : ℕ) (f : Reel E) : Prop :=
  ∀ (s : Face) z, s.Site d z → ∀ θ, Weak n (fun b => f b (s.path z b) θ)

/-- Orders, pathwise and at evaluation. -/
structure Level (c : Pier) (d : ℝ) (n : ℕ) (f : Hy (Reel E)) : Prop where
  paths : Ev (PathOrder d n f)
  eval {z : Hy (V 4)} : Ev (diamond d z) → ∀ θ : Hy ℝ, ‖f c.a z θ‖ ≲[c.cost] c.a^n

variable {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℝ F]
  [NormedSpace ℝ G] {f g : Hy (Reel E)}

namespace Level

omit [NormedSpace ℝ E] in
lemma congr (hf : c.Level d n f)
    (h : Ev (∀ (s : Face) z, s.Site d z → ∀ θ, ∀ᶠ b in 𝓝[≠] (0:ℝ),
      f b (s.path z b) θ = g b (s.path z b) θ))
    (k : Ev (∀ z, diamond d z → ∀ θ, f c.a z θ = g c.a z θ)) :
    c.Level d n g where
  paths := by
    filter_upwards [hf.paths, h] with i a e s z hz θ
    exact (a s z hz θ).congr (e s z hz θ)
  eval hz θ := by
    refine transfer (hf.eval hz θ) ?_
    filter_upwards [k, hz] with i e hz using congrArg norm (e _ hz _)

omit [NormedSpace ℝ E] in
lemma agree (hf : c.Level d n f)
    (h : Ev (∀ b, bOK c.a b → ∀ z, diamond d z → ∀ θ, f b z θ = g b z θ)) :
    c.Level d n g := by
  refine hf.congr ?_ ?_
  · filter_upwards [h, c.a_pos] with i h ha s z hz θ
    filter_upwards [eventually_bOK ha, hz.dia] with b hb hz using h _ hb _ hz _
  · filter_upwards [h, c.a_ok] with i h ha using h _ ha

omit [NormedSpace ℝ E] in
lemma down (hf : c.Level d n f) (h : m ≤ n) : c.Level d m f :=
  ⟨hf.paths.mono fun a s z hz θ => (a s z hz θ).mono h,
   fun hz θ => (hf.eval hz θ).trans (c.pow_bound h)⟩

omit [NormedSpace ℝ E] in
lemma add (hf : c.Level d n f) (hg : c.Level d n g) : c.Level d n (f + g) where
  paths := by
    filter_upwards [hf.paths, hg.paths] with i a b s z hz θ
    exact (a s z hz θ).add (b s z hz θ)
  eval hz θ := Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le _ _))) ((hf.eval hz θ).add (hg.eval hz θ))

lemma bil (hf : c.Level d n f) {k : Hy (Reel F)} (hk : c.Level d m k)
    (L : E →L[ℝ] F →L[ℝ] G) :
    c.Level d (n+m) (fun b z θ => L (f b z θ) (k b z θ)) where
  paths := by
    filter_upwards [hf.paths, hk.paths] with i a b s z hz θ
    exact (a s z hz θ).bilinear (b s z hz θ) L
  eval hz θ := by
    have h := ((Budget.Bound.const ‖L‖).mul (hf.eval hz θ)).mul (hk.eval hz θ)
    simp only [one_mul, ← pow_add] at h
    exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (L.le_opNorm₂ ..))) h

lemma map (hf : c.Level d n f) (L : E →L[ℝ] F) :
    c.Level d n (fun b z θ => L (f b z θ)) where
  paths := hf.paths.mono fun a s z hz θ => (a s z hz θ).clm L
  eval hz θ := by
    have h := (Budget.Bound.const ‖L‖).mul (hf.eval hz θ)
    simp only [one_mul] at h
    exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (L.le_opNorm _))) h

lemma mon (n) : c.Level d n (fun b _ _ => b^n) :=
  ⟨.of_forall fun _ _ _ _ => Weak.mon _, fun _ _ => (Budget.Bound.refl _).abs⟩

lemma tempered {r : c.Hall d} (hf : Temper r.ink f) : c.Level d 0 f where
  paths := by
    have h : Ev (∀ θ, BShape d (fun b z => f b z θ)) :=
      ev_forall.mpr fun θ => (hf.slice θ).shape c.a_pos
    filter_upwards [h] with i h s z hz θ
    cases s
    · exact ((h θ).outside_trace_zero hz).weak
    · exact ((h θ).inside_trace_zero hz).weak
  eval hz θ := by simpa using eval_bound (hf.slice θ) hz

lemma mon_tempered {r : c.Hall d} (hf : Temper r.ink f) (n : ℕ) :
    c.Level d n (fun b z θ => b^n • f b z θ) :=
  (mon n).bil (tempered hf) (ContinuousLinearMap.lsmul ℝ ℝ)

end Level

lemma divide_level [CompleteSpace E] {r : c.Hall d} (hf : Temper r.ink f)
    (h : Ev (PathOrder d n f)) :
    Temper r.ink (fun b z θ => (b^n)⁻¹ • f b z θ) :=
  hf.divide (fun θ => h.mono fun a z hz => a .ext z hz θ)
    (fun θ => h.mono fun a z hz => a .int z hz θ)

/-- Approximation by a tempered surrogate. -/
def Approx (r : c.Hall d) (n : ℕ) (f : Hy (Reel E)) : Prop :=
  ∃ v : Hy (Reel E), Temper r.ink v ∧ c.Level d n (f - v)

structure Leading (r : c.Hall d) (n : ℕ) (f v : Hy (Reel E)) : Prop where
  temper : Temper r.ink v
  error : c.Level d (n+1) (fun b z θ => f b z θ - b^n • v b z θ)

lemma Leading.level {r : c.Hall d} (h : Leading r n f g) : c.Level d n f :=
  ((h.error.down (Nat.le_succ n)).add (.mon_tempered h.temper n)).agree <|
    .of_forall fun _ _ _ _ _ => sub_add_cancel ..

namespace Approx

variable {r : c.Hall d}

lemma leading [CompleteSpace E] (a : Approx r (n+1) f) (h : Ev (PathOrder d n f)) :
    ∃ v : Hy (Reel E), Leading r n f v := by
  obtain ⟨v,hv,e⟩ := a
  have p : Ev (PathOrder d n v) := by
    filter_upwards [h, (e.down (Nat.le_succ n)).paths] with i h e s z hz θ
    exact ((h s z hz θ).sub (e s z hz θ)).congr' fun _ => sub_sub_cancel ..
  refine ⟨_, divide_level hv p, e.agree (.of_forall fun b hb z _ θ => ?_)⟩
  simp [pow_ne_zero _ hb.1]

lemma map (a : Approx r n f) (L : E →L[ℝ] F) :
    Approx r n (fun b z θ => L (f b z θ)) := by
  obtain ⟨v,hv,e⟩ := a
  exact ⟨_, hv.map L, (e.map L).agree (.of_forall fun _ _ _ _ _ => map_sub L _ _)⟩

lemma sub_t (a : Approx r n f) (hg : Temper r.ink g) : Approx r n (f-g) := by
  obtain ⟨v,hv,e⟩ := a
  exact ⟨_, hv.sub hg, e.agree (.of_forall fun _ _ _ _ _ => by simp)⟩

lemma apply {L : Hy (Reel (E →L[ℝ] F))} (a : Approx r n L) (hg : Temper r.ink g) :
    Approx r n (fun b z θ => L b z θ (g b z θ)) := by
  obtain ⟨v,hv,e⟩ := a
  exact ⟨_, hv.clm_apply hg, e.bil (.tempered hg) (.id ℝ _)⟩

lemma smul (a : Approx r n f) {k : Hy (Reel ℝ)} (hk : Temper r.ink k) :
    Approx r n (fun b z θ => k b z θ • f b z θ) := by
  obtain ⟨v,hv,e⟩ := a
  exact ⟨_, hk.smul hv, (e.bil (.tempered hk) (ContinuousLinearMap.lsmul ℝ ℝ).flip).agree
    (.of_forall fun b _ z _ θ => smul_sub _ _ _)⟩

lemma congr (a : Approx r n f)
    (h : Ev (∀ (s : Face) z, s.Site d z → ∀ θ, ∀ᶠ b in 𝓝[≠] (0:ℝ),
      f b (s.path z b) θ = g b (s.path z b) θ))
    (k : Ev (∀ z, diamond d z → ∀ θ, f c.a z θ = g c.a z θ)) :
    Approx r n g := by
  obtain ⟨v,hv,e⟩ := a
  exact ⟨v,hv,e.congr
    (h.mono fun m s z hz θ => (m s z hz θ).mono fun _ h => congrArg (· - _) h)
    (k.mono fun m z hz θ => congrArg (· - _) (m z hz θ))⟩

end Approx

/-! ### Tape evaluation -/

open scoped DeckInstances

variable {H T : Hy Story}

lemma Reg.feed_level (r : c.Hall d) (u : c.Reg d (lower n H)) (h : Half) :
    c.Level d n (fun b z θ => c.c.feed h b z θ (H b)) :=
  (Level.mon_tempered (u.temper_feed r h) n).agree <|
    .of_forall fun b hb z _ θ => by rw [lower, Cove.feed_smul, smul_inv_smul₀ (pow_ne_zero _ hb.1)]

lemma Reg.tape_eval (r : c.Hall d) (u : c.Reg d H)
    {z : Hy (V 4)} (hz : Ev (diamond d z)) (h : Half) (θ : Hy ℝ) :
    Ev (c.c.tape h c.a z θ (H c.a) =
      c.c.pureTape h c.a z + c.c.feed h c.a z θ (H c.a)) := by
  filter_upwards [r.shell, u.smooth r, hz, c.a_ok] with i r s hz ha
  exact (s _ ha _ hz).tape_eq r.core (r.dia hz) ha.1 h θ

lemma Reg.tape_near (r : c.Hall d) (u : c.Reg d (lower 1 H))
    {z : Hy (V 4)} (hz : Ev (diamond d z)) (h : Half) (θ : Hy ℝ) :
    ∃ y ∈ playable, Near (𝓝 y) (c.c.tape h c.a z θ (H c.a)) := by
  obtain ⟨y,hy,p⟩ := (r.clean_pure h).near c.a_ok hz
  have e := (u.feed_level r h).eval hz θ
  simp only [pow_one] at e
  have k := p.add (near_of_small e)
  rw [add_zero] at k
  exact ⟨y,hy,k.congr ((u.unweight.tape_eval r hz h θ).mono Eq.symm)⟩

lemma Reg.linear_eval [Reduced.ReducedAPI] (r : c.Hall d)
    (u : c.Reg d (lower 1 H)) (v : c.Reg d T) (f : Hy MeanFn) (h : Half) :
    Ev (∀ z, diamond d z → ∀ θ, weigh h c.a z θ (c.c.dResidual f H T c.a) =
      fderiv ℝ play (c.c.tape h c.a z θ (H c.a)) (c.c.feed h c.a z θ (T c.a)) - c.c.push c.a z f) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_forall.mpr fun θ => ?_
  obtain ⟨y,hy,k⟩ := u.tape_near r hz h θ
  filter_upwards [r.shell, hz, c.a_ok, u.unweight.smooth r, v.smooth r, k.ev (playable_open.mem_nhds hy)]
    with i r hz ha s t hp
  exact Cove.weigh_dError r.core (r.dia hz) ha.1 (s _ ha _ hz) (t _ ha _ hz) hp f

lemma Reg.surrogate [CompleteSpace E] (r : c.Hall d)
    (u : c.Reg d (lower 1 H)) (h : Half) (n : ℕ) {k : Tape → E}
    (hk : ∀ x ∈ playable, ContDiffAt ℝ ∞ k x) :
    Approx r n (fun b z θ => k (c.c.tape h b z θ (H b))) := by
  refine ⟨_, Temper.sec_temper n (r.clean_pure h) hk
    (u.unweight.temper_feed r h), ?_, ?_⟩
  · filter_upwards [r.shell, u.runs r] with i r v s z hz θ
    obtain ⟨y,hy,p⟩ := r.pure_limit hz h
    refine (weak_sec n (hk y hy) p (v.weak hz h θ)).congr ?_
    filter_upwards [v.soft.tape r hz h θ] with b e
    simp only [Pi.sub_apply, e]
  · intro z hz θ
    obtain ⟨y,hy,p⟩ := (r.clean_pure h).near c.a_ok hz
    have e := (u.feed_level r h).eval hz θ
    simp only [pow_one] at e
    refine transfer (eval_sec n (hk y hy) p (near_of_small e) e) ?_
    filter_upwards [u.unweight.tape_eval r hz h θ] with i e
    simp only [Pi.sub_apply, e]

/-- Allowable forcing. -/
def Force (c : Pier) (d : ℝ) (f : Hy MeanFn) :=
  ∀ z : Hy (V 4), Ev (diamond d z) → TameAt c.cost (f ∘ c.c.chart) z

lemma Force.push {f : Hy MeanFn} (hf : c.Force d f) (r : c.Hall d) :
    Temper r.ink (fun b z _ => c.c.push b z f) :=
  .constant (B.zero.prodMk ((B.radius.pow 2).smul
    ((B.parameter.pow 4).smul (B.of_tame hf))))

/-- A response from a regular symmetric story, of either kind. -/
inductive Valid (c : Pier) (d : ℝ) : Hy (ℝ → Res) → Prop
  | main {H : Hy Story} (u : c.Fit d 2 H) : Valid c d (c.c.residual H)
  | variation {H T : Hy Story} {f : Hy MeanFn}
      (u : c.Fit d 2 H) (v : c.Fit d 0 T) (hf : c.Force d f) :
      Valid c d (c.c.dResidual f H T)

namespace Valid

variable [Reduced.ReducedAPI]

variable {R : Hy (ℝ → Res)}

lemma approx (r : c.Hall d) (v : c.Valid d @R) (h : Half) (n : ℕ) :
    Approx r n (fun b z θ => weigh h b z θ (R b)) := by
  cases v with
  | main u =>
    refine (u.first.surrogate r h n (fun _ => play_cd)).congr (.of_forall ?_) ?_
    · intro i s z _ θ
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact (Cove.weigh_error hb ..).symm
    · exact c.a_ok.mono fun e _ _ _ => (Cove.weigh_error e.1 ..).symm
  | @variation H T f u v hf =>
    have hk (x) (hx : x ∈ playable) : ContDiffAt ℝ ∞ (fderiv ℝ play) x :=
      (play_cd hx).fderiv_right (by simp)
    refine (((u.first.surrogate r h n hk).apply (v.reg.temper_feed r h)).sub_t
      (hf.push r)).congr ?_ ?_
    · filter_upwards [r.shell, u.first.runs r, v.reg.soft r] with i r a e s z hz θ
      exact (a.linearize r e hz f h θ).mono fun _ w => w.symm
    · exact (u.first.linear_eval r v.reg f h).mono fun a z hz θ => (a z hz θ).symm

end Valid

/-! ### Division and evaluation -/

/-- Weighted wave. -/
def signal (R : ℝ → Res) : Reel (Ten ℝ) :=
  fun b z θ => rho b z ^ 2 • (R b).2 (z,θ)

def flag (l d p : ℝ) := Real.smoothTransition ((guard d - p) / (guard d - l))

/-- Clipped eikonal. -/
def clipped (l d : ℝ) (R : ℝ → Res) (h : Half) : Reel ℝ :=
  fun b z _ => flag l d (frac b z) • (R b).1 h z

variable {l : ℝ}

lemma flag_zero (hl : l < guard d) {p} (hp : guard d ≤ p) :
    flag l d p = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (sub_nonneg.mpr hl.le))

lemma flag_one (hl : l < guard d) {p} (hp : p ≤ l) :
    flag l d p = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hl)).mpr
    (by rw [one_mul]; gcongr))

lemma clipped_punct (hl0 : 0 < l) (hl : l < guard d) (R h)
    (hz : 0 < rz z) (θ) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), clipped l d R h b z θ = (R b).1 h z := by
  filter_upwards [(frac_lim hz).eventually (gt_mem_nhds hl0)] with b e
  rw [clipped, flag_one hl e.le, one_smul]

lemma clipped_inside (hl : l < guard d) (R h)
    (hz : (kap 1 z)⁻¹ ≤ l) (θ) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ),
      clipped l d R h b (sh (b^4) z) θ = (R b).1 h (sh (b^4) z) := by
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [clipped, frac_inner hb, flag_one hl hz, one_smul]

lemma path_signal (a : Order d n R) : PathOrder d n (signal R) :=
  fun s _ hz θ => (a s).weigh_wave .out θ hz

lemma path_clipped (hl0 : 0 < l) (hl : l < guard d) (a : Order d n R) (h : Half) :
    PathOrder d n (clipped l d R h) := by
  intro s z hz θ
  cases s with
  | ext => exact ((a .ext).eik h z hz).congr (EventuallyEq.symm (clipped_punct hl0 hl R h hz.2 θ))
  | int =>
    have k : Weak n (fun b => flag l d (kap 1 z)⁻¹ • (R b).1 h (sh (b^4) z)) := by
      by_cases hz' : (kap 1 z)⁻¹ < guard d
      · exact ((a .int).eik h z ⟨hz,hz'⟩).const_smul _
      · simp only [flag_zero hl (not_lt.mp hz'), zero_smul]
        exact .zero
    refine k.congr ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [Face.path, clipped, frac_inner hb]

namespace Valid

variable [Reduced.ReducedAPI] {R : Hy (ℝ → Res)}
variable (r : c.Hall d) (v : c.Valid d R) (ord : Ev (Order d n R))
include r v ord

lemma wave_model : ∃ w : Hy (Reel (Ten ℝ)), Leading r n (signal R) w := by
  apply Approx.leading _ (ord.mono path_signal)
  exact (v.approx r .out _).map (.snd ..)

lemma branch_model (hl0 : 0 < l) (hl : l < guard d) (h : Half) :
    ∃ w : Hy (Reel ℝ), Leading r n (clipped l d R h) w := by
  apply Approx.leading _ (ord.mono fun a => path_clipped hl0 hl a h)
  have hc : ContDiff ℝ ∞ (flag l d) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  exact ((v.approx r h _).map (.fst ..)).smul (.constant (.of_fraction (fun _ _ => hc.contDiffAt)))

lemma focus : c.Focus d n (R c.a) where
  wave z θ hz := (v.wave_model r ord).choose_spec.level.eval hz θ
  eik h z hz hp := by
    have hl : 1/2 < guard d := lt_add_of_pos_right _ r.pos
    have k := (v.branch_model r ord (by norm_num) hl h).choose_spec.level.eval hz 0
    refine Budget.Bound.trans (.of_abs_le (hp.mono fun e => ?_)) k
    rw [clipped, flag_one hl e, one_smul, Real.norm_eq_abs, abs_abs]

end Valid

lemma Force.mono {f : Hy MeanFn} (u : c.Force d f) (hd : d' ≤ d) :
    c.Force d' f := fun z hz => u z (hz.mono fun h => h.mono hd)

lemma Valid.mono {R : Hy (ℝ → Res)} (u : c.Valid d @R) (hd : d' ≤ d) :
    c.Valid d' R := by
  cases u with
  | main u => exact .main (u.mono hd)
  | variation u v hf => exact .variation (u.mono hd) (v.mono hd) (hf.mono hd)

end Pier

/-! ### Parity -/

/-- Symmetry of residuals. -/
def HalfTurn (d : ℝ) (R : ℝ → Res) : Prop :=
  ∀ᶠ b in 𝓝[≠] (0:ℝ), ∀ z, diamond d z → ∀ h θ,
    (R (-b)).1 h z = (R b).1 h z ∧ (R (-b)).2 (z,θ) = (R b).2 (z,θ+Real.pi)

/-- Parity of source data. -/
structure Parity (d : ℝ) (s : Face) (n : ℕ) (S : Res) : Prop where
  odd (hn : Odd n) (h z) : s.Rim d z → S.1 h z = 0
  wave (z θ) : s.Site d z → S.2 (z,θ+Real.pi) = (-1:ℝ)^n • S.2 (z,θ)

lemma fourth_neg (b : ℝ) : (-b)^4 = b^4 := by ring

lemma Face.path_neg (s z b) : path s z (-b) = path s z b := by
  cases s <;> simp [path, fourth_neg]

lemma odd_zero {V : Type} [AddCommGroup V] [Module ℝ V] (hn : Odd n)
    {x : V} (h : x = (-1:ℝ)^n • x) : x = 0 := by
  rw [hn.neg_one_pow, neg_one_smul] at h
  have e : (2:ℝ) • x = 0 := by
    rw [two_smul]
    nth_rw 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

lemma Parity.mean {S} (p : Parity d s n S) (hn : Odd n) (hz : s.Site d z) :
    circleMean (fun θ => S.2 (z,θ)) = 0 := by
  have hp : Function.Periodic (fun θ => S.2 (z,θ)) (2*Real.pi) := by
    intro θ
    dsimp
    rw [two_mul, ← add_assoc, p.wave _ _ hz, p.wave _ _ hz, smul_smul, ← mul_pow]
    simp
  apply odd_zero hn
  refine (circleMean_add_right hp Real.pi).symm.trans ?_
  simp_rw [fun θ => p.wave z θ hz]
  exact circleMean_smul ..

lemma HalfTurn.parity {S} (p : HalfTurn d R) (u : Image d s n R S) (L) :
    Parity d s n (S L) where
  odd hn h z hz := by
    apply odd_zero hn
    refine congrFun ((u.eik h z hz).unique ((u.eik h z hz).comp_neg.congr ?_)) L
    filter_upwards [p, hz.site.dia] with b p hz
    rw [Face.path_neg]
    exact (p _ hz h 0).1
  wave z θ hz := by
    refine congrFun ((u.wave z _ hz).unique ((u.wave z θ hz).comp_neg.congr ?_)) L
    filter_upwards [p, hz.dia] with b p hz
    have e := (p _ hz .out θ).2
    cases s with
    | ext => exact e
    | int =>
      change (-b)^8 • (R (-b)).2 (sh ((-b)^4) z,θ) = _
      rw [fourth_neg, show (-b)^8 = b^8 by ring]
      exact congrArg (b^8 • ·) e

namespace Pier

variable {c : Pier}

lemma Valid.turn {c : Pier} {R : Hy (ℝ → Res)}
    (r : c.Hall d) (v : c.Valid d @R) : Ev (HalfTurn d R) := by
  cases v with
  | main u =>
    filter_upwards [r.shell, c.a_pos, u.symmetric] with i r ha a
    filter_upwards [eventually_bOK ha] with b hb z hz
    exact r.core.error_shift (r.dia hz) (fourth_neg b) (Cove.sym_shift a hz hb)
  | variation u v _ =>
    filter_upwards [r.shell, c.a_pos, u.symmetric, v.symmetric] with i r ha a s
    filter_upwards [eventually_bOK ha] with b hb z hz
    exact r.core.dError_shift (r.dia hz) (fourth_neg b) (Cove.sym_shift a hz hb) (Cove.sym_shift s hz hb) _

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
