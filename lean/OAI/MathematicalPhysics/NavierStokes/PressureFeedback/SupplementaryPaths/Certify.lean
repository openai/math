module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Badge
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Chorus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.Analysis.AsymptoticField.ChangeOfChart

/-!
# Certifying badges

Pass the neighboring-launch signal test `Pattern` through prefixes
at arbitrary oscillator offsets. Boxwise: unwrap angles, meeting
the pitch test from the ticket, and tune with the banner chorus.
Slow ground handles the boxes without unwrapping. Horizontally
differentiating the oscillatory part costs little enough for the
launch spin requirement, thanks to the label and phase prices.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.SupplementaryPaths

open WaveMatch MovingDomain Analysis.AsymptoticField Set NonlinearStack
open scoped FastCol

variable [Scale] {I : Type} [Fintype I] {J : ℕ}

variable {b : Banner I J}

/-! ## Pitch unwrapping from tickets -/

section

/-- Allowed spectrum through each angle axis. -/
def key (b : Banner I J) (i : I) : AddSubgroup 𝓡 where
  carrier := {x | ‖x‖ ≤ ‖b.da i‖}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' ha hb := (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)

variable {d H M : ℝ} {U : Set AsymptoticVector3}

private theorem ok_congr {g g' : AsymptoticVector3 → AsymptoticVector3} (openU : IsOpen U)
    (h : OkSlope d H M U g) (e : EqOn g' g U) :
    OkSlope d H M U g' := by
  unfold OkSlope at h ⊢
  let f := fun (g : AsymptoticVector3 → AsymptoticVector3) h z => ∀ p ∈ U,
    JetBound (widths d H) (hor ∘ g) p h ∧ JetBound (widths d H) (fun x => g x 2) p z
  have c {h z} (a : f g h z) : f g' h z := by
    intro p hp
    have u := e.eventuallyEq_of_mem (openU.mem_nhds hp)
    exact ⟨(a p hp).1.congr (u.fun_comp hor), (a p hp).2.congr (u.fun_comp (· 2))⟩
  rcases h with s | ⟨F, u, a, n⟩
  · exact .inl (c s)
  · exact .inr ⟨F, u, c a, fun p hp => by rw [e hp]; exact n p hp⟩

/-- Per-box local angles (including arbitrary constant offsets). -/
theorem Ticket.unwrap (t : Ticket b d H) (hd : 0 < d) (hp : 0 < H) :
    ∃ M, ∀ x ∈ b.W, ∀ ξ, ∃ φ, Pitch d H M (box d H x) φ (key b) ∧
      ∀ y ∈ box d H x, ∀ k, (b.theta y + ξ) k - φ y k ∈ cInt := by
  obtain ⟨M, L⟩ := t.pitch
  refine ⟨M, ?_⟩
  intro x hx ξ
  have up := box_open hd hp x
  have h (k) := t.lift k hx
  simp only [Banner.Lift, inter_eq_self_of_subset_left (t.boxes hx)] at h
  choose a reg lat grad using h
  refine ⟨fun y k => a k y + ξ k, ⟨RegularOn.pi (fun k => (reg k).add (.const _)),
      fun i => ⟨‖b.da i‖, fun _ e => e⟩, ?_⟩, fun y hy k => by simpa using lat k y hy⟩
  intro m hm hz
  apply ok_congr up (L x hx m hm hz)
  intro y hy
  have r (k) := (reg k).regAt (up.mem_nhds hy)
  ext j
  change dirDerivWithin univ (asymptoticUnitVec j)
    (fun p => ∑ k, m k • (a k p + ξ k)) y = (∑ k, m k • b.grad k y) j
  rw [dirDerivWithin_sum (fun k _ => ((RegularAt.const (m k)).smul ((r k).add (.const (ξ k)))).cdr),
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [((r k).add (.const (ξ k))).cdr.dirDerivWithin_const_smul,
    dirDerivWithin_add_const, Pi.smul_apply, grad k y hy]

variable [DecidableEq I]

variable {F : Banner.Z I → 𝓡} {K : Set AsymptoticVector3} {A : ℝ} {P : AsymptoticVector3 → 𝓡}

private theorem tune (g : Ground K d H A P) (ok : b.OK)
    (hw : widths d H ⊆ b.xdirs) (n : b.Nice F) (s : U ⊆ b.W) :
    InTune d H U (key b) (fun z => P z.1 + F z) where
  reg := (g.reg.comp RegularOn.id.fst (fun _ _ => trivial)).add
    (n.reg.mono (prod_mono s Subset.rfl))
  periodic x hx θ i := by
    have := n.loops i (x, θ) ⟨s hx, trivial⟩
    simpa [Banner.e] using congrArg (P x + ·) this
  spectrum x hx θ i k hk hn :=
    let c : b.Nice (fun _ => P x) :=
      ⟨.const _, fun _ _ _ => rfl, _, fun _ _ => .const _⟩
    Banner.Nice.spectrum ok (c.add n) (s hx) θ i hk (lt_of_not_ge hn)
  amp := by
    obtain ⟨C, u⟩ := n.jet
    refine ⟨max A C, fun x hx θ => (g.jet x).add ?_⟩
    exact (u _ ⟨s hx, trivial⟩).left fun v hv =>
      norm_prod_le_iff.mpr ⟨hw hv, by simp [Banner.cap]⟩

/-- A slow seed plus oscillatory launch, tuned on every box. -/
theorem Ticket.tuned (t : Ticket b d H) (g : Ground K d H A P) (ok : b.OK)
    (hd : 0 < d) (hp : 0 < H) (hw : widths d H ⊆ b.xdirs)
    (n : b.Nice F) (ξ) :
    let f := fun y => F (y, b.theta y + ξ)
    Function.support f ⊆ b.W → ∃ M, ∀ x, Tuned d H M (box d H x) (P + f) := by
  intro f pad
  obtain ⟨M, w⟩ := t.unwrap hd hp
  refine ⟨M, fun x => ?_⟩
  by_cases hx : x ∈ b.W
  · obtain ⟨φ, u, lat⟩ := w x hx ξ
    refine .phase u (tune g ok hw n (t.boxes hx)) ?_
    intro y hy
    exact congrArg (P y + ·) (Banner.Nice.lattice ok n (t.boxes hx hy) (lat y hy))
  · have e : EqOn (P + f) P (box d H x) := by
      intro y hy
      refine add_eq_left.mpr <| by_contra fun h => hx (t.boxes (pad h) ?_)
      change x - y ∈ widths d H
      rw [← neg_sub]
      simp only [widths, mem_ofPred_eq, map_neg, Pi.neg_apply, norm_neg]; exact hy
    exact .slow ⟨A, fun y hy =>
      (g.jet y).congr (e.eventuallyEq_of_mem ((box_open hd hp x).mem_nhds hy))⟩

end

/-! ## Clear badges -/

namespace Badge

open LayerMatching Real
variable [Params] [DecidableEq I] {z : Badge}

omit [DecidableEq I] in
theorem mast (r : z.Ready b) (i) : b.Mast i (exp z.p) := by
  obtain ⟨_, _, w⟩ := r.warrant
  obtain ⟨t, _, _, s, g⟩ := w.terms
  have e : exp (-t.a i.castSucc) ≤ exp z.p :=
    exp_le_exp.mpr ((neg_nonpos.mpr (s i).pos.le).trans r.p.le)
  refine ⟨fun j hj => ?_, fun k j ik hj x hx => ?_⟩
  · simpa [Banner.diag, hj] using ((s i).label j).trans e
  rcases ik.lt_or_eq with h | h
  · simpa [Banner.diag, hj, norm_mul] using ((s i).earlier k j h x hx).trans e
  · obtain ⟨c, a, _, u, v⟩ := g i
    have fee : exp c * exp c ≤ exp z.p :=
      (exp_add c c).symm.le.trans (exp_le_exp.mpr (by linarith only [u, r.gp, a]))
    refine (mul_le_mul ?_ (v.angle k h) (norm_nonneg _) (exp_pos _).le).trans fee
    simpa [load, hj] using v.grad k h x hx j

public theorem Ready.clear {j : Node J} {c} (r : z.Ready b) (i : z.Issue b j c) (ξ) :
    z.Clear b j c ξ := by
  let F := b.chord c.m j
  let f := fun y => F (y, b.theta y + ξ)
  have eq : potential b j c ξ = c.π + f := rfl
  obtain ⟨_, _, w⟩ := r.warrant
  have supp : Function.support f ⊆ b.core :=
    fun _ hx => by_contra fun e => hx (i.loud.voices.zero_off e)
  have n : b.Nice F := i.loud.voices.nice w.ok
  have reg : Regular f := i.loud.voices.slice_regular w.ok w.open_W w.inset ξ
  have cd (x) (k) (hk : k ≠ 2) :
      ‖dirDerivWithin univ (asymptoticUnitVec k) f x‖ ≤ (exp z.p) ^ 2 := by
    rw [sq]
    exact i.loud.dirDerivWithin_bound w.ok w.inset (exp_pos _).le (fun i _ => mast r i) hk x ξ
  have cost (x) : ‖WaveMatch.spin (c.π + f) x‖ ≤ (exp z.p) ^ 2 := by
    rw [spin_add i.base.reg reg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ((i.base.spin_le r.H_pos x).trans r.price) (spin_bound (cd x)))
  constructor <;> rw [eq]
  · obtain ⟨M, t⟩ := r.ticket.tuned i.base w.ok r.d_pos r.H_pos
      (fun _ => widths_cap r.d_pos r.H_pos r.rates) n ξ
      (supp.trans w.inset.sub)
    exact ⟨fun x => (cost x).trans r.room, r.ad, z.H, z.K, r.ah, r.hd, r.inset, i.base.reg.add reg,
      (Function.support_add ..).trans (union_subset i.base.supp (supp.trans r.core)),
      M, fun x _ => t x⟩
  · exact cost
  · exact fun s a => a.add ((holds_closed supp (w.inset.isClosed w.ok.core)).mono s) i.base.reg reg

end Badge
end PressureFeedback.SupplementaryPaths

end

end OAI.MathematicalPhysics.NavierStokes
