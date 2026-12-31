module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Solve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Edge
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.Analysis.VectorCalculus.RayIntegrals

/-!
# Train calculus for the horizontal perturbation solver

* Target inverse for nominal scalar transport: Shuttle. We charge a
  reciprocal length weight, the *fare*, to take advantage of retarded
  integration gain on forces with profile decay.
* Stiff estimates: nominal tilted derivatives and divergence
  are cheap in this norm.
* Far boost: very far away the old axial speed may grow, in the
  standalone (narrow-only) regime. Automatically, axial derivatives
  there are tiny, angular dependence disappears and even the mass
  change is tiny, compensating for far speed in the axial flux.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wake

open Analysis.AsymptoticField Ride Compact Set
open scoped FastPack

variable [Scale]

/-! ## Shuttle target -/

section

/-- Nominal transport, possibly damped. -/
def wind (r : Reference) (drag : Bool) (f : PhysQ) :=
  r.motion.D f + if drag then Grid.damp * f else 0

structure Shuttle (r : Reference) (drag : Bool) (w : Width)
    (ret : PhysQ → PhysQ) : Prop where
  rig : RigOn ret (Quiet w)
  quiet {f} : f ∈ Quiet w → ret f ∈ Quiet w
  right {f} : f ∈ Quiet w → wind r drag (ret f) = f
  left {f} : f ∈ Quiet w → ret (wind r drag f) = f
  fare {f u a} [Weight u] : TrigonometricField.Silent f → Fare w f u a → TrainBound w (ret f) u a
  front {f} : f ∈ Quiet w → Agrees f 0 → Agrees (ret f) 0
  sub {f g} : f ∈ Quiet w → g ∈ Quiet w → ret (f - g) = ret f - ret g

end

/-! ## Kit and transport calculus -/

section

variable {w : Width} {f g : PhysQ} {a : ℝ}

lemma pWeight_le (u : Coord → Wt) [Weight u] : pWeight ≤ u := by
  rcases Weight.cases (u := u) with rfl | rfl
  · exact le_rfl
  · exact fun x => (pWeight x).2.2

lemma Fare.reweight (hf : Fare w f pWeight a) (u) [Weight u] :
    Fare w f u a := hf.weight (pWeight_le u)

lemma Bound.reweight (hf : Bound w a f) (u) [Weight u] :
    TrainBound w f u a := hf.weight (pWeight_le u)

lemma Allow.reweight [Challenge] (hf : Allow w f a) (u) [Weight u] :
    Boost w f u a := hf.weight (pWeight_le u)

namespace Quiet

lemma closed (w) : IsClosed (Quiet w) :=
  (Train.closed w).inter TrigonometricField.isClosed_silent

lemma zero : (0 : PhysQ) ∈ Quiet w := ⟨Train.zero, .zero⟩

lemma sub (hf : f ∈ Quiet w) (hg : g ∈ Quiet w) : f - g ∈ Quiet w :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

lemma add (hf : f ∈ Quiet w) (hg : g ∈ Quiet w) : f + g ∈ Quiet w :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma smul (hf : f ∈ Quiet w) (c : 𝓒) : c • f ∈ Quiet w :=
  ⟨hf.1.smul c, hf.2.smul c⟩

lemma rsmul (hf : f ∈ Quiet w) (c : 𝓡) : c • f ∈ Quiet w := by
  simpa using smul hf (algebraMap 𝓡 𝓒 c)

lemma star (hf : f ∈ Quiet w) : star f ∈ Quiet w := ⟨hf.1.star, hf.2.star⟩

lemma mul (hf : Train w f) (hg : g ∈ Quiet w) : f * g ∈ Quiet w :=
  ⟨hf.mul hg.1, hg.2.mul_left f⟩

lemma pd (hf : f ∈ Quiet w) (v) : TrigonometricField.pd v f ∈ Quiet w :=
  ⟨hf.1.pd v, hf.2.pd v⟩

lemma D (hf : f ∈ Quiet w) {l : Motion}
    (hu : Train w l.u) (hv : Train w l.v) (hw : Train w l.w) :
    l.D f ∈ Quiet w :=
  add (add (add (pd hf _) (mul hu (pd hf _))) (mul hv (pd hf _))) (mul hw (pd hf _))

end Quiet

section
variable {r : Reference}

namespace Reference.Good

lemma motion_u (hr : r.Good) (w) : Bound w 1 r.motion.u := by
  rw [hr.u]
  exact (Facts.speed w).add_same (hr.success w).bound.du

lemma motion_v (hr : r.Good) (w) : Bound w 1 r.motion.v :=
  hr.v.symm ▸ (hr.success w).bound.dv

lemma motion_w (hr : r.Good) (w) : Bound w 1 r.motion.w :=
  (hr.success w).drift

lemma quiet (hr : r.Good) (drag : Bool) (hf : f ∈ Quiet w) :
    wind r drag f ∈ Quiet w := by
  refine Quiet.add (Quiet.D hf (hr.motion_u w).train (hr.motion_v w).train
    (hr.motion_w w).train) ?_
  split
  · exact Quiet.mul (Facts.damp w).train hf
  · exact Quiet.zero

end Reference.Good
end

open Topology Filter

namespace Agrees

variable {f' g' : PhysQ}

lemma refl (f : PhysQ) : Agrees f f := fun _ _ => rfl

lemma add (hf : Agrees f g) (hg : Agrees f' g') : Agrees (f + f') (g + g') :=
  fun _ hx => congrArg₂ (· + ·) (hf hx) (hg hx)

lemma sub (hf : Agrees f g) (hg : Agrees f' g') : Agrees (f - f') (g - g') :=
  fun _ hx => congrArg₂ (· - ·) (hf hx) (hg hx)

lemma mul (hf : Agrees f g) (hg : Agrees f' g') : Agrees (f * f') (g * g') :=
  fun _ hx => congrArg₂ (· * ·) (hf hx) (hg hx)

lemma sub_zero : Agrees (f - g) 0 ↔ Agrees f g := by
  simp only [Agrees, EqOn, TrigonometricField.sub_apply, TrigonometricField.zero_apply, sub_eq_zero]

lemma pd (hf : Agrees f g) (v) : Agrees (TrigonometricField.pd v f) (TrigonometricField.pd v g) := by
  intro p hp
  have ho : IsOpen (physQ.dom ∩ Column front) :=
    physQ.isOpen.inter stable_front.column
  have he : f =ᶠ[𝓝 p] g := (ho.eventually_mem hp).mono hf
  exact TrigonometricField.pd_congr hp.1 hp.1 he _

lemma closed_right (g : PhysQ) : IsClosed {f | Agrees f g} := by
  simp only [Agrees, EqOn, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (TrigonometricField.continuous_apply x) continuous_const

end Agrees

end

/-! ## Stiff estimates -/

section

open Packet

abbrev SmallFare (w : Width) (f : PhysQ) := Fare w f pWeight cutback

/-- Stiff estimates: while some derivatives themselves are far
too big to treat perturbatively, certain combinations (`Qz`, `Qa`,
and derivatives along the flow) have the fare decay. -/
abbrev Tight (w) (r : Reference) := Stiff (SmallFare w) r.x r.y

open Kit

private lemma play_z (f : Qpkt) : playQ (Qz f) = Qz f.playQ := by
  simp only [Qz, playQ_add, play_Grid_dz, playQ_mul, play_Grid_dq]
  rfl

private lemma play_a (f : Qpkt) : playQ (Qa f) = Qa f.playQ := by
  simp only [Qa, playQ_add, play_Grid_da, playQ_mul, play_Grid_dq, crossDamp]
  rfl

private lemma play_div (x : Kit Qpkt) (y : Run Qpkt) :
    playQ (x.divergence y) = (play x).divergence (Run.play y) := by
  simp only [divergence, playQ_add, play_Grid_dz, play_Grid_da, play_Grid_dq, play_u, play_v,
    play_w]

private theorem transfer {f} (h : Suppressed f) (w) : SmallFare w f.playQ :=
  loosen w (h.1.scale fun p hp => h.2 (Frame.z p) p hp (ZNear.refl ..))

private lemma soft {f} (h : Soft Suppressed f) (w) :
    Soft (SmallFare w) f.playQ :=
  ⟨play_z f ▸ transfer h.z w, play_a f ▸ transfer h.a w⟩

theorem Reference.Good.tight {r : Reference} (hr : r.Good) (w) : Tight w r := by
  obtain ⟨_, h⟩ := hr.solution
  have s := h.stiff rfl
  exact {
    q := by
      have a := congrArg playQ s.q
      rw [play_Grid_dq, play_Z, map_zero] at a
      exact a
    div := by simpa only [play_div] using transfer s.div w
    b := by simpa only [playQ_sub, play_u, Grid.speed_Qpkt, Grid.speed_PhysQ] using soft s.b w
    v := by simpa only [play_v] using soft s.v w
    s := by simpa only [play_s] using soft s.s w
    DY := by simpa only [play_D, playQ_mul, playQ_two, play_Y] using transfer s.DY w
    Z := by simpa only [play_Z] using soft s.Z w
    H := by simpa only [play_H] using transfer s.H w
    H_soft := by simpa only [play_H] using soft s.H_soft w
    DQz := by simpa only [play_D, play_z, play_Z] using transfer s.DQz w
    DQa := by simpa only [play_D, play_a, play_Z] using transfer s.DQa w
  }

theorem Reference.Good.divergence {r : Reference} (hr : r.Good) (w) :
    Fare w r.motion.div pWeight cutback :=
  (hr.tight w).div

end

/-! ## Far boost in the standalone model -/

section

open HarmonicTransfer.Frame

private abbrev Far (z : 𝓡) : Prop := Real.exp (0.95 * Ex.P) < ‖z‖

variable {f g : PhysQ} {u : Coord → Wt} {a b : ℝ}

section

private def farZone : Set QSite := {x | Far (z x)}

private lemma open_farZone : IsOpen farZone :=
  isOpen_lt continuous_const z.continuous.norm

private lemma gone {g : Qpkt} (hc : CompactSym .narrow g) {x} (hx : x ∈ qSlab.dom)
    (hz : Far (z x)) {i} (hi : i ≠ 0) : g i x = 0 :=
  (hc i).far x hx (lt_trans (by tfast) hz) (mt Label.k_eq_zero.mp hi)

private lemma da_zero (hf : Train .narrow f) : TrigonometricField.ZeroOn farZone (PhysQ.da f) := by
  obtain ⟨g, hc, rfl⟩ := hf
  rw [← Packet.playQ_da]
  intro x hx hz
  apply deckQ.play_apply_eq_zero hx
  intro i
  rw [Packet.da_apply, TrigonometricField.smul_apply]
  rcases eq_or_ne i 0 with rfl | h
  · simp
  · rw [gone hc (deckQ.dom hx) hz h, smul_zero]

private lemma damp_zero : TrigonometricField.ZeroOn farZone (Grid.damp : PhysQ) := by
  intro x hx hz
  by_contra h
  exact (damp_support hx h).2.1.not_gt (lt_trans (by tfast) hz)

variable [Challenge]

omit [Scale] in
private lemma worlds : Challenge.goal = .wide ∨ Challenge.goal = .narrow := by
  cases Challenge.goal <;> simp

/-- To recover an ordinary bound, it suffices to remove the boost from
the pointwise bound. Far away the startup weights present no obstruction,
because they only tax nonzero labels and these are automatically absent. -/
private lemma Boost.improve (w : World) (hf : Boost w.width f u a)
    (h : Challenge.goal = .narrow → ∀ x ∈ physQ.dom, x ∈ farZone → ‖f x‖ ≤ a) :
    TrainBound w.width f u a := by
  rcases worlds with wide | narrow
  · exact hf.base wide
  rw [w.fits narrow] at hf ⊢
  obtain ⟨g, hc, rfl⟩ := hf.train
  apply hc.scale
  intro x hx
  by_cases hz : Far (z x)
  · intro i
    rw [Cost.eval_const]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Wt.zero_label, one_mul]
      refine deckQ.norm_apply_le_of_norm_play hc.t hx (fun _ _ p hp e => h narrow p hp ?_) 0
      change Far (z (deckQ.base p))
      simpa [e] using hz
    · rw [gone hc hx hz hi, norm_zero]
      exact mul_nonneg ((u x).nonneg_eval i) hf.nonneg
  · have hr : range (z x) = 1 := ite_eq_right (mt And.right hz)
    simpa only [hr, mul_one] using hf.over hc.mirror x hx trivial

private lemma Boost.clear (w : World) (hf : Boost w.width f u a)
    (hz : TrigonometricField.ZeroOn farZone f) :
    TrainBound w.width f u a :=
  hf.improve w fun _ x hx h => by rw [hz x hx h, norm_zero]; exact hf.nonneg

lemma FarLaw.da (w : World) (hf : Boost w.width f u a) :
    TrainBound w.width (PhysQ.da f) u (‖physK‖ * a) := by
  rcases worlds with wide | narrow
  · exact (hf.base wide).da
  rw [w.fits narrow] at hf ⊢
  have hb : Boost .narrow (PhysQ.da f) u a := by
    obtain ⟨g, hc, rfl⟩ := hf.train
    rw [← Packet.playQ_da]
    exact hc.da.scale fun x hx => (hf.over hc.mirror x hx trivial).da
  exact (hb.clear World.dry (da_zero hf.train)).mono
    (le_mul_of_one_le_left hf.nonneg (by tfast))

variable [Weight u]

lemma FarLaw.dq (w : World) (hf : Boost w.width f u a) :
    TrainBound w.width (Grid.damp * PhysQ.dq f) u (‖physK‖ * a) := by
  -- Both damp and its derivative erase a far boost. Multiply
  -- then differentiate.
  have hd := (Facts.damp w.width).reweight u
  have h₁ := ((Boost.bound_mul hd hf).clear w (damp_zero.mul_right f)).dq
  have h₂ := (Boost.bound_mul hd.dq hf).clear w ((damp_zero.pd open_farZone _).mul_right f)
  rw [one_mul] at h₁
  rw [mul_one] at h₂
  have h : PhysQ.dq (Grid.damp * f) = PhysQ.dq Grid.damp * f + Grid.damp * PhysQ.dq f :=
    TrigonometricField.pd_mul ..
  simpa only [h, add_sub_cancel_left] using h₁.sub_same h₂

private abbrev refund := Real.exp (-0.5 * Ex.P)
private def rate (z : 𝓡) := if Far z then refund else ‖physK‖

/-- Fee reduction far away, by narrow axial derivative gain on a patch. -/
private lemma reduced_dz (hf : Boost .narrow f u a) :
    TrainScale .narrow (TrigonometricField.dz f) u (fun x => rate (z x) * a) := by
  obtain ⟨g, hc, rfl⟩ := hf.train
  rw [← Packet.playQ_dz]
  apply hc.dz.scale
  intro x hx
  have hm := mem_zPatch_self x
  unfold rate
  split
  next hz =>
    have ho : Packet.WOver g u (ZPatch (z x)) (.const (a * Real.exp (0.35 * Ex.P))) :=
      fun y hy _ => hf.coarse.over hc.mirror y hy trivial
    exact ((ho.zbill hc).dz_far hz x hx hm).mono (by cost_le [hf.nonneg])
  next hz =>
    have ho : Packet.WOver g u (ZPatch (z x)) (.const a) := by
      intro y hy hn
      have e : ZNear .narrow (z x) (z y) := hn
      have hr : range (z y) = 1 :=
        ite_eq_right fun h => h.2.not_ge (e.norm_le (by tfast) (not_lt.mp hz))
      simpa only [hr, mul_one] using hf.over hc.mirror y hy trivial
    exact ((ho.zbill hc).dz x hx hm).mono (by cost_le [hf.nonneg])

lemma FarLaw.dz (w : World) (hf : Boost w.width f u a) :
    TrainBound w.width (TrigonometricField.dz f) u (‖physK‖ * a) := by
  rcases worlds with wide | narrow
  · exact (hf.base wide).dz
  rw [w.fits narrow] at hf ⊢
  refine (reduced_dz hf).mono fun _ _ => mul_le_mul_of_nonneg_right ?_ hf.nonneg
  unfold rate
  split
  · tfast
  · exact le_rfl

lemma FarLaw.advection (w : World) (hf : Boost w.width f u a) (hg : TrainBound w.width g u b) :
    TrainBound w.width (f * TrigonometricField.dz g) u (a * (‖physK‖ * b)) := by
  have h₁ := FarLaw.dz w (hf.mul_bound hg)
  have h₂ := (FarLaw.dz w hf).mul hg
  rw [mul_assoc] at h₂
  have h : TrigonometricField.dz (f * g) =
    TrigonometricField.dz f * g + f * TrigonometricField.dz g :=
    TrigonometricField.pd_mul ..
  rw [mul_left_comm a]
  simpa only [h, add_sub_cancel_left] using h₁.sub_same h₂

end

/-! ## Far flux

In the standalone regime we also need to pay for the boost in the
*undifferentiated* flux change. We first get the boosted bound (so
its axial derivative will be tiny far away) then apply the continuity
equation. With no mass forcing and with damping and angular dependence
both gone here, all that's left is

`dt (mass change) + dz (flux change) = 0`.

Thus the mass change is itself tiny. This absorbs the boost in
its product with the old axial velocity.
-/

private lemma startup (hs : TrigonometricField.Silent f)
    (hd : ∀ x ∈ physQ.dom, Far (z x) → ‖TrigonometricField.dt f x‖ ≤ refund)
    {x} (hx : x ∈ physQ.dom) (hz : Far (z x)) : ‖f x‖ ≤ ‖emissionTimescale‖ * refund := by
  have ht : t x ∈ timeTile.dom := hx.1.1.1.1.1
  have hm : MapsTo (setT x) (uIcc Time.start (t x)) physQ.dom := by
    intro s h
    simp only [setT_prod, setT_base]
    exact ⟨⟨⟨⟨⟨Time.ordConnected.uIcc_subset Time.start_mem ht h, trivial⟩,
      trivial⟩, trivial⟩, hx.1.2⟩, hx.2⟩
  have hn : NearlyInternalOn (fun s => f (setT x s)) (uIcc Time.start (t x)) :=
    f.reg.ni.comp (.add (.const x) (.smul (.sub .id (.const _)) (.const _))) hm
  have hp (s) : HasDerivAt (setT x) et s :=
    (hasDerivAt_add_smul _ x et).comp_sub_const s (t x)
  rw [← sub_zero (f x), ← hs _ (hm left_mem_uIcc) (by rw [t_setT]; exact early_start)]
  rw [← congrArg f (setT_same x)]
  exact (hn.norm_sub_le' (fun s h => (f.along (hp s) (hm h)).hasDerivWithinAt) (fun _ h =>
    hd _ (hm h) (by rwa [z_setT]))).trans (mul_le_mul_of_nonneg_right
      (um_sub (Time.norm_le ht) (Time.norm_le Time.start_mem)) (by tfast))

private lemma decomp (x : Kit PhysQ) (y) :
    flux x y = x.m y * y.du + y.dm * x.u₀ := by
  unfold flux Kit.m Kit.u
  ring

section
variable [Challenge] {r : Reference} {x : Kit PhysQ} {y : Run PhysQ}

private lemma far_dt
    (hx : Estimates .narrow x) (hy : Success .narrow r x y) (h : x.fm = 0)
    (hf : Allow .narrow (flux x y) 1)
    {p} (hp : p ∈ physQ.dom) (hz : Far (z p)) : ‖TrigonometricField.dt y.dm p‖ ≤ refund := by
  have e := congrArg Run.dm hy.equation
  change x.cont y - x.cont₀ - x.fm = 0 at e
  rw [h, sub_zero, Kit.cont, Kit.cont₀, Grid.dt_PhysQ, Grid.dz_PhysQ,
    Grid.da_PhysQ, Grid.dq_PhysQ] at e
  have eq : TrigonometricField.dt y.dm = -(TrigonometricField.dz (flux x y) +
      (PhysQ.da (x.m y * x.v y) - PhysQ.da (x.m₀ * x.v₀)) + PhysQ.dq (x.m y * x.w y)) := by
    unfold flux Kit.m
    rw [map_sub]
    rw [Kit.m, map_add] at e
    rw [← add_eq_zero_iff_eq_neg]
    convert e using 1
    abel
  have t : Train .narrow (x.m y * x.v y) :=
    (hx.m₀.train.add hy.bound.dm.train).mul (hx.v₀.train.add hy.bound.dv.train)
  have hq : PhysQ.dq (x.m y * x.w y) p = 0 :=
    (((damp_zero.mul_right _).mul_left _).pd open_farZone _) p hp hz
  rw [eq, TrigonometricField.neg_apply, norm_neg,
    TrigonometricField.add_apply, hq, add_zero, TrigonometricField.add_apply,
    TrigonometricField.sub_apply, da_zero t p hp hz, da_zero (hx.m₀.train.mul hx.v₀.train) p hp hz,
    sub_zero, add_zero]
  have bd := (reduced_dz hf).bound p hp
  rwa [show z (deckQ.base p) = z p from rfl, rate, ite_eq_left hz, mul_one] at bd

private lemma improve (w : World) (hx : Estimates w.width x) (hy : Success w.width r x y)
    (hm : Challenge.goal = .narrow → x.fm = 0) :
    Bound w.width 1 (flux x y) := by
  have h₁ : Bound w.width 1 (x.m y * y.du) :=
    ((hx.m₀.add_same hy.bound.dm).mul hy.bound.du).mono (one_mul _).le
  have h₂ : Boost w.width (y.dm * x.u₀) pWeight 1 :=
    (Boost.bound_mul hy.bound.dm hx.u₀).up (one_mul _).le
  rw [decomp]
  refine h₁.add_same (h₂.improve w ?_)
  intro narrow p hp hz
  rw [w.fits narrow] at h₁ h₂ hx hy
  have hf : Allow .narrow (flux x y) 1 := decomp x y ▸ (Boost.of_bound h₁).add_same h₂
  have hdm := startup hy.silent.dm (fun _ => far_dt hx hy (hm narrow) hf) hp hz
  rw [TrigonometricField.mul_apply, norm_mul]
  refine (mul_le_mul hdm ((Boost.coarse hx.u₀).bound p hp) (norm_nonneg _) (by tfast)).trans ?_
  tfast

theorem FluxLaw.flux (w : World) (hr : r.Good) (hx : Near w.width r x)
    (hy : Success w.width r x y)
    (hm : Challenge.goal = .narrow → x.fm = 0) :
    Bound w.width 1 (flux x y) :=
  improve w (hx.estimates hr) hy hm

end

end

end HarmonicTransfer.Wake

end

end OAI.MathematicalPhysics.NavierStokes
