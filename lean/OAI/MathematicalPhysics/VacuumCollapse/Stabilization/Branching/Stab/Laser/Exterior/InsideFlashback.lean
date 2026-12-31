module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.StageDoor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.InsidePlayback
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Reading a premium recording

Variant of `Accent.ahead_pair`: for the pinned request we need more
precise exponents. Here we normalize the raw leading term along with
its error by a subpower cost, amplify the whole raw tangent by a⁻³,
and apply the same Taylor estimate as for the nilpotent modes.
Amplified orders (after costs) are now a and a²; background changes
are also within this regime. Thus we can use Taylor exactly at
`mark a`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK

variable {θ : Turf} {B : Board θ}

namespace Board

variable {l dl : Lilt θ}

lemma Lit.smul (h : B.Lit l dl) (c : ℝ) : B.Lit l (c • dl) where
  pages n _ hx := h.pages n (by
    intro hz
    apply hx
    exact (congrArg (c • ·) hz).trans (smul_zero _))
  under := h.under.const_smul c
  g _ hx := (h.g _ hx).const_smul c
  cusp _ hx := (h.cusp _ hx).const_smul c
  high _ hx := (congrArg (c • ·) (h.high _ hx)).trans (smul_zero _)

lemma FitVar.smul (h : B.FitVar l dl) (c : ℝ) : B.FitVar l (c • dl) where
  slots_cd := h.slots_cd.const_smul c
  coord := by
    change c • dl.ξ = B.move (c • dl.frame)
    rw [B.linear_move.map_smul, h.coord]
  inv x := by
    change c • dl.ζ (l.Y x) = -fderiv ℝ l.Z (l.Y x) (c • dl.ξ x)
    rw [map_smul,h.inv,smul_neg]

lemma LiltPair.smul {z : ℂ} {d : Duo (Lilt θ)}
    (h : B.LiltPair l z d) (c : ℝ) : B.LiltPair l z (c • d) where
  fit i := (h.fit i).smul c
  lit i := (h.lit i).smul c
  echo := ⟨h.echo.slots.const_smul c, h.echo.pages.const_smul c, h.echo.ξ.const_smul c,
    h.echo.ζ.const_smul c, h.echo.under.const_smul c, h.echo.cusp.const_smul c,
    h.echo.g.const_smul c⟩

end Board

namespace Encore
open scoped SmoothBranching.Ultra.Grow

open Accent

section
variable {R : Type} [AddCommGroup R] [Module ℝ R] {S : Screen R}
variable {w : Scale} {c r : Hy R}

lemma normalize (v : S.Valid)
    (hc : S.Ok w.sub 1 c)
    (hr : S.Ok w.sub (w.a^5) (r - w.a^4 • c)) :
    ∃ u : Hy ℝ, Ev (0 < u) ∧ u⁻¹ ≲[w.sub] 1 ∧
      S.Ok .base 1 (u • c) ∧
      S.FamilyOk .base 1 ball
        (strum w.a w.a (fun _ : ℝ => u • c) (fun _ => (u / w.a^3) • r)) := by
  obtain ⟨C,cost₁,hC,hc⟩ := v.tight hc (wide_sub _).loose
  obtain ⟨D,cost₂,hD,hr⟩ := v.tight hr (wide_sub _).loose
  let u : Hy ℝ := (C*D)⁻¹
  have lead : S.Ok .base 1 (u • c) :=
    v.mono (v.smul hc .rfl) le_rfl (by unfold u; ugrow [hC,hD])
  refine ⟨u, by unfold u; ugrow [hC,hD], by unfold u; ugrow [cost₁,cost₂],lead,?_⟩
  have l := v.mono (v.smul lead (.refl (w.a⁻¹*w.a))) le_rfl (A := _) (B := 1) (by ugrow [])
  have k : S.Ok .base 1 ((u / w.a^5) • (r - w.a^4 • c)) :=
    v.mono (v.smul hr .rfl) le_rfl (by unfold u; ugrow [hC,hD])

  have d : S.Ok .base 1 ((w.a^2)⁻¹ • ((u / w.a^3) • r - w.a • (u • c))) := v.congr k (by
    filter_upwards [w.a_pos] with _ ha
    rw [smul_sub,smul_sub]
    simp only [smul_smul]
    have x : (w.a ^ 2)⁻¹ * (u / w.a ^ 3) = u / w.a ^ 5 := by field_simp
    have y : (w.a ^ 2)⁻¹ * (w.a * u) = u / w.a ^ 5 * w.a ^ 4 := by field_simp
    rw [x,y])
  have t := (twin_ball (P := ℝ × Q)).snd
  exact v.fadd (family_expand v (v.family l) t.fst)
    (family_expand v (v.family d) t.snd.fst)

lemma background (v : S.Valid) (hr : S.Ok .base w.σ r) :
    S.FamilyOk .base (w.a⁻¹*w.σ) ball (slack w.a (fun _ : ℝ => r)) :=
  family_expand v (v.family (v.smul hr .rfl)) twin_ball.snd.snd.snd

end

variable [Tracks] [Cusp.Engine] {o : Organ θ}
variable {s : Hy (Slow θ)} {pin : Bool} {z : Hy ℂ}
variable {c r : Hy (Duo (Slow θ))}

local notation "H" => (θ.prominence : ℝ)

omit [Tracks] [Cusp.Engine] in
lemma rescale_error {u a : ℝ} (hu : u ≠ 0) (ha : a ≠ 0)
    (z : ℂ) (s : Slow θ) (c r : Duo (Slow θ)) (i : Bool) :
    (o.run s).dfilm (o.drun z s r i) - a^4 • veil o z c i =
      (a^3/u) • ((o.run s).dfilm (o.drun z s ((u/a^3) • r) i) -
        a • veil o z (u • c) i) := by
  rw [smul_sub, veil_smul, map_smul, Pi.smul_apply, film_smul]
  simp only [smul_smul]
  rw [show a^3 / u * (a * u) = a^4 by field_simp,
    show a^3 / u * (u / a^3) = 1 by field_simp, one_smul]

lemma flash {p₀ : Page} (ho : B.Tuned o p₀) (hclear : B.Axle)
    (hz : B.Allowed pin z)
    (hs : (B.slowPair false 1 (H+4)).Ok .base B.ω.σ (fun _ => s))
    (hc : (B.slowPair pin z H).Ok B.ω.sub 1 c)
    (hr : (B.slowPair pin z H).Ok B.ω.sub (B.ω.a^5) (r - B.ω.a^4 • c)) :
    B.Afterimage z (o.run 0) (o.run s) (o.drun z 0 c) (o.drun z s r) := by
  have v := B.slowPair_valid pin z H
  have g := B.slowPair_valid false 1 (H+4)
  obtain ⟨u,hu,hb,hc,k⟩ := normalize v hc hr
  have a0 := B.ω.a_pos
  have a1 := B.ω.a_sub.strict
  have small : Ev (B.ω.a ∈ Set.Ioo (0 : ℝ) 1) := by
    simp only [Set.mem_Ioo]
    ugrow [a0,a1]
  have col := ((ho.play (X := ℝ) (s := fun _ => 0) six_pos a0 a1
    g.fzero).2 hz (.inl rfl) (v.family hc)).medium
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · filter_upwards [hu,col.proper] with _ hu h
    simpa only [map_smul, inv_smul_smul₀ hu.ne'] using (h 0 ball_zero).smul u⁻¹
  · apply (col.lilt i).rescale (c := u⁻¹) (by ugrow [hb])
    filter_upwards [hu] with _ hu p
    rw [map_smul, Pi.smul_apply, film_smul, inv_smul_smul₀ hu.ne']
  · have pair := (ho.play (s := slack B.ω.a (fun _ => s)) six_pos
      (by ugrow [a0,B.ω.σ_pos]) (by ugrow [a0,B.ω.a_sub,B.ω.σ_sub])
      (background g hs)).2 hz (.inl rfl) k
    have d := (marked_pair (c := fun _ : ℝ => u • c)
      (r := fun _ => (u / B.ω.a^3) • r) (σ := B.ω.a)
      small (fun _ => s) i).grade hclear (pair.medium.lilt i)
    apply d.rescale (c := B.ω.a^3/u) (by ugrow [hb])
    filter_upwards [hu,a0] with _ hu ha p
    exact rescale_error hu.ne' ha.ne' z s c r i

end Encore

namespace Board.Dub

open Engine

variable [Tracks] [Cusp.Engine]
variable {o : Organ θ} {φ : Scalar} {m : Mode} {L : Rates B.nCols}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {b : Badge B.Ink} {x : Hy B.Ink} {v : Hy (Duo B.Ink)}
variable (h : B.Dub o φ m L X b x v)
include h

lemma premium (ha : b.award) (hc : Ev ((b.label false).3 = 0)) :
    ‖(v false).3‖ ≲[B.ω.sub] B.ω.a ^ b.precision := by
  have k := ModeReady.space_slow.mp ((h.rate 0).premium ha)
  refine Budget.Bound.trans (.of_ev_eq ?_) k.2
  filter_upwards [hc] with _ hc
  change _ = ‖(v false).3 - (b.mark B.ω false).3‖
  unfold Badge.mark
  split
  · change _ = ‖(v false).3 - B.ω.a ^ 4 • (b.label false).3‖
    rw [hc, smul_zero, sub_zero]
  · exact congrArg norm (sub_zero _).symm

lemma afterimage (ha : b.award) (hf : b.flash) {c : Hy (Duo (Slow θ))}
    (hl : Ev (∀ i, (b.label i).1 = c i))
    (hc : (B.slowSource m).Ok B.ω.sub 1 c) :
    B.Afterimage m.z (o.run 0) (o.run x.1) (o.drun m.z 0 c)
      (o.drun m.z x.1 (fun i => (v i).1)) := by
  obtain ⟨_, t⟩ := h.amp.tuned
  have hs : B.slowPair m.pin m.z θ.prominence = B.slowSource m := by
    simp [slowSource, Mode.depth, h.tangent]
  apply Encore.flash t h.seat.toAxle h.amp.admits.allowed
  · exact (B.slow_valid _).slice (p := 0) h.bed.slow (.of_forall Accent.ball_zero)
  · rw [hs]; exact hc
  · have k := (ModeReady.space_slow.mp ((h.rate 0).premium ha)).1
    simp only [Badge.precision, Badge.mark, hf, Mode.feed, Mode.channel,
      h.tangent, ite_true] at k
    rw [hs]
    apply (B.slow_valid _).congr k
    filter_upwards [hl] with _ hl
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, ← hl]
    rfl

end Board.Dub

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
