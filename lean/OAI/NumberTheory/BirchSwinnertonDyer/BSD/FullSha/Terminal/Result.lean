module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Margin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.VerticalAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.EvalAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Contest.Sound

/-! # Terminal assembly

This file applies the soundness of a contest to the marker playback,
and rules out simultaneous maskability and collision.
A collision gives two blends of vertical leaves that are close in d₁,
one for the active labels and one for the zero labels. Maskability at
every scale would bound the contest action from above on each active
leaf, hence on the active blend by convexity. The challenge gives a
lower bound on the zero blend. At sufficiently large stages the gap
exceeds the variation allowed by the Lipschitz estimate for the action. -/

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.FullSha.Terminal

variable {A : Arith.{u}}

open Filter Obs
variable {K₀ : Level} {k : Knob} {s : Stage k} {T : Tape A}

section Collision
variable [Shifts A] {K : Level} {h : K₀ ≤ K} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {V M : A.C} {C : Contest V M ι}
variable {π : Gate V M} {σ : M ≅ M}
variable {Q Q₀ : Pins K p → SimpleScore (Cut V)}

/-- A pin palette. Charges are clear, and invariant under
the event gates. -/
private structure Palette (s : Stage k) (U : ι → Gate V M)
    (Q : Pins K p → SimpleScore (Cut V)) : Prop where
  ink : s.InkOK Q
  clear : ∀ v, (Q v).Clear
  stable : ∀ i v, (U i).Fixes (Q v)

variable [H.Good A] [T.Good] [T.Detection]
variable [Neutral V]

private def leaf (s : Stage k) (Q : Pins K p → SimpleScore (Cut V))
    (x : SimpleScore (Cut V)) : Prop :=
  ∃ z > 0, x = spend (Region.pins A K p) Q s.qWidth (s.P ^ (-20:ℝ)) z

variable {x : SimpleScore (Cut V)} [Neutral M]

omit [Fintype ι] in
/-- Obtain a vertical series realizing each palette leaf. -/
private theorem Palette.realize {U : ι → Gate V M} (P : Palette s U Q) (hx : leaf s Q x) :
    ∃ D : Series T V,
      x = D.flag ∧
      Vertical Q s.qWidth (s.P ^ (-20:ℝ)) (s.P ^ (-5:ℝ)) D ∧
      ∀ i, D.Admits (U i) := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨D,rfl,hD⟩ := exists_vertical T Q P.clear s.qWidth_pos.le
    P.ink.lower
    (fun v => (P.ink.upper v).trans (SimpleScore.const_mono
      (neg_nonpos.mpr s.tint_pos.le)))
    (η := s.P ^ (-20:ℝ)) (ε := s.P ^ (-5:ℝ))
    (by positivity) (Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num)) hz
  exact ⟨D,hD.flag.symm,hD,fun i => hD.admits (P.stable i)⟩

/-- Cold propagation uses the vertical invariance. -/
private theorem cold (g : C.Advantage s π σ) (P : Palette s C.U Q)
    (hπ : ∀ v, π.Fixes (Q v)) (hx : Hull (leaf s Q) x) :
    C.Cold T K π x := by
  induction hx with
  | leaf h =>
    obtain ⟨D,rfl,hD,had⟩ := P.realize (T := T) h
    exact g.cold hD.rules had (hD.admits hπ)
  | branch _ _ _ _ _ ih₁ ih₂ =>
    exact (C.sound T K).mix_cold ih₁ ih₂ _ _

/-- Hot propagation uses landing and the fee bounds. -/
private theorem hot (land : Landing K₀ T s)
    (hu : K.Unram p) (hp : s.P ≤ Real.log p.val) (hp' : Real.log p.val ≤ 2*s.P)
    (g : C.Advantage s π σ) (P : Palette s C.U Q)
    (hb : Band s Q T h C.e C.U C.Y)
    (hx : Hull (leaf s Q) x) :
    C.Hot T K s x := by
  induction hx with
  | leaf hx =>
    obtain ⟨D,rfl,hD,had⟩ := P.realize (T := T) hx
    obtain ⟨c,t,r,err,dest,hL,hR,he⟩ :=
      land K h p hu hp hp' V C.mass_V Q P.ink P.clear D hD hb.under
    refine g.hot hD.rules had hL ?_ ?_ hR
    · rw [P.ink.mass_slot c T C.mass_V]
      exact he
    · rw [P.ink.mass_slot c T C.mass_V]
      exact hb.mask c
  | branch _ _ ha hb' hab ih₁ ih₂ =>
    exact (C.sound T K).mix_hot ih₁ ih₂ ha hb' hab

/-- Hot and cold cannot collide, by the strict numerical margin. -/
private theorem reject (land : Landing K₀ T s) (margin : Margin s)
    (hu : K.Unram p) (hp : s.P ≤ Real.log p.val) (hp' : Real.log p.val ≤ 2*s.P)
    (g : C.Advantage s π σ)
    (P : Palette s C.U Q) (P₀ : Palette s C.U Q₀)
    (hπ : ∀ v, π.Fixes (Q₀ v))
    (hc : Collide s (Region.pins A K p) Q Q₀) :
    ¬ Band s Q T h C.e C.U C.Y := by
  intro hb
  obtain ⟨x,x₀,hx,hx₀,hxx⟩ := hc
  exact not_lt_of_ge hxx ((C.sound T K).separate margin g
    (hot land hu hp hp' g P hb hx) (cold g P₀ hπ hx₀))

end Collision

section Playback
variable [T.Base] {D : BitDeck A}
variable {ι : Type} [Fintype ι] {Γ Y : Type} [BitSpace Γ] [BitSpace Y] [AddCommGroup Y]
variable {tick : ZMod s.r →+ Y} {W : SimpleScore (Cut (D.obj (Y × ZMod s.r)))}
variable (e : Events A ι) (b : Broadcast D (T.obj 1) tick W) (f : ι → Cassette s Γ → Y)

/-- Core playback contest, before any spectator extension. -/
private def play : Contest (D.mark (T.obj 1) (Cassette s Γ)) (D.obj (Y × ZMod s.r)) ι where
  e := e
  U := fun i => D.shift (T.obj 1) (ZMod s.r) (f i)
  Y := W
  cap := 4*s.L
  ε := s.P ^ (-5:ℝ)
  mass_V := by simp [BitDeck.mark]
  mass_M := D.mass_obj _
  rational := b.rational
  lower := b.nonneg
  upper := b.cap.trans (SimpleScore.const_mono (by linarith [s.L_pos]))
  cap_nonneg := by positivity
  ε_pos := by positivity

/-- Challenge by the bump-spin pair. -/
private theorem playback (he : e.θ = s.θ)
    (hf : ∀ i a r c, f i (a,r+c) = f i (a,r) + if e.side i then tick c else 0) :
    (play e b f).Advantage s (D.bump (T.obj 1) s Γ Y) (D.spin s tick) where
  θ := he
  cap := rfl
  ε := rfl
  signal := b.signal
  cost := b.cost
  challenge := (play e b f).challenge_of_score fun i =>
    D.bump_shift_score (T.obj 1) tick (e.side i) (f i) (hf i) W (b.bump Γ)

variable [AddCommGroup Γ] {K : Level} {p : Nat.Primes}

/-- Tag labels, both hot (tilted) and cold (blank), are palettes. -/
private theorem labels {R : A.C} (hR : mass R = 1)
    (q : Pins K p → (Fin s.m → ℤ) →+ Γ) (a : Fin s.m → ℤ) :
    Palette s ((play e b f).after R hR).U (fun v => D.label (T.obj 1) (q v) a) where
  ink := ⟨fun v => (D.clear_label _ (q v) a).rational,
    fun _ => D.label_lower _ _ _, fun _ => D.label_upper _ _ _⟩
  clear _ := D.clear_label _ _ _
  stable i v := (D.shift_fixes_label (T.obj 1) (q v) a (ZMod s.r) (f i)).after R

end Playback

/-- At sufficiently advanced stages, marker collision, broadcast and
horizontal maskability cannot coexist. -/
public theorem eventually_sound (K₀ : Level)
    {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]
    (D : BitDeck A) :
    ∀ᶠ k in huge, ∀ᶠ s in k.life, Sound K₀ T D s := by
  filter_upwards [eventually_landing K₀ T] with k hk
  filter_upwards [hk, eventually_margin k] with s land margin
  intro K h p hu hp hp' ι _ e he Γ _ _ q a hc Y _ _ tick W b f hf R _ hR
  exact reject land margin hu hp hp' ((playback e b f he hf).after hR)
    (labels e b f hR q a) (labels e b f hR q 0)
    (fun v => (D.bump_fixes_label (T.obj 1) (q v) Y).after R) hc

end BSD.FullSha.Terminal

end OAI.NumberTheory.BirchSwinnertonDyer
