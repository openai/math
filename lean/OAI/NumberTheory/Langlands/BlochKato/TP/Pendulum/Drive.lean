module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.Curtain.Play
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.Swing

/-!
# Swinging: instantiate width laws

* Projection is by keeping fewer axes active, so it commutes with
  any coefficient operator on solutions.
* Spectator splittings also commute with any coefficient operator.
  Indeed, on **active** coordinates they're given by linear maps
  between scalar clouds; and these are automatically real linear.

Such commutations are why `Arm`s (modules with an operator)
worked in place of just modules throughout.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum

-- Assembling the intertwiner for a splitting
private lemma join {R : Type} [Ring R] (A B C : Arm R) (f : A.X →ₗ[R] C.X) (g : B.X →ₗ[R] C.X)
    (bij : Function.Bijective (f.coprod g))
    (hf : ∀ x, f (A.turn x) = C.turn (f x))
    (hg : ∀ x, g (B.turn x) = C.turn (g x)) :
    ∃ e : (A.X × B.X) ≃ₗ[R] C.X,
      (∀ x, e ((A.prod B).turn x) = C.turn (e x)) ∧ ∀ y, e (0, y) = g y := by
  refine ⟨LinearEquiv.ofBijective _ bij, fun x => ?_, fun y => ?_⟩
  · change f (A.turn x.1) + g (B.turn x.2) = C.turn (f x.1 + g x.2)
    rw [hf, hg, map_add]
  · change f 0 + g y = _
    rw [map_zero, zero_add]

open Studio Gait
attribute [local instance] ACloud.real

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} [Fintype J] {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E) (r : Echo.Radar K J) (S : Finset (Place ℚ))

open Capstone.X Palace Studio.RR REC

variable
  {B T r S}
  {d e : Desk K} {A A' : Finset ℕ} {i : ℕ}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

private lemma plays (h : Legal d D.b S A) : d.Plays D S :=
  ⟨h.valid, h.base, h.stamp⟩

private lemma pole (x : Pole K) : (atPole d i x).v i = x := by
  simp [atPole]

private lemma step (h : Legal d D.b S A) (hi : i ∉ A)
    {x z : Pole K} (hx : 0 < D.b i + mass x) (hz : 0 < D.b i + mass z) (le : x ≤ z) :
    Width.Step D S A i (atPole d i x) (atPole d i z) where
  src := plays (h.atPole hx)
  dst := plays (h.atPole hz)
  many := h.card
  idle := hi
  off j hj := by simp [atPole, Finsupp.update_apply, hj]
  le := by rwa [pole, pole]

end

variable
  (pr : ∀ d : Desk K, d.Plays D S → Recovery (d.orchestra B T r))
  (w : Width.Law B T S r)
  {M : Matrix J J ℝ} {f : Spin (fun d => d.orchestra B T r) D.b S}

local notation "solutions" => Sol (fun d => d.orchestra B T r)

private lemma active_ext (pr : Recovery (d.orchestra B T r)) {u v : solutions d A}
    (eq : ∀ s : ℕ × ℕ, s.1 ∈ A → d.chord B T r A u s = d.chord B T r A v s) :
    u = v := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ A
  · funext k j
    exact congrArg (fun z => (z j).val) (eq (x, k) hx)
  · have zero (z : solutions d A) : z.val x = 0 :=
      ((pr.ready A).tame.mp z.property).2.1 x hx
    exact (zero u).trans (zero v).symm

include pr

section
variable (tunes : ∀ {d : Desk K} {A : Finset ℕ}, Legal d D.b S A →
  Tuning (d.chord B T r A) (d.chord B T r A) M (arm f d A).turn)
include tunes

private lemma shrink (h : Legal d D.b S A) (h' : Legal d D.b S A') (sub : A' ⊆ A) :
    (arm f d A).Turns (arm f d A') := by
  have pr := pr d (plays h)
  have bij := pr.bijOn sub h'.card
  let p : solutions d A →ₗ[T.target.R] solutions d A' :=
    ((d.concerto B T r).keep A').restrict (fun _ hz => bij.mapsTo hz)
  refine ⟨LinearEquiv.ofBijective p bij.bijective, fun z => ?_⟩
  refine active_ext pr (fun s hs => ?_)
  have note (v) : d.chord B T r A' (p v) s = d.chord B T r A v s := by
    refine funext fun j => Subtype.ext ?_
    change (d.concerto B T r).keep A' v.val s.1 s.2 j = _
    rw [Concerto.keep_apply, ite_eq_left hs]
    rfl
  exact (note _).trans ((tunes h z s).trans
    ((tunes h' (p z) s).trans (congrArg (mix M) (note z))).symm)

private lemma rise (h : Width.Step D S A i d e) (z) :
    w.rise h ((arm f d A).turn z) = (arm f e A).turn (w.rise h z) := by
  have left : Legal d D.b S A := ⟨h.src.b, h.src.seats, h.src.toValid, h.many⟩
  have right : Legal e D.b S A := ⟨h.dst.b, h.dst.seats, h.dst.toValid, h.many⟩
  refine active_ext (pr _ h.dst) (fun s hs => ?_)
  let p : (B.cloud T (d.page s.1 s.2)).tame →ₗ[T.target.R] (B.cloud T (e.page s.1 s.2)).tame :=
    (B.rise T _ _).restrict (fun _ hx => w.tame h hs _ hx)
  have note (v) : e.chord B T r A (w.rise h v) s = p ∘ d.chord B T r A v s := rfl
  refine (note _).trans ((congrArg (fun u => p ∘ u) (tunes left z s)).trans ?_)
  refine Eq.symm ((tunes right _ s).trans ((congrArg (mix M) (note z)).trans ?_))
  exact mix_map p (ACloud.map_act _ _ p) M (d.chord B T r A z s)

include w

private lemma couple (h : Legal d D.b S A) (hi : i ∉ A) {x y z : Pole K}
    (s : Split (D.b i) x y z) :
    let a t := arm f (atPole d i t) A
    ∃ (step : Width.Step D S A i (atPole d i y) (atPole d i z))
      (e : ((a x).X × (a y).X) ≃ₗ[T.target.R] (a z).X),
      (∀ u, e (((a x).prod (a y)).turn u) = (a z).turn (e u)) ∧ ∀ v, e (0, v) = w.rise step v := by
  intro a
  have l := step h hi s.left s.top s.le₁
  have r := step h hi s.right s.top s.le₂
  exact ⟨r, join (a x) (a y) (a z) (w.rise l) (w.rise r)
    (w.bijective l r (by rwa [pole, pole, pole])) (rise pr w tunes l) (rise pr w tunes r)⟩

private lemma swingOf : Swing f where
  shrink := shrink pr tunes
  spectator h _ hi := {
    split := by
      intro x y z s
      obtain ⟨_, e, eq, _⟩ := couple pr w tunes h hi s
      exact ⟨e, eq⟩
    cancel := by
      intro x x' y z s s'
      obtain ⟨_, e, eq, right⟩ := couple pr w tunes h hi s
      obtain ⟨_, e', eq', right'⟩ := couple pr w tunes h hi s'
      exact Arm.cancel e e' eq eq' fun v => (right v).trans (right' v).symm
  }
end

include w

private lemma swing
    (tunes : ∀ (d : Desk K) A hd, Tuning (d.chord B T r A) (d.chord B T r A) M (f d A hd)) :
    Swing f :=
  swingOf pr w (M := M) fun h => by rw [arm_turn f h]; exact tunes _ _ _

theorem drive : Curtain B T r S where
  law := by
    apply (swing pr w (M := 0) (f := fun _ _ _ => 0) ?_).law
    intro d A _ z s
    rw [LinearMap.zero_apply, map_zero, zero_mix]
    rfl
  rotary _ _ t := (swing pr w t).rotary

end OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum
