module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ClassClosure
public import OAI.AlgebraicGeometry.ZilberPink.Availability.FractionRat

/-!
# TangentPlots to families of measurements

At a station, a uniformly bounded family of cases, together with
dyadic transport, is `Heard` if the back-transported measurements
are synced on every valid band.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid

variable [M : World] [Arith M] [BandRules M]

open ValuedLattice Matrix
variable {T : Type*} {k : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
variable {i j : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]

structure MeasurementSystem (k : ★ℝ) (v : ℕ) (N : ℕ → ℕ) (T : Type*) where
  huge : Huge k
  b : T → ValuedLattice (sLog k)
  β : T → ★ℝ
  d (t) : Measure k (β t) v N (b t)
  traffic : SynchronizedClass b

structure Steady (k : ★ℝ) (X : T → Case i) (G : T → GL i (★ℚ_[2])) : Prop where
  bound : ∃ m, ∀ t, (X t).Costs k m
  path (t) : Both Limited (G t)

variable {X : T → Case i} {G : T → GL i (★ℚ_[2])}
variable {Y : T → Case j} {H : T → GL j (★ℚ_[2])}

lemma Steady.good (h : Steady k X G) (t) : (X t).Good k := by
  obtain ⟨_,u⟩ := h.bound; exact (u t).good

lemma Steady.together (p : Steady k X G) (q : Steady k Y H) :
    ∃ m, (∀ t, (X t).Costs k m) ∧ ∀ t, (Y t).Costs k m := by
  obtain ⟨m,a⟩ := p.bound; obtain ⟨n,c⟩ := q.bound
  exact ⟨m ⊔ n,fun t => (a t).mono le_sup_left,fun t => (c t).mono le_sup_right⟩

variable [FrameIx i] [FrameIx j]

namespace MeasurementSystem
variable (s : MeasurementSystem k v N T)

def signals (X : T → Case i) (G : T → GL i (★ℚ_[2])) (J : Band) :
    ObjectFamily s.b (J.line i) :=
  fun t => untwist (G t) ((s.d t).run J (X t))

structure Heard (X : T → Case i) (G : T → GL i (★ℚ_[2])) : Prop
    extends Steady k X G where
  sync {J} : Valid k J → s.traffic.Sync (s.signals X G J)

variable {s}

lemma heard (h : Steady k X G) (m : ℕ)
    (sync : ∀ J, Wide k m J → s.traffic.Sync (s.signals X G J)) :
    s.Heard X G := by
  refine ⟨h, fun {J} v => ?_⟩
  obtain ⟨K,w,e⟩ := v.enlarge s.huge m
  refine ((sync _ w).restrict e).congr fun t => ?_
  rw [signals,restrict_untwist (h.path t) e,(s.d t).window w.valid e (h.good t)]
  rfl

namespace Heard

lemma sum (p : s.Heard X G) (q : s.Heard Y H) :
    s.Heard (fun t => (X t).sum (Y t)) (fun t => glSum (G t,H t)) := by
  obtain ⟨m,a,c⟩ := p.together q.toSteady
  have : Giant k := ⟨s.huge⟩
  refine ⟨⟨⟨m,fun t => (a t).sum (c t)⟩,fun t => (p.path t).sum (q.path t)⟩,
    fun v => ((p.sync v).pair (q.sync v)).congr fun t => ?_⟩
  symm
  unfold signals
  rw [(s.d t).sum v (p.good t) (q.good t), untwist_pair (p.path t) (q.path t)]

lemma move (p : s.Heard X G) {g : GL i (★ℚ_[2])} (h : Both Limited g) :
    s.Heard X (fun t => G t * g) := by
  refine ⟨⟨p.bound,fun t => (p.path t).mul h⟩,fun {J} v => ?_⟩
  refine ((p.sync v).pull (J.pMap (numerator g.val)) (v.line i)).congr fun t => ?_
  exact (untwist_mul (p.path t) h _).symm

lemma haze (p : s.Heard X G) {Z}
    (e : ∀ t, (X t).NearCases k (s.β t) v (Z t)) :
    s.Heard Z G := by
  obtain ⟨m,a⟩ := p.bound
  have : Giant k := ⟨s.huge⟩
  refine ⟨⟨⟨m,fun t => (a t).of_haze (e t)⟩, p.path⟩,
    fun w => (p.sync w).congr fun t => ?_⟩
  unfold signals
  rw [(s.d t).stable w (p.good t) ((a t).of_haze (e t)).good (e t)]

lemma regauge (p : s.Heard X G) {D : T → GL i (★ℝ)}
    (e : ∀ t, GaugeClose (Subpower k) (X t).D (D t)) :
    s.Heard (fun t => (X t).regauge (D t)) G := by
  obtain ⟨m,a⟩ := p.bound
  have : Giant k := ⟨s.huge⟩
  refine ⟨⟨⟨m,fun t => (a t).regauge (e t)⟩,p.path⟩,
    fun w => (p.sync w).congr fun t => ?_⟩
  unfold signals
  rw [(s.d t).regauge w (p.good t) (e t)]

variable {f : T → Matrix j i ℚ} {r : Matrix j i ℚ}

lemma into (q : s.Heard Y H) (p : Steady k X G)
    (e : ∀ t, (f t).map (Rat.castHom _) * (G t).val =
      (H t).val * r.map (Rat.castHom _))
    (sub : ∀ t, (X t).Into k (s.β t) (Y t) ((f t).map (Rat.castHom _))) :
    s.Heard X G := by
  obtain ⟨m,a,c⟩ := p.together q.toSteady
  refine heard p (N m) (fun J w => ?_)
  refine ((q.sync w.valid).pull (J.pMap (numerator (r.map (Rat.castHom _)))) (w.valid.line i)).congr ?_
  intro t
  symm
  unfold signals
  rw [← (s.d t).into_rat w (a t) (c t) (sub t)]
  exact untwist_square_pull (p.path t) (q.path t) (max_rat _) (max_rat _) (e t) _

lemma onto (p : s.Heard X G) (q : Steady k Y H)
    (e : ∀ t, (f t).map (Rat.castHom _) * (G t).val =
      (H t).val * r.map (Rat.castHom _))
    (sub : ∀ t, (X t).Onto k (s.β t) (Y t) ((f t).map (Rat.castHom _))) :
    s.Heard Y H := by
  obtain ⟨m,a,c⟩ := p.together q
  refine heard q (N m) (fun J w => ?_)
  refine ((p.sync w.valid).push (J.pMap (numerator (r.map (Rat.castHom _)))) (w.valid.line j)).congr ?_
  intro t
  symm
  unfold signals
  rw [← (s.d t).onto_rat w (a t) (c t) (sub t)]
  exact untwist_square_push (p.path t) (q.path t) (max_rat _) (max_rat _) (e t) _

end Heard
end MeasurementSystem
end OAI.AlgebraicGeometry.ZilberPink.Availability
