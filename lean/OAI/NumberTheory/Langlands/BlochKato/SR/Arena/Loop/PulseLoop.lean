module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Beat
public import OAI.NumberTheory.Langlands.BlochKato.SR.Volume
import OAI.NumberTheory.Langlands.BlochKato.SR.Encore
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.BlochKato.SR.Reliable

/-!
# Passing venue bounds to arena increments

Sufficiency criteria for capital.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Arena.Loop

variable {A : Arena T} (l : A.Loop)
include l

lemma collect {φ : ∀ i, T.W i a → ℝ} {C} (h : ∀ i, BoundSpeed (φ i) C) :
    Warp (l.tracks a) (A.g.o a) φ (A.collect φ) where
  speed := ⟨_,h⟩
  tends {x u} hx := by
    have v := (l.tracks a x (A.g.o a)).const_mul C
    have t : Tendsto (fun i => φ i (A.rough a x i) - φ i (A.rough a (A.g.o a) i)) T.U.f
        (𝓝 (A.collect φ x)) :=
      limit_of_bounds v.neg v (.of_forall fun i => abs_le.mp (h i _ _))
    apply t.congr_dist
    have d := (((l.tracks a).realizes ..).mp hx).const_mul C
    rw [mul_zero] at d
    refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) d
    rw [dist_comm,dist_sub_right,Real.dist_eq]
    exact h i _ _

lemma collects {φ : ∀ i, T.W i a → ℝ} {C} (h : ∀ i, BoundSpeed (φ i) C) :
    A.Collects φ (A.collect φ) C :=
  let w := l.collect h
  ⟨w.origin,w.bound h, fun _ _ _ _ hu hv =>
    w.diff (((l.tracks a).realizes ..).mpr hu) (((l.tracks a).realizes ..).mpr hv)⟩

variable (b : A.toVenue.Beat)

include b

lemma rhythm : l.Rhythm where
  bass o := l.collect (b.bass o)
  delta {a} o q h v := by
    obtain ⟨_,g⟩ := h.axis
    obtain ⟨_,r⟩ := h.rel
    have d : Warp (l.tracks a) (A.g.o _)
        (fun i x => if v then 0 else q.fill * A.s.vac * A.s.P *
          A.toVenue.axis o i (q.axis i) x)
        (fun x => if v then 0 else q.fill * A.s.vac * A.s.P * A.axis o q.axis x) := by
      cases v
      · exact (l.collect (b.horiz o g)).mul _
      · exact Warp.const _ _ 0
    exact (d.add (l.collect (b.rel o v (h.nonneg none) (h.short none) r))).add
      (Warp.sum fun j _ => l.collect
        (b.priv o v (h.nonneg (some j)) (h.short (some j)) (h.priv j) (q.meter j)))
  quiet {a} o v x := by
    have c : A.Collects _ (A.relative o v 0 (0 : Brush T (T.reg · a))) _ :=
      l.collects (b.rel o v le_rfl zero_short Brush.limited_zero)
    have e := c.lip x (A.g.o a)
    rw [c.center,sub_zero,mul_zero,zero_mul,abs_nonpos_iff] at e
    rw [A.delta_no_priv]
    change (if v then 0 else ((0 : unitInterval) : ℝ) * _ * _ * _) +
      A.relative o v 0 0 x = 0
    simp [e]


omit l b in
/-- Consequences on a loop used before knowing it has stable grove laws. -/
structure Live (l : A.Loop) : Prop where
  beat : A.toVenue.Beat
  loud : l.Loud
  capital : A.Capital
  broadcast : A.Broadcast

theorem live (zero : ∀ o (a : T.R), A.Guarantees o (0 : Edit T a) 0)
    (faithful : ∀ {a : T.R} o {q : Edit T a} (_ : q.Valid) N extra,
      (A.render o q N extra).Faithful) :
    l.Live := by
  let s : l.Loud := ⟨l.rhythm b,faithful⟩
  have br := s.broadcast zero
  refine ⟨b,s,?_,br⟩
  exact {
    gates := l.good.reliable
    horiz := fun o _ _ g => l.collects (b.horiz o g)
    rel := fun o v _ _ _ p q g => l.collects (b.rel o v p q g)
    priv := fun o v _ _ _ M p q g => l.collects (b.priv o v p q g M)
    cost := fun o _ h v x => by
      have t := (s.change o h v).val x
      cases v <;> exact t
    reserve := fun o _ _ _ h => br.editedReserve l.good o h
    loaded := fun o _ h _ _ _ _ => s.loaded o h
  }

end Arena.Loop
end OAI.NumberTheory.Langlands.BlochKato.SR
