module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Covers
public import OAI.NumberTheory.Langlands.BlochKato.Boiler.Echo
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.Concave.MoreauSlope

/-!
# Controlled covers of regular points

A riser realizes a point with a joint slope bound converging after
scaling. Products of risers are risers in the presence of sharpness.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open Boiler EN Lab Filter _root_.MeasureTheory Topology TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {E : Engine B} {d : PosReal}
  {A U C : Lab finiteKit}
  {x : State (replica d E.X) A} {y : State (replica d E.X) U}
  {a b : ℝ} {u : RepSeq E.X A} {v : RepSeq E.X U}
  {σ τ : ℕ → ℝ}

structure Riser (E : Engine B) (x : State (replica d E.X) A) (a : ℝ)
    (u : RepSeq E.X A) (σ : ℕ → ℝ) : Prop where
  to_rep : RepTo u x
  still : ∀ᶠ n in UFrame.omega.f, Still E.free (u n) (σ n)
  scale : Tendsto (fun n => repScale d n * σ n) UFrame.omega.f (𝓝 a)

theorem still_push (D : E.free.Law) {x : State E.X A} (hx : Still E.free x a)
    (e : Gate A C) : Still E.free (push e x) a := by
  -- as for pushSlope internally to replication
  have g {f : Family E.X} (d : f.Law) (k : (f A).SlopeLe x a) :
      (f C).SlopeLe (push e x) a := by
    obtain ⟨m,v⟩ := d.map_push e k.mem
    refine ⟨m,k.nonneg,?_⟩
    intro z hz
    obtain ⟨mz,vz⟩ := d.map_push e.symm hz
    rw [v, ← vz, ← dist_push e.symm, push_symm_push]
    exact k.le mz
  exact ⟨g D.h hx.1, g D.v hx.2⟩

variable [ReplicaAPI]

lemma Riser.push (h : E.Riser x a u σ) (D : E.free.Law) (e : Gate A C) :
    E.Riser (push e x) a (fun n => push ((rep n).gate e) (u n)) σ :=
  ⟨h.to_rep.push e, h.still.mono (fun _ hx => still_push D hx _), h.scale⟩

lemma Riser.tens (h : E.Riser x a u σ) (k : E.Riser y b v τ) (D : Sharp E.free) :
    E.Riser (x ⊗ₑ y) (a+b) (fun n => repTens (u n) (v n)) (σ+τ) := by
  refine ⟨h.to_rep.tens k.to_rep, ?_, ?_⟩
  · filter_upwards [h.still,k.still] with n hx hy
    exact still_push D.law ((D.pair hx hy).mono (Real.sqrt_le_iff.mpr
      ⟨add_nonneg hx.nonneg hy.nonneg,
       by nlinarith only [mul_nonneg hx.nonneg hy.nonneg]⟩)) _
  · simpa [mul_add] using h.scale.add k.scale

lemma riser_zero (D : E.free.Law) (A d) :
    E.Riser (0 : State (replica d E.X) A) 0 (fun _ => 0) 0 :=
  ⟨repTo_zero .., .of_forall fun _ => still_zero D _, by simp⟩

variable [ReplicaFamilyAPI] [ReplicaGradesAPI]

theorem CoreLaw.exists_riser (H : E.CoreLaw)
    (hx : (((E.repl d).free A).mix 1 1).SlopeLe x a) :
    ∃ c ≤ a, ∃ u σ, E.Riser x c u σ := by
  have := H.cone
  obtain ⟨u, hu, h⟩ := ((H.recovers_free A d).mix one_pos one_pos).exists_lift_slope hx.mem
  obtain ⟨σ,hs,hl⟩ := h hx.regular
  exact ⟨_,hx.ascSlope_le,u,σ, repUR_realizes.mp hu.realizes,
    hs.mono (fun _ hn => still_of_mix H.free hn), hl⟩

theorem Riser.covers (h : E.Riser x a u σ) (H : E.CoreLaw) :
    x ∈ ((E.repl d).free A).dom ∧ E.Covers x u := by
  have := H.cone
  have r := H.recovers_free A d
  have l := repUR_realizes.mpr h.to_rep
  have f := r.h.lifts_of_slopeLe l h.scale (h.still.mono fun _ hn => hn.1)
  have g := r.v.lifts_of_slopeLe l h.scale (h.still.mono fun _ hn => hn.2)
  exact ⟨⟨f.fin,g.fin⟩, Covers.of_lifts ⟨f,g⟩⟩

theorem CoreLaw.pair_mem (H : E.CoreLaw) (D : Sharp E.free)
    (hx : (((E.repl d).free A).mix 1 1).SlopeLe x a)
    (hy : (((E.repl d).free U).mix 1 1).SlopeLe y b)
    (e : Gate (A.prod U) C) :
    push e (x ⊗ₑ y) ∈ ((E.repl d).free C).dom ∧
    push e (x ⊗ₑ 0) ∈ ((E.repl d).free C).dom := by
  obtain ⟨_,_,_,_,h⟩ := H.exists_riser hx
  obtain ⟨_,_,_,_,k⟩ := H.exists_riser hy
  exact ⟨(((h.tens k D).push D.law e).covers H).1,
    (((h.tens (riser_zero D.law U d) D).push D.law e).covers H).1⟩

end OAI.NumberTheory.Langlands.BlochKato.Engine
