module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Descend lifts from the pocket band

For sewing emission work (ADS demit) from pocket coordinates back to
Cartesian coordinates. At the level of germs we can use uncharting
directly; here we want lifts on a whole band. We use the reader from `Locate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stitch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open Ultra Set

variable [Zoom]

variable {b : Ann K} {w : ℝ}

theorem lifts_unpocket (b : Ann K) : Lifts b.unpocket := by
  apply LiftsOn.pi
  have e (i : Fin 4) : Lifts (fun q : KV 4 => q i) := LiftsOn.id.apply i
  intro i
  fin_cases i <;> simp only [Ann.unpocket, Ann.x, div_eq_mul_inv]
  · exact ((e 0).mul (.const _)).mul (.const _)
  · exact ((e 1).mul (.const _)).mul (.const _)
  · exact (LiftsOn.const b.a).mul ((e 2).sub (.const _))
  · exact (e 3).mul (.const _)

variable [Geo.Locate]
variable {A R : Type} [Reps A R] {S : Set A}
variable {B R' : Type} [Reps B R'] {f : A × KV 4 → B}

/-- Descend a function with arbitrary spectators to the tube, if its pocket expression
has lifts. -/
theorem tube (r : b.Regular w)
    (hf : LiftsOn (fun z => f (z.1, b.pocketChart z.2)) (S ×ˢ b.pocketBand)) :
    LiftsOn f (S ×ˢ b.tube) := by
  have hg : LiftsOn (fun z => f (z.1, b.chart z.2)) (S ×ˢ b.band) := by
    have lx := LiftsOn.id (U := S ×ˢ b.band)
    refine (hf.comp (lx.fst.pair (lx.snd.post (lifts_unpocket b))) ?_).congr ?_
    · intro t ht
      refine ⟨ht.1, ?_⟩
      change b.pocket (b.unpocket t.2) ∈ b.band
      rw [r.pocket_unpocket]
      exact ht.2
    · intro t _
      change f (_, b.chart _) = _
      rw [r.pocket_unpocket]
  obtain ⟨rdr, hr⟩ := r.toRegular.exists_reader
  obtain ⟨m, hm⟩ := hg
  refine ⟨fun v => m (v.1, rdr v.2), ?_⟩
  rintro ⟨a,x⟩ hx y hy
  obtain ⟨q,hq,rfl,hv⟩ := hr x hx.2 hy.2
  exact @hm (a,q) ⟨hx.1,hq⟩ (y.1,rdr y.2) ⟨hy.1,hv⟩

variable [Zero B]

/-- Descend globally if also supported in a narrower tube. -/
theorem desc (r : b.Regular w)
    (hf : LiftsOn (fun z => f (z.1, b.pocketChart z.2)) (univ ×ˢ b.pocketBand))
    (supp : ∀ t, f t ≠ 0 → b.Near (b.pitch t.2)) :
    Lifts f := by
  have l : Lifts (fun t : A × KV 4 => |b.pitch t.2 - b.p₀|) :=
    ((LiftsOn.id.snd.post r.pitch_lifts).sub (.const _)).abs
  refine LiftsOn.glue₂ (DetectOn.lt l (.const b.wide))
    (DetectOn.lt (.const b.near) l) ?_ ((tube r hf).mono fun _ h => ⟨trivial,h.2⟩) ?_
  · intro t _
    have e : b.near < b.wide := by linarith only [r.near_small, r.near.pos]
    exact or_iff_not_imp_left.mpr (fun h => e.trans_le (le_of_not_gt h))
  · refine (LiftsOn.const 0).congr fun t ht => Eq.symm ?_
    by_contra h
    exact ht.2.not_ge (supp t h).le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stitch
