module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wage

/-!
# Motion along a toric note

Scalar and normal cohomology, rigidity, grazing alignment, and finding
an eligible deposit all use motion of labels under the toric frequency.
Here are the shared flow lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Note

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set

variable [Zoom]

/-- Angular primitive along an interval of compact times. -/
def advance (f : Note) (r : K) (x : Label K) :=
  ∫ᶻ t in x.t..x.t + r, f (x.atT t)

/-- Motion along a toric note. -/
def orbit (f : Note) (r : K) (x : Label K) : Label K :=
  (x.c,x.v,(x.θ + advance f.ω r x,x.ψ + advance f.Ω r x),x.t + r)

variable {D : Set K} {f : Note} {x : Label K} {w : ℝ}

/-- Sufficient law for the flow (see `sails`). -/
structure Sails (f : Note) (D : Set K) : Prop where
  lifts_ω : LiftsOn f.ω (slab D)
  lifts_Ω : LiftsOn f.Ω (slab D)
  toric_ω {x : Label K} : x ∈ slab D → toric f.ω x
  toric_Ω {x : Label K} : x ∈ slab D → toric f.Ω x

section
variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem pay_speed (hd : Buffered w (slab D)) (hf : Paid w (slab D) f) :
    Paid w (slab D) f.ω ∧ Paid w (slab D) f.Ω :=
  have h := hf.dif hd.iso Label.dc
  ⟨hf.sub (Paid.id.fst.mul h), h.neg⟩

theorem sails (hd : Buffered w (slab D)) (hf : Paid w (slab D) f)
    (ht : ∀ x ∈ slab D, f.toric x) : f.Sails D := by
  have h (z : Label K) (hz : z ∈ slab D) (a b) :
      difZ f (z.atAng a b) Label.dc = difZ f z Label.dc := by
    have i : HasDifZ (fun y => y) z Label.dc Label.dc := .id
    have hh : HasDifZ (fun y : Label K => y.atAng a b) z Label.dc Label.dc :=
      i.fst.pair (i.snd.fst.pair ((HasDifZ.const (a,b)).pair i.snd.snd.snd))
    symm
    apply HasDifZ.difZ
    refine (hh.comp (hf.holAt hd (a := z.atAng a b) hz)).congr ?_
    exact (disc_mem_nhdsZ w).mono fun y hy => ht y (hd hz hy) a b
  obtain ⟨ha,hb⟩ := pay_speed hd hf
  exact ⟨ha.lifts,hb.lifts,
    fun hx a b => by unfold ω; rw [ht _ hx a b, h _ hx],
    fun hx a b => by unfold Ω; rw [h _ hx]⟩

end

variable [IntegrationTheory]

section

variable {A R : Type} [Reps A R] {s : Set A}
variable {x : A → Label K} {r : A → K}

theorem lifts_advance (h : LiftsOn f (slab D)) (hr : LiftsOn r s)
    (hx : LiftsOn x s) (hm : MapsTo x s (slab D)) :
    LiftsOn (fun y => f.advance (r y) (x y)) s := by
  have ht := hx.snd.snd.snd
  apply liftsOn_boxZ ht (ht.add hr)
  refine h.comp (f := fun z : A × K => (x z.1).atT z.2) ?_ (fun _ hz => hm hz.1)
  let p := {z : A × K | z.1 ∈ s}
  have hy : LiftsOn (fun z => x z.1) p := hx.comp (LiftsOn.id.fst) (fun _ h => h)
  exact (hy.fst.pair (hy.snd.fst.pair (hy.snd.snd.fst.pair LiftsOn.id.snd))).mono
    fun _ hz => hz.1

theorem Sails.lifts (h : f.Sails D) (hr : LiftsOn r s)
    (hx : LiftsOn x s) (hm : MapsTo x s (slab D)) :
    LiftsOn (fun y => f.orbit (r y) (x y)) s :=
  hx.fst.pair (hx.snd.fst.pair
    (((hx.snd.snd.fst.fst.add (lifts_advance h.lifts_ω hr hx hm)).pair
      (hx.snd.snd.fst.snd.add (lifts_advance h.lifts_Ω hr hx hm))).pair
      (hx.snd.snd.snd.add hr)))

end

omit [IntegrationTheory] in
theorem lifts_time (h : LiftsOn f (slab D)) (hx : x ∈ slab D) :
    Lifts (fun t => f (x.atT t)) :=
  h.comp (f := x.atT) (.pair (.const _) (.pair (.const _) (.pair (.const _) .id)))
    fun _ _ => hx

theorem dif_advance (h : LiftsOn f (slab D)) (hx : x ∈ slab D) (r : K) :
    HasDifZ (fun t => f.advance t x) r 1 (f (x.atT (x.t+r))) := by
  intro p
  obtain ⟨q,hq⟩ := hasDifZ_primitive (a:=x.t) (b:=x.t+r) (lifts_time h hx)
    (subset_univ _) .univ p
  refine ⟨q, fun y hy hn => ?_⟩
  unfold advance
  dsimp only
  rw [← add_assoc]
  exact hq y hy hn

theorem Sails.dif (h : f.Sails D) (hx : x ∈ slab D) (r : K) :
    HasDifZ (fun t => f.orbit t x) r 1 (f.X (f.orbit r x)) := by
  refine .pair (.const _) (.pair (.const _) (.pair (.pair ?_ ?_) ?_))
  · let y := x.atT (x.t+r)
    have : f.ω (f.orbit r x) = f.ω y := h.toric_ω (x:=y) hx _ _
    rw [this, ← zero_add (f.ω y)]
    exact .add (.const _) (dif_advance h.lifts_ω hx r)
  · let y := x.atT (x.t+r)
    have : f.Ω (f.orbit r x) = f.Ω y := h.toric_Ω (x:=y) hx _ _
    rw [this, ← zero_add (f.Ω y)]
    exact .add (.const _) (dif_advance h.lifts_Ω hx r)
  · simpa using (HasDifZ.const x.t (x:=r) (v:=1)).add .id

theorem advance_add (h : LiftsOn f (slab D)) (ht : ∀ x ∈ slab D, f.toric x)
    (hx : x ∈ slab D) (r s : K) (g : Note) :
    f.advance (r+s) x = f.advance r x + f.advance s (g.orbit r x) := by
  have e : (fun t => f ((g.orbit r x).atT t)) = fun t => f (x.atT t) :=
    funext fun t => ht (x.atT t) hx _ _
  unfold advance
  rw [← add_assoc, e]
  exact (boxZ_add_k (b:=x.t+r) ((lifts_time h hx).mono (subset_univ _))).symm

theorem Sails.add (h : f.Sails D) (hx : x ∈ slab D) (r s : K) :
    f.orbit (r+s) x = f.orbit s (f.orbit r x) := by
  conv_lhs => unfold orbit
  rw [advance_add h.lifts_ω (fun _ => h.toric_ω) hx r s f,
    advance_add h.lifts_Ω (fun _ => h.toric_Ω) hx r s f, ← add_assoc, ← add_assoc x.ψ,
    ← add_assoc x.t]
  rfl

theorem advance_zero (h : LiftsOn f (slab D)) (hx : x ∈ slab D) :
    f.advance 0 x = 0 := by
  unfold advance
  rw [add_zero, boxZ_eq_unitZ ((lifts_time h hx).mono (subset_univ _)),
    Cart.content_k, sub_self, zero_smul]

theorem Sails.zero (h : f.Sails D) (hx : x ∈ slab D) :
    f.orbit 0 x = x := by
  unfold orbit
  rw [advance_zero h.lifts_ω hx, advance_zero h.lifts_Ω hx,
    add_zero, add_zero, add_zero]

section

variable {x : K → Label K} {r : K → K}

theorem arc_advance (h : LiftsOn f (slab D))
    (hr : Arc r) (hx : Arc x) (hm : MapsTo x delta (slab D))
    (hf : ∀ s ∈ Icc (0:K) 1,
      Arc (fun t => f ((x t).atT ((x t).t + r t * s)))) :
    Arc (fun t => f.advance (r t) (x t)) := by
  have e (a b s : K) : Cart.boxMap a (a+b) s = a+b*s := by
    change a+((a+b)-a)*s = _
    rw [add_sub_cancel_left]
  apply arc_boxZ hx.snd.snd.snd (hx.snd.snd.snd.add hr)
  · exact fun _ ht => (lifts_time h (hm ht)).mono (subset_univ _)
  · simpa only [e, unitZ_set_k] using hf

theorem Sails.arc (h : f.Sails D)
    (hr : Arc r) (hx : Arc x) (hm : MapsTo x delta (slab D))
    (hω : ∀ s ∈ Icc (0:K) 1,
      Arc (fun t => f.ω ((x t).atT ((x t).t + r t * s))))
    (hΩ : ∀ s ∈ Icc (0:K) 1,
      Arc (fun t => f.Ω ((x t).atT ((x t).t + r t * s)))) :
    Arc (fun t => f.orbit (r t) (x t)) :=
  hx.fst.pair (hx.snd.fst.pair
    (((hx.snd.snd.fst.fst.add (arc_advance h.lifts_ω hr hx hm hω)).pair
      (hx.snd.snd.fst.snd.add (arc_advance h.lifts_Ω hr hx hm hΩ))).pair
      (hx.snd.snd.snd.add hr)))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Note
