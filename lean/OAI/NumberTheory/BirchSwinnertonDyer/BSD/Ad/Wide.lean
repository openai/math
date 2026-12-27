module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program.Warm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Fold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex

/-!
# Wide metric

API on all warm programs (not necessarily nice), for the cap
arguments. We use points in the wide completion `e.wide A`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H2 CAT H.Row Mat MeasureTheory

variable {e : Env} {A B C : Slot} [Live A] [Live B] [Live C]
  {x x' : Program e A} {y y' : Program e B}

namespace Program

/-- Point in the wide completion, for warm programs. -/
@[expose] def point (x : Program e A) := (e.wide A).take x

@[simp] theorem point_zero : point (0 : Program e A) = 0 := (e.wide A).take_zero

theorem point_shift (h : x.Warm) (s) : (x.shift s).point = H2.shift s x.point :=
  (e.wide A).take_shift s h

theorem point_sup (h : x.Warm) (k : x'.Warm) : (x ⊔ x').point = x.point ⊔ x'.point :=
  (e.wide A).take_sup h k

theorem point_inf (h : x.Warm) (k : x'.Warm) : (x ⊓ x').point = x.point ⊓ x'.point :=
  (e.wide A).take_inf h k

theorem vol_point (h : x.Warm) : e.cash (vol x.point) = x.v A.own :=
  (e.wide A).vol_take h

theorem gap_point (h : x.Warm) (k : x'.Warm) :
    e.cash (gap x.point x'.point) = fee A.own x x' := by
  rw [gap, map_sub, ← point_sup h k, vol_point (h.sup k), vol_point k, fee]

theorem call_point (h : x.Warm) (k : x'.Warm) (s) :
    e.cash (gap x.point (H2.shift s x'.point)) = fee A.own x (x'.shift s) := by
  rw [← point_shift k s, gap_point h (k.shift s)]

theorem point_le (h : x.Warm) (k : x'.Warm) :
    x.point ≤ x'.point ↔ fee A.own x x' = 0 := by
  rw [← gap_point h k, ← map_zero e.cash, Place.cash_inj, gap_eq_zero]

theorem point_eq (h : x.Warm) (k : x'.Warm) :
    x.point = x'.point ↔ Same A.own x x' := by
  rw [le_antisymm_iff, point_le h k, point_le k h]
  exact ⟨fun hh => ⟨h.pp, k.pp, hh.1, hh.2⟩, fun hh => ⟨hh.lr, hh.rl⟩⟩

private theorem dist_eq_calls {X Y : Type*}
    [Lattice X] [Shifted X] [MetricSpace X] [Loose X] [Tight X]
    [Lattice Y] [Shifted Y] [MetricSpace Y] [Loose Y] [Tight Y]
    {v w : X} {s t : Y}
    (h : ∀ r, gap v (H2.shift r w) = gap s (H2.shift r t))
    (k : ∀ r, gap w (H2.shift r v) = gap t (H2.shift r s)) :
    dist v w = dist s t := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← (near v w).area_sum, ← (near s t).area_sum]
  simp only [area, h, k]

theorem dist_point (h : x.Warm) (k : x'.Warm) (l : y.Warm) (m : y'.Warm)
    (hx : ∀ s, fee A.own x (x'.shift s) = fee B.own y (y'.shift s))
    (hy : ∀ s, fee A.own x' (x.shift s) = fee B.own y' (y.shift s)) :
    dist x.point x'.point = dist y.point y'.point := by
  apply dist_eq_calls <;> intro s
  · rw [← e.cash_inj, call_point h k, call_point l m, hx]
  · rw [← e.cash_inj, call_point k h, call_point m l, hy]

theorem dist_point_change {u : BasisChange B A} (hu : e.Ready u)
    (h : x.Warm) (k : x'.Warm) :
    dist (x.push u.mat).point (x'.push u.mat).point = dist x.point x'.point := by
  apply dist_point (h.change hu) (k.change hu) h k
  · intro s; rw [u.own, shift_push, fee_change h.pp (k.shift s).pp]
  · intro s; rw [u.own, shift_push, fee_change k.pp (h.shift s).pp]

theorem dist_point_perm (r : Reindex A B) (h : x.Warm) (k : x'.Warm) :
    dist (x.push (r.mat ℂ)).point (x'.push (r.mat ℂ)).point = dist x.point x'.point :=
  dist_point_change (ready_unitary (.perm r)) h k

theorem dist_point_ten (h : x.Warm) (k : x'.Warm) (l : y.Warm) (p : y.Atom) :
    dist (x.ten y).point (x'.ten y).point = dist x.point x'.point := by
  apply dist_point (h.ten l) (k.ten l) h k
  · intro s
    rw [Shape.own_mul, ← shift_ten k.pp.rep l.pp.rep,
      fee_ten_atom h.pp (k.shift s).pp p l.pp.fits, Place.weight_own]
  · intro s
    rw [Shape.own_mul, ← shift_ten h.pp.rep l.pp.rep,
      fee_ten_atom k.pp (h.shift s).pp p l.pp.fits, Place.weight_own]

theorem dist_point_ten' (h : x.Warm) (k : x'.Warm) (l : y.Warm) (p : y.Atom) :
    dist (y.ten x).point (y.ten x').point = dist x.point x'.point := by
  rw [← ten_swap h.pp.rep l.pp.rep, ← ten_swap k.pp.rep l.pp.rep,
    dist_point_perm _ (h.ten l) (k.ten l), dist_point_ten h k l p]

end Program

namespace Cloud

theorem gap_ofProg (h : x.Admitted) (k : x'.Admitted) :
    e.cash (gap (ofProg x) (ofProg x')) = x.fee A.own x' := by
  rw [gap, map_sub, ← ofProg_sup h k, vol_ofProg (h.sup k), vol_ofProg k, Program.fee]

theorem call_ofProg (h : x.Admitted) (k : x'.Admitted) (s) :
    e.cash (gap (ofProg x) (H2.shift s (ofProg x'))) = x.fee A.own (x'.shift s) := by
  rw [← ofProg_shift k s, gap_ofProg h (k.shift s)]

theorem dist_ofProg (h : x.Admitted) (k : x'.Admitted) :
    dist (ofProg x) (ofProg x') = dist x.point x'.point := by
  apply Program.dist_eq_calls <;> intro s
  · rw [← e.cash_inj, call_ofProg h k, Program.call_point h.toWarm k.toWarm]
  · rw [← e.cash_inj, call_ofProg k h, Program.call_point k.toWarm h.toWarm]

theorem ofProg_le (h : x.Admitted) (k : x'.Admitted) :
    ofProg x ≤ ofProg x' ↔ x.fee A.own x' = 0 := by
  rw [← gap_ofProg h k, ← map_zero e.cash, Place.cash_inj, gap_eq_zero]

theorem ofProg_eq (h : x.Admitted) (k : x'.Admitted) :
    ofProg x = ofProg x' ↔ Program.Same A.own x x' := by
  rw [← dist_eq_zero, dist_ofProg h k, dist_eq_zero, Program.point_eq h.toWarm k.toWarm]

end Cloud

namespace Program

open _root_.Filter Filter Topology

private theorem convex_closure {X : Type*}
    [Lattice X] [Shifted X] [MetricSpace X] [Loose X] [Tight X] [CAT0 X] (S : Set X)
    (hs : ∀ s v, v ∈ S → H2.shift s v ∈ S)
    (hl : ∀ v w, v ∈ S → w ∈ S → v ⊓ w ∈ S ∧ v ⊔ w ∈ S) :
    MixClosed (closure S) := by
  apply MixClosed.of_mid isClosed_closure
  intro v hv w hw
  rw [← closure_closure]
  refine map_mem_closure₂ (f:=mid) (by unfold Function.uncurry mid; fun_prop) hv hw
    (fun x hx y hy => ?_)
  have p {a b} (h : Fold x y a b) : a ∈ S ∧ b ∈ S := by
    induction h with
    | start => exact ⟨hx, hy⟩
    | sort _ ih => exact hl _ _ ih.1 ih.2
    | move _ _ ih => exact ⟨hs _ _ ih.1, hs _ _ ih.2⟩
  obtain ⟨_, _, k, l, -⟩ := (near x y).fold_mid (isMix_mid x y)
  exact isClosed_closure.mem_of_tendsto l (Eventually.of_forall fun n => subset_closure (p (k n)).1)

theorem thin_closure (h : x.Warm)
    (k : x.point ∈ closure (point '' {y : Program e A | y.Warm ∧ y.Thin A.own})) :
    x.Thin A.own := by
  refine Thin.closed fun r hr => ?_
  let f := fun z => gap x.point z + gap z x.point
  have hf : Continuous f := by unfold f gap; fun_prop
  obtain ⟨_, t, y, ⟨w, l⟩, rfl⟩ := mem_closure_iff.mp k {z | f z < r}
    (isOpen_lt hf continuous_const) (by simpa [f])
  refine ⟨y, l, h.pp, w.pp, ?_⟩
  rw [← gap_point h w, ← gap_point w h, ← map_add, Place.cash_le]
  exact le_of_lt t

/-- Thinness passes to geodesic interpolation in the wide metric. -/
theorem thin_mix (h : x.Warm) (h' : x'.Warm) {z : Program e A} (k : z.Warm)
    (hx : x.Thin A.own) (hx' : x'.Thin A.own)
    {t} (hz : z.point = mix t x.point x'.point) :
    z.Thin A.own := by
  apply thin_closure k
  rw [hz, ← mix_clip t]
  refine (convex_closure _ ?_ ?_).mix_mem (clip_mem t)
    (subset_closure ⟨_, ⟨h, hx⟩, rfl⟩) (subset_closure ⟨_, ⟨h', hx'⟩, rfl⟩)
  · rintro _ _ ⟨_, ⟨p, q⟩, rfl⟩
    exact ⟨_, ⟨p.shift _, q.shift _⟩, point_shift p _⟩
  · rintro _ _ ⟨_, ⟨p, q⟩, rfl⟩ ⟨_, ⟨r, s⟩, rfl⟩
    exact ⟨⟨_, ⟨p.inf r, q.inf s⟩, point_inf p r⟩,
      ⟨_, ⟨p.sup r, q.sup s⟩, point_sup p r⟩⟩

end Program
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
