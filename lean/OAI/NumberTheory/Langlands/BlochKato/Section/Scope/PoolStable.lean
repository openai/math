module

import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.BlochKato.Section.Stable
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Pool
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI

/-!
# Small pools are stable
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet Mark _root_.Filter Topology

namespace Scope

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W]
  [MulAction Sym W] {R : Scope L W}

open scoped Pointwise

/-- Room support from lattice support and induced action. -/
theorem Valid.supported [RoomAPI] [ActionAPI] (h : R.Valid) (i : R.Invariant Sym)
    (l : ∀ v : W, Supported v) (x : R.Room) : Supported x := by
  obtain ⟨y,m,t⟩ := mem_closure_iff_seq_limit.mp (h.fm.dense_pt x)
  have k := h.induced Sym i
  have a (n) : Supported (y n) := by
    obtain ⟨v,-,e⟩ := m n
    rw [← e]
    exact (l v).map _ fun g => (k.smul_pt g v).symm
  obtain ⟨s,b,c⟩ := (supported_pi (Cardinal.mk_nat.trans_le Cardinal.aleph0_le_continuum)).mpr a
  refine ⟨s,b,fun g e => ?_⟩
  have iso : Isometry ((g • ·) : R.Room → R.Room) := Isometry.of_dist_eq (k.dist_smul g)
  exact tendsto_nhds_unique ((iso.continuous.tendsto x).comp t)
    (t.congr' (.of_forall fun n => congrFun (c g e).symm n))

namespace Pool

variable [MulAction Circuit W] [CutOK L] {P Q : R.Pool}

omit [MulAction Circuit W] [CutOK L] in
theorem TensorLaw.tiles (h : P.TensorLaw) : Tiles P.set P.tensor :=
  ⟨h.tensor_zero, h.zero_tensor, h.tensor_dist⟩

namespace Valid

variable [SunAPI]

omit [MulAction Sym W] [MulAction Circuit W] in
theorem sun_extend (r : R.Valid) (x : Score2 L) (a) {t : ℝ} (ht : 0 < t) (kt : t ≤ 1) :
    ∃ b, interp 0 (R.sun (x.scale b)) t = R.sun (x.scale a) := by
  let u := max a 0
  have hu : 0 ≤ u := le_max_right ..
  refine ⟨u/t, ?_⟩
  rw [← Score2.dilate_eq, ← Score2.dilate_eq]
  have e : interp 0 (dilate (u/t) x) t = dilate a x := by
    rw [interp_zero_left _ ht.le kt, dilate_dilate _ ht.le (div_nonneg hu ht.le),
      mul_div_cancel₀ _ ht.ne']
    exact dilate_clamp ..
  rw [← e]
  symm
  apply eq_interp ht.le kt
  · rw [r.sf.sun_norm, dist_interp_left _ _ ht.le kt, dist_comm 0 (R.sun _),
      r.sf.sun_norm, dist_comm 0]
  · refine (r.sf.sun_dist ..).trans ?_
    rw [dist_interp_right _ _ ht.le kt, dist_comm 0 (R.sun _), r.sf.sun_norm, dist_comm 0]

variable (h : P.Valid) (r : R.Valid)
include h r

theorem raySpan : RaySpan P.set where
  closed := h.closed
  convex := h.convex
  zero := h.zero_mem
  spans _ c v k := by
    refine h.hull (k ⟨h.zero_mem, fun _ _ _ => ⟨0,h.zero_mem,interp_self ..⟩⟩) ?_ c v
    intro x hx a
    refine k ⟨h.sun_mem hx a, ?_⟩
    intro t ht kt
    obtain ⟨b,e⟩ := sun_extend r x a ht kt
    exact ⟨_,h.sun_mem hx b,e⟩

variable (l : ∀ x : R.Room, Supported x)
include l

theorem stable : Stable P.set P.tensor :=
  ⟨h.toTensorLaw.tiles,
    ⟨R.liftAction_dist Sym,R.liftAction_zero Sym,h.symm,fun _ => l _⟩, h.raySpan r⟩

theorem unique_tensor (k : Q.TensorLaw) (e : P.set = Q.set)
    {x y} (hx : x ∈ P.set) (hy : y ∈ P.set) (d : Apart x y) :
    P.tensor x y = Q.tensor x y :=
  (h.stable r l).unique (e.symm ▸ k.tiles) hx hy d

end Valid
end Pool
end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
