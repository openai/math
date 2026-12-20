module
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Trial
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Induced
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Hut
open Sheet C09 Weaver OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable (h : Hut W G a) {I : Type} [Fintype I] (x : NW) (t : I ↪ ℕ) {v : Ind I} {k : ℕ}

/-- Center full exit. -/
def crown (v : Ind I) (k : ℕ) :=
  W.νη.arr (h.L.shoot (ochre k) (rate.indWidth v x) (initial v.h))

lemma crown_on :
    h.crown x v k :ₒ W.η.ob (h.L.tape (ochre k) (rate.indWidth v x)).obj ⟶
      W.νη.ob ((h.kit x).full v k) := by
  rw [Kit.full, h.window]
  exact W.νη.arr_on (h.L.shoot_on ..)

lemma crown_mask {l r} (i : Set.Ico l r ⊆ Set.Ico 0 v.h) :
    (W.νη.arr ((h.kit x).project v k l r) ⊚ h.crown x v k).ker =
      h.L.mask (ochre k) (rate.indWidth v x) l r := by
  rw [crown, h.project x v k i,
    ← W.νη.arr_compT ((h.L.shoot_on ..).tgt.trans (h.L.move_on ..).src.symm),
    h.L.move_shoot (P := initial v.h) (Q := ⟨l,r⟩) _ _ _ i,
    h.L.tint_self, Arr.comp_id (h.L.shoot_on ..).src, ← W.νη.cut_kerT]
  exact h.L.shoot_ker ..

variable {A B : Atom I} (g : A.Grow B v k)

lemma removes_pos : Removes (.inr g.pos) (lift x g.e) := by
  constructor
  · rintro (_|i)
    · exact Sum.inl_ne_inr
    · exact fun e => g.ne i (Sum.inr.inj e)
  · rintro (⟨(i|j),_⟩|l) n
    · exact (range_lift_anc ..).mpr ⟨i,rfl⟩
    · exact (range_lift_spr ..).mpr (g.spr j)
    · exact (range_lift_ind ..).mpr ((g.image l).resolve_left (fun e => n (congrArg _ e)))

include g

lemma sec_grow {p : I → Pulse} (hp : ∀ i, (v.ask i).val x = p i) :
    (h.c x t B).sec ((B.leafEdges x).profile G) =
      (h.c x t A).expanded (ochre k) (rate.indWidth v x) ((A.leafEdges x).profile G)
        (fins G (A.probe x p)) := by
  have e : (fun j => (B.leafEdges x).profile G (.inr g.pos) (lift x g.e j)) =
      fins G (A.probe x p) := by
    funext j
    rcases j with (⟨(_|_),_⟩|_) <;>
      simp [fins, lift, Atom.leafEdges, Atom.waves, Atom.probe, g.bg, g.ind, hp]
  have s : (h.c x t B).slot (.inr g.pos) = h.L.tape (ochre k) (rate.indWidth v x) := by
    change h.L.tape (ochre (B.ink g.pos)) (rate.indWidth (B.ind g.pos) x) = _
    rw [g.ink, g.ind]
  rw [(h.c x t B).sec_peel_incident (removes_pos x g), h.pull_lift x t _ g.pres,
    Cloth.fiber, s, e, edge_lift]
  rfl

lemma out_grow :
    (h.c x t B).out (front x B) = h.crown x v k * (h.c x t A).out (front x A) := by
  rw [(h.c x t B).out_peel _ (removes_pos x g), h.pull_lift x t _ g.pres, front_lift]
  change h.crown x (B.ind g.pos) (B.ink g.pos) * (h.c x t A).out _ = _
  rw [g.ind, g.ink]

lemma pressure {ι : Type} [Fintype ι]
    (r : I → Pulse) (hr : ∀ i, (v.ask i).val x = r i)
    (Y : W.N.Ob) (p : Pens ι W.N.Cut)
    (ht : ∀ i, p.tgt i ≤ ((h.kit x).board t A * Y).full)
    {lo : ι → ℝ} (fit : Fits lo p.w v.h) :
    ((W.D ((h.kit x).board t A * Y).widen).restrict
        (· ≤ h.q x t A r * (W.νη.ob Y).full)).P
        (p.map W.νη.cut) (v.b + h.room.due x r) =
      len ((h.kit x).trial ((h.kit x).board t A) Y v k ((h.kit x).atom t B) p lo) := by
  let up := fun i => lo i + p.w i
  have cost : p.map W.νη.cut = fees lo up (W.νη.cut ∘ p.tgt) := by
    ext i
    · change p.w i = max (lo i + p.w i - lo i) 0; simp [fit.nonneg]
    · rfl
  have strike : v.b + h.room.due x r = rate.indWidth v x := by
    change v.b + ∑ i, toll x (r i) = _
    simp [Fees.indWidth, rate, hr]
  rw [cost, strike, h.q_map, asked]
  refine (h.c x t A).expanded_pressure (P := fins G (A.probe x r))
    (fun i => Packet.lsc_profile _ _) fit.disjoint ((h.kit x).board_apart_grow t g).symm
    (h.crown_on x) ?_ (h.loss x t A) ?_ ?_ ?_
    (q := fun i => (h.kit x).project v k (lo i) (up i))
    (fun i => Kit.exit_on ..)
    (fun i => h.crown_mask x (Set.Ico_subset_Ico (fit.lo_nonneg i) (fit.le i))) ht
  · rw [← h.canopy]
    exact (h.c x t A).out_integral _
  · rw [← h.out_grow x t g, ← h.sec_grow x t g hr]
    exact h.loss x t B
  · rw [← (h.kit x).board_grow t g]
    exact h.atom_le x t B
  · rw [← h.out_grow x t g, ← h.sec_grow x t g hr, h.atom, h.q_map, h.asked_zero]

omit g in
lemma trialLaw : h.room.TrialLaw where
  query_pressure x t _ _ _ _ g := h.pressure x t g

end OAI.NumberTheory.BSD.RADCOM.C10.Hut
