module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.SlackDecrease
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.BoxBound
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim

/-!
# The family argument

Following §3 of the manuscript, phrased in terms of slack.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)

namespace Family

namespace Layout

variable (F : Layout) {r : ℕ}

def t : ℕ := Fintype.card F.B

variable (P : F.Base → Set F.X) (b : F.Base)

/-- r-fold power over the parameter space. -/
def rel (r : ℕ) : Set (F.Ambient r) := {u | ∀ i, F.get i u ∈ P (F.par u)}

lemma mem_rel {u : F.Ambient (r+1)} :
    u ∈ F.rel P (r+1) ↔ F.prev u ∈ F.rel P r ∧ F.top u ∈ P (F.par u) := by
  change (∀ _, _) ↔ (∀ _, _) ∧ _
  simp_rw [get_prev]
  rw [Fin.forall_fin_succ,and_comm]
  rfl

/-- Y, living over b, has slack at most t − r if its defect can't be
improved by more than t − r through enlargement *anywhere in the power*. -/
structure Stage (Y : Set (F.Ambient r)) : Prop where
  irr : ZI Y
  sub : Y ⊆ F.rel P r
  over {u} : u ∈ Y → F.par u = b
  slack {V} : ZI V → Y ⊆ V → V ⊆ F.rel P r →
    F.T.defectZ Y - F.T.defectZ V ≤ F.t - (r : ℤ)

lemma initial : ∃ Y : Set (F.Ambient 0), F.Stage P b Y := by
  let u : F.Ambient 0 := Sum.elim (fun _ => 0) (Sum.elim b (fun _ => 0))
  refine ⟨{u},zi_singleton,fun _ _ i => Fin.elim0 i,?_,?_⟩
  · rintro _ rfl; rfl
  intro V _ hv _
  have d : dimZ V ≤ F.t := by
    apply (dimZ_mono (subset_univ _)).trans
    rw [dimZ_univ_pi_complex, Nat.card_eq_fintype_card]
    change Fintype.card ((Fin 0 × F.T.I) ⊕ (F.B ⊕ Fin 0 × F.J)) ≤ _
    simp [t]
  have := F.T.amp_mono hv
  unfold Tile.defectZ
  omega

lemma finalStage : ∃ r ≤ F.t, (∃ Y : Set (F.Ambient r), F.Stage P b Y) ∧
    ∀ Y' : Set (F.Ambient (r+1)), ¬ F.Stage P b Y' := by
  let s := {r | ∃ Y : Set (F.Ambient r), F.Stage P b Y}
  have hb : ∀ r ∈ s, r ≤ F.t := by
    rintro r ⟨Y,h⟩
    have := h.slack h.irr subset_rfl h.sub
    omega
  have ne : s.Nonempty := ⟨0,F.initial P b⟩
  have bd : BddAbove s := ⟨_,fun _ hr => hb _ hr⟩
  have k := Nat.sSup_mem ne bd
  exact ⟨_,hb _ k,k,fun Y' h => Nat.not_succ_le_self _ (le_csSup bd ⟨Y',h⟩)⟩

lemma exists_charge
    (hs : F.T.Spec) (hc : ZC (F.rel P (r+1))) (hs' : F.rel P (r+1) ⊆ F.room (r+1))
    (hb : ZC (P b)) {Y} (hy : F.Stage (r := r) P b Y)
    (last : ∀ Y' : Set (F.Ambient (r+1)), ¬ F.Stage P b Y')
    {Z} (hz : F.T.Opt (P b) Z) :
    ∃ V, F.T.Opt (F.rel P (r+1)) V ∧ F.Charge Y V Z := by
  have over {u} (hu : F.prev u ∈ Y) : F.par u = b := hy.over hu
  have sub : F.box Y Z ⊆ F.rel P (r+1) := by
    intro u hu
    rw [F.mem_rel,over hu.1]
    exact ⟨hy.sub hu.1,hz.subset hu.2⟩
  have irr := F.zi_box hy.irr hz.irr
  obtain ⟨V,hv,h,low⟩ := F.T.opt_min irr sub
  refine ⟨V,hv,hz.zc hb,hz.irr,?_⟩
  by_contra bad

  have hr : V ∩ F.prev ⁻¹' Y ⊆ F.top ⁻¹' P b := by
    intro u hu
    rw [← over hu.2]
    exact ((F.mem_rel P).mp (hv.subset hu.1)).2
  have drop := F.drop hs hy.irr hz hv.irr (hv.zc hc).zlc (hv.subset.trans hs') h hr bad

  have pre : Y ⊆ F.prev '' V := by
    rw [← F.prev_box (Y := Y) hz.nonempty]
    exact image_mono h
  have post : F.prev '' V ⊆ F.rel P r := by
    rintro _ ⟨u,hu,rfl⟩
    exact ((F.mem_rel P).mp (hv.subset hu)).1
  have bound := hy.slack (hv.irr.image F.morph_prev) pre post

  -- Then we can continue to the next stage, contradicting finality.
  refine last _ ⟨irr,sub,fun hu => over hu.1,?_⟩
  intro U hi h₁ h₂
  have := low U hi h₁ h₂
  omega

lemma bound_family [DegreeEstimates] (hs : F.T.Spec) (hb : ZC (P b))
    (n : ℕ) (h : ∀ r, 0 < r → r ≤ F.t + 1 →
      ZC (F.rel P r) ∧ F.rel P r ⊆ F.room r ∧ WeightBound deg (F.T.Opt (F.rel P r)) n) :
    WeightBound deg (F.T.Opt (P b)) n := by
  obtain ⟨r,hr,⟨Y,hy⟩,last⟩ := F.finalStage P b
  obtain ⟨hc,hs',hw⟩ := h (r+1) (by omega) (by omega)
  exact hw.cover (F.Charge Y)
    (fun _ => F.exists_charge P b hs hc hs' hb hy last)
    (fun _ hv => F.bound_charge hv.irr (hv.zc hc) hy.irr)
