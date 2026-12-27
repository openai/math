module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Draft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig.Station

/-!
# From sails to late joins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Real Filter
open Rig
namespace Keel

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {ℓ : ℝ} {bw : ι → ℝ} {A B : Sample p}

def Broad (T : Sail A) (ℓ : ℝ) (bw : ι → ℝ) (U H : ℝ) : Prop :=
  ∀ (r : Pattern T) (l : r.grid.Loc), l.Ordinary → ∀ i ∈ A.block,
    Breeze ℓ (bw i) l.x U H (r.wind l i)

lemma of_template (T : Template A ℓ bw) :
    ∃ H, Broad T.sail ℓ bw T.bound H := by
  have e : ∀ᶠ H in atTop, ∀ i ∈ A.block, (T.bar i).height ≤ H := by
    rw [eventually_all_finset]; exact fun i _ => eventually_ge_atTop _
  obtain ⟨H,h⟩ := e.exists
  refine ⟨H, fun r l ord i hi => ?_⟩
  obtain ⟨⟨short,a,⟨_,area⟩,core⟩,same⟩ := r.big l ord hi
  refine ⟨same,fun g => area.trans_le (Window.area_le_mass _ a.lt.le (core g)),short,
    fun _ => ⟨?_,fun t => ((r.wing l i).bound _).trans ((r.ht_le l hi).trans (h i hi))⟩⟩
  intro t p
  obtain ⟨lo,u⟩ := (r.wing l i).pos_iff.mp p
  obtain ⟨tl,tu⟩ := T.times i hi
  exact abs_le.mpr
    ⟨by linarith only [show l.x ≤ l.y from ord,lo,r.left l hi,tl],
     by linarith only [u,r.right l hi,tu]⟩

variable {T : Sail A} [T.Law] [LinearOrder ι] {U H : ℝ}

lemma drift (b : Broad T ℓ bw U H) (f : Plan T B) (e : f.extra = 0)
    {L : ℝ} (le : L ≤ f.L) : Drift ℓ bw U H f.rim L f.join := by
  have lo (a) (l : (f.row a).grid.Loc) : L ≤ l.x :=
    le.trans ((f.le_lo a (f.unpad e a)).trans l.x_mem.1)
  exact {
    piece := fun a k => ⟨_,lo a _,fun i hi =>
      b (f.row a) _ ((f.row a).grid.ord_pt k) i (Finset.sdiff_subset hi)⟩
    overlap := fun a k => ⟨_,lo a _,fun i hi =>
      b (f.row a) _ ((f.row a).grid.ord_ov k) i (Finset.sdiff_subset hi)⟩
    guides := fun _ _ => f.guides
  }

lemma route (b : Broad T ℓ bw U H) (B : Sample p) (K : ℝ) :
    ∃ η > 0, ∃ f : ℝ → Plan T B, (∀ L, (f L).Late K) ∧
      (∀ L, Drift ℓ bw U H η L (f L).join) ∧
      (∀ L L', L ≤ L' → ∃ j, Drift ℓ bw U H η L j ∧ j.Direct (f L).join ∧ j.Direct (f L').join) := by
  obtain ⟨a,m⟩ := Plan.exists_late T B K
  let f (L : ℝ) := { a with
    L := max a.L L
    U := max a.L L
    le := le_rfl
    pay := (spill_anti T a.R a.Hp (le_max_left ..)).trans a.pay
  }
  refine ⟨a.rim,a.rim_pos,f,
    fun L => ⟨m.small,m.low.trans (sub_le_sub (le_max_left ..) le_rfl),m.extra⟩,
    fun L => drift b (f L) m.extra (le_max_right ..),?_⟩
  intro L L' h
  have l : (f L).L ≤ (f L').L := max_le_max le_rfl h
  have n : 0 ≤ a.seed := a.rim_pos.le.trans a.seed_least
  let g := { f L with
    U := (f L').L
    le := l
    seed := a.ceiling + a.gap
    seed_least := (a.seed_least.trans a.seed_le).trans (le_add_of_nonneg_right a.gap_nonneg)
    cap := by
      change a.ceiling + a.gap + B.block.card * a.gap ≤ _
      have := m.small
      unfold Plan.ceiling at *
      linarith only [this,n,a.gap_nonneg,T.pos]
  }
  have sep : a.ceiling + a.rim + 2*a.rim ≤ a.ceiling + a.gap := by linarith only [a.margin]
  exact ⟨g.join,drift b g m.extra (le_max_right ..),
    g.direct (f L) rfl rfl le_rfl l sep,g.direct (f L') rfl rfl l le_rfl sep⟩

lemma convoy {b : Base ι G} (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw) :
    Nonempty (Convoy A ℓ bw) := by
  obtain ⟨bar,tile⟩ := firm
  obtain ⟨T,_⟩ := Template.of_tile (.long b (lt_max_of_lt_right zero_lt_one))
    (le_max_left ℓ 1) (A:=A) bar tile
  obtain ⟨s,h⟩ := station_of_template T
  obtain ⟨K,likes⟩ := h A
  obtain ⟨_,broad⟩ := of_template T
  obtain ⟨η,p,f,m,d,q⟩ := route broad A K
  exact ⟨⟨s,_,_,_,η,p,fun L => likes _ (m L),d,fun le => q _ _ le⟩⟩

end Keel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
