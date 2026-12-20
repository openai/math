module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
public import OAI.NumberTheory.BSD.RADCOM.C07.A.NetStable
public import OAI.NumberTheory.HeckeWeil.AR.Rank

/-!
# Setup for the multi-pair proof

By transport to the window (see `Main.lean`), we can work on the
whole of a complete rank lattice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory

/-- A net with its parameters, window the whole rank lattice. -/
structure Stage (Λ L : Type*) [RankLat L] where
  n : Net Λ L
  B : Box
  sh : Shape
  m : ℝ
  p : Pairing Λ
  lo : n.lo = ⊥
  hi : n.hi = ⊤
  law : n.Law B sh len m p

namespace Stage

variable {L : Type*} [RankLat L] {u v w x y : L}

/-- Corank. -/
def wt (x : L) : ℝ := len (⊤ : L) - len x

@[simp] theorem wt_top : wt (⊤ : L) = 0 := sub_self _

theorem wt_anti : Antitone (wt : L → ℝ) := fun _ _ h =>
  sub_le_sub_left (len_mono h) _

theorem wt_nonneg (x : L) : 0 ≤ wt x := wt_top (L := L) ▸ wt_anti (le_top (a := x))

theorem wt_val (x y : L) : wt (x ⊓ y) + wt (x ⊔ y) = wt x + wt y := by
  simp only [wt, sub_add_sub_comm, len_val]


theorem wt_indep (h : x ⊔ y = ⊤) : wt (x ⊓ y) = wt x + wt y := by
  simpa [h] using wt_val x y

theorem eq_of_wt (h : x ≤ y) (hw : wt x ≤ wt y) : x = y :=
  dist_eq_zero.mp <| by
    rw [dist_rank_of_le h, sub_eq_zero]
    exact (sub_right_inj.mp (show len (⊤ : L) - len x = _ from hw.antisymm (wt_anti h))).symm

theorem wt_sub_sup_le (h : x ≤ y) (u : L) :
    wt (x ⊔ u) - wt (y ⊔ u) ≤ wt x - wt y := by
  linarith [wt_val x u, wt_val y u, wt_anti (inf_le_inf h (le_refl u))]

@[fun_prop] theorem continuous_wt : Continuous (wt : L → ℝ) :=
  continuous_const.sub continuous_id.len

/-- Joining with x distributes over meets on Q via a complement. -/
def Splitter (Q : L → Prop) (x : L) : Prop :=
  ∃ y, ∀ w, Q w → SplitsAt x y w

namespace Splitter
variable {Q : L → Prop}

theorem inf (hx : Splitter Q x) (hu : Q u) (hv : Q v) :
    x ⊔ (u ⊓ v) = (x ⊔ u) ⊓ (x ⊔ v) := by
  obtain ⟨y,h⟩ := hx
  simpa only [sup_comm] using (h u hu).inf_sup (h v hv)


theorem le_iInf {ι : Sort*} {f : ι → L} (hx : Splitter Q x)
    (h : ∀ i, Q (f i) ∧ u ≤ x ⊔ f i) :
    u ≤ x ⊔ ⨅ i, f i := by
  cases isEmpty_or_nonempty ι
  · simp
  obtain ⟨y,hy⟩ := hx
  rw [sup_comm]
  apply (SplitsAt.glb_sup (range_nonempty f)
    (forall_mem_range.mpr fun i => hy _ (h i).1) (isGLB_iInf ..)).2
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  simpa only [sup_comm] using (h i).2

end Splitter

variable {Λ : Type*} (S : Stage Λ L)
  {s t : Finset ℕ} {r : Grant Λ} {ok : Grant Λ → Prop}
  {P : Price} {e : Event} {b b' : Box} {I : Band} {i : ℕ}

abbrev box := S.n.box
abbrev rect := S.n.rect S.p
abbrev span := S.n.span S.p
abbrev event := S.n.event S.B S.p
abbrev cone (s : Finset ℕ) (P : Price) := S.n.cone S.B S.p ⟨s,P⟩
abbrev Spec := S.n.Invariant S.B S.sh S.p
abbrev Stable := S.n.toGrid.BandStable S.B
abbrev band (I : Band) := S.box (S.B.withBand I)
abbrev a := S.sh.a
abbrev c (i : ℕ) := S.sh.c (S.p.j i)
abbrev H := S.sh.cap S.p

theorem a_pos (hi : i ∈ S.p.s) : 0 < S.a i := (S.law.vert hi).pos
theorem c_pos (hi : i ∈ S.p.s) : 0 < S.c i := (S.law.horiz hi).pos


theorem wt_eq (u : L) : wt u = len S.n.hi - len u := S.hi ▸ rfl

theorem span_eq :
    S.span s ok = ⨅ r : {r // ok r}, S.rect s r.val := by
  unfold span Net.span
  rw [S.hi, sInf_insert, top_inf_eq]
  apply congrArg sInf
  ext z
  simp [mem_range, rect]

theorem le_span (h : ∀ r, ok r → u ≤ S.rect s r) : u ≤ S.span s ok := by
  rw [S.span_eq]
  exact le_iInf fun r => h _ r.property

theorem span_le (hr : ok r) : S.span s ok ≤ S.rect s r :=
  sInf_le (.inr ⟨r,hr,rfl⟩)

abbrev Pays (s : Finset ℕ) (P : Price) (r : Grant Λ) :=
  (Test.mk s P).Allows r

theorem le_cone (h : ∀ r : Grant Λ, r.Valid S.B s → Pays s P r → u ≤ S.rect s r) :
    u ≤ S.cone s P :=
  S.le_span fun r hr => h r hr.1 hr.2

theorem cone_le (hv : r.Valid S.B s) (hp : Pays s P r) :
    S.cone s P ≤ S.rect s r :=
  S.span_le ⟨hv,hp⟩

theorem Splitter.le_span {Q} (hx : Splitter Q x)
    (h : ∀ r, ok r → Q (S.rect s r) ∧ u ≤ x ⊔ S.rect s r) :
    u ≤ x ⊔ S.span s ok := by
  rw [S.span_eq]
  exact hx.le_iInf (fun r => h _ r.property)


theorem Splitter.le_cone {Q} (hx : Splitter Q x)
    (h : ∀ r : Grant Λ, r.Valid S.B s → Pays s P r →
      Q (S.rect s r) ∧ u ≤ x ⊔ S.rect s r) :
    u ≤ x ⊔ S.cone s P :=
  hx.le_span S (fun r hr => h r hr.1 hr.2)

theorem box_anti (h : b ≤ b') (hh : b' ≤ S.B) : S.box b' ≤ S.box b :=
  S.law.grid.anti h hh

@[simp] theorem box_root : S.box S.B = ⊥ :=
  S.law.grid.root.trans S.lo

@[simp] theorem band_root : S.band S.B.band = ⊥ := S.box_root

theorem band_mono (h : b ≤ S.B) : S.band b.band ≤ S.box b :=
  S.box_anti ⟨le_rfl,h.2⟩ ⟨h.1,le_rfl⟩

theorem split_band (h : I ≤ S.B.band) : Splitter S.Stable (S.band I) := by
  obtain ⟨y,_,hy⟩ := S.law.grid.compl_band (A := S.B.withBand I) ⟨h,le_rfl⟩ rfl
  exact ⟨y,hy⟩


theorem wt_box_add (hu : S.Stable u) {l r : Box} (hb : b ≤ S.B) (sp : b.Bin l r) :
    wt (u ⊔ S.box b) = wt (u ⊔ S.box l) + wt (u ⊔ S.box r) := by
  have h := S.law.grid.bandExact_sup hu hb sp
  unfold box
  simp only at h
  rw [← h]
  apply wt_indep
  rw [sup_sup_sup_comm, S.law.grid.split_sup hb sp, S.hi, sup_top_eq]

theorem split_rect [Infinite Λ] (hs : s ⊆ S.p.s) (hr : r.Valid S.B s)
    (hh : r.b.h = S.B.h) :
    Splitter (S.Spec s) (S.rect s r) := by
  obtain ⟨y,_,hy⟩ := S.law.compl_rect hs hr hh
  exact ⟨y,hy⟩

theorem spec_top (hs : s ⊆ S.p.s) : S.Spec s ⊤ :=
  S.hi ▸ S.law.invariant_hi hs

theorem spec_bot (hs : s ⊆ S.p.s) : S.Spec s ⊥ :=
  S.lo ▸ S.law.invariant_lo hs

theorem spec_iInf {ι : Sort*} {f : ι → L} (hs : s ⊆ S.p.s)
    (h : ∀ j, S.Spec s (f j)) :
    S.Spec s (⨅ j, f j) := by
  cases isEmpty_or_nonempty ι
  · rw [iInf_of_empty]
    exact S.spec_top hs
  exact (Net.Sideline.sInf S.law.isRank.toHasBoundsOn (range_nonempty f)
    (forall_mem_range.mpr fun j => (h j).sideline)).invariant


/-! ### Event theorem, induction statement -/

def gens (s : Finset ℕ) (e : Event) (U : ℕ → Set Λ) :=
  S.span s (fun r => e.Generator S.B s r ∧ ∀ i ∈ s, r.g i ∈ U i)

variable {U : ℕ → Set Λ}

theorem event_le_gens (hs : s ⊆ S.p.s) (he : e.Valid S.B s) :
    S.event e ≤ S.gens s e U :=
  S.law.event_le_span hs he (fun _ hr => hr.1)

theorem gens_le (hr : e.Generator S.B s r) (hg : ∀ i ∈ s, r.g i ∈ U i) :
    S.gens s e U ≤ S.rect s r :=
  S.span_le ⟨hr,hg⟩

abbrev MaskMass := S.n.MaskMass S.B len

theorem mass_bot : S.MaskMass ⊥ volume S.m where
  nonneg := S.law.mass.nonneg
  dom := Measure.restrict_le_self
  box _ hb := by
    rw [sup_bot_eq, S.law.mass.mass hb, Cell.area_volume, Cell.area,
      Box.u_cell, sub_zero]
    simp [Box.mass, mul_comm]

theorem mass_box {μ k} (hm : S.MaskMass w μ k) (hb : b ≤ S.B) :
    wt (w ⊔ S.box b) = k * μ.real b.cell.half := by
  rw [S.wt_eq, sup_comm]
  exact hm.box hb


theorem mass_le {μ k} (hm : S.MaskMass w μ k)
    {D : Set (ℝ × ℝ)} (hD : D ⊆ S.B.cell.half) : μ D ≤ volume D := by
  simpa only [Measure.restrict_apply' Cell.measurableSet_half, inter_eq_left.mpr hD] using
    hm.dom D

theorem mass_finite {μ k} (hm : S.MaskMass w μ k) :
    μ S.B.cell.half < ⊤ :=
  (S.mass_le hm subset_rfl).trans_lt
    ((measure_mono Cell.half_subset).trans_lt Cell.compact_closed.measure_lt_top)

/-- Masked lengths and generation on a pair set. -/
structure Events (s : Finset ℕ) : Prop where
  sub : s ⊆ S.p.s
  mask ⦃e : Event⦄ : e.Valid S.B s → ∀ ⦃w⦄, S.Spec s w → ∀ ⦃μ k⦄, S.MaskMass w μ k →
    wt (S.event e ⊔ w) = k * ∫ x in S.B.cell.half, e.frac S.H x ∂μ
  gen ⦃e : Event⦄ : e.Valid S.B s → ∀ ⦃U : ℕ → Set Λ⦄, (∀ i ∈ s, (U i).Infinite) →
    S.event e = S.gens s e U

theorem Events.wt_event {S : Stage Λ L} (h : S.Events s) (he : e.Valid S.B s) :
    wt (S.event e) = S.m * S.B.cell.integral (e.frac S.H) := by
  simpa only [sup_bot_eq, Cell.integral] using h.mask he (S.spec_bot h.sub) S.mass_bot

end Stage
end OAI.NumberTheory.BSD.RADCOM.Cones
