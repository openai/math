module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Net
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sups

/-!
# Band stability

Primal convention. Basic stability uses only root splits. Deduce exact
splitting for `box A ⊔ w` when splitting *any* subbox A,
box-cut lattice identities, and complements for arbitrary subbands.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

variable {B A C l r : Box}

namespace Box

theorem exists_bin {t : ℝ} (ht : t ∈ A.carrier) :
    ∃ l r : Box, A.Bin l r ∧ l.hi = t ∧ r.lo = t := by
  let I : Band := ⟨A.lo, t, ht.1, (sub_le_sub ht.2.le le_rfl).trans A.small⟩
  let J : Band := ⟨t, A.hi, ht.2, (sub_le_sub le_rfl ht.1.le).trans A.small⟩
  exact ⟨A.withBand I, A.withBand J, ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩, rfl,rfl⟩

theorem bin_separator (hl : l ≤ B) (hr : r ≤ B) (hlr : l.hi ≤ r.lo) :
    ∃ l' r', B.Bin l' r' ∧ l ≤ l' ∧ r ≤ r' := by
  have hc : l.hi ∈ B.carrier :=
    ⟨hl.1.1.trans_lt l.lo_lt_hi, hlr.trans_lt (r.lo_lt_hi.trans_le hr.1.2)⟩
  obtain ⟨l',r',d,dl,dr⟩ := exists_bin hc
  exact ⟨l', r', d, ⟨⟨d.band.lo.le.trans hl.1.1, dl.ge⟩, hl.2.trans d.h_left.ge⟩,
    ⟨⟨dr.le.trans hlr, hr.1.2.trans d.band.hi.ge⟩, hr.2.trans d.h_right.ge⟩⟩

/-- Reduce a box assertion by binary splits to the case of avoiding
finitely many band breakpoints. -/
theorem of_avoid (s : Finset ℝ) {P : Box → Prop}
    (split : ∀ ⦃D l r : Box⦄, D ≤ A → D.Bin l r → P l → P r → P D)
    (base : ∀ ⦃D : Box⦄, D ≤ A → (∀ t ∈ s, t ∉ D.carrier) → P D) :
    P A := by
  induction s using Finset.induction_on generalizing A with
  | empty => exact base le_rfl (by simp)
  | @insert t s ht ih =>
    have avoid {D : Box} (hd : D ≤ A) (ha : t ∉ D.carrier) : P D := by
      refine ih (fun _ _ _ he => split (he.trans hd)) ?_
      intro E he hav
      apply base (he.trans hd)
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact fun hx => ha ((Band.carrier_subset_carrier.mpr he.1) hx)
      · exact hav _ hu
    by_cases hx : t ∈ A.carrier
    · obtain ⟨l,r,d,dl,dr⟩ := exists_bin hx
      exact split le_rfl d (avoid d.left (fun hh => hh.2.ne' dl))
        (avoid d.right (fun hh => hh.1.ne dr))
    · exact avoid le_rfl hx

end Box

namespace Cones.Grid
open Set

variable {L : Type*} [Lattice L] {g : Grid L} {u v : L}

namespace BandStable

theorem sup (hu : g.BandStable B u) (hv : g.BandStable B v) :
    g.BandStable B (u ⊔ v) :=
  ⟨sup_mem_Icc hu.mem hv.mem, fun _ _ d => (hu.splits d).join (hv.splits d)⟩

theorem inf [IsModularLattice L] (hu : g.BandStable B u) (hv : g.BandStable B v) :
    g.BandStable B (u ⊓ v) :=
  ⟨inf_mem_Icc hu.mem hv.mem, fun _ _ d => (hu.splits d).meet (hv.splits d)⟩

theorem fjoin {ι : Type*} {s : Finset ι} {f : ι → L}
    (hu : g.BandStable B u) (hf : ∀ i ∈ s, g.BandStable B (f i)) :
    g.BandStable B (fjoin u s f) :=
  fjoin_mem (fun _ _ => sup) hu hf

variable [SupSet L] [InfSet L] {s : Set L}
  (h : HasBoundsOn g.lo g.hi) (hn : s.Nonempty) (hs : ∀ x ∈ s, g.BandStable B x)
include h hn hs

theorem sSup : g.BandStable B (sSup s) :=
  have m : s ⊆ Icc g.lo g.hi := fun _ hx => (hs _ hx).mem
  ⟨h.sSup_mem hn m, fun _ _ d => .of_lub hn (fun _ hx => (hs _ hx).splits d) (h.lub hn m)⟩

theorem sInf [IsModularLattice L] : g.BandStable B (sInf s) :=
  have m : s ⊆ Icc g.lo g.hi := fun _ hx => (hs _ hx).mem
  ⟨h.sInf_mem hn m, fun _ _ d => .of_glb hn (fun _ hx => (hs _ hx).splits d) (h.glb hn m)⟩

end BandStable

namespace Basic
variable (h : g.Basic B)
include h

theorem compl (d : B.Bin l r) : IsComplOn g.lo g.hi (g.box l) (g.box r) :=
  ⟨(h.split_inf le_rfl d).trans h.root, h.split_sup le_rfl d⟩

theorem band_lo : g.BandStable B g.lo :=
  ⟨h.root ▸ h.bound le_rfl, fun _ _ d => (h.compl d).splits_lo⟩

theorem band_hi : g.BandStable B g.hi :=
  ⟨⟨h.band_lo.mem.2, le_rfl⟩, fun _ _ d => (h.compl d).splits_hi⟩

private theorem sup_sep (hl : l ≤ B) (hr : r ≤ B) (hle : l.hi ≤ r.lo) :
    g.box l ⊔ g.box r = g.hi := by
  obtain ⟨l',r',d,dl,dr⟩ := Box.bin_separator hl hr hle
  exact (sup_le (h.bound hl).2 (h.bound hr).2).antisymm
    ((h.compl d).sup.ge.trans (sup_le_sup (h.anti dl d.left) (h.anti dr d.right)))

theorem sup_disj (hA : A ≤ B) (hC : C ≤ B) (hd : A.Disj C.band) :
    g.box A ⊔ g.box C = g.hi :=
  hd.elim (h.sup_sep hA hC) (fun le => (sup_comm ..).trans (h.sup_sep hC hA le))

variable [IsModularLattice L]

theorem band_box (hA : A ≤ B) : g.BandStable B (g.box A) := by
  refine ⟨h.bound hA, ?_⟩
  intro l r d
  refine Box.of_avoid {l.hi} (P := fun D => SplitsAt (g.box l) (g.box r) (g.box D)) ?_ ?_
  · intro D a b hd s ha hb
    rw [← h.split_inf (hd.trans hA) s]
    exact ha.meet hb
  · intro D hd hav
    have db := hd.trans hA
    have top := (h.bound db).2.trans (h.compl d).sup.ge
    by_cases le : D.hi ≤ l.hi
    · exact .of_left_le (h.anti
        ⟨⟨d.band.lo.le.trans db.1.1, le⟩, db.2.trans d.h_left.ge⟩ d.left) top
    · have ge : l.hi ≤ D.lo :=
        le_of_not_gt fun lt => hav _ (by simp) ⟨lt, not_le.mp le⟩
      exact .of_right_le (h.anti
        ⟨⟨d.band.mid.ge.trans ge, db.1.2.trans d.band.hi.ge⟩, db.2.trans d.h_right.ge⟩ d.right) top

theorem bandExact_sup (hu : g.BandStable B u) :
    BandExact B (fun D => u ⊔ g.box D) := by
  intro D l r hd s
  rw [SplitsAt.raw_distrib, h.split_inf hd s]
  obtain ⟨l',r',d,dl,dr⟩ := Box.bin_separator (s.left.trans hd) (s.right.trans hd) s.band.mid.le
  exact (sup_le inf_le_left inf_le_left).antisymm ((hu.splits d).sup.ge.trans
    (sup_le_sup (inf_le_inf le_rfl (h.anti dl d.left)) (inf_le_inf le_rfl (h.anti dr d.right))))

private theorem le_sup_box_of_h (hA : A ≤ B) (hC : C ≤ B) (hh : C.h ≤ A.h)
    (hu : u ≤ g.hi) (hle : ∀ D, D ≤ A → D ≤ C → u ≤ g.box D) :
    u ≤ g.box A ⊔ g.box C := by
  refine Box.of_avoid {A.lo,A.hi} (P := fun D => u ≤ g.box A ⊔ g.box D) ?_ ?_
  · intro D l r hd s hl hr
    exact (le_inf hl hr).trans (h.bandExact_sup (h.band_box hA) (hd.trans hC) s).le
  · intro D hd hav
    rcases Band.le_or_disj (J := A.band) (hav _ (by simp)) (hav _ (by simp)) with le|dj
    · exact le_sup_of_le_right (hle D ⟨le, hd.2.trans hh⟩ hd)
    · rw [h.sup_disj hA (hd.trans hC) dj.symm]
      exact hu

theorem le_sup_box (hA : A ≤ B) (hC : C ≤ B) (hu : u ≤ g.hi)
    (hle : ∀ D, D ≤ A → D ≤ C → u ≤ g.box D) :
    u ≤ g.box A ⊔ g.box C := by
  rcases le_total C.h A.h with hh|hh
  · exact h.le_sup_box_of_h hA hC hh hu hle
  rw [sup_comm]
  exact h.le_sup_box_of_h hC hA hh hu (fun D hc ha => hle D ha hc)

theorem sup_box_eq (hA : A ≤ B) (hC : C ≤ B)
    {D : Box} (ha : D ≤ A) (hc : D ≤ C)
    (hd : ∀ E, E ≤ A → E ≤ C → E ≤ D) :
    g.box A ⊔ g.box C = g.box D :=
  (sup_le (h.anti ha hA) (h.anti hc hC)).antisymm
    (h.le_sup_box hA hC (h.bound (ha.trans hA)).2
      (fun E hea hec => h.anti (hd E hea hec) (ha.trans hA)))

theorem sup_box_inter (hA : A ≤ B) (hC : C ≤ B) (hov : ¬ A.Disj C.band) :
    g.box A ⊔ g.box C = g.box ⟨A.inter C.band hov, min A.h C.h,
      le_min A.h_nonneg C.h_nonneg⟩ :=
  h.sup_box_eq hA hC
    ⟨Band.inter_le_left hov,min_le_left ..⟩
    ⟨Band.inter_le_right hov,min_le_right ..⟩
    (fun _ ha hc => ⟨(Band.le_inter hov).mpr ⟨ha.1,hc.1⟩, le_min ha.2 hc.2⟩)

theorem sup_box_cases (hA : A ≤ B) (hC : C ≤ B) :
    g.box A ⊔ g.box C = g.hi ∨
      ∃ D, D ≤ A ∧ D ≤ C ∧ g.box A ⊔ g.box C = g.box D := by
  by_cases hd : A.Disj C.band
  · exact Or.inl (h.sup_disj hA hC hd)
  · refine Or.inr ⟨_, ?_, ?_, h.sup_box_inter hA hC hd⟩
    · exact ⟨Band.inter_le_left hd,min_le_left ..⟩
    · exact ⟨Band.inter_le_right hd,min_le_right ..⟩

/-!
### Complement for a subband

One can also require the complement to satisfy an invariant `P` closed
under meets, known for subbands (e.g., stability for all packets).
-/

variable (P : L → Prop)
  (PH : P g.hi) (PB : ∀ A ≤ B, P (g.box A))
include PH PB

private theorem compl_prefix (hA : A ≤ B) :
    ∃ l : Box, A ≤ l ∧ l ≤ B ∧ l.hi = A.hi ∧
      ∃ y, g.BandStable B y ∧ P y ∧ IsComplOn g.lo g.hi (g.box l) y ∧
        ∀ w, g.BandStable B w → SplitsAt (g.box l) y w := by
  rcases hA.1.2.eq_or_lt with eq|lt
  · refine ⟨B, hA, le_rfl, eq.symm, g.hi, h.band_hi, PH, ?_⟩
    rw [h.root]
    have le := h.band_hi.mem.1
    exact ⟨⟨inf_eq_left.mpr le, sup_eq_right.mpr le⟩,
      fun _ hw => .of_le_right (inf_le_left.trans hw.mem.1) hw.mem.2⟩
  · have hmid : A.hi ∈ B.carrier := ⟨hA.1.1.trans_lt A.lo_lt_hi, lt⟩
    obtain ⟨l,r,d,eq,_⟩ := Box.exists_bin hmid
    have al : A ≤ l := ⟨⟨d.band.lo.le.trans hA.1.1, eq.ge⟩, hA.2.trans d.h_left.ge⟩
    exact ⟨l,al,d.left,eq,g.box r,h.band_box d.right,PB _ d.right,
      h.compl d,fun _ hw => hw.splits d⟩

theorem compl_band_aux (PI : ∀ x y, P x → P y → P (x ⊓ y))
    (hA : A ≤ B) (hh : A.h = B.h) :
    ∃ y, g.BandStable B y ∧ P y ∧ IsComplOn g.lo g.hi (g.box A) y ∧
      ∀ w, g.BandStable B w → SplitsAt (g.box A) y w := by
  obtain ⟨d,ad,db,de,y,yb,yp,cy,sy⟩ := h.compl_prefix P PH PB hA
  rcases hA.1.1.eq_or_lt with eq|lt
  · have da : d ≤ A := ⟨⟨eq.ge.trans db.1.1,de.le⟩, db.2.trans hh.ge⟩
    rw [ad.antisymm da]
    exact ⟨y,yb,yp,cy,sy⟩
  have hmid : A.lo ∈ B.carrier := ⟨lt, A.lo_lt_hi.trans_le hA.1.2⟩
  obtain ⟨l,r,s,_,re⟩ := Box.exists_bin hmid
  have ar : A ≤ r :=
    ⟨⟨re.le, hA.1.2.trans s.band.hi.ge⟩, hA.2.trans s.h_right.ge⟩
  rw [← h.sup_box_eq db s.right ad ar (fun _ hd hr =>
    ⟨⟨re.ge.trans hr.1.1, hd.1.2.trans de.le⟩, hd.2.trans (db.2.trans hh.ge)⟩)]
  have lb := h.band_box s.left
  have sl := sy _ lb
  have sr := sy _ (h.band_box s.right)
  exact ⟨_,yb.inf lb,PI _ _ yp (PB _ s.left),
    cy.fuse (h.compl s).symm sr sl,
    fun _ hw => (sy _ hw).fuse (hw.splits s).symm sr sl⟩

omit PH PB

theorem compl_band (hA : A ≤ B) (hh : A.h = B.h) :
    ∃ y, IsComplOn g.lo g.hi (g.box A) y ∧
      ∀ w, g.BandStable B w → SplitsAt (g.box A) y w := by
  obtain ⟨y,_,_,hy⟩ := h.compl_band_aux (fun _ => True) trivial (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) hA hh
  exact ⟨y,hy⟩

end Basic
end Cones.Grid
end OAI.NumberTheory.BSD.RADCOM
