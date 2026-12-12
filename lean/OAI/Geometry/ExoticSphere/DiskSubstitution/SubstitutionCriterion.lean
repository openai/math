import OAI.Geometry.ExoticSphere.DiskSubstitution.ExtensionCriteria
import OAI.Geometry.ExoticSphere.DiskSubstitution.RectangularSlots

/-!
Reduce planar substitution to separation by free slices, shrinking, and straightening of rectangular
slots.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
open LittleDisks Skein.CylinderReparam

variable {J : Type} [Finite J] {p : J → Ends} {q : Ends}
variable {c : J → Inset} {w v : BarrelFrame} {a : Prop}
variable {h : SlotDiagram p q c w} {k : SlotDiagram p q c v}

def TransfersEvaluation (a : Prop) (h : SlotDiagram p q c w) (k : SlotDiagram p q c v) : Prop :=
  ∀ {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F},
    k.HasEvaluation Q P a → h.HasEvaluation Q P a

def Shoulder (U : Set ℝ) (w v : BarrelFrame) : Prop :=
  ∀ x ∈ barrel, x ∈ TangleCategory.support v →
    ∃ y ∈ barrel, y ∈ TangleCategory.support w ∧ normalCoords y = normalCoords x ∧
      (axisCoord y = axisCoord x ∨ (axisCoord y ∈ U ∧ axisCoord x ∈ U))

/-- Open gap allows an X split there. -/
def AdmitsFreeSlice : Prop :=
  ∀ {J : Type} [Finite J] {p : J → Ends} {q c w} {a : Prop}
    (h : SlotDiagram p q c w), h.Planar a →
    ∀ {U : Set ℝ}, IsOpen U → U.Nonempty → U ⊆ Band →
      (∀ j, ∀ x ∈ (c j).area, axisCoord x ∉ U) →
      ∃ t : Band, t.val ∈ U ∧ ∃ v, ∃ k : SlotDiagram p q c v,
        k.Planar a ∧ TransfersEvaluation a h k ∧ Shoulder U w v ∧ ∃ m, Slice v t.val m

end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
open LittleDisks Skein.CylinderReparam

def timesAtHeight (w : BarrelFrame) (y : ℝ) :=
  axisCoord '' ((barrel ∩ TangleCategory.support w) ∩ normalCoords ⁻¹' {low y})

def boundaryFreeTimes (w : BarrelFrame) (v : CylinderReparam.Interval) : Set ℝ :=
  (timesAtHeight w v.lo ∪ timesAtHeight w v.hi)ᶜ

variable {q : Ends} {w w' : BarrelFrame} {u v : CylinderReparam.Interval}

lemma timesAtHeight_closed (h : Disk.Barrel.Tangle q w) (y) : IsClosed (timesAtHeight w y) :=
  ((h.compact_support.inter_right (isClosed_singleton.preimage
    continuous_normalCoords)).image continuous_axisCoord).isClosed

lemma boundaryFreeTimes_open (h : Disk.Barrel.Tangle q w) (v : CylinderReparam.Interval) :
    IsOpen (boundaryFreeTimes w v) :=
  ((timesAtHeight_closed h _).union (timesAtHeight_closed h _)).isOpen_compl

lemma mem_boundaryFreeTimes {s} :
    s ∈ boundaryFreeTimes w v ↔ ∀ x ∈ barrel, x ∈ TangleCategory.support w → axisCoord x = s →
      normalCoords x ≠ low v.lo ∧ normalCoords x ≠ low v.hi := by
  constructor
  · exact fun h _ b k e =>
      ⟨fun l => h (.inl ⟨_, ⟨⟨b, k⟩, l⟩, e⟩), fun r => h (.inr ⟨_, ⟨⟨b, k⟩, r⟩, e⟩)⟩
  · rintro h (⟨x,⟨⟨b,k⟩,l⟩,e⟩|⟨x,⟨⟨b,k⟩,r⟩,e⟩)
    · exact (h _ b k e).1 l
    · exact (h _ b k e).2 r

lemma Shoulder.boundaryFreeTimes_subset {U} (m : Shoulder U w w')
    (h : U ⊆ boundaryFreeTimes w v) :
    boundaryFreeTimes w v ⊆ boundaryFreeTimes w' v := by
  intro s d
  rw [mem_boundaryFreeTimes]
  intro x b k e
  obtain ⟨y, t, l, r, hg⟩ := m x b k
  have a : axisCoord y ∈ boundaryFreeTimes w v :=
    hg.elim (fun g => (g.trans e).symm ▸ d) (fun g => h g.1)
  rw [← r]
  exact mem_boundaryFreeTimes.mp a y t l rfl

lemma boundaryFreeTimes_press (g : CylinderReparam.Interval) {s}
    (h : g.f s ∈ boundaryFreeTimes w v) :
    s ∈ boundaryFreeTimes ((Disk.Barrel.rescale g).read w) v := by
  rw [mem_boundaryFreeTimes]
  intro x b k e
  exact mem_boundaryFreeTimes.mp h ((Disk.Barrel.rescale g).f x) (maps_rescale g b)
    (((Disk.Barrel.rescale g).regular b).supp_iff.mp k) (congrArg g.f e)

lemma vacancies (h : Icc (-1) 1 ⊆ boundaryFreeTimes w v) :
    Vacant w v.lo ∧ Vacant w v.hi :=
  ⟨fun x b e m => (mem_boundaryFreeTimes.mp (h (abs_le.mp b.1)) x b m rfl).1 e,
    fun x b e m => (mem_boundaryFreeTimes.mp (h (abs_le.mp b.1)) x b m rfl).2 e⟩

lemma boundaryFreeTimes_slot (h : BoundaryGerm q ((rect u v).read w)) :
    Icc u.lo u.hi ⊆ boundaryFreeTimes w v := by
  rw [← u.toHomothety.closedBall_real]
  intro s i
  rw [mem_boundaryFreeTimes]
  intro x _ k e
  have t : |u.toHomothety⁻¹.f s| ≤ 1 := i
  have side (z : ℝ) (hz : |z| = 1)
      (l : normalCoords x = low (v.f z)) : False := by
    let y : Solid := ((u.toHomothety⁻¹.f s, z), 0)
    have a : ‖normalCoords y‖ = 1 := (norm_low _).trans hz
    have b : y ∈ barrel := ⟨t, a.le⟩
    have eq : (rect u v).f y = x := by
      apply splitCoords.injective
      exact Prod.ext ((rect_yz ..).trans ((extendScale_low ..).trans l.symm))
        ((u.toHomothety.f_inv s).trans e.symm)
    exact (((rect u v).regular b).supp_iff.mpr (eq.symm ▸ k))
      (((faces_iff.mpr h).side y b a).eq_of_nhds)
  exact ⟨side _ (by norm_num), side _ (by norm_num)⟩

namespace SingleSlot
variable {J : Type} [Finite J] {p : J → Ends}
variable {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F}
variable {T : TangleOperations} {Y : SignedDisk.Juxtaposition T} (L : Q.CompositionLaws P Y)
variable {a : Prop}
variable (S : AdmitsFreeSlice)
variable [Subsingleton J] (j : J)

include S L j

lemma finish
    (z : SlotDiagram p q (fun _ => rect u v) w)
    (ph : z.Planar a)
    (r : u.hi < 1)
    (f : Icc (-1) u.hi ⊆ boundaryFreeTimes w v) :
    z.HasEvaluation Q P a := by
  have l : -1 < u.hi := u.neg_one_le_lo.trans_lt u.lo_lt_hi
  obtain ⟨d, g, s⟩ := exists_Ico_subset_of_mem_nhds
    ((boundaryFreeTimes_open z.toTangle v).mem_nhds (f ⟨l.le, le_rfl⟩)) ⟨_, r⟩
  let U := Ioo u.hi (min d 1)
  obtain ⟨t, b, w', z', ph', fee, m, n, sl⟩ := S z ph (U := U)
    isOpen_Ioo (nonempty_Ioo.mpr (lt_min g r))
    (fun _ h => ⟨l.trans h.1, h.2.trans_le (min_le_right ..)⟩)
    (fun _ _ h k => k.1.not_ge (rect_axle_mem _ _ h).2)
  have sub := m.boundaryFreeTimes_subset (v := v)
    (fun _ h => s ⟨h.1.le, h.2.trans_le (min_le_left ..)⟩)
  have left := (splitAt_l_lo t).trans_le u.neg_one_le_lo
  have right := b.1.trans_eq (splitAt_l_hi t).symm
  obtain ⟨d', e⟩ := interval_factor left right.le
  have frame :
      Icc (-1) 1 ⊆ boundaryFreeTimes ((Disk.Barrel.rescale (Disk.Barrel.splitAt t).l).read w')
        v := by
    intro x h
    apply boundaryFreeTimes_press
    apply sub
    rcases le_total ((Disk.Barrel.splitAt t).l.f x) u.hi with a|a
    · exact f ⟨(splitAt_l_lo t).symm.trans_le ((Disk.Barrel.splitAt t).l.mono.monotone h.1), a⟩
    · exact s ⟨a, (((Disk.Barrel.splitAt t).l.mono.monotone h.2).trans_eq (splitAt_l_hi t)).trans_lt
        (b.2.trans_le (min_le_left ..))⟩
  obtain ⟨f₁, f₂⟩ := vacancies frame
  apply fee
  subst u
  obtain ⟨k, h, p⟩ := x L t false z' ph' sl
  exact p (fenced L j k h f₁ f₂)

lemma unique_slot
    (z : SlotDiagram p q (fun _ => rect u v) w)
    (ph : z.Planar a) (k : Small u) :
    z.HasEvaluation Q P a := by
  have f := boundaryFreeTimes_slot (z.hems j)
  obtain ⟨d, g, s⟩ := exists_Ioc_subset_of_mem_nhds
    ((boundaryFreeTimes_open z.toTangle v).mem_nhds (f ⟨le_rfl, u.lo_lt_hi.le⟩)) ⟨_, k.1⟩
  let U := Ioo (max d (-1)) u.lo
  obtain ⟨t, b, w', z', ph', fee, m, n, sl⟩ := S z ph (U := U)
    isOpen_Ioo (nonempty_Ioo.mpr (max_lt g k.1))
    (fun _ h => ⟨(le_max_right ..).trans_lt h.1, h.2.trans (u.lo_lt_hi.trans k.2)⟩)
    (fun _ _ h k => k.2.not_ge (rect_axle_mem _ _ h).1)
  have sub := m.boundaryFreeTimes_subset (v := v)
    (fun _ h => s ⟨(le_max_left ..).trans_lt h.1, h.2.le⟩)
  have left := (splitAt_r_lo t).trans_lt b.2
  have right := k.2.trans_eq (splitAt_r_hi t).symm
  obtain ⟨d', e, sm⟩ := interval_factor_small left right
  have frame :
      Icc (-1) d'.hi ⊆ boundaryFreeTimes ((Disk.Barrel.rescale (Disk.Barrel.splitAt t).r).read w')
        v := by
    intro x h
    apply boundaryFreeTimes_press
    apply sub
    rcases le_total ((Disk.Barrel.splitAt t).r.f x) u.lo with a|a
    · exact s ⟨(((le_max_left ..).trans_lt b.1).trans_eq (splitAt_r_lo t).symm).trans_le
        ((Disk.Barrel.splitAt t).r.mono.monotone h.1), a⟩
    · apply f
      exact ⟨a, by rw [e, LittleDisk.hi_mul]; exact (Disk.Barrel.splitAt t).r.mono.monotone h.2⟩
  apply fee
  subst u
  obtain ⟨k', h, p⟩ := x L t true z' ph' sl
  exact p (finish L S j k' h sm.2 frame)

end SingleSlot
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
open LittleDisks Skein.CylinderReparam

lemma interval_mul_reflects_separation {a b c : CylinderReparam.Interval}
    (h : (a*b).hi < (a*c).lo) : b.hi < c.lo := by
  rw [LittleDisk.hi_mul, LittleDisk.lo_mul] at h
  exact a.mono.lt_iff_lt.mp h

variable {J : Type}

/-- Well-separated intervals in the open band. -/
structure SlotPartition.SeparatedIntervals (u : J → CylinderReparam.Interval) : Prop where
  small (j) : Small (u j)
  disjoint_rows : Pairwise fun i j =>
    (u i).hi < (u j).lo ∨ (u j).hi < (u i).lo

namespace SlotPartition
variable [Finite J] {u : J → CylinderReparam.Interval}

lemma SeparatedIntervals.divide [Nontrivial J] (r : SeparatedIntervals u) :
    ∃ s : J → Bool, Surjective s ∧ ∃ l h : ℝ, -1 < l ∧ l < h ∧ h < 1 ∧
      ∀ j, (s j = false → (u j).hi ≤ l) ∧ (s j = true → h ≤ (u j).lo) := by
  classical
  let := Fintype.ofFinite J
  obtain ⟨i, _, f⟩ := Finset.univ.exists_min_image (fun j => (u j).lo)
    Finset.univ_nonempty
  obtain ⟨k, d⟩ := exists_ne i
  have non : (Finset.univ.erase i).Nonempty :=
    ⟨k, Finset.mem_erase.mpr ⟨d, Finset.mem_univ _⟩⟩
  obtain ⟨j, h, g⟩ := (Finset.univ.erase i).exists_min_image (fun j => (u j).lo) non
  refine ⟨fun a => if a = i then false else true, ?_, (u i).hi, (u j).lo,
    (r.small i).1.trans (u i).lo_lt_hi, ?_, (u j).lo_lt_hi.trans (r.small j).2, ?_⟩
  · rintro (_|_)
    · exact ⟨i, ite_eq_left rfl⟩
    · exact ⟨k, ite_eq_right d⟩
  · exact (r.disjoint_rows (Finset.mem_erase.mp h).1).resolve_left (fun e =>
      ((u j).lo_lt_hi.trans e).not_ge (f j (Finset.mem_univ _)))
  · intro a
    beta_reduce
    split
    · subst a; exact ⟨fun _ => le_rfl, by simp⟩
    · rename_i n
      exact ⟨by simp, fun _ => g _ (Finset.mem_erase.mpr ⟨n, Finset.mem_univ _⟩)⟩

private abbrev Slots (s : J → Bool) (i : Bool) := {j // s j = i}

private lemma fewer {s : J → Bool} (e : Surjective s) (i : Bool) :
    Nat.card (Slots s i) < Nat.card J := by
  classical
  let := Fintype.ofFinite J
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  obtain ⟨j, x⟩ := e (!i)
  exact Fintype.card_subtype_lt (x := j) (by simp [x])

variable {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F}
variable {T : TangleOperations} {Y : SignedDisk.Juxtaposition T} (L : Q.CompositionLaws P Y)

include L in
theorem hasEvaluation (S : AdmitsFreeSlice) {p : J → Ends} {q : Ends}
    {v : J → CylinderReparam.Interval} {w : BarrelFrame} {a : Prop}
    (z : SlotDiagram p q (fun j => rect (u j) (v j)) w)
    (ph : z.Planar a) (r : SeparatedIntervals u) :
    z.HasEvaluation Q P a := by
  induction e : Nat.card J using Nat.strong_induction_on generalizing J q w with
  | h n ih =>
    rcases subsingleton_or_nontrivial J with single|many
    · rcases isEmpty_or_nonempty J with empty|⟨⟨j⟩⟩
      · exact z.flat L.flat ph
      have g : (fun i => rect (u i) (v i)) =
          fun _ => rect (u j) (v j) :=
        funext fun i => by rw [Subsingleton.elim i j]
      revert z
      rw [g]
      exact fun z ph => SingleSlot.unique_slot L S j z ph (r.small j)
    obtain ⟨s, sur, l, h, ll, lh, hh, d⟩ := r.divide
    obtain ⟨t, b, w', z', ph', fee, _, m, sl⟩ := S z ph
      isOpen_Ioo (nonempty_Ioo.mpr lh)
      (fun _ k => ⟨ll.trans k.1, k.2.trans hh⟩) (by
        intro j x g k
        obtain ⟨l', h'⟩ := rect_axle_mem _ _ g
        cases e : s j
        · exact k.1.not_ge (h'.trans ((d j).1 e))
        · exact k.2.not_ge (((d j).2 e).trans l'))
    have f (i) (j : Slots s i) :
        ∃ a', u j = stackingIntervals (Disk.Barrel.splitAt t) i * a' ∧ Small a' := by
      cases i
      · exact interval_factor_small ((splitAt_l_lo t).trans_lt (r.small j).1)
          ((((d j).1 j.property).trans_lt b.1).trans_eq (splitAt_l_hi t).symm)
      · exact interval_factor_small
          ((splitAt_r_lo t).trans_lt (b.2.trans_le ((d j).2 j.property)))
          ((r.small j).2.trans_eq (splitAt_r_hi t).symm)
    choose a' eq sm using f
    have rr (i) : SeparatedIntervals (a' i) := by
      refine ⟨sm i, ?_⟩
      intro j k n
      have c := r.disjoint_rows (Subtype.val_injective.ne n)
      beta_reduce at c
      rw [eq i j, eq i k] at c
      exact c.imp interval_mul_reflects_separation interval_mul_reflects_separation
    have g : NestedCharts (fun i (j : Slots s i) => j.val)
        (DiskSubstitution.splitAt t) (fun i j => rect (a' i j) (v j))
        (fun j => rect (u j) (v j)) := by
      refine ⟨(Equiv.sigmaFiberEquiv s).bijective,
        fun _ _ => rect_maps .., fun _ _ => rect_inside .., ?_⟩
      intro i j
      rw [eq i j]
      exact Filter.Eventually.of_forall (congrFun (press_rect ..))
    let k := Interval.cut z'.toTangle sl
    apply fee
    apply g.hasEvaluation k z' (SlotDiagram.EvaluationRule.hasEvaluation
        (Interval.evaluationRule k L.stitch) _)
    intro i
    exact ih _ ((fewer sur i).trans_eq e) _
      (g.inner_planar k z' ph' i (preservesPlane_press _)) (rr i) rfl

end SlotPartition
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
open LittleDisks Skein.CylinderReparam

section

variable {J : Type} {p : J → Ends} {q : Ends} {c : J → Inset} {s : Set Solid}
variable {I K : J → Type} {b : ∀ j, Disk.Matching.Coloring (I j)}
  {d : ∀ j, Disk.Matching.Coloring (K j)}

lemma slotColors_pick (r : ∀ j, K j → I j) :
    ((slotColors p q c s b).reindex (fun i : Sigma K => ⟨i.1, r _ i.2⟩)).Similar
      (slotColors p q c s (fun j => (b j).reindex (r j))) :=
  ⟨⟨⟨fun a => ⟨a.toLocallyConstantColor, a.spot, a.lip⟩, fun a => ⟨a.toLocallyConstantColor, a.spot,
          a.lip⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩

private def spot_map {e : ∀ j, Disk.Matching.Coloring (I j)}
    (t : ∀ j, (b j).Equivalence (e j)) (a : DiskSubstitution.Coloring p c s b) :
    DiskSubstitution.Coloring p c s e :=
  ⟨a.toLocallyConstantColor, fun j => (t j).e (a.spot j), fun j x => by
    cases x
    · exact ((t j).west _).trans (a.lip j false)
    · exact ((t j).east _).trans (a.lip j true)⟩

lemma slotColors_similar {e : ∀ j, Disk.Matching.Coloring (I j)}
    (h : ∀ j, (b j).Similar (e j)) :
    (slotColors p q c s b).Similar (slotColors p q c s e) :=
  let t := fun j => (h j).equivalence
  ⟨⟨⟨spot_map t, spot_map (fun j => (t j).symm),
    fun _ => Coloring.ext (fun _ _ => rfl) (fun j => (t j).e.symm_apply_apply _),
    fun _ => Coloring.ext (fun _ _ => rfl) (fun j => (t j).e.apply_symm_apply _)⟩,
    fun _ => rfl, fun _ => rfl, fun i _ => (t i.1).mark _ _⟩⟩

end

def PreservesColors {p : Ends} {c : Inset} {w : BarrelFrame}
    (h : SlotDiagram (fun _ : Unit => p) p (fun _ => c) w) : Prop :=
  ∀ {I : Type} {b : Disk.Matching.Coloring I},
    b.Width p.l.n p.r.n →
    ((h.palette (fun _ => b)).reindex (fun i => ⟨(), i⟩)).Similar b

def AdmitsSmallSlots : Prop :=
  ∀ {p : Ends} {w}, Disk.Barrel.Tangle p w → ∀ u v, Small u → Small v →
    ∃ t, ∃ h : SlotDiagram (fun _ : Unit => p) p (fun _ => rect u v) t,
      h.Planar True ∧ PreservesColors h

lemma preservesColors_germ {p : Ends} {c : Inset} {w t : BarrelFrame}
    {h : SlotDiagram (fun _ : Unit => p) p (fun _ => c) w}
    {k : SlotDiagram (fun _ : Unit => p) p (fun _ => c) t}
    (e : h.AgreesOutside k) (u : PreservesColors h) : PreservesColors k := by
  intro I b s
  rw [← e.palette]
  exact u s

lemma planar_true {J : Type} {p : J → Ends} {q : Ends} {c : J → Inset} {w}
    {h : SlotDiagram p q c w} (g : h.Planar True) (a) : h.Planar a :=
  ⟨g.clear, fun _ m => ⟨(g.planarAt _ m).level, fun _ => (g.planarAt _ m).upward trivial⟩⟩

variable {J : Type} [Finite J] {p : J → Ends} {q : Ends}
variable {c d : J → Inset} {u v : J → CylinderReparam.Interval}
variable {w : BarrelFrame} {a : Prop}

variable {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F}
variable {T : TangleOperations} {Y : SignedDisk.Juxtaposition T} (L : Q.CompositionLaws P Y)

variable (g : NestedCharts (fun j (_ : Unit) => j) c
  (fun j _ => rect (u j) (v j)) d)

lemma recover (h : SlotDiagram p q c w) (z : SlotDiagram p q d w)
    (gz : ∀ j, PreservesColors (g.inner h z j))
    (bi : ∀ j, (g.inner h z j).EvaluationRule Q P 0)
    {s} (bz : z.EvaluationRule Q P s) :
    h.EvaluationRule Q P s := by
  intro I b t x hx
  let y :=
    fun j => ((g.inner h z j).pointedEvaluation P (fun _ => x j)).reindexDots (fun i => ⟨(), i⟩)
  have sim j := gz j (hx j).width
  have cy (j) : (y j).DotIsomorphic (x j) := by
    have a := ((bi j (fun _ => hx j)).reindex _).similar (sim j)
    exact (a.cast (by rw [finsum_eq_single _ () (fun i n => (n (Subsingleton.elim ..)).elim)]; exact zero_add _)).unique (hx j)
  have m := (g.passes h z b x _).mp (bz hx)
  have w := (m.reindex _).similar
    ((slotColors_pick (fun _ i => ⟨(), i⟩)).trans (slotColors_similar sim))
  exact w.copy ((P.onMorphisms (indices p) q.index h.op).dotIsomorphic cy)

include L g in
lemma admitsSmallSlots (S : AdmitsFreeSlice) (R : AdmitsSmallSlots) (h : SlotDiagram p q c w)
    (ph : h.Planar a)
    (hu : ∀ j, Small (u j)) (hv : ∀ j, Small (v j))
    (ok : ∀ {t} (z : SlotDiagram p q d t), z.Planar a → z.HasEvaluation Q P a) :
    h.HasEvaluation Q P a := by
  choose t b pe pg using fun j =>
    R (h.jig j) (u j) (v j) (hu j) (hv j)
  obtain ⟨s, k, e, m⟩ := h.refill t (fun j => (b j).toTangle)
  have z := g.outer k (fun j => (b j).germ (m j))
  have eg (j) : (b j).AgreesOutside (g.inner k z j) := SlotDiagram.agreesOutside_of_germ _ _ (m j)
  have pe' := fun j => (eg j).planar (pe j)
  have pz := g.planar k z (e.planar ph) (fun j => planar_true (pe' j) _)
  have bi j : (g.inner k z j).EvaluationRule Q P 0 := by
    obtain ⟨r, h', q⟩ := SlotPartition.hasEvaluation L S
      (u := fun _ => u j) (v := fun _ => v j)
      (g.inner k z j) (pe' j)
      ⟨fun _ => hu j, fun _ _ n => (n (Subsingleton.elim ..)).elim⟩
    rwa [← q trivial]
  obtain ⟨_, bz, z0⟩ := ok z pz
  exact ⟨_, e.symm.evaluationRule
    (recover g k z (fun j => preservesColors_germ (eg j) (pg j)) bi bz), z0⟩

end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

/-! `AdmitsFreeSlice`, `AdmitsSmallSlots`, `ReducesToRectangles` imply `PlanarSubstitution`. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
open LittleDisks Skein.CylinderReparam

variable {J : Type}

/-- Some small rectangles in the slot coordinates are rectangles well-separated in the outer
box. -/
def RectangularSlots (c : J → Inset) : Prop :=
  ∃ u v u' v' : J → CylinderReparam.Interval, (∀ j, Small (u j)) ∧ (∀ j, Small (v j)) ∧
    SlotPartition.SeparatedIntervals u' ∧ ∀ j,
      (c j).f ∘ (rect (u j) (v j)).f =ᶠ[𝓝ˢ barrel]
        (rect (u' j) (v' j)).f

def ReducesToRectangles : Prop :=
  ∀ {J : Type} [Finite J] {p : J → Ends} {q c w} (k : Disk.Barrel.Configuration p q c w),
    k.Planar →
    ∃ d t, ∃ z : SlotDiagram p q d t, z.Planar k.Vertical ∧ RectangularSlots d ∧
      ∀ {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F},
        z.HasEvaluation Q P k.Vertical → (slotDiagram k).HasEvaluation Q P k.Vertical

lemma planarSubstitution_of_rectangles (S : AdmitsFreeSlice) (R : AdmitsSmallSlots) (W : ReducesToRectangles) :
    PlanarSubstitution := by
  intro T Y F P Q L J _ p q c w k h
  obtain ⟨d, t, z, ph, ⟨u, v, u', v', hu, hv, r, germ⟩, f⟩ := W k h
  apply SlotDiagram.plugs k
  apply f
  have g : NestedCharts (fun j (_ : Unit) => j) d
      (fun j _ => rect (u j) (v j)) (fun j => rect (u' j) (v' j)) :=
    ⟨⟨by rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩ e; change i = j at e; cases e; rfl,
      fun j => ⟨⟨j, ()⟩, rfl⟩⟩,
      fun _ _ => rect_maps .., fun _ _ => rect_inside .., fun _ _ => germ _⟩
  exact admitsSmallSlots L g S R z ph hu hv (fun z ph => SlotPartition.hasEvaluation L S z ph r)

end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
