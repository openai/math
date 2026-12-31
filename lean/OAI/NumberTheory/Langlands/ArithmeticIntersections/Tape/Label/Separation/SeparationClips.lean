module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.Profile.Plateaux
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-!
# Local clips from separation

For density and small increments, without using the cost estimate on separators.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation

open Function Filter Topology Set

private theorem band {L δ : ℝ} (hl : 0 < L) (hd : 0 < δ) {x : ℝ} {V : Set ℝ}
    (h : V ∈ 𝓝 x) :
    ∃ I : FBand L, I.len ≤ δ ∧ I.interior ∈ 𝓝 x ∧ I.interior ⊆ V := by
  obtain ⟨r,pr,s⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨u,pu,us⟩ := exists_between (lt_min pr (lt_min hl hd))
  obtain ⟨ur,ul,ud⟩ : u < r ∧ u < L ∧ u < δ := by simpa using us
  refine ⟨⟨x-u/2,x+u/2,by linarith,by linarith⟩,
    show (x+u/2)-(x-u/2) ≤ δ from by linarith,
    Ioo_mem_nhds (show x-u/2 < x by linarith) (by linarith), ?_⟩
  apply Subset.trans _ s
  intro y hy
  change x-u/2 < y ∧ y < x+u/2 at hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G}

theorem clip (sep : l.Separation) (hL : 0 < L) {z : TimeGroup G}
    {U : Set (TimeGroup G)} (hu : U ∈ 𝓝 z) {c} (hc : 0 < c) :
    ∃ f, (l.Regular f ∧ LowerSemicontinuous f.toFun) ∧
      support f.toFun ⊆ U ∧ (∀ x, f x ≤ c) ∧ ∀ᶠ x in 𝓝 z, f x = c := by
  rw [nhds_prod_eq] at hu
  obtain ⟨V,v,W,w,s⟩ := mem_prod_iff.mp hu
  obtain ⟨K,k,zK,kw⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr w)
  obtain ⟨δ,pd,d⟩ := sep K _ k isOpen_interior kw
  obtain ⟨I,di,n,is⟩ := band hL pd (x := z.1.toAdd) (V := V) v
  obtain ⟨_,_,D⟩ := d I.len I.len_pos di
  let B : Box L := ⟨I,c,hc⟩
  obtain ⟨f,F⟩ := D B rfl
  have h (x) : f x ≤ c := (F.upper x).trans
    (indicator_apply_le' (fun _ => le_rfl) (fun _ => hc.le))
  refine ⟨f, ⟨F.regular, F.lsc⟩, ?_, h, ?_⟩
  · intro x hx
    have hw : x.1.toAdd ∈ I.interior ∧ x.2 ∈ interior W := by
      by_contra neg
      have hb := F.upper x
      rw [Box.interiorBar, indicator_of_notMem] at hb
      · exact hx (le_antisymm hb (f.nonneg_apply x))
      · exact neg
    exact s ⟨is hw.1,interior_subset hw.2⟩
  · have n' : (Multiplicative.toAdd ⁻¹' I.interior) ∈ 𝓝 z.1 := n
    filter_upwards [prod_mem_nhds n' (mem_interior_iff_mem_nhds.mp zK)] with x hx
    refine le_antisymm (h x) (?_ : c ≤ _)
    have hb := F.le x
    rw [Box.interiorBar, indicator_of_mem] at hb
    · exact hb
    · exact hx

variable [LengthComplete R.G]

theorem pleat (sep : l.Separation) (ht : t.Valid) (hl : l.Valid) :
    Profile.Pleat (fun f => l.Regular f ∧ LowerSemicontinuous f.toFun) where
  zero := ⟨hl.regular_zero ht, lowerSemicontinuous_const⟩
  sup h k := ⟨h.1.sup hl ht k.1, h.2.sup k.2⟩
  clip _ _ hu _ hc := sep.clip ht.pos hu hc

theorem dense_regular [T2Space G] [SecondCountableTopology G] (sep : l.Separation)
    (ht : t.Valid) (hl : l.Valid) :
    Dense {f | l.Regular f ∧ LowerSemicontinuous f.toFun} :=
  (sep.pleat ht hl).dense

theorem splits (sep : l.Separation) (ht : t.Valid) (hl : l.Valid) :
    Profile.Splits l.Regular := by
  intro z U hu a ha
  obtain ⟨q,⟨r,_⟩,s,b,e⟩ := sep.clip ht.pos hu ha
  exact ⟨q,s,b,e,fun _ _ h k _ => h.sup hl ht (k.inf hl ht r)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation
