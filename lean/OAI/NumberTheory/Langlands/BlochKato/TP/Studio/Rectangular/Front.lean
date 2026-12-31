module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sharp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.SeamDefs

/-!
## Taking a fixed-marker slice of the `../../Pad` front
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

open Pad RR
namespace Rectangular

private theorem arithmetic (g : ℕ → ℝ) (hg : g.HasFiniteMulSupport) :
    (Sum.elim g (fun _ => 1) : Axis → ℝ).HasFiniteMulSupport ∧
      (∏ᶠ k : Axis, Sum.elim g (fun _ => 1) k) = ∏ᶠ i, g i := by
  let s := hg.toFinset
  have bound : Function.mulSupport (Sum.elim g (fun _ => 1) : Axis → ℝ) ⊆
      (s.map .inl : Finset Axis) := by
    rintro (i|i) h
    · exact Finset.mem_map.mpr ⟨i,hg.mem_toFinset.mpr h,rfl⟩
    · exact (h rfl).elim
  refine ⟨(Finset.finite_toSet _).subset bound, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ bound,
    finprod_eq_prod_of_mulSupport_subset g (s:=s) (fun _ h => hg.mem_toFinset.mpr h),
    Finset.prod_map]
  rfl

variable {E : Point} (X : Rectangular K E)
  (A : Chart (Pole K)) (w : Widths) (m : ℕ × ℕ →₀ ℝ × ℝ) (f : ℝ)

/-- Parameters for taking a fixed-marker slice. -/
structure Matches : Prop where
  width : A.width = Pole.width
  base : X.t.w = w.b
  unit : X.t.b = w.b
  const : X.t.c = A.vol w (0,m) * f

namespace Matches

variable {X A w m f}

theorem wide (h : X.Matches A w m f) (d i) :
    (X.weight d).w i = A.wide w (.inl i) (d,m) := by
  rw [Chart.wide,Chart.gw_inl,h.width, weight_w,h.base]
  rfl

theorem coeff (h : X.Matches A w m f) (d I) :
    (X.weight d).coeff I = A.rest w (I.map .inl) (d,m) * f := by
  obtain ⟨n,s⟩ := exists_supported ((0,m) : Cost (Pole K))
  have hg : (fun i => A.factor w i (0,m)).HasFiniteMulSupport :=
    (display n).finite_toSet.subset fun i hi =>
      by_contra fun no => hi (A.factor_outside w s no)
  obtain ⟨hs,ep⟩ := arithmetic _ ((X.weight d).finite_factors I)
  unfold Weight.coeff Chart.rest
  change X.t.c * _ = _
  rw [h.const, mul_right_comm]
  congr 1
  unfold Chart.vol
  rw [← ep,← finprod_mul_distrib hg hs]
  refine finprod_congr fun i => ?_
  rcases i with i | i
  · have one : A.factor w (.inl i) (0,m) = 1 := A.factor_zero w _
    rw [one,one_mul]
    have mem : (Sum.inl i : Axis) ∈ I.map .inl ↔ i ∈ I := by simp
    rw [Sum.elim_inl, Weight.factors,h.wide,
      show (X.weight d).b = w.b from h.unit]
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi,ite_eq_left (mem.mpr hi),one_div]; rfl
    · rw [ite_eq_right hi,ite_eq_right (mt mem.mp hi)]; rfl
  · rw [Sum.elim_inr,mul_one,ite_eq_right]
    · rfl
    · simp

theorem vol (h : X.Matches A w m f) (d) :
    (X.weight d).vol = A.vol w (d,m) * f := by
  rw [Weight.vol,h.coeff, Finset.map_empty, Chart.rest_empty]

private def arrow (i j : ℕ) (ne : i ≠ j) : Bool ↪ ℕ where
  toFun b := if b then j else i
  inj' := by rintro (_|_) (_|_) <;> simp [ne,ne.symm]

private theorem seat_arrow {i j : ℕ} (ne : i ≠ j) (p : Bool → Pole K) :
    seat (arrow i j ne) p = (duet i j p,0) := by
  rw [duet_def]
  have e : p = Pi.single false (p false) + Pi.single true (p true) := by
    funext b; cases b <;> simp
  conv_lhs => rw [e,map_add,seat_single,seat_single]
  exact Prod.ext rfl (zero_add _)

private theorem row_arrow {i j : ℕ} (ne : i ≠ j) :
    row (arrow i j ne) = ({i,j} : Finset ℕ).map .inl := by
  ext k
  rw [mem_row,Finset.mem_map]
  constructor
  · rintro ⟨(_|_),rfl⟩
    · exact ⟨i,by simp,rfl⟩
    · exact ⟨j,by simp,rfl⟩
  · rintro ⟨l,hl,rfl⟩
    simp at hl
    rcases hl with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

theorem of_front (h : X.Matches A w m f) (r : X.Rect)
    {c : Catalog (Profile K) (Pole K)} (cw : c.width = Pole.width)
    {W : Cost (Pole K) → Submodule E.R X.A}
    (front : c.Front W A w (fun U => (E.length U).toReal) f)
    (slice : ∀ d, X.W d = W (d,m)) :
    X.OK c where
  toRect := r
  width := cw
  sharp {i j} ne d wi wj := by
    have flat : A.Flat w (row (arrow i j ne)) (d,m) := by
      intro k hk
      obtain ⟨(_|_),rfl⟩ := (mem_row _).mp hk
      · exact (h.wide d i).symm.trans wi
      · exact (h.wide d j).symm.trans wj
    have e : X.plane i j d = fun p => W ((d,m) + seat (arrow i j ne) p) := by
      funext p
      rw [plane,slice,seat_arrow]
      exact congrArg W (Prod.ext rfl (add_zero _).symm)
    rw [e,h.coeff,← row_arrow ne]
    exact front _ _ flat

end Matches
end Rectangular

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
