module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Fleet.Routes

/-!
# Gathering sector choices

A pulse may be assembled over a gigantic partition. For costing,
group instead by dictionary entry: prescriptions add on the sectors
which use that entry, such that we're playing once through their union.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
open P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open _root_.CategoryTheory CategoryTheory Limits
open scoped _root_.Matrix



variable {v : Place ℚ}

lemma Partition.flag_gather {I : Type*} {U : I → Zone v}
    (h : Partition U) (s : Finset I) :
    ∃ V, flag V = ∑ i ∈ s, flag (U i) := by
  classical
  let f := ∑ i ∈ s, flag (U i)
  let V : Zone v := ⟨f ⁻¹' {1}, ⟨isOpen_compl_iff.mp
    (f.isLocallyConstant ({1}ᶜ)), f.isLocallyConstant _⟩⟩
  refine ⟨V, LocallyConstant.ext fun x => ?_⟩
  change flag V x = f x
  have e : f x = ∑ i ∈ s, flag (U i) x :=
    map_sum (LocallyConstant.evalAddMonoidHom x) (fun i => flag (U i)) s
  obtain ⟨i,hx,only⟩ := h x
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => flag_out fun h => hj (only j h)),
      flag_in hx] at e
    rw [flag_in (show x ∈ V from e), e]
  · rw [Finset.sum_eq_zero (fun j hj => flag_out fun h => hi ((only j h) ▸ hj))] at e
    rw [flag_out (show x ∉ V from fun hy => zero_ne_one (e.symm.trans hy)),e]

variable {R : Realization} [R.World] {C : SectorRep} {K : Runway}

namespace Launch

variable (L : Launch K)

lemma play_gather {I : Type*} (s : Finset I) (U : I → Zone arch) (V)
    (h : flag V = ∑ i ∈ s, flag (U i)) (z) (x : Notes R L.trial) :
    (L.seat V).play (R.binary_sWire _) L.pre z x =
      ∑ i ∈ s, (L.seat (U i)).play (R.binary_sWire _) L.pre z x := by
  let S := L.seat V
  have e : flag S.U = _ := h
  show S.play _ _ _ _ = _
  rw [Seat.play,Seat.prescribe,e,map_sum,
    Pane.transport_sum (S := S.stretch) (R.binary_sWire _) (fun _ _ => trivial) (fun i _ => ?_),
    Preadditive.sum_comp,Preadditive.comp_sum,Preadditive.sum_comp]
  · exact Finset.sum_congr rfl fun _ _ => rfl
  · exact (L.seat (U i)).allows (W := R.sWire L.x)

end Launch

namespace Fleet

variable (A : Fleet R C K)

def melody : Melody R := fun t => ⋃ b, {x | ∃ y i, A.u b t y i = x}

lemma light : Light K.c A.melody := Light.iUnion _ (fun b => (A.flying b).light)

variable {A}


lemma Routes.gather {L : Launch K} {b} (T : Routes A L b)
    (D : Dictionary K.c A.melody) (a : C.ι) (z) :
    ∃ V : D.ι L.trial → Zone arch,
      T.wide.entry a z = ∑ j, (L.seat (V j)).play (R.binary_sWire _) L.pre z (D.a L.trial j) := by
  choose sel eq using (fun i => D.covers L.trial (A.field L b (T.y i) a)
    (Set.mem_iUnion.mpr ⟨b,T.y i,a,rfl⟩))
  let f i := (L.seat (T.U i)).play (w := arch) (R.binary_sWire L.x) L.pre z
  have e i : f i (A.field L b (T.y i) a) =
      ∑ j, if sel i j then f i (D.a _ j) else 0 := by
    have h (j) : Paid L.α (if sel i j then D.a _ j else 0) := by
      split
      · exact D.paid _ _
      · exact .zero
    rw [eq]
    refine ((L.seat _).play_sum _ (L.funds _) z h).trans (Finset.sum_congr rfl fun j _ => ?_)
    dsimp only
    split
    · rfl
    · simpa using (L.seat (T.U i)).play_nsmul (R.binary_sWire _) (L.funds _) z (D.paid _ j) 0
  let s j := Finset.univ.filter fun i => sel i j
  choose V hV using fun j => T.part.flag_gather (s j)
  refine ⟨V, ?_⟩
  rw [T.entry]
  refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L.play_gather _ _ _ (hV j), Finset.sum_filter]

variable {I : Type} {L : I → Launch K} {B : Budget I} {z : I → ℝ}

lemma good_atom (D : Dictionary K.c A.melody)
    (h : Budgeted B (fun i => (L i).trial))
    (hd : ScaledModerate B.v B.T (fun i => (L i).t - (L i).pre))
    (hz : ScaledModerate B.v B.T (fun i => z i - (L i).pre))
    (U : I → Zone arch) (j : ∀ i, D.ι (L i).trial) :
    R.plot.GoodOver B (fun i =>
      ((L i).seat (U i)).play (R.binary_sWire (L i).x) (L i).pre (z i) (D.a _ (j i))) := by
  have hm := hz.max (.const _ _ 0)
  have lev : Proxy.Level B (fun i => archBand (L i).pre (z i)) :=
    ⟨_,hm,fun _ => Pane.band_depth ..⟩
  refine Seat.good_play (R.tidy_sWire B (fun i => (L i).x)) (fun i => (L i).seat (U i)) hd
    (WidthOK.band_iff.mpr hm) ?_
  refine (D.trade h j).good ?_ lev (fun i => Seat.move _ ((L i).funds (U i)) (z i))
  exact lev.translate _

variable (A)

lemma good_trial
    (h : Budgeted B (fun i => (L i).trial))
    (hd : ScaledModerate B.v B.T (fun i => (L i).t - (L i).pre))
    (hz : ScaledModerate B.v B.T (fun i => z i - (L i).pre)) (a b : I → C.ι) :
    R.plot.GoodOver B (fun i => (A.pulse (L i)).entry (a i) (b i) (z i)) := by
  let T i := A.routes (L i) (b i)
  obtain ⟨D⟩ := A.light
  choose V hv using fun i => (T i).gather D (a i) (z i)
  have tidy := R.tidy_sWire B (fun i => (L i).x)
  have okOut : WidthOK B (fun i => (archBand (L i).pre (z i)).τ) :=
    WidthOK.band_iff.mpr (hz.max (.const ..))
  have okIn : WidthOK B (fun i => (archBand (L i).pre (L i).t).τ) :=
    WidthOK.band_iff.mpr (hd.max (.const ..))
  have src : WidthOK B (fun i => (archBand (L i).s (L i).t).τ) :=
    okIn.band_shorter (fun i => Set.Ico_subset_Ico (L i).pre_le le_rfl)
  have tgt : WidthOK B (fun i => (archBand (L i).s (z i)).τ) :=
    okOut.band_shorter (fun i => Set.Ico_subset_Ico (L i).pre_le le_rfl)
  have main : R.plot.GoodOver B (fun i => (T i).wide.entry (a i) (z i)) := by
    simp_rw [hv]
    refine Plot.GoodOver.sum (D.few h) (fun _ _ => _) (tidy.fits src) (tidy.fits okOut) ?_
    exact good_atom (L := fun ij : Σ i, D.ι (L i).trial => L ij.1) (z := fun ij => z ij.1) D
      (h.comp Sigma.fst) (hd.comp Sigma.fst) (hz.comp Sigma.fst)
      (fun ij => V ij.1 ij.2) (fun ij => ij.2)
  exact main.comp (tidy.crop okOut tgt)

end Fleet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
