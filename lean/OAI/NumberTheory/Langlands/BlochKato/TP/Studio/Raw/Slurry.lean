module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stroke
public import OAI.NumberTheory.Langlands.BlochKato.TP.SpinRaw

/-!
# Stroke division through migration

To test divisibility of a stroke's image on raw slot cohomology,
migrate to pool (assume iso on cohomology at the output)
and use charts. If divisibility by a row integer holds
row by row, we get divisibility by its raw Spin action.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw

open Filter DC Scale Point.Transfer Fabric
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
  {U : Raw P b T} {I : Batch} {c : Set (HD I K)} {c' : RowSeq I (Set (Paint K))}
  {d : HD I K} {d' : RowSeq I (Paint K)}
  {z : ∀ n, I n → ℤ}
  {x : ℕ} {t : Toll K x} {m : U.Pen}


private lemma lift_diag (hc : Cart c c') (hd : Draw d d') (hz : Batch.QEntries z)
    (j) (v : ((U.pool I).slot c d).H j)
    (h : ∀ᶠ ω in T.env, ∀ i, ∃ y,
      (T.slotChart (fun n _ => U.base n) hc hd).repH j v ω i = z _ i • y) :
    ∃ u, v = ((U.poolSpin I).act (I.diag z hz) c d).H j u := by
  let a := T.slotChart (fun n _ => U.base n) hc hd
  let f n i : Module.End (E n).R (((U.base n).slot (c' n i) (d' n i)).H j) :=
    z n i • LinearMap.id
  have mem : a.H j v ∈ (T.flock f).range := by
    rw [← T.lane_range, T.mem_lane]
    filter_upwards [h] with ω h i
    exact (h i).imp fun _ => Eq.symm
  obtain ⟨w,hw⟩ := mem
  obtain ⟨u,rfl⟩ := (a.H j).surjective w
  refine ⟨u,(a.H j).injective (hw.symm.trans (T.flock_eq _ ?_))⟩
  exact (T.repH_act_diag I U.base hc hd z hz j u).mono fun _ h i => (h i).symm

private lemma pass {R : Type} [Ring R] {X X' Y Y' : DC R}
    {j} (a : X ⟶d X') {b : Y ⟶d Y'}
    (bij : Function.Bijective (b.H j)) {f : X ⟶d Y} {g : Y ⟶d Y}
    (f' : X' ⟶d Y') (g' : Y' ⟶d Y')
    (cf : ∀ v, b.f (f.f v) = f'.f (a.f v))
    (cg : ∀ v, b.f (g.f v) = g'.f (b.f v))
    (h : ∀ v, ∃ u, f'.H j v = g'.H j u)
    (v) : ∃ u, f.H j v = g.H j u := by
  obtain ⟨u',e⟩ := h (a.H j v)
  obtain ⟨u,rfl⟩ := bij.2 u'
  exact ⟨u,bij.1 ((DC.square_H cf j v).trans (e.trans (DC.square_H cg j u).symm))⟩

lemma Stroke.divide (h : U.Stroke t m) (ok : U.OK)
    (hc : Cart c c') (hd : Draw d d') (hz : Batch.QEntries z) (j)
    {e : HD I K} {e' : RowSeq I (Paint K)}
    (he : Draw e e') (de : d+t.charge I ≤ e)
    (de' : ∀ n i, d' n i+t.stamp n ≤ e' n i)
    (bij : Function.Bijective (((ok.migrate_goes I).map c e).H j))
    (div : ∀ᶠ n in uf.f, ∀ i v, ∃ u,
      ((h.carriesBase ok n).map (c' n i) (de' n i)).H j v = z n i • u)
    (v : ((U.F I).slot c d).H j) :
    ∃ u, ((h.carriesRaw I ok).map c de).H j v =
      ((U.spin I ok).act (I.diag z hz) c e).H j u := by
  refine pass ((ok.migrate_goes I).map c d) bij ((h.carriesPool I ok).map c de)
    ((U.poolSpin I).act (I.diag z hz) c e) ?_ ?_ ?_ v
  · intro a
    obtain ⟨a,rfl⟩ := (U.F I).rf_surj _ _ a
    rw [Carries.map_rf,Goes.map_rf,Goes.map_rf,Carries.map_rf]
    exact congrArg _ (Subtype.ext (U.stroke_migrate I _ _))
  · intro a
    obtain ⟨a,rfl⟩ := (U.F I).rf_surj _ _ a
    rw [Spin.act_rf _ (.diag z hz) (.diag z hz), Goes.map_rf,Goes.map_rf,
      Spin.act_rf _ (.diag z hz) (.diag z hz)]
    exact congrArg _ (Subtype.ext (U.migrate_spin I ok _ _))
  intro w
  refine lift_diag hc he hz j (((h.carriesPool I ok).map c de).H j w) ?_
  filter_upwards [repH_carries (F := fun n _ => U.base n) (G := fun n _ => U.base n)
      hc hd he (h.carriesPool I ok) de j w, T.eventually div]
    with ω hr hg i
  obtain ⟨u,hu⟩ := hg i ((T.slotChart (fun n _ => U.base n) hc hd).repH j w ω i)
  exact ⟨u,(hr i _ (h.carriesBase ok _) (de' _ i)).trans hu⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw
