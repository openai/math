module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.RunLinear
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Prism.PrismPass
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.MalletHead

/-!
# Swirling scalar contact coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open DC

variable {T} {L : Fabric T.target.R (Paint K)}
  {P G : ∀ i, Fabric (src i).R (Paint K)} {m : Mallet T L P}
  {J : Set (Paint K)} {d e r : Paint K} {j : ℤ}

variable {V : Type} [Fintype V] {c : V → Paint K}

namespace Prism
section
variable {R : Type} [Ring R] {F : Fabric R (Paint K)}

@[no_expose] def swirl (p : Prism F J c) (n : V → ℤ) (z : (F.slot J d).H j) :
    (F.slot J d).H j :=
  (p.epi_H d j (fun v => n v • (F.cut J (c v) d).H j z)).choose

lemma res_swirl (p : Prism F J c) (n : V → ℤ) (z : (F.slot J d).H j) (v) :
    (F.res (Set.subset_insert (c v) J) d).H j (p.swirl n z) =
      n v • (F.res (Set.subset_insert (c v) J) d).H j z :=
  (p.epi_H d j (fun v => n v • (F.cut J (c v) d).H j z)).choose_spec v

end

lemma run_swirl (p : Prism L J c) (n : V → ℤ)
    (h : m.Aligned) (a : Bits J) (q : ∀ i, Prism (G i) J c)
    (f g : ∀ i, (P i).Op (G i) J r)
    (wind : ∀ i v, (f i).cut (Set.subset_insert (c v) J) =
      n v • (g i).cut (Set.subset_insert (c v) J))
    (le : d+r ≤ e) (z) :
    run T f le j (m.head J d j z) = run T g le j (m.head J d j (p.swirl n z)) := by
  apply Prism.case_inj T q
  intro v
  have b := a.insert (p.nn v)
  rw [inlay_run,inlay_run,h.inlay _ b,h.inlay _ b,res_swirl,map_zsmul,map_zsmul]
  rw [funext (fun i => wind i v)]
  exact run_zsmul ..

lemma wind_turn (p : Prism L J c) (n : V → ℤ)
    (h : m.Aligned) (a : Bits J) (q : ∀ i, Prism (G i) J c)
    (f : ∀ i, (P i).Op (G i) J r) (k : ∀ i, (P i).Op (G i) J 0) (r0 : 0 ≤ r)
    (wind : ∀ i v, (f i).cut (Set.subset_insert (c v) J) =
      n v • ((k i).pay r0).cut (Set.subset_insert (c v) J))
    (le : d+r ≤ e) (l : d ≤ e) (z) :
    run T f le j (m.head J d j z) =
      run T k (add_zero e).le j (m.head J e j ((L.up J l).H j (p.swirl n z))) := by
  rw [p.run_swirl n h a q f (fun i => (k i).pay r0) wind,
      ← h.grow a, run_pre,run_pay]

end Prism

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
