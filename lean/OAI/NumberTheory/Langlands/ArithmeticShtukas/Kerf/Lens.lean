module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Alloy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Squeeze
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Sampled
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# A fully lit pencil

Partners need to inspect the same Y-test packet at both widths,
using their common sensor. Also need a *good* sensor with this
condition throughout the sweep. Use the full window of rays.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

open Stand
open scoped Ac
variable {P : PairYears K S} {s : P.Slides} {r : ℝ}
  (h : P.Regular U r s)
  {M : Type} [GeneralizedBooleanAlgebra M]

open Probe

lemma window_high {d : F → ℕ}
    (p : (test x U F m).Pencil d (F.window F)) (t : F → ℚ) (b : ℚ)
    (ht : (fun _ => max b 1) ≤ t) :
    let y := (p.f.obj (bundle d t)).val.tag.width
    F.White y ∧ ∀ i ∈ F, b ≤ y i := by
  intro y
  have hy : F.supports y := (p.f.obj (bundle d t)).ok.approaches.supports
  have e : F.pack y = t := by
    have e : F.pack y = (F.window F).label t := p.label t
    rw [e, Lab.Stencil.label, F.window_mat]
    exact (zero_add _).trans (F.pack_extend t)
  have hi (i) (hi : i ∈ F) : max b 1 ≤ y i := by
    exact (ht ⟨i,hi⟩).trans (congrFun e.symm _).le
  refine ⟨⟨hy, ?_, ?_⟩, fun i h => (le_max_left ..).trans (hi i h)⟩
  · intro i
    by_cases h : i ∈ F
    · exact (zero_le_one.trans (le_max_right ..)).trans (hi i h)
    · exact (hy i h).ge
  · intro r hr
    obtain ⟨⟨_,k⟩,hk,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨k, zero_lt_one.trans_le ((le_max_right ..).trans (hi _ hk))⟩

theorem lens [MintLaw] [LuminaLaw] [Forge.DialLaw]
    {bt n} (a : P.Both U bt n F m)
    {Ω : M}
    {R T : Row M (Stand.venue P.wide U F m).C.Obj}
    {f : R.src ⟶ T.src}
    (b : ℚ)
    (ok : ∀ {Y : Gleaner P.wide U m} {Z : Gleaner P.yr U m},
      Partners h F Y Z →
      ∀ (p : (test P.wide U F m).Packet), P.Sampled U F m p.val →
      (bill P.yr U F m).edict.program.ok p.val →
      F.White p.val.tag.width →
      (∀ i ∈ F, b ≤ p.val.tag.width i) →
      let Γ := see P.wide U F m Y p
      Quote Y.metal Ω r (R.map Γ) (T.map Γ) (Γ.map f)) :
    ∃ s : Scanner (Stand.venue P.wide U F m).C, s.Good ∧ Kerf.Lit s Ω r R T f := by
  obtain ⟨Y,Z,g⟩ := partners h a
  let L := F.daylot n
  have k : L.Ok F n := Face.daylot_ok (by exact Finset.Subset.refl F)
  have full : ∀ i : F, ∃ t, 0 < L.ray t i := by
    intro i
    exact ⟨i, by simp [L, Face.daylot, Face.rays]⟩
  obtain ⟨_,narrow⟩ := a.yr
  obtain ⟨_,wide⟩ := a.wide
  obtain ⟨z,ready,_⟩ := narrow.freshWheel k Usage.empty
  have w := ((a.ready k z).mp ready).calibrated wide
  let p : (test P.wide U F m).Pencil L.degree (F.window F) := w.pencil
  have flood : Flood (F.window F) :=
    ⟨fun i j => (k.sun i).nonneg j, full⟩
  refine ⟨sweep p Y, (LuminaLaw.glows a.wide g.1).scan p flood, ?_⟩
  refine (eventually_ge_atTop (fun _ : F => max b 1)).mono fun t ht => ?_
  let q := bundle L.degree t
  exact ⟨(look P.wide U F m Y).exact.comp
      ((test P.wide U F m).atPacket Y.metal.C (p.f.obj q)).exact,
    ok g (p.f.obj q) (a.sampled k full ready q)
      ((ready.calibrated narrow).accepts q)
      (window_high p t b ht).1 (window_high p t b ht).2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
