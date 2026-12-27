module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Songbird
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QOrigin

/-!
# Propagation of marking information

* Local fullness of marked cohomology on the reduced pair is
  place-independent, by rational models and the
  rank lemma.
-/

set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Graph

open Depth P3.Vol P3.Paired Rec

variable {P : Probe.{0}} [P.Saturated]

private lemma goodMarks_independent (K : CochainComplex (QForm P) ℤ)
    {U : QForm P} (m : U ⟶ K.X 1)
    (c : m ≫ K.d 1 2 = 0) (hz : K.d 0 1 = 0) (v w : Place ℚ) :
    GoodMarks (((QForm.realizeFunctor P v).mapHomologicalComplex _).obj K)
      ((QForm.realizeFunctor P v).map m) ↔
    GoodMarks (((QForm.realizeFunctor P w).mapHomologicalComplex _).obj K)
      ((QForm.realizeFunctor P w).map m) := by
  rw [goodMarks_image c _ hz, goodMarks_image c _ hz]
  exact and_congr ((QForm.isIso_realizeMap_iff v).trans (QForm.isIso_realizeMap_iff w).symm)
    (forall_congr' fun _ => forall_congr' fun _ =>
      (QForm.isZero_realize_iff v _).trans (QForm.isZero_realize_iff w _).symm)

namespace Roc.Pack

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} [T.Law] [T.RankComplete] [T.integral.RankComplete] [T.AllObj] [T.AllMap]
  {F : C ⥤ Lat P} [F.Additive] {p : IEmbed T (Lat.tameSys P) F} {S : Stack C}
  {q : Reactor (S.image (RCat.core T .H))} {L : Loft q} {ι : Type} [Fintype ι]
  {W : SCat T .H} {a : Roc ι W L}
  {sl : Sleeve (a.seeds p)} (k : a.Pack p sl) (t : Tune p ι W)


private lemma rings {D : Type*} [Category* D] [Abelian D]
    (G : QForm P ⥤ D) [G.Additive] :
    (k.lyric t).Rings (Lat.toQFunctor P ⋙ G) ↔
      GoodMarks ((G.mapHomologicalComplex _).obj k.K) (G.map (k.lead t)) := by
  refine goodMarks_ext (.refl _) (fun _ _ => .refl _) ?_ ?_
  · erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · intro i hi
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, Pair.complex'_d,
      ← Blocks.map_d, k.lyric_d]
    rfl

lemma sonorous_iff :
    (k.lyric t).Sonorous ↔ GoodMarks k.K (k.lead t) :=
  k.rings t (𝟭 _)

lemma hear (v : Place ℚ)
    (f : t.chest.out.realize v ≅ (a.hold p).out.realize v) :
    ((k.lyric t).send (Lat.realizeFunctor P v) f).Heard ↔
      GoodMarks (((QForm.realizeFunctor P v).mapHomologicalComplex _).obj k.K)
        ((QForm.realizeFunctor P v).map (k.lead t)) := by
  rw [← k.rings]
  simp only [Lat.toQFunctor_comp_realize]
  exact Verse.send_acyclic_iff ..

lemma travels (v w : Place ℚ) (f g) :
    ((k.lyric t).send (Lat.realizeFunctor P v) f).Heard ↔
    ((k.lyric t).send (Lat.realizeFunctor P w) g).Heard := by
  rw [k.hear, k.hear]
  exact goodMarks_independent k.K _ (k.lead_cycle t) k.d_zero v w

end Roc.Pack


namespace Quorum

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι]
variable (Q : Quorum B Y ι)

abbrev high := (Ban.forget ..).mapIso Q.clef

namespace Call.Load

variable {Q} {s : Soundings} {S : Finset Nat.Primes} {h : Q.Call s S} (k : h.Load)

lemma listen_eq :
    k.listen = k.verse.send (Lat.realizeFunctor _ (.infinite default)) Q.high :=
  k.verse.send_map ..

lemma heard (p q : Nat.Primes) :
    (k.whistle p).Heard ↔ (k.whistle q).Heard :=
  k.travels (Nest.tune ..) (.finite p) (.finite q) (Q.pitch p) (Q.pitch q)

end Call.Load
end Quorum

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
