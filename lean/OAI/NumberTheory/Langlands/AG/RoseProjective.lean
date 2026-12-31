module

public import OAI.NumberTheory.Langlands.AG.BlowupAPI
public import OAI.NumberTheory.Langlands.AG.Rose
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.DescentAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Cartier

import OAI.NumberTheory.Langlands.AG.Kernel
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.RelativeProp

import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.AffineDescent

/-! # Projectivity of rose spaces and their perfections -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open QC Space

variable {k : Type} [Field k] {X Y : Space k}
    (p : ℕ) [Fact p.Prime] [cp : CharP k p] [PerfectRing k p]


section atlas

lemma PQPChart.fpqcCover {a : X ⟶ Y} (ha : PQPChart a)
    (hs : Function.Surjective (ptMap a)) : FpqcSurj a := by
  have f := ha.etale.smooth
  have h : FpqcJoint (fun _ : Unit => a) :=
    .of_flat_lfp (fun _ => f.flat) (fun _ => f.locallyFinitePresentation) fun y => ⟨(), hs y⟩
  exact fun _ y => (h y).mono fun _ e => e.choose_spec

variable [ChartedAPI k]

lemma BlowTest.isPerfect (h : BlowTest X) : IsPerfect p X := by
  rcases h with h|⟨_, q, _, hq, _, h⟩
  · exact h.isPerfect p
  · obtain rfl := CharP.eq k hq cp
    exact h

lemma BlowTest.reduced (h : BlowTest X) : Reduced X := by
  rcases h with h|⟨ha, q, _, _, _, h⟩
  · exact h.reduced
  · have := ha.scheme
    exact PerfectLocal.reduced q

lemma Charted.exists_cutter (hx : Charted X) {I : QIdeal X} (hf : I.FG) :
    ∃ (M : QC X) (c : M ⟶ unit X), M.IsFinite ∧ imageIdeal c = I := by
  obtain ⟨U, a, ha, hs⟩ := hx.atlas
  have := ha.domain.qcSepScheme
  obtain ⟨M, c, hc⟩ := I.exists_sheaf a ha.etale.smooth.flat (ha.fpqcCover hs)
  exact ⟨M, c, hc.isFinite hf, hc.image⟩

lemma BlowTest.stamped [CartierAPI] (hx : BlowTest X) {I : QIdeal X} (hf : I.FG)
    (hp : I.Principal) (hd : Dense I.good) : I.Stamped := by
  have hr := hx.reduced
  rcases hx with hx|hx
  · obtain ⟨U, a, ha, hs⟩ := hx.atlas
    have := ha.domain.qcSepScheme
    have f := ha.etale.smooth
    apply CartierAPI.atlas f.flat (ha.fpqcCover hs)
    apply CartierAPI.dense ha.domain.charted.reduced (hf.pull _) (hp.pull _)
    rw [QIdeal.good_pull]
    exact hd.preimage (f.flat.isOpenMap f.locallyFinitePresentation)
  · have := hx.1.scheme
    exact (CartierAPI.dense hr hf hp hd).stamped

end atlas

theorem stampAPI [CartierAPI] [∀ (k : Type) [Field k], ChartedAPI k] : StampAPI where
  exists_stamp hx _ hf hp hd := (hx.stamped hf hp hd).imp fun _ => And.symm


section perfect

variable [ChartedAPI k]

lemma perfected_projMap {f : X ⟶ Y} (hf : ProjMap f) (hy : Charted Y) :
    Charted (X.perfection p) ∧ PQPProper (perfection.proj p X ≫ f) := by
  have := hy.isPerfect p
  refine ⟨hf.charted p (Charted.of_iso (asIso (perfection.proj p Y)) hy), ?_⟩
  exact (hf.pqpProper p).comp (.of_isIso (perfection.proj p Y))

variable [AmpleAPI] [AmpleDescent]

lemma perfected_relAmple {f : X ⟶ Y} {L : Line X}
    (hf : ProjMap f) (hy : Charted Y) (ha : RelAmple f L) :
    RelAmple (perfection.proj p X ≫ f) (L.pull (perfection.proj p X)) := by
  have := hy.isPerfect p
  have := hy.fpqcSheaf
  have := (perfected_projMap p hf hy).1.fpqcSheaf
  obtain ⟨U, u, hu, hs⟩ := hy.atlas
  apply RelAmple.of_fpqcSurj (relFpqc _) (hu.fpqcCover hs)
  have := hu.domain.charted.isPerfect p
  let sq := pb.isPullback f u
  have s : IsPullback (u.perfection p) (perfection.proj p U) (perfection.proj p Y) u :=
    .of_vert_isIso ⟨rfl⟩
  have t : IsPullback ((pb.fst f u).perfection p)
      (perfection.proj p _ ≫ pb.snd f u) (perfection.proj p X ≫ f) u :=
    (sq.perfection p).paste_vert s
  refine RelAmple.factor t ?_ (pb.isPullback _ _) _ (Category.id_comp _)
  have := hu.domain.qcSepScheme
  have := (hf.pb_snd u).proper.finiteType.locallyFiniteType.representable.scheme
  exact (ha.base sq).pull (perfection.affine_proj p (pb f u)).quasiAffine

end perfect

namespace Rose

variable {M : QC X} (c : M ⟶ unit X)

lemma closedImm_ι : ClosedImm (ι c) := (ideal c).closedImm_zeros

variable [AmpleAPI] [Grass.API]

lemma ample_stamp (hm : M.IsFinite) : RelAmple (π c) (stamp c).L :=
  (ProjB.relAmple_O1 hm).pull (closedImm_ι c).affine.quasiAffine

lemma projMap (hm : M.IsFinite) : ProjMap (π c) :=
  ⟨(closedImm_ι c).projMap.proper.comp (Grass.proper_π hm 1), _, ample_stamp c hm⟩

end Rose

end OAI.NumberTheory.Langlands.AG
