module

public import OAI.NumberTheory.Langlands.AG.GD.Invariance
public import OAI.NumberTheory.Langlands.AG.Gr.Stage
public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.NumberTheory.Langlands.AG.Wing.Plume
import OAI.NumberTheory.Langlands.AG.RoseProjective
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.StalkSmooth
import OAI.NumberTheory.Langlands.AG.Wing.Wield

/-! # Ordinary stages: center, strict wing and joint -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

open Gr
open Space.prod (snd)

variable {k : Type} [Field k] {G X Y : Space k}

lemma reduced (hx : Smooth (toPt X)) : Reduced X :=
  Smooth.reduced (hx.comp (BaseStable.of_iso Smooth (ptIso k).hom))
    (reduced_spec (CommAlgCat.of k k))

lemma smooth_snd (hx : Smooth (toPt X)) (Y : Space k) : Smooth (snd : X ×ₛ Y ⟶ Y) :=
  hx.base (Space.prod.isPullback X Y)

lemma smooth_product (hx : Smooth (toPt X)) (hy : Smooth (toPt Y)) :
    Smooth (toPt (X ×ₛ Y)) := (smooth_snd hx Y).comp hy

variable [Gr G] {d : ℕ}

lemma Body.stage (hx : Body X d) {a : Ac G X} (E : ELine a.gd) (ha : Ample E.val) : a.Stage :=
  ⟨hx.qp, hx.smooth, ⟨_, hx.pure⟩, E, ha⟩

variable [CartierAPI]

private lemma regular (hx : Smooth (toPt X)) (s : QIdeal.Stamp X) (hd : Dense s.ideal.good)
    {f : Y ⟶ X} (hf : Smooth f) : (s.pull f).Regular :=
  letI := (hf.comp hx).representable.scheme
  (s.pull f).regular_of_dense (reduced (hf.comp hx))
    (by rw [QIdeal.Stamp.ideal_pull, QIdeal.good_pull]
        exact hd.preimage (hf.flat.isOpenMap hf.locallyFinitePresentation))

lemma Stem.Clean.stages [AmpleAPI] [Grass.API] [ProjB.CellAPI] {ι : Type} {u : Stem X ι}
    (h : u.Clean d) (aff : IsAffine X)
    (actor : Actor G) {a : Ac G X} (hi : a.gd.KeepsIdeal u.ideal) (hd : Dense u.stamp.ideal.good) :
    ∃ (s : Ac G u.S) (c : Ac G u.C) (d : Ac G u.D),
      s.Stage ∧ c.Stage ∧ d.Stage ∧
      s.Equivariant a u.s ∧ c.Equivariant a u.c ∧
      d.Equivariant s u.ds ∧ d.Equivariant c u.d := by
  have := h.finite
  have hs := h.body_S.smooth
  have hp := smooth_snd actor.smooth u.S
  obtain ⟨c, hc⟩ := u.center_action hi
  obtain ⟨s, w, E, he⟩ := u.strict_action hi
    (by
      have := hs.representable.scheme
      exact u.stamp.regular_of_dense (reduced hs) hd)
    (regular hs u.stamp hd hp) (regular hs u.stamp hd ((smooth_snd actor.smooth _).comp hp))
  obtain ⟨d, ds, dc⟩ := pullback_action u.ds_isPullback w hc
  have ae : Ample E.val := by
    rw [he]
    exact (ProjSpace.ample_O1 aff ι).pull_affine (Rose.closedImm_ι (freeLift u.x)).affine
  have ac := u.closed_c.affine.isAffine aff
  exact ⟨s, c, d, h.body_S.stage E ae, h.body_C.stage (.one c.gd) (ac.ample (.one _)),
    h.body_D.stage (E.pull ds.gdMap) (ae.pull_affine u.cuts_s.closed.affine), w, hc, ds, dc⟩

end OAI.NumberTheory.Langlands.AG.Wing
