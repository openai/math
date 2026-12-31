module

public import OAI.NumberTheory.Langlands.AG.InvSystem.SpreadGlue
public import OAI.NumberTheory.Langlands.AG.ChartFin
public import OAI.NumberTheory.Langlands.AG.Diagonal

/-! # Target-local spreading -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open Langlands
open Space _root_.CategoryTheory Filter

variable {k : Type} [CommRing k] {X Y Z A B C L : Space k}
variable {ι : Type} [Preorder ι] {i j : ι} {s : InvSystem k ι}
variable {π : (i : ι) → L ⟶ s.obj i}

section
variable [AffineLimitLaw]
variable (P : MorProp k) [BaseStable P]
variable (fam : Families P) (aff : ∀ ⦃X Y⦄ ⦃f : X ⟶ Y⦄, P f → Affine f)
include fam aff

private lemma local_ev [Nonempty ι] [IsDirectedOrder ι] (h : s.IsAffineLimit π)
    {f : X ⟶ s.obj i} (hf : FinitePresentation f)
    {a : Y ⟶ X} {g : Y ⟶ L} (m : IsPullback a g f (π i)) (hg : P g)
    (ha : IsAffine A) (x : A ⟶ s.obj i) :
    ∀ᶠ j in atTop, ∀ (e : i ≤ j) ⦃Z⦄ ⦃b : Z ⟶ X⦄ ⦃l : Z ⟶ s.obj j⦄,
      IsPullback b l f (s.map e) → P (pb.snd l (pb.snd x (s.map e))) := by
  obtain ⟨_, v, y, sq⟩ := takePB x (π i)
  obtain ⟨t, ρ, u, ht, h1, h2, h3⟩ := h.branch ha.qcqs sq
  have al := ((h.law.affine i).base sq.flip).isAffine ha
  obtain ⟨_, _, _, r⟩ := takePB g y
  have hp := BaseStable.base (P := P) hg r
  have lim := r.paste_horiz m
  have d := fam.desc_affine ht ((aff hp).isAffine al) al (hf.base lim) hp
  let o : Set.Ici i := ⟨i, le_rfl⟩
  obtain ⟨_, _, l, s₀⟩ := takePB f (u o ≫ x)
  obtain ⟨_, s₁, -⟩ := splitPB lim s₀ (ρ o) (by rw [← Category.assoc, h1, sq.w])
  obtain ⟨j, e, hj⟩ := ((eventually_ge_atTop o).and (d.ev ht P (hf.base s₀) s₁)).exists
  obtain ⟨_, _, _, sj⟩ := takePB l (t.map e)
  have sml := sj.paste_horiz s₀
  rw [← Category.assoc, h2] at sml
  obtain ⟨_, m₁, -⟩ := h3 j
  refine (eventually_ge_atTop j.val).mono fun n b en _ _ l' big => ?_
  obtain ⟨w, -, eq⟩ := splitPB (pb.isPullback x (s.map en)) m₁ _ (s.map_trans j.property b)
  exact BaseStable.factor P sml (hj e sj)
    ((pb.isPullback l' _).paste_horiz big) w (by rw [← Category.assoc, eq, pb.condition])

lemma Families.spreads_target [TargetLocal P] : Spreads k P := by
  intro _ _ _ _ s _ _ h i _ _ hf _ _ _ m hg
  have := h.stage i
  obtain ⟨n, c, hc⟩ := Chart.fin_cover (s.obj i)
  let x (r : Fin n) := ofPoint (c r).x
  have joint : ZarJoint x := .of_open (fun r => (c r).isChart) (by
    intro z
    obtain ⟨r, h⟩ := hc z
    exact ⟨r, by unfold x; rw [range_ptMap_ofPoint]; exact h⟩)
  refine (eventually_all.mpr (fun r =>
    local_ev P fam aff h hf m hg ⟨_, ⟨Iso.refl _⟩⟩ (x r))).mono ?_
  intro j hj d _ _ _ m'
  exact TargetLocal.of_joint P (hf.base m').qcqsMap.rep.relZariski
    (joint.base fun _ => pb.isPullback _ (s.map d)) (fun r => hj r d m')

end

private lemma product_pb {f : X ⟶ A} {g : Y ⟶ B} {v : Y ⟶ X} {u : B ⟶ A}
    (m : IsPullback v g f u) :
    IsPullback (diagMap m.w) (pb.fst g g ≫ g) (pb.fst f f ≫ f) u := by
  -- base change of product
  refine isPullback_of_app ?_ ?_ ?_
  · exact hom_ext (fun _ y => m.w_app y.val.1)
  · intro _ x y e h
    exact Subtype.ext (Prod.ext (m.app_ext (congrArg (·.val.1) e) h)
      (m.app_ext (congrArg (·.val.2) e) (x.property.symm.trans (h.trans y.property))))
  · rintro _ ⟨⟨x, y⟩, e⟩ z h
    obtain ⟨x', rfl, rfl⟩ := m.exists_app x z h
    obtain ⟨y', rfl, t⟩ := m.exists_app y (g.app x') (e.symm.trans h)
    exact ⟨⟨(x', y'), t.symm⟩, rfl, rfl⟩

lemma spreads_separated [AffineLimitLaw] (hp : Spreads k ClosedImm) : Spreads k Separated := by
  intro _ _ _ _ s _ _ h i _ f hf _ _ _ m hg
  have hd : FinitePresentation (diagonal f) := by
    have hfst := hf.pb_fst f
    have id : diagonal f ≫ pb.fst f f = 𝟙 _ := rfl
    exact .of_comp (by rw [id]; exact .of_isIso _) hfst.finiteType.1 hfst.3
  obtain ⟨_, d, _, _, _, _, _, _, mb, r, o⟩ := step_relative _ h hp
    (h.source ((hf.pb_fst f).comp hf)) (product_pb m) hd
    (diag_sq m.w m.app_ext) hg.diagonal
  obtain ⟨_, _, _, n⟩ := takePB f (s.map d)
  apply Ev.of_step Separated n
  obtain ⟨w, -, e⟩ := splitPB (product_pb n) mb (𝟙 _) (Category.id_comp _)
  exact ⟨BaseStable.factor ClosedImm r o (diag_sq n.w n.app_ext) w e⟩

end OAI.NumberTheory.Langlands.AG.InvSystem
