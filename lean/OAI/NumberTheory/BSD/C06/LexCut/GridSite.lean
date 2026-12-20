module
public import OAI.NumberTheory.BSD.C06.LexCut.Site
public import OAI.NumberTheory.BSD.C06.LexCut.Grid
public import OAI.NumberTheory.BSD.C06.Lex.WidthSite

/-!
# Specifying cuts on grid sites

* Pullback along pencil columns.
* `Cut.exists_of_steps`, `Cut.exists_of_grid`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG

namespace LexMod.Cut

variable {E : Geo} {J : Scope} {C : Stage} {F : LexMod (widthChart E J) C}

section

variable (X : F.Cut) {U V W : Width} {s t : MarkVal}

variable [EncodeAPI] [stage.GradeAPI]

theorem comap_pencil (W : Width)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    (F.act W (W+U) s).comap (X.eval (W+U)) ⊓
      (F.act W (W+V) t).comap (X.eval (W+V)) = X.eval W := by
  apply le_antisymm _ (fun _ hx => ⟨X.act_mem _ _ _ hx, X.act_mem _ _ _ hx⟩)
  intro x hx
  let y : X.sub.eval (W+U) := ⟨_,hx.1⟩
  let z : X.sub.eval (W+V) := ⟨_,hx.2⟩
  have h := F.lExact_pencil W hu hv hs ht hn
  have k := X.sub.lExact_pencil W hu hv hs ht hn
  obtain ⟨u,hu⟩ := k.exact.exists_eq (y := (y,z))
    (Subtype.ext (h.exact.apply_eq_zero x))
  have e : u.1 = x := h.injective
    (congrArg (fun p : X.sub.eval (W+U) × X.sub.eval (W+V) => (p.1.1,p.2.1)) hu)
  rw [← e]
  exact u.2

theorem comap_step [MarkAPI] (W : Width) {i : Axis} (hi : i ∈ J) :
    (F.act W (W + 2 • i.sq) (markZ E i ^ 2)).comap (X.eval (W + 2 • i.sq)) ⊓
      (F.act W (W + 2 • i.sq) (markX E i)).comap (X.eval (W + 2 • i.sq)) = X.eval W :=
  X.comap_pencil W (.step hi) (.step hi) (pow_mem_sections (markZ_mem ..) _)
    (markX_mem ..) ((markZX_noBase E i).pow_left _)

end

variable [EncodeAPI] [stage.GradeAPI] [Curve.CoordAPI] [Curve.ThetaAPI]

private theorem lift_step_aux (W : Width) (a : ↥J) {V : Width}
    (hv : V = W + 2 • a.val.sq) (Z : (F.eval V).Cut) (X : (F.eval W).Cut)
    (h : (F.act W V (markZ E a ^ 2)).comap Z ⊓
      (F.act W V (markX E a)).comap Z ≤ X) :
    ∃ t, (F.map (.ofTag W) (.ofTag V) (((widthSetup E J).pen a).stepS t)).comap Z ⊓
      (F.map (.ofTag W) (.ofTag V) (((widthSetup E J).pen a).stepT t)).comap Z ≤ X := by
  subst hv
  refine ⟨tagStep E W a, ?_⟩
  rwa [F.map_tagStepS, F.map_tagStepT]

variable [stage.SetupAPI] [LexCogenAPI] [LexSiteAPI]

theorem exists_of_steps {ι : Type} (B : ι → Width) (hb : Nonempty ι)
    (hv : ∀ i, GoodWidthIn J (B i)) (X : ∀ i, (F.eval (B i)).Cut)
    (hm : ∀ i j s, s ∈ marks E (B j - B i) → (F.act (B i) (B j) s).map (X i) ≤ X j)
    (he : ∀ i a, a ∈ J → ∃ j, B j = B i + 2 • a.sq ∧
      (F.act (B i) (B j) (markZ E a ^ 2)).comap (X j) ⊓
        (F.act (B i) (B j) (markX E a)).comap (X j) ≤ X i) :
    ∃ Y : F.Cut, ∀ i, Y.eval (B i) = X i := by
  have st : (widthSetup E J).Stable (fun i => tagLine E J (B i)) := by
    refine ⟨hb, fun i a => ?_⟩
    obtain ⟨j,hj,_⟩ := he i _ a.property
    refine ⟨j, ?_⟩
    rw [hj]
    exact ⟨(rel_tag_step E (B i) a).iso⟩
  apply exists_of_site (F := F) (fun i => .ofTag (B i)) (stage.setup_good E Kalg true J _ st)
    (fun _ => .refl _) X
  · intro i j f
    have h := hm i j _ (encodeHom_tag_mem (hv i) (hv j) f)
    rwa [act_encodeHom] at h
  · intro i a
    obtain ⟨j,hj,h⟩ := he i _ a.property
    exact ⟨j,lift_step_aux (B i) a hj (X j) (X i) h⟩

theorem exists_of_grid {D : Set Width} (hd : IsGrid J D)
    (X : ∀ W ∈ D, (F.eval W).Cut)
    (hmap : ∀ U V hu hv s, s ∈ marks E (V-U) →
      (F.act U V s).map (X U hu) ≤ X V hv)
    (hstep : ∀ W hw i hi,
      (F.act W (W + 2 • i.sq) (markZ E i ^ 2)).comap (X _ (hd.step hw hi)) ⊓
        (F.act W (W + 2 • i.sq) (markX E i)).comap (X _ (hd.step hw hi)) ≤ X W hw) :
    ∃ Y : F.Cut, ∀ W hw, Y.eval W = X W hw := by
  obtain ⟨Y,h⟩ := exists_of_steps (fun i : D => i) hd.nonempty.to_subtype
    (fun i => hd.valid i.property) (fun i => X _ i.property)
    (fun i j => hmap _ _ i.property j.property)
    (fun i a ha => ⟨⟨_,hd.step i.property ha⟩, rfl, hstep _ i.property _ ha⟩)
  exact ⟨Y,fun W hw => h ⟨W,hw⟩⟩

end LexMod.Cut
end OAI.NumberTheory.BSD
