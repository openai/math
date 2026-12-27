module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Valance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Camera.Drop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Pointwise

/-!
# Compatibility with charts and stages

Given flags on a camera, also tag slots (or thickness stages).
Require strict bar (or strict shutter projection to that stage):
the quotient map takes *each* flag onto the corresponding one.
Then transfer the chart to the changed camera; sector projection
and transport transfer automatically. Similarly it now suffices
to prove the stage calculation for the changed stages.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute.Camera
open Mobile Formal SharedCat

universe w

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {I : Type} {J : Finset ℝ} {p : Nat.Primes} {W V : Coloring}
variable {Z : C} {N : Camera J I p Z} {s t : Faces J}

namespace Chart

variable {U : Atelier J p} {A : U.Key s} {Y : C}
variable (G : N.Chart A Y)

abbrev spot (α : Tag p W s) : Y ⟶ Y :=
  G.proj α ≫ G.put α

lemma bar_spot (α : Tag p W s) :
    G.bar ≫ G.spot α = N.spot α ≫ N.shine α ≫ G.bar := by
  rw [spot,bar_proj_assoc,chip_put]

lemma spot_eq {X : C} (f g : X ⟶ Y) (α : Tag p W s) :
    f ≫ G.spot α = g ≫ G.spot α ↔ f ≫ G.proj α = g ≫ G.proj α := by
  unfold spot
  rw [← Category.assoc, ← Category.assoc]
  have : Mono (G.put α) := mono_of_mono_fac (G.put_proj α)
  exact cancel_mono _

end Chart

namespace Coat
variable {E : C ⥤ D} {r : FTag (E.obj Z)} (K : N.Coat r)
variable {P Q : Runs I p}
variable [PreservesFiniteColimits E] [E.Additive]

variable [PreservesFiniteLimits E]

section
variable {U : Atelier J p} {A : U.Key s} {Y : C} {G : N.Chart A Y}
variable {q : FTag (E.obj Y)}

abbrev compatible (G : N.Chart A Y) (q : FTag (E.obj Y)) : Prop :=
  (K.row _).Strict q (E.map G.bar)

variable (h : K.compatible G q)

abbrev chart : K.form.Chart A q.f where
  bar := h.maps.f
  epi := h.epi
  kernel := by rw [h.kernel, ← Subobject.fmap_kernel, G.kernel]

lemma bar : (K.row _).Last q G.bar (K.chart h).bar := h.maps.last

lemma spot (α : Tag p W s) : q.Last q (G.spot α) ((K.chart h).spot α) := by
  apply FTag.Last.cancel h
  change (K.row _).Last q _ ((K.chart h).bar ≫ _)
  rw [Chart.bar_spot,Chart.bar_spot]
  exact (K.res _).last.comp ((K.shine _).last.comp (K.bar h))

lemma mark (f : N.Op) : (K.row _).Last q (G.mark f) ((K.chart h).mark f) :=
  (K.fire ..).last.comp (K.bar h)

lemma proj_eq {X : C} {j : FTag (E.obj X)} {f g : X ⟶ Y} {m n : j.f ⟶ q.f}
    (fm : j.Last q f m) (gn : j.Last q g n) {α : Tag p W s}
    (eq : f ≫ G.proj α = g ≫ G.proj α) :
    m ≫ (K.chart h).proj α = n ≫ (K.chart h).proj α :=
  (Chart.spot_eq ..).mp <| (fm.comp (K.spot h α)).unique (gn.comp (K.spot h α))
    ((G.spot_eq ..).mpr eq)

lemma travel {B : U.Key t} {Y' : C} {G' : N.Chart B Y'} {q' : FTag (E.obj Y')}
    (h' : K.compatible G' q')
    {f : Y ⟶ Y'} {m : q.f ⟶ q'.f} (fm : q.Last q' f m)
    {op : N.Op} {e : s ≤ t} {α : Tag p W t} (p : G.Travels G' e α f op) :
    (K.chart h).Travels (K.chart h') e α m op := by
  rw [Chart.Travels, ← Category.assoc, ← Category.assoc]
  exact K.proj_eq h' ((K.bar h).comp fm) ((K.fire ..).last.comp (K.bar h'))
    ((Category.assoc ..).trans (p.trans (Category.assoc ..).symm))

end

section

variable {a : ℝ → Tile p W} {d : Wind I}
variable (q : Tags E ((N.lab W).stage a d))
variable (h : ∀ s, (K.row _).Strict (q.app s) (E.map ((N.shutter s a).q d)))

include h

lemma stage_iso (s) :
    ∃ m : (K.form.shutter s a).modAt d ⟶ (q.app s).f,
      (K.form.shutter s a).q d ≫ m = (h s).maps.f ∧ IsIso m := by
  have e :
      kernelSubobject (h s).maps.f =
      kernelSubobject ((K.form.shutter s a).q d) := by
    apply (h s).kernel.trans
    rw [Subobject.kernel_proj]
    apply congrArg (K.row _).dim
    exact (Subobject.fmap_kernel E _).symm.trans (congrArg _ (Subobject.kernel_proj _))
  have := (h s).epi
  obtain ⟨m,i⟩ := descend_kernel _ _ e.ge
  obtain ⟨v,j⟩ := descend_kernel _ _ e.le
  exact ⟨m,i,v,
    by rw [← cancel_epi ((K.form.shutter s a).q d), ← Category.assoc, i,j,Category.comp_id],
    by rw [← cancel_epi (h s).maps.f, ← Category.assoc,j,i,Category.comp_id]⟩

lemma rich {τ : Prop} {fee : Fee D}
    [IsIso r.ba] [IsIso r.bf]
    (size : 4 ≤ J.card) (b : Legs q.b (E.obj Z))
    (go : ∀ s, b.app s ≫ q.ba.app s = E.map (((N.lab W).wire a d).app s))
    (rich : Rich τ (b.on q.bf) fee) :
    Rich τ ((K.form.lab W).wire a d) fee := by
  choose i eq iso using K.stage_iso q h
  let v : (K.form.lab W).stage a d ⟶ q.f := {
    app := i
    naturality s t f := by
      rw [← cancel_epi ((K.form.shutter s a).q d), ← Category.assoc,
        (K.form.lab W).q_stage f, Category.assoc, eq, ← Category.assoc _ (i s),eq]
      have m : (q.app s).Last (E := E) (q.app t) (((N.lab W).stage a d).map f)
          (q.f.map f) := FTag.Relates.last (E := E) (q.relates_map f)
      exact ((K.res _).last.comp (h t).maps.last).unique ((h s).maps.last.comp m)
        ((N.lab W).q_stage f).symm
  }
  have : IsIso v := (NatTrans.isIso_iff_isIso_app v).mpr iso
  have : IsIso (map v) := (F J).cochainFunctor.map_isIso _
  refine ⟨rich.root.iso (asIso v),
    (expect_iff (reach_pos size) v ((asIso r.bf).symm ≪≫ asIso r.ba)
      (fun s => ?_) (fun _ _ => inferInstance)).mpr rich.expect⟩
  change ((K.entry _).f ≫ _) ≫ i s = (CategoryTheory.inv r.bf ≫ r.ba) ≫ b.app s ≫ _
  rw [Category.assoc,eq,Category.assoc (CategoryTheory.inv r.bf), ← cancel_epi r.bf,
    IsIso.hom_inv_id_assoc,(K.entry _).bf_assoc,(h s).maps.bf,
    ← Category.assoc, ← Category.assoc r.ba]
  congr 1
  rw [← cancel_mono (q.ba.app s),Category.assoc,Category.assoc,go]
  change _ ≫ (h s).maps.b ≫ (q.app s).ba = r.ba ≫ E.map (_ ≫ _)
  rw [(h s).maps.ba,(K.entry _).ba_assoc,E.map_comp]

end
end Coat
end BSD.P3.Absolute.Camera

end OAI.NumberTheory.BirchSwinnertonDyer
