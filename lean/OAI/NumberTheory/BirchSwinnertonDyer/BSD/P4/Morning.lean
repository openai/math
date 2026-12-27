module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DawnGlassGlass

/-!
# Ordinary dawn and restoration of Seen structures

If a sensor iso from the measurements of a projective descends
to a sector iso, that gives a sector rig with the same lifting
and splitting data. Existence can be checked plot point by
plot point. Further, it is inherited along lifted split-monic
arrows which are also split monic at the sector level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log _root_.CategoryTheory CategoryTheory
variable (R : Realization) [R.World]

omit [R.World] in
lemma sunrise_complete : Complete R.plot R.rankA := R.complete_plot

omit [R.World] in
lemma sunrise_closed (s) : R.rankA.Closed (R.live s) := R.palette_closed _

@[instance_reducible]
def sunrise : Dawn (Drapery.ordinary R).toHorizon where
  A := R.A
  plot := R.plot
  base := R.live
  change := PlotHom.id _
  mem hx := hx
  eval := R.eyes.eval
  changeIso _ := Iso.refl _
  rank := R.rankA
  faithful := R.eyes_faithful
  measures := R.eyes_measures
  complete := sunrise_complete R
  closed := sunrise_closed R

lemma sunrise_fits : (sunrise R).Fits (S := Drapery.ordinary R) :=
  fun hu hv _ h =>
    let ⟨_,l,e⟩ := Rig.lift_hazy_iff.mp h
    (((sunrise R).tint_lift hu hv l).after _).congr e

namespace Rig

variable {R} {α I : Type} {b : Budget α} {B : α → AxBlock ℝ I}

variable (R b B) in
def pane :
    𝟭 (House R b B) ⋙ (sunrise R).sense b B ≅ House.discern R b B ⋙ scrub R b B :=
  (sunrise R).square b B

section sunrise

variable {x y : Seen R b B} {u : Rig (House.discern R b B) x}
    {v : Rig (House.discern R b B) y} {f : x ⟶ y}

abbrev sun (u : Rig (House.discern R b B) x) :=
  u.push (pane R b B)

lemma ap_sun (g : u.rep ⟶ v.rep) :
    u.sun.ap v.sun g = (scrub R b B).map (u.ap v g) :=
  ap_push (pane R b B) g

lemma of_sun (h : u.sun.Lift v.sun ((scrub R b B).map f)) : u.Lift v f :=
  let ⟨g,e⟩ := h
  ⟨g, scrub_injective_rig u v ((ap_sun _).symm.trans e)⟩

lemma of_sun_same {z : Rig (House.discern R b B) x} (h : u.sun.Same z.sun) : u.Same z :=
  ⟨of_sun (by simp; exact h.hom), of_sun (by simp; exact h.inv)⟩

lemma of_sun_lse (h : u.sun.LSE v.sun ((scrub R b B).map f)) : u.LSE v f := by
  have := (sunrise R).sense_faithful b B
  obtain ⟨g,rfl⟩ := of_sun h.lift
  have : IsSplitEpi g := h.split_lift (ap_injective ..) (ap_sun g)
  exact lse_ap ..

end sunrise

variable {x : Seen R b B}
    (p : Rig ((sunrise R).sense b B) ((scrub R b B).obj x))

def shine :
    (scrub R b B).obj ((House.discern R b B).obj p.rep) ≅ (scrub R b B).obj x :=
  ((pane R b B).app p.rep).symm ≪≫ p.iso

def Rosy : Prop :=
  ∃ e : (House.discern R b B).obj p.rep ≅ x, (scrub R b B).map e.hom = p.shine.hom

variable {p}

lemma rosy_mono {y} {v : Rig (House.discern R b B) y}
    {f : x ⟶ y} (split : IsSplitMono f) (l : p.LSM v.sun ((scrub R b B).map f)) :
    p.Rosy := by
  obtain ⟨g,e⟩ := l.lift
  have := (sunrise R).sense_faithful b B
  let k : (p.rep : House R b B) ⟶ v.rep := g
  have : IsSplitMono k := l.split_lift (ap_injective ..) e
  let i := (House.discern R b B).map k ≫ v.iso.hom
  have t : p.shine.hom ≫ (scrub R b B).map f = (scrub R b B).map i := by
    erw [← e]
    unfold shine ap
    erw [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
    dsimp [sun,push,i]
    erw [(pane R b B).hom.naturality_assoc k]
    simp
  obtain ⟨d,h⟩ := Down.sameMono (scrub R b B) (scrub_injective_rig v v) i f p.shine t
  exact ⟨d, by rw [← cancel_mono ((scrub R b B).map f), t, ← Functor.map_comp,h]⟩

variable (p)

variable {β : Type} (q : β → α)

include p in
abbrev flare : Rig ((sunrise R).sense (b.comp q) (B ∘ q))
    ((scrub R _ _).obj ((Seen.pull (b.comp q) q).obj x)) :=
  without_expected_type p.push ((sunrise R).pullSense b B q .rfl)

lemma shine_pull :
    (flare p q).shine = (Ent.pull q).mapIso p.shine := by
  apply Iso.ext
  simp [shine, flare, push, Dawn.pullSense]
  rfl

lemma rosy (h : ∀ i, (flare p (fun _ : Unit => i)).Rosy) : p.Rosy := by
  choose e he using h
  refine ⟨Pi.isoMk (fun s =>
    without_expected_type (Pi.eval _ ((),s.p,s.n)).mapIso (e s.i)), ?_⟩
  funext ⟨i,z⟩
  have t := he i
  rw [shine_pull] at t
  exact congrFun t ((),z)

def awake (h : p.Rosy) : Rig (House.discern R b B) x :=
  ⟨p.rep,h.choose⟩

lemma awake_iso (h : p.Rosy) : (p.awake h).sun.iso = p.iso :=
  Iso.ext (by
    change ((pane R b B).app _).hom ≫ (scrub R b B).map h.choose.hom = p.iso.hom
    erw [h.choose_spec,shine,Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc])

lemma awake_sun (h : p.Rosy) : (p.awake h).sun = p :=
  congrArg (Rig.mk p.rep) (p.awake_iso h)

variable {p} {y : Seen R b B} {r : Rig ((sunrise R).sense b B) ((scrub R b B).obj y)}
    (h : p.Rosy) (k : r.Rosy) {f : x ⟶ y}

lemma awake_ap {g} (e : p.ap r g = (scrub R b B).map f) :
    (p.awake h).ap (r.awake k) g = f := by
  apply scrub_injective_rig (p.awake h) (r.awake k)
  rw [← ap_sun, ← e]
  -- iso eq
  unfold ap
  rw [awake_iso, awake_iso]

variable {x y : Seen R b B} {u : Rig (saw R b B) x} {v : Rig (saw R b B) y}
    {z : Rig (House.discern R b B) x}

lemma tint_eq (hu : u.Represented) :
    (sunrise R).tint u hu = (u.extract hu).sun :=
  rfl

lemma tint_same (hu : u.Represented) :
    ((sunrise R).tint u hu).Same z.sun ↔ u.Same z.post := by
  rw [tint_eq]
  refine ⟨fun e => (lIso_extract hu).symm.same_trans (lIso_post_iff.mpr (of_sun_same e)), ?_⟩
  intro e
  have g := (lIso_post_iff.mp ((lIso_extract hu).same_trans e)).push (pane R b B)
  rw [Functor.mapIso_refl] at g
  exact g

variable {x y : Seen R b.bump (B ∘ Prod.fst)}
    {u : Rig (saw R _ _) x} {v : Rig (saw R _ _) y}
    (hu : u.Represented) (hv : v.Represented)
    {f : (haze R b (B ∘ Prod.fst)).obj x ⟶ (haze R b (B ∘ Prod.fst)).obj y}

lemma dull (h : ((sunrise R).glass u hu).Lift ((sunrise R).glass v hv) f) :
    u.hazy.Lift v.hazy f := by
  have l := Ovate.lift_into.mp h
  erw [Dawn.muted, Dawn.muted, tint_eq, tint_eq] at l
  obtain ⟨g,e⟩ := l
  erw [ap_after, ap_sun] at e
  exact lift_hazy_iff.mpr
    ⟨_, (lift_extract_iff hu hv).mp ((u.extract hu).lift_ap (v.extract hv) g), e⟩

end Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
