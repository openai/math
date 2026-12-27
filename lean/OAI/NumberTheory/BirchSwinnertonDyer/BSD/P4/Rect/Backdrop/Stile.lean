module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Listen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Focus

/-!
# Sector actions on steps, in arithmetic Fog

Descend the cutoff-preserving sector action via the Γ sandwich
and clip inverses likewise (`stile`, `unclipStep`).
Then do locality on a step: clipping reduces to small balls, and
thin wall cuts fade in rank by the same sandwich.
This allows commuting a cut past a projection narrowing
the interval (without needing the gauge section to be natural).
Finally get compatibility with section reading at *any* cutoff.

Wire names:
* `listen_cut`, `listen_unclip`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop

open Rec Shore Time P3.Stars
open _root_.CategoryTheory CategoryTheory Limits

variable {C : Context} (D : Backdrop C) (Y : Primary)
variable {s t : Scene} (hs : Here C s.face) (ht : Here C t.face)
variable {u : Set (ℝ → ℝ)} {I J : Slab} {q r : ℝ} {a b : Shore.Caps}

local notation "F" => cabinAQ C.R
local notation "ψ" => fog C.R


private lemma listen_cok_aux (I : Slab) {z} (l : z ≤ I.hi) (a : Shore.Caps)
    (hz : z = min I.lo I.hi) {Z}
    (f : (ψ).obj ((D.road Y hs).Γ I.hi a) ⟶ Z)
    (h : (ψ).map ((D.road Y hs).raise l (.refl a)) ≫ f = 0) :
    ∃ g, D.listen Y hs I I.hi a ≫ g = f := by
  rcases le_total I.lo I.hi with e | e
  · rw [min_eq_left e] at hz
    subst z
    let S := D.octave Y hs e a
    refine ⟨S.inr ≫ f, ?_⟩
    rw [←D.octave_snd Y hs e]
    rw [←D.octave_inl Y hs e] at h
    conv => rhs; rw [←Category.id_comp f, ←S.total]
    rw [Preadditive.add_comp, Category.assoc, h, comp_zero, zero_add, Category.assoc]
  · rw [min_eq_right e] at hz
    subst z
    rw [raise_refl, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact ⟨0, by rw [comp_zero, h]⟩

private def wharf (I : Slab) :
    Wharf (D.road Y hs).toShore ((F).obj (D.step Y s I)) (min I.lo I.hi) I.hi where
  le := min_le_right ..
  π a := D.listen Y hs I I.hi a
  nat ab := D.raise_listen Y hs I le_rfl ab
  zero a := by rw [raise_listen, D.listen_low Y hs (min_le_left ..)]
  epi a := by obtain ⟨g, h⟩ := D.listen_split Y hs I a; exact ⟨⟨g, h⟩⟩
  cok a := D.listen_cok_aux Y hs I _ a rfl

noncomputable def stile (I : Slab) : SectorProj s.face ((F).obj (D.step Y s I)) :=
  (D.wharf Y hs I).projection

noncomputable def unclipStep (I : Slab) (c : (D.ribbon s).Clip (D.ribbon t) u) :
    (F).obj (D.step Y t I) ⟶ (F).obj (D.step Y s I) :=
  (D.wharf Y ht I).map (D.wharf Y hs I)
    ((D.ribbon_valid hs).reaches_unclip (D.ribbon_valid ht) Y c)

lemma stile_junk (I) (h : ¬ IsSector s.face u) : (D.stile Y hs I).cut u = 0 :=
  (D.wharf Y hs I).map_zero _ ((D.ribbon_valid hs).reaches_cut Y u)
    ((D.ribbon_valid hs).cut_junk Y h)

lemma stile_supported (I) : (D.stile Y hs I).SupportedOn s.times := by
  rw [←s.times_uniform]
  exact (D.wharf Y hs I).supported

lemma stile_tight (I) : (D.stile Y hs I).Tight :=
  SectorProj.tight_star (D.stile_supported Y hs I) (fun _ _ => Set.finite_range _)

lemma stile_free (I) : (D.stile Y hs I).Free :=
  (D.wharf Y hs I).free

open Topology in
lemma stile_fades (I) {i j} (hi : i ∈ s.face) (hj : j ∈ s.face) (h : i ≠ j) (z : ℝ) :
    Depth.RCat.Fades (𝓝[>] 0) (fun ε => (D.stile Y hs I).cut (slab i j z ε)) :=
  (D.wharf Y hs I).fades hi hj h z

variable {D} in
lemma shrinkElem (p : (D.ribbon s).Shrink (D.ribbon t)) : Elem s t :=
  ⟨(Aster.uniform_le s t).mp p.le, p.root⟩

lemma crossWater_crest (p : (D.ribbon s).Shrink (D.ribbon t)) :
    (D.crossWater Y hs ht (shrinkElem p).le).Crest :=
  p.crest ..

private lemma turn_wharf (p : (D.ribbon s).Shrink (D.ribbon t)) (I : Slab) :
    (F).map (D.turn Y ((shrinkElem p).pass (le_refl I))) =
      (D.wharf Y hs I).map (D.wharf Y ht I) (D.crossWater_crest Y hs ht p).reaches := by
  have e := (D.crossWater_crest Y hs ht p).pays I.hi 0
  rw [←cancel_epi (D.listen Y hs I I.hi 0), D.listen_turn Y hs ht _ e]
  exact ((D.wharf Y hs I).map_π (D.wharf Y ht I) (D.crossWater_crest Y hs ht p).reaches e).symm

@[reassoc] lemma shrink_cut (p : (D.ribbon s).Shrink (D.ribbon t)) (I : Slab)
    (hu : IsSector s.face u) :
    (F).map (D.turn Y ((shrinkElem p).pass (le_refl I))) ≫ (D.stile Y ht I).cut u =
      (D.stile Y hs I).cut u ≫ (F).map (D.turn Y ((shrinkElem p).pass (le_refl I))) := by
  have eq := (D.ribbon_valid hs).ferry_cut (D.ribbon_valid ht) Y p.via hu
  rw [D.turn_wharf Y hs ht p]
  unfold stile Wharf.projection
  dsimp only
  rw [Wharf.map_comp, Wharf.map_comp]
  exact Wharf.map_congr _ _ _ _ eq

@[reassoc] lemma turn_unclip (c : (D.ribbon s).Clip (D.ribbon t) u) (I : Slab) :
    (F).map (D.turn Y ((shrinkElem c.toShrink).pass (le_refl I))) ≫
      D.unclipStep Y hs ht I c = (D.stile Y hs I).cut u := by
  rw [D.turn_wharf Y hs ht c.toShrink, unclipStep, Wharf.map_comp]
  exact Wharf.map_congr _ _ _ ((D.ribbon_valid hs).reaches_cut Y u)
    ((D.ribbon_valid hs).ferry_unclip (D.ribbon_valid ht) Y c)

@[reassoc] lemma unclip_turn (c : (D.ribbon s).Clip (D.ribbon t) u) (I : Slab) :
    D.unclipStep Y hs ht I c ≫
      (F).map (D.turn Y ((shrinkElem c.toShrink).pass (le_refl I))) =
      (D.stile Y ht I).cut u := by
  rw [D.turn_wharf Y hs ht c.toShrink, unclipStep, Wharf.map_comp]
  exact Wharf.map_congr _ _ _ ((D.ribbon_valid ht).reaches_cut Y u)
    ((D.ribbon_valid hs).unclip_ferry (D.ribbon_valid ht) Y c)

variable (s) in
lemma clipFocus (x ε) :
    (D.ribbon s).Clip (D.ribbon (s.focus s.face x ε)) (ball s.face x (ε/4)) :=
  (D.ribbon s).clip_focus s.face x ε

/-- Narrowing the step interval commutes with all cuts. -/
@[reassoc] lemma cut_narrow (ij : I ≤ J) (u) :
    (D.stile Y hs I).cut u ≫ (F).map (D.turn Y (.self s ij)) =
      (F).map (D.turn Y (.self s ij)) ≫ (D.stile Y hs J).cut u := by
  by_cases hu : IsSector s.face u
  · refine SectorProj.locality _ _ (D.stile_tight Y hs J) (fun _ h => D.stile_free Y hs J h)
      le_rfl le_rfl ?_ hu
    intro x ε hε
    let t := s.focus s.face x ε
    have ht : Here C t.face := hs
    have c : (D.ribbon s).Clip (D.ribbon t) (ball s.face x (ε/4)) :=
      D.clipFocus s x ε
    have st := shrinkElem c.toShrink
    have m : IsSector t.face (ball s.face x ε) := IsSector.ball
    refine ⟨ε / 4, by positivity, SectorProj.locality_test _ _
      ((F).map (D.turn Y (st.pass (le_refl I)))) _
      (D.unclipStep Y hs ht J c) ((F).map (D.turn Y (.self t ij))) ?_
      (D.turn_unclip Y hs ht c J) ?_⟩
    · rw [←D.shrink_cut Y hs ht c.toShrink I IsSector.ball,
        (D.stile_supported Y ht I).cover m (s.times_focus x le_rfl hε),
        (D.stile Y ht I).univ, Category.comp_id]
    · rw [←Functor.map_comp, ←Functor.map_comp]
      unfold turn
      rw [go_go, go_go]
  · rw [D.stile_junk Y hs I hu, D.stile_junk Y hs J hu, comp_zero, zero_comp]

@[reassoc] lemma listen_cut (I)
    (p : ((D.ribbon_valid hs).cut Y u).Pays q a r b) :
    D.listen Y hs I q a ≫ (D.stile Y hs I).cut u =
      (ψ).map p.sectionMap ≫ D.listen Y hs I r b := by
  let J : Slab := ⟨I.lo, max I.hi (max q r)⟩
  have ji : J ≤ I := ⟨le_rfl, le_max_left ..⟩
  have qj : q ≤ J.hi := le_trans (le_max_left ..) (le_max_right ..)
  have rj : r ≤ J.hi := le_trans (le_max_right ..) (le_max_right ..)
  have e := (D.ribbon_valid hs).reaches_cut Y u
  have w : ((D.ribbon_valid hs).cut Y u).Pays J.hi a J.hi b := ⟨e _, p.spends⟩
  have hJ : D.listen Y hs J J.hi a ≫ (D.stile Y hs J).cut u =
      (ψ).map w.sectionMap ≫ D.listen Y hs J J.hi b :=
    (D.wharf Y hs J).map_π (D.wharf Y hs J) e w
  rw [←D.listen_narrow_assoc Y hs ji, ←D.cut_narrow Y hs ji,
    ←D.raise_listen_assoc Y hs J qj (.refl a), ←Category.assoc _ ((D.stile Y hs J).cut u),
    hJ, Category.assoc, D.listen_narrow Y hs ji, ←Functor.map_comp_assoc,
    ←p.compare w qj (.refl _) rj (.refl _), Functor.map_comp_assoc, D.raise_listen]

@[reassoc] lemma listen_unclip (I) (c : (D.ribbon s).Clip (D.ribbon t) u)
    (p : ((D.ribbon_valid hs).unclipShip (D.ribbon_valid ht) Y c).Pays q a r b) :
    D.listen Y ht I q a ≫ D.unclipStep Y hs ht I c =
      (ψ).map p.sectionMap ≫ D.listen Y hs I r b := by
  have e := D.crossWater_crest Y hs ht c.toShrink
  have w := e.pays q a
  have : IsSplitEpi w.sectionMap := e.sectionMap q a
  have hw : D.crossWater Y hs ht (shrinkElem c.toShrink).le ≫
      (D.ribbon_valid hs).unclipShip (D.ribbon_valid ht) Y c =
      (D.ribbon_valid hs).cut Y u :=
    (D.ribbon_valid hs).ferry_unclip (D.ribbon_valid ht) Y c
  have k : ((D.ribbon_valid hs).cut Y u).Pays q a r b := by rw [← hw]; exact w.comp p
  rw [←cancel_epi ((ψ).map w.sectionMap),
    ←D.listen_turn_assoc Y hs ht ((shrinkElem c.toShrink).pass (le_refl I)) w,
    D.turn_unclip Y hs ht c I, D.listen_cut Y hs I k,
    ←Functor.map_comp_assoc, w.sectionMap_comp, Hom.Pays.congr_sectionMap hw _ k]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
