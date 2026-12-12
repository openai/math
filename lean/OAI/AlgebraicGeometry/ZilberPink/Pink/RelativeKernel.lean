module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.SpecialDimension
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomainPair

/-!
# Relative kernel seen in the left Lie algebra
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp}
lemma fst_d_inl (X : G.lie) : fst.d ((inl H).d X) = X := by
  rw [← Hom.d_comp,show fst.comp (inl H) = G.id by exact Hom.ext_fun (fun _ => fst_both _ _), d_id]
lemma snd_d_inl (X : G.lie) : snd.d ((inl H).d X) = 0 := by
  rw [← Hom.d_comp,show snd.comp (inl H) = trivialHom G H by exact Hom.ext_fun (fun _ => snd_both _ _),
    d_trivialHom]
end QGrp

namespace Hodge
variable {G H R : QGrp} (h : Hodge G) (k : Hodge H)

/-- Directions on the left invisible to the right. -/
abbrev hush := (h.pair k).tone.comap (inl H).d.toLinearMap

lemma hush_pitch (X) : X ∈ h.hush k ↔ (inl H).d X ∈ (h.pair k).pitch snd :=
  (and_iff_left_of_imp (fun _ => snd_d_inl X)).symm

lemma hush_tone : h.hush k ≤ h.tone := by
  intro X hx
  rw [← (h.pair k).tone_map fst _ (h.pair_fst k)]
  exact ⟨_,hx,fst_d_inl X⟩

lemma hush_mono (t : Hodge R) (f : H.Hom R) (e : ∀ s, t s = f (k s)) :
    h.hush k ≤ h.hush t := by
  let u := G.id.cross f
  have c : u.comp (inl H) = inl R := Hom.ext_fun fun X => by
    rw [Hom.comp_apply,inl_apply,inl_apply,G.id.cross_both,map_one]; rfl
  have a (s) : h.pair t s = u (h.pair k s) := by
    rw [pair_apply,pair_apply,G.id.cross_both,e]; rfl
  rw [hush,hush, ← (h.pair k).tone_map u _ a]
  intro X hx
  exact ⟨_,hx,show u.d ((inl H).d X) = (inl R).d X by rw [← Hom.d_comp,c]⟩

lemma hush_bot : h.hush k = ⊥ ↔ (h.pair k).pitch snd = ⊥ := by
  constructor
  · intro e
    refine bot_unique fun X hx => ?_
    have d : (inl H).d (fst.d X) = X :=
      d_ext (fst_d_inl _) ((snd_d_inl _).trans (Eq.symm hx.2))
    have v : fst.d X ∈ h.hush k := by rw [hush_pitch,d]; exact hx
    rw [e,Submodule.mem_bot] at v
    rw [v,map_zero] at d
    exact d.symm
  · intro e
    refine bot_unique fun X hx => ?_
    rw [hush_pitch,e,Submodule.mem_bot] at hx
    change X = 0
    rw [← fst_d_inl (H := H) X,hx,map_zero]

/-- Graph case. -/
lemma hush_ker (f : G.Hom H) (e : ∀ t, k t = f (h t)) {X} (hx : X ∈ h.hush k) :
    f.d X = 0 := by
  rw [hush, ← h.tone_map (G.id.join f) _ (fun t => by rw [pair_apply,e]; rfl)] at hx
  obtain ⟨Y,-,w⟩ := hx
  change (G.id.join f).d Y = (inl H).d X at w
  have l := congrArg fst.d w
  have r := congrArg snd.d w
  rw [← Hom.d_comp,fst_d_inl,show fst.comp (G.id.join f) = G.id from
    Hom.ext_fun (fun _ => fst_both _ _),d_id] at l
  rwa [← Hom.d_comp,snd_d_inl,show snd.comp (G.id.join f) = f from
    Hom.ext_fun (fun _ => snd_both _ _),l] at r
