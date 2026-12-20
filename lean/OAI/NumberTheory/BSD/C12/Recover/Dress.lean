module

public import OAI.NumberTheory.BSD.C12.Recover.Display
import OAI.NumberTheory.BSD.C06.Decor.TensorForm
import OAI.NumberTheory.BSD.C06.Decor.IntegralBase
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C12.Recover.Alignment

/-!
# Dressing the event

Tensor the program by its spectator. Only on this tensor are we
certain to have a Decor morphism for the snapshot event. Thus we
can decorate the event slice tensored by the spectator, and we can
normalize its rank by tensoring again with an appropriate spectator.

This is done for **all** rotations together.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD

open AC

private def BLex.Form.tensRightIso {A : AC} [A.Tensor] {S : LexChart}
    {F : LexMod S A.G} {X : A.G.Obj} (m : BLex.Form A F) (L : A.Form X) :
    (m.tensRight L).toBLex.Iso (m.toBLex.tensRight L.bundle) :=
  (m.toBLex.tensRight L.bundle).formIso.symm

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
  {S : LexChart} {F F' : LexMod S s.B.G}
  {f : Facet} {a b c : I → ℝ}

namespace AC.Decor.Lift

section

variable [s.Orbits f]
variable {d : (s.decor f a).Lift F} {d' : (s.decor f a).Lift F'}

theorem Allows.integral_turn {t : F.Hom F'}
    (h : d.Allows d' t) (z) :
    (d.turn z).Integral (d'.turn z) t := by
  rw [d.turn_eq_push z, d'.turn_eq_push z]
  exact (h.push _).integral

theorem dress_retract (d : (s.decor f a).Lift F)
    (i : F'.Hom F) (p : F.Hom F') (e : p.comp i = F'.id)
    (h : d.Allows d (i.comp p))
    (m : f.Zs I G → BLex.Form s.B F')
    (hm : ∀ z, (m z).Integral (d.turn z) i ∧ (d.turn z).Integral (m z) p) :
    ∃ d' : (s.decor f a).Lift F', ∀ z, d'.turn z = m z := by
  obtain ⟨d', hi, hp⟩ := d.exists_retract i p e h
  refine ⟨d', fun z => ?_⟩
  rw [le_antisymm_iff, ← BLex.Form.integral_id_iff, ← BLex.Form.integral_id_iff, ← e]
  exact ⟨(hm z).2.comp (hi.integral_turn z), (hp.integral_turn z).comp (hm z).1⟩

end

variable [DiagramAPI] (d : (s.decor f a).Lift F) {X : s.B.G.Obj}
  (w : (s.decor f b).Mark X)

theorem turn_tensRight (e : a + b = c) (z) :
    (d.tensRight (s.tensorAs f e) w).turn z =
      (d.turn z).tensRight (((s.push f b z).map w).form) := by
  rw [turn_eq_push, turn_eq_push]
  exact BLex.Form.ext fun U => Deck.Screen.push_tensorAs_form e (d.obj U) w z

variable {α : Type} [MeasurableSpace α]

theorem dress_event (hl : S.X.HasLines)
    {x : Label F.base.Cut α} (hx : ∀ z, (d.turn z).Act x) (u : Set α)
    (hu : let m := (s.tensor f _ _).map d.base w
          m.Allows m (x.proj u ⊗ₕ X.id)) :
    ∃ d' : (s.decor f (a+b)).Lift ((F.projector x u).slice.tensRight X),
      ∀ z, d'.turn z = ((hx z).event u).tensRight (((s.push f b z).map w).form) := by
  let t := F.projector x u
  have h : t.Idem := (hx 1).idem u
  refine (d.tensRight (s.tensorAs f rfl) w).dress_retract
    (t.sliceIncl.tensRight X.id) (h.sliceProj.tensRight X.id) ?_ ?_ _ ?_
  · rw [← LexMod.Hom.tensRight_comp, h.sliceProj_sliceIncl, Obj.Hom.id_comp, LexMod.id_tensRight_id]
  · rw [← LexMod.Hom.tensRight_comp, h.sliceIncl_sliceProj, allows_iff_base hl]
    have ht : t.base = x.proj u := (hx 1).gen.projector_base u
    rw [← ht] at hu
    exact hu
  · intro z
    rw [turn_tensRight]
    exact ⟨((hx z).event_incl u).tensRight (.id _), ((hx z).event_proj u).tensRight (.id _)⟩

theorem dress_size (hl : S.X.HasLines)
    {x : Label F.base.Cut α} (hx : ∀ z, (d.turn z).Act x) (u : Set α)
    (hu : let m := (s.tensor f _ _).map d.base w
          m.Allows m (x.proj u ⊗ₕ X.id))
    (hv : 0 < X.vol) (hn : ∀ z, ((s.push f b z).map w).form.bundle.Neutral)
    (r : ℝ) (hr : 0 < r) :
    ∃ L : s.Full S f, ∀ z, ∃ B : s.B.Bundle, B.Neutral ∧ B.rank = r ∧
      Nonempty ((L.eval z).Iso (((hx z).event u).toBLex.tensRight B)) := by
  obtain ⟨d', hd⟩ := d.dress_event w hl hx u hu
  obtain ⟨Y, y, hy, hny⟩ := s.exists_spec f (r / X.vol) (div_pos hr hv)
  refine ⟨⟨_, _, d'.tensRight (s.tensorAs f rfl) y⟩, fun z => ?_⟩
  refine ⟨_ ⊗ᵦ _, (hn z).tens (hny z), ?_, ⟨?_⟩⟩
  · rw [Bundle.rank_tens]
    change X.vol * Y.vol = _
    rw [hy, mul_div_cancel₀ _ hv.ne']
  · change BLex.Iso (BLex.Form.toBLex ((d'.tensRight _ y).turn z)) _
    rw [turn_tensRight, hd]
    exact (BLex.Form.tensRightIso ..).trans
      (((BLex.Form.tensRightIso ..).tensRight (.refl _)).trans (BLex.assocRight ..))

end AC.Decor.Lift

namespace C12.Recover

public theorem Realization.can_dress [DiagramAPI] {n : ℕ}
    (r : Realization s n) : r.CanDress :=
  fun u hu p => (r.run p).d.dress_size (r.run p).w r.c.lines
    (fun z => (r.primed ⟨p,z⟩).act) u ((r.run p).allows_left u)
    r.c.pos_F (r.run p).neutral_spec _ (inv_pos.mpr hu)

end C12.Recover
end OAI.NumberTheory.BSD
