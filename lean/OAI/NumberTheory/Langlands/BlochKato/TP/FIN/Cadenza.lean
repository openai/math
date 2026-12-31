module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Node.Handle.Arpeggio

/-! Joint injection on H¹ via tail reflection. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Studio Local CMP Octave
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ}

namespace Octave
variable {X Y : LiftChain R}

lemma catch_iff (f : X ⟶l Y) (h : ∀ n, Injective (f.f n).f) (t) :
    inc p Y t ∈ LinearMap.range (pp p f) ↔ t ∈ LinearMap.range (gg p f) := by
  constructor
  · rintro ⟨x,hx⟩
    have : d p X x = 0 := by
      apply cc_inj p f h
      rw [← d_pp,hx,map_zero]
      exact (exact_start ..).mpr ⟨t,rfl⟩
    obtain ⟨y,rfl⟩ := (exact_start ..).mp this
    exact ⟨y, inc_inj p Y ((inc_gg ..).trans hx)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(inc_gg ..).symm⟩

end Octave

namespace Beam
open Node.Handle
variable {N M : Node K R} {T U} (h : N.Handle p T) (k : M.Handle p U)
 {i j s t : Holes} (a : i ≤ j) (b : s ≤ t) (f : Beam N j M t) (g : Beam N i M s)

def Hear (p : ℕ) (a : i ≤ j) (b : s ≤ t) (g : Beam N i M s) (u : Tuner) : Prop :=
  ∀ x, gg p (g.cap u N.x) x ∈ LinearMap.range (gg p ((M.up b).cap u N.x)) →
    x ∈ LinearMap.range (gg p ((N.up a).cap u N.x))

include h k


lemma pinch (fit : f.Fits g) (eq : N.x = M.x)
    (x : C p (N.slot j)) (y : P p (N.slot i))
    (dy : d p _ y = cc p (N.up a).slot x)
    (z) (yz : pp p g.slot y = pp p (M.up b).slot z)
    (u) (hear : Hear p a b g u) :
    CapFrom a y u := by
  obtain ⟨w,dw⟩ := d_surj p _ (h.tail_flat j u h.axis).epi
    (fun m => h.cap_pure j u h.axis m 1 (by decide))
    (cc p (N.eval j u N.x) x)
  have van : d p _ (pp p (N.eval i u N.x) y - pp p ((N.up a).cap u N.x) w) = 0 := by
    rw [map_sub, d_pp, d_pp, dw, dy, ← cc_comp, ← cc_comp, eval, sub_self]
  obtain ⟨r,cr⟩ := (exact_start ..).mp van
  have hit : r ∈ LinearMap.range (gg p ((N.up a).cap u N.x)) := by
    apply hear
    rw [← catch_iff _ (by rw [eq]; exact k.cap_inj b u), inc_gg, cr, map_sub]
    apply Submodule.sub_mem
    · rw [← pp_comp, g.eval, pp_comp, yz, ← pp_comp, ← eval, pp_comp]
      exact ⟨_,rfl⟩
    · rw [← pp_comp, show (g.cap u N.x).comp _
          = ((M.up b).cap u N.x).comp (f.cap u N.x)
        from congrArg (·.cap u N.x) (fit a b).symm, pp_comp]
      exact ⟨_,rfl⟩
  rw [← catch_iff _ (h.cap_inj a u), cr] at hit
  obtain ⟨q,e⟩ := hit
  exact ⟨q+w, by rw [map_add, e, sub_add_cancel]⟩


lemma joint (fit : f.Fits g) (eq : N.x = M.x)
    (ni : N.Focus i 1) (nj : N.Focus j 1) (ms : M.Focus s 1) (mt : M.Focus t 1)
    (S : Finset VPlace) (off : ∀ v, j v ≠ i v → v ∈ S)
    (hear : ∀ v ∈ S, ∃ u : Tuner, u.v = v ∧ Hear p a b g u)
    (x) (hx : hh p (N.up a).slot x = 0) (fx : hh p f.slot x = 0) : x = 0 := by
  obtain ⟨X,rfl⟩ := cls_surj _ _ (h.flat j) x
  rw [← cls_cc] at hx fx
  obtain ⟨y,dy⟩ := ((low _ _ (h.Γzero ni)).exact _).mp hx
  obtain ⟨z,dz⟩ := ((low _ _ (k.Γzero mt)).exact _).mp fx
  have yz : pp p g.slot y = pp p (M.up b).slot z := by
    apply (low _ _ (k.Γzero ms)).inj
    rw [d_pp, d_pp, dy, dz, ← cc_comp, ← cc_comp,
        show (M.up b).slot.comp _ = g.slot.comp _ from congrArg slot (fit a b)]
  obtain ⟨r,hr⟩ := h.from_cap a y S off fun v hv => by
    obtain ⟨u,e,w⟩ := hear v hv
    exact ⟨u,e,pinch h k a b f g fit eq X y dy z yz u w⟩
  refine ((low _ _ (h.Γzero nj)).exact _).mpr ⟨r, ?_⟩

  apply cc_inj p _ (h.up_inj a)
  rw [← d_pp, hr, dy]

end Beam


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
