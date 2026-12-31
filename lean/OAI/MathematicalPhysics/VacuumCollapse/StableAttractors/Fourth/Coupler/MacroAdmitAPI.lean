module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroAdmit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroPatchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroBoxCalc

/-!
# Getting a coupler fit in any chosen chart
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler

set_option autoImplicit false

public section
noncomputable section

open Ep (K H)
variable [Epoch]

theorem good_zero (R : Region) (k : Shape) : Good (k := k) R 0 where
  tame _ _ _ _ := ⟨⟨.all (CAt.const _), .zero⟩, ⟨.all (CAt.const _), .zero⟩⟩
  away _ _ _ _ _ := .all rfl
  fits _ _ _ _ :=
    ⟨fun _ _ => .zero,
     ⟨fun _ => 0, .all (fun _ _ => ⟨fun _ => rfl, rfl⟩), fun _ _ _ => .zero⟩,
     .all fun _ _ _ => rfl⟩

variable {k : Shape} {R : Region} {C : ℋ (Coupler k)}
variable {δ : ℋ ℝ} {S : Scale} {d : ℋ Deck} {free : ℋ Bool}

theorem Good.slow (h : Good R C) (hδ : Margin δ) (hd : Deck.Stage R δ S free d) :
    Opt.Slow K d (K.val ^ R.soft) (H.val ^ (10000 : ℝ)) (C.host ∘ d.host.y) := by
  intro x hx
  have hdom := hd.host_dom hx
  have hs : Ev (R.safeAt (0.25*δ) (d.host.y x)) := by
    evt [hd.safe, hdom] with hs hx
    exact hs _ (.inl ⟨_, hx, rfl⟩)
  have hh := (h.tame _ (hδ.mul (by norm_num) (by norm_num)) _ hs).1.sym
  have wd : K.Wander R.soft (-R.soft) d.host.y x := by
    apply (hd.jac_host hx).sym.kwander₀
    refine .of_ev ?_
    evt [hd.valid, hdom] with v hx
    exact v.host.smooth_y x hx
  apply (wd.kthen hh).mono
  apply Gauge.Dom.of_le
  evt []
  rw [Real.rpow_zero, norm_one]
  exact le_trans (Real.one_le_rpow H.one_lt.le (by norm_num)) (le_abs_self _)

omit [Epoch] in
private theorem relabel {L : Scale} {loss size : ℋ ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g g' : ℋ (X 4 → E)}
    (p : Opt.Pair L d loss size f g) (e : Ev (g = g')) :
    Opt.Pair L d loss size f g' := by
  obtain ⟨a, b, c⟩ := p.env
  refine ⟨p.slow, ⟨a, ?_, c⟩, ?_⟩
  · evt [e, b]
    rwa [← e]
  · evt [e, p.off] with e h
    rwa [← e]

/-- Coupler fit on any deck stage, including dummy. There the two plots
are equal (`localize`); we need only a slow estimate. -/
theorem Good.fits_local (h : Good R C) (hδ : Margin δ)
    (hd : Deck.Stage R δ S free d) :
    Fits R (C.localize free) d := by
  have cases' : Ev (free = false) ∨ Ev (free = true) :=
    Ev.or_iff.mp (.all (by intro; cases free <;> simp))
  rcases cases' with e | e
  · have hd' : Deck.Stage R δ S false d := by
      refine { hd with act := ?_, same := ?_, registered := fun _ => hd.registered e }
      · evt [e, hd.act] with e a
        exact fun _ => a e
      · exact .all fun he => by contradiction
    apply relabel (h.fits hδ hd')
    evt [e]
    rw [e]
    rfl
  · have slow := h.slow hδ hd
    have env := slow.envelope (hd.scales.mono fun p => ⟨p.1, p.2.1⟩)
    refine relabel ⟨slow, env, .all (fun _ _ _ => rfl)⟩ ?_
    evt [e, hd.same] with e same
    rw [same e, e]
    rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler
