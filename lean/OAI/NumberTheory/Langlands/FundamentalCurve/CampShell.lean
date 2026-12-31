module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Camp
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Spin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Lit
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Using small grades for shells
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter Topology

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {l : t.Label G} {s : Sample P G} {W : WireClass R}
variable {H : Type} [Group H] [TopologicalSpace H] {D : R.wires.SubRightAct H}

/-- Centers implementing a turn. -/
def Turns (s : Sample P G) (D : R.wires.SubRightAct H) (u : H)
    (Z : Set (TimeGroup G)) : Prop :=
  Z.Finite ∧
  ∀ z ∈ Z, ∀ X (p : (R.ofN X).Cut), D.sub.mem (X := X) p →
    s.act (R.ofN X) z p = D.eval u (X := X) p

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem Turns.sighting {u Z} (t : Turns s D u Z)
    (r : W.Spin D) (x : W.space D.sub) : Sighting s x (r.act u x) Z := by
  refine ⟨t.1, _, r.ranked u, rfl, fun z hz X p => ?_⟩
  exact (t.2 z hz _ _ (r.has p)).trans (r.turns u p).symm

theorem Camp.shells [IntervalAPI] [TotalKit R] [CampBudget]
    [T2Space G] [SecondCountableTopology G] (h : Camp W D.sub l s)
    (r : W.Spin D)
    (small : ∀ U ∈ 𝓝 (1 : H), ∀ V ∈ 𝓝 (1 : TimeGroup G), ∀ k : ℝ, 0 < k →
      ∃ K ⊆ U, IsCompact K ∧ ∃ Z w b, Turns s D 1 Z ∧
        ((W.deck D.sub).slots l).GOK w 0 b ∧ 0 < b.mass ∧ Jet.Skein b V k Z ∧
        ∀ x, Lit l s w 0 b x (translates r.act K x)) :
    Shells r.act where
  one := r.one
  mul := r.mul
  fixed := r.generic
  orbit x := r.continuous.comp (continuous_id'.prodMk continuous_const)
  small x hx U hu := by
    obtain ⟨M,_,p⟩ := Point.seesTorsion hx
    obtain ⟨V,hv,k,hk,g⟩ := h.lamp.thin M (x M / 2) (half_pos p)
    obtain ⟨K,sub,hK,Z,w,b,t,ok,pos,sk,lit⟩ := small U hu V hv k hk
    refine ⟨K,sub,fun x => (W.deck D.sub).through _ l s x 0 b,⟨?_,?_,?_⟩,M,‹_›,?_⟩
    · intro y
      exact ⟨⟨(h.lamp.probe ok y).read,h.lamp.spectator_through ok y,CampBudget.paid h ok y⟩,
        hK.image (r.continuous.comp (continuous_id'.prodMk continuous_const)),
        h.lamp.supported ok (by simpa) (lit y)⟩
    · exact fun _ _ e _ => div_le_div_of_nonneg_right (e _) h.lamp.mult_pos.le
    · exact fun _ => HStage.continuous_through ..
    · have e := (abs_le.mp (g (t.sighting r x) ok (by simpa))).1
      rw [r.one, Profile.mass_zero, sub_zero] at e
      linarith only [e, mul_pos pos p]

end OAI.NumberTheory.Langlands.FundamentalCurve
