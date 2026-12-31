module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design.Vintage
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Hallmark
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.DayAbacus

/-!
# Vintage closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design
open LatticeModifications PIT Supply Filter Emission
open scoped Ac

variable {I : Type} {U : UFrame I} {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Theme I}
variable {D : Deck U} {x : Costume.Yearly E S} {w : ∀ i, (x i).View} {m : S.Records}
variable {d : Design}
variable (e : E.On) (b : ∀ᶠ i in U.f, (x i).Staffed)
variable (h : (x.years w).Age U (x.buttons w) d.s D d.f m)

private abbrev xi (x : Costume.Yearly E S) (w : ∀ i, (x i).View) (m : S.Records) (i) :
    Smith (((x.years w).machine m).R i) :=
  (x i).issuer (m i)

include e b
private lemma valued : ∀ᶠ i in U.f, (xi x w m i).Valued := by
  filter_upwards [b] with i bi
  exact fun r hr => (bi.rank (E.aux r)).trans (e.aux hr)

private def cask (d : Design) (x : Costume.Yearly E S)
    (w : ∀ i, (x i).View) (m : S.Records) :
    (x.years w).Floatwheel (x.buttons w) m (d.f.daylot d.s) :=
  fun a => strike _ (xi x w m) ((x.years w).plan m) (Encodable.encode a) d.f

include h

private lemma ready : (cask d x w m).Ready U d.f := by
  have ok : (d.f.daylot d.s).Ok d.f d.s := Face.daylot_ok (fun _ => id)
  apply Years.Floatwheel.Ready.of_ready h ok
  · intro a
    have ax := (h.brightSpokes ok a).axis
    apply strike_ready _ _ _ h.plan_sound ax.supports ax.nonneg (valued e b)
    filter_upwards [b] with i bi
    intro _ A c
    exact ⟨(bi.rank _).trans (e.rotor _).rank, trivial,
      (x i).issuer_mint (m i) _ e c.plain⟩
  · intro a b ne
    exact strike_disjoint _ _ _ h.plan_sound _ _ (Encodable.encode_injective.ne ne)

private lemma fits (q : I → ℝ) : ∀ᶠ i in U.f, d.Fits ⟨m.tray i, q i⟩ := by
  unfold Fits
  apply eventually_all.mpr
  intro a
  exact ((ready e b h).deploy a).loaded.mono fun _ z j =>
    ⟨(z.chip j).legal, (z.chip j).plain⟩

omit e b h

theorem vintageLaw_of_dial [Forge.DialLaw] : VintageLaw where
  valid {_ I U K _ E S D x w m q} d e b h r := by
    have f := hallmark_final q (xi x w m) (h.scenery.final h.decks) (valued e b) r
    have a : (x.years w).AtMark U m d.f 1 (hallmark (m.mark d.f) q (xi x w m)) :=
      ⟨rfl, one_pos, scaled_one f⟩
    exact ⟨(ready e b h).valid h a, fits e b h q⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design
