module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowWire
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Parameters
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.TPAPI

/-!
# Loft: arranging the generic witness axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {χ : Chime T.K d} [SecondCountableTopology T.K]

open ArithmeticGeometry.Langlands.Script Generic Filter

/-- Allowed context: reserve valid and contains a padding pin. -/
def Safe (D : Desire T) (δ : ℝ) (p : BigPole T.K) : Prop :=
  D.Takes p ∧ δ • Pole.pin T.K Pin.H ≤ D.reserve p

omit [Division] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
lemma safe {I : Type} {D : I → Desire T} {l : Filter I} (h : Desire.Rises l D)
    (δ : ℝ) (p : BigPole T.K) :
    ∀ᶠ i in l, Safe (D i) δ p := by
  filter_upwards [h.takes p,h.trunc_le_sub p (δ • Pole.pin T.K Pin.H)] with i h k
  exact ⟨h,le_sub_comm.mp k⟩

variable [TorsionData] [TorsionLaws] [PencilExtension.{0}] [Phases]

namespace Glow
variable {D : Desire T} (g : Glow D.q χ (Pole.width D.M))

abbrev area (m : Menu) := Raw.tensor m.s m.e (fun _ => D.raw g.master)

def spread (m : Menu) (c : Param (Cols d m.s)) :
    Pal (Board.Ar (Vect d) m.α) (g.area m).Y :=
  Board.pal (pigment m.s m.e (fun j => g.hue (axis c (m.e.symm j))))

attribute [local instance] scriptScalar tensorScalar

/-- Finite witness promotion statement on a stage. -/
def Gilded : Prop :=
  ∀ (m : Menu) (δ : ℝ), 0 < δ →
  ∀ {J K : Type} [Fintype J] [Finite K] (r : Req (Board.Ar (Vect d) m.α) J),
    r.Fits (fun l => l.2.Valid ∧ l.2.cost χ.weight < δ) →
  ∀ (p : J → m.α → BigPole T.K) (u : K → m.α → BigPole T.K),
    (∀ j b, Safe D δ (p j b)) →
    (∀ k b, Safe D δ (u k b)) →
    (∀ k j b, Safe D δ (u k b + p j b)) →
  ∀ {l : Ultrafilter (Param (Cols d m.s))}, Uni l →
    ∀ ε > 0, ∀ᶠ c in (l : Filter _), r.Ok (g.spread m c)
      ((g.area m).w ∘ p) ((g.area m).w ∘ u)
      (fun k j => (g.area m).w (u k + p j)) ε

end Glow

variable {I : Type} {U : UFrame I} {D : I → Desire T}
  {g : ∀ i, Glow (D i).q χ (Pole.width (D i).M)}

def GDAt (U : UFrame I) (D : I → Desire T)
    (g : ∀ i, Glow (D i).q χ (Pole.width (D i).M)) (cs : I → ℕ → Vect d) : Prop :=
  GD (C := fun _ => B.stageCat.cat) U
    (fun i => (D i).raw (g i).master)
    (fun i n => (g i).hue (cs i n))

omit [SecondCountableTopology T.K] in
theorem dominates (hg : ∀ i, (g i).Gilded) (h : Desire.Rises U.f D)
    (V : UFrame (Roll d)) (hv : Universal V.ultra) :
    GDAt (U.prod V) (fun i => D i.1) (fun i => g i.1) (fun i n k => i.2 (n,k)) := by
  intro m e J K _ _ r hr p u ε hε
  obtain ⟨a, ha⟩ := Finite.exists_le (fun t : r.tests => t.val.1.2.cost χ.weight)
  obtain ⟨δ,hδ⟩ := exists_gt (max 0 a)
  have rf : r.Fits (fun l => l.2.Valid ∧ l.2.cost χ.weight < δ) :=
    fun t ht => ⟨hr t ht, (ha ⟨t,ht⟩).trans_lt ((le_max_right ..).trans_lt hδ)⟩
  rw [UFrame.eventually_prod]
  have hp : ∀ᶠ i in U.f,
      (∀ j b, Safe (D i) δ (p j b)) ∧ (∀ k b, Safe (D i) δ (u k b)) ∧
      ∀ k j b, Safe (D i) δ (u k b + p j b) := by
    simp only [eventually_and, eventually_all]
    exact ⟨fun _ _ => safe h _ _,fun _ _ => safe h _ _,fun _ _ _ => safe h _ _⟩
  filter_upwards [hp] with i hi
  have hz := hg i m δ ((le_max_left ..).trans_lt hδ) r rf p u hi.1 hi.2.1 hi.2.2
    (uni_localize (e.injective.comp m.e.injective) hv) ε hε
  rw [Ultrafilter.coe_map, eventually_map] at hz
  simpa only [Glow.spread,axis_localize,Function.comp_apply,Equiv.apply_symm_apply] using! hz

variable [PriorAPI] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
  [PennantAPI] [SetupPricesAPI] [Jet.SetupAPI]
  [FixedAPI] [BaseFormCompleteAPI] [HaveAtlas]
variable [Stabilizers T.K] [HasContact T.K] [HaveEdgeGeometry]
  [ParadeAPI] [FocusSlopeAPI] [HaveTapeSource] [Arith.DeviationAPI] [Division.Laws]

omit [FixedAPI] [BaseFormCompleteAPI] [HaveAtlas] in
private lemma assemble {R : Rates T.K} [R.Valid] (h : TicketBook R)
    {cs : I → ℕ → Vect d} (gd : GDAt U D g cs) (hd : Desire.Rises U.f D) [U.CI] :
    ∃ D y γ, Outfit R χ U D y γ :=
  ⟨_,_,_,outfit g cs h hd inferInstance gd⟩

lemma produce (r : Generic.Results) {R : Rates T.K} [R.Valid]
    (h : TicketBook R) (hr : χ.Realized T)
    (hg : ∀ (D : Desire T) (g : Glow D.q χ (Pole.width D.M)), g.Gilded) :
    ∃ (I : Type) (U : UFrame I), ∃ D y γ, Outfit R χ U D y γ := by
  obtain ⟨q,hl,hq⟩ := hr
  obtain ⟨I,U,D,_,hD,he⟩ := Desire.exists_rises (T := T) q
  let g (i : I) : Glow (D i).q χ (Pole.width (D i).M) :=
    (glow (D i).width_pos (hl.mono (he i)) (hq _ (he i))).some
  obtain ⟨v,hv⟩ := universal_exists r.params (ℕ × d)
  let V : UFrame (Roll d) := ⟨v⟩
  have gd := dominates (g := g) (fun i => hg _ _) hD V hv
  exact ⟨_,_,assemble h gd (hD.comp (f := Prod.fst) (l' := (U.prod V).f) (U.prodFst V).tendsto)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
