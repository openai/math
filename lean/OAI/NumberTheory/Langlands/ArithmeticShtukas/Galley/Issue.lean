module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Issuer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Literal
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeLow
import OAI.NumberTheory.Langlands.LatticeModifications.FaceTime
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Calendar.Match.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.GridReel
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CodePair

/-!
# Issue permanent loops for horizontal transport

Choose floatwheels paired along the calendar. The capsules here are
not spending markers: their readiness is monotone as the palette
expands. So choose already at the small palette (the single-slot
year), and with only minimal tester roles; later we can authorize
the very same wheels also on the large palette and/or with more
tester roles.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications Emission PIT Supply Probe Filter
open Emission.Years

section

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I : Type}
    {U : UFrame I} [Serre.Available.{0}] {x : Brine K S U} {T : Theme I}
    {p : Port x T} {m : T.Records} {σ : Type} {D : Daylot σ}
    {L L' : Layout S} {u : (p.years L).Buttons} {z : (p.years L).Floatwheel u m D}
    {f F : Face} {s : ℕ → ℕ} {d : Deck U}

private theorem also_ready (r : z.Ready U f)
    (sub : f ⊆ F) (incl : L.rolesTest ⊆ L'.rolesTest)
    (ok : D.Ok F s) (age : (p.years L').Age U u s d F m) :
    Floatwheel.Ready (x := p.years L') (p := u) (m := m) (L := D) z U F := by
  refine Floatwheel.Ready.of_ready age ok (fun a => ?_) r.disj
  have h := (r.deploy a).toReady
  refine ⟨h.usage.enlarge (.of_forall fun _ => le_rfl) sub (.of_forall fun _ => incl),
    h.grows, ?_⟩
  filter_upwards [h.loaded] with i j
  exact ⟨fun b => (j.chip b).enlarge le_rfl sub (fun ne => (ne rfl).elim),
    j.disj, j.spark, j.anchor, j.anchor_disj, j.balance, j.aux⟩

omit [Serre.Available] in
private lemma label_width [Finite σ] (ok : D.Ok F s) (v : σ → ℚ) :
    F.extend ((D.stencil F).label v) = D.width v := by
  let := Fintype.ofFinite σ
  simp only [Lab.Stencil.label, Lab.Stencil.mat, Daylot.stencil, zero_add,
    Euler.columns_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg (fun w => v a • w) (ok.sun a).supports.extend_pack

variable [Fintype σ]

private noncomputable def roll (z : (p.years L).Floatwheel u m D) :
    Looper p m D where
  ruler := z.ruler

private theorem spans [Forge.DialLaw] (r : z.Ready U f)
    (roles : L.rolesTest = Layout.R₀)
    (sub : f ⊆ F)
    (ok : D.Ok F s) (age : (p.years L).Age U u s d F m) :
    (roll z).Spans F where
  good {L'} valid incl := by
    have age' : (p.years L').Age U u s d F m :=
      age.resize (fun _ => L') (.of_forall fun _ => valid)
    exact {
      calibrated := (also_ready r sub (roles ▸ incl) ok age').calibrated age'
      passive := fun {t w} k => Eventually.of_forall fun i a b =>
        z.arrow_passive i () (x := t.level) (y := w.level) k a b
      width := fun t => by
        change (z.ruler.tag t).width = F.extend ((D.stencil F).label t.level)
        rw [z.tag_net, label_width ok]
        rfl }
  exact_year t i := by
    change (z.ruler.tag t).year i = (z.ruler.tag t).width
    rw [z.tag_net]
    rfl

end

public theorem looperLaw [Forge.DialLaw] : LooperLaw where
  issue := by
    intro K _ S I J U V _ x y T T' p q m n L roles s f σ _ D ok
      u v dx dy ax ay b c st rp h
    have := pairMintLaw
    obtain ⟨l,r,hl,hr,couple⟩ := h.floatwheel st rp ay ax ok
    exact ⟨roll l, roll r,
      fun _ _ sub => spans hl roles sub (ok.mono sub),
      fun _ _ sub => spans hr roles sub (ok.mono sub),
      couple.mono fun _ hi k => (hi k).reel⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
