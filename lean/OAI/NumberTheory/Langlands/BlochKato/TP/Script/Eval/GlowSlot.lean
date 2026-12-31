module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.KernelLaws
public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.PinAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Radiance
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.SlotKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Action at slots and on seam constituents
-/

@[expose] public section

noncomputable section

/-!
## GlowSlot: Reading at a slot
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

open ED.Torsion

/-- Kernel in the unary deck. Named separately from `Deck.ker`:
the profile here is already on the Lie quotient. -/
def ker (i : g.Step) (f : Profile q.G) : Sb (g.deck i).space :=
  i.label.kernel _ f

/-- Can use as reading. -/
def OK (f : Profile q.G) : Prop := g.l.SlotOK 0 f

/-- Elliptic diagram on slot. -/
abbrev film (f : Profile q.G) : Diagram d B.R.B := g.D.slot w f

abbrev screen (i : g.Step) (f : Profile q.G) := B.R.gen (g.film f i.val)

def eval (i : g.Step) (f : Profile q.G) : Mor (g.deck i).space (g.screen i f) :=
  B.R.gen.map (g.D.eval w f i.val)

variable {f : Profile q.G}

omit [T.Valid] in
lemma pencil (hf : g.OK f) :
    IsPencil B.heightScalar.target Set.univ (g.film f) :=
  g.trip.slot _ hf

section

variable [SetupPricesAPI] [PennantAPI]

lemma eval_ker (hf : g.OK f) (i : g.Step) : (g.eval i f).ker = g.ker i f :=
  slot_ker (g.trip.setup i) (g.trip.ok i hf) i.pos.le

lemma eval_epic (hf : g.OK f) (i : g.Step) (hw : f.mass < (g.deck i).w) :
    (g.eval i f).Epic :=
  slot_epic (g.trip.setup i) (g.trip.ok i hf) hw

end

variable [TorsionData] [TorsionLaws]

abbrev slide (f : Profile q.G) (i j : g.Step) (s : Fun d) :
    Mor (g.film f i.val) (g.film f j.val) :=
  (g.film f).map (emit _ _ s)

omit [T.Valid] in
lemma slide_eval (hf : g.OK f) (i j : g.Step) (s : Fun d) :
    g.trip.penRay.go i j s ≫ₐ g.D.eval w f j.val =
      g.D.eval w f i.val ≫ₐ g.slide f i j s :=
  g.trip.toValid.eval _ hf i.property j.property _

lemma eval_go (hf : g.OK f) (i j : g.Step) (s : Fun d) :
    g.ray.go i j s ≫ₐ g.eval j f = g.eval i f ≫ₐ B.R.gen.map (g.slide f i j s) := by
  change B.R.gen.map _ ≫ₐ B.R.gen.map _ = B.R.gen.map _ ≫ₐ _
  rw [← AF.map_seq, ← AF.map_seq,g.slide_eval hf]

variable [PencilExtension.{0}]

omit [T.Valid] in
lemma slide_short (hf : g.OK f) {C : Ac.{0}} [Abel C]
    {F : AF B.R.B C} (hF : SendsShort B.heightScalar.target F)
    {i j : g.Step} {v} (hw : j.val - i.val = twice v) :
    let u := fun b => F.map (g.slide f i j (rowPair v b))
    ∃ X : B.R.B, ∃ p : Mor _ (F X), ShortExactA (bip.lift (u false) (u true)) p :=
  ⟨_,_,beam_short (g.pencil hf) g.trip.scalar.effective Upper.univ hF
    (s := ⟨i.val,trivial⟩) (t := ⟨j.val,trivial⟩) (r := ⟨_,trivial⟩)
    hw (add_sub_cancel_left ..)⟩

lemma filtering_ker_slot [SetupPricesAPI] [PennantAPI] (hf : g.OK f) :
    g.ray.Filtering (fun i => g.ker i f) where
  send i j s _ := by
    rw [← g.eval_ker hf,← g.eval_ker hf]
    intro x hx
    rw [Mor.mem_ker] at *
    rw [← Mor.seq_apply,g.eval_go hf,Mor.seq_apply,hx]
    simp
  test {i j v} hw := by
    rw [← g.eval_ker hf,← g.eval_ker hf]
    intro x hx
    obtain ⟨_,_,h⟩ := g.slide_short hf (gen_short _) hw
    rw [Mor.mem_ker]
    apply h.monic.eq_zero.mp
    have e b : (B.R.gen.map (g.slide f i j (rowPair v b))) (g.eval i f x) = 0 := by
      rw [← Mor.seq_apply,← g.eval_go hf,Mor.seq_apply,← Mor.mem_ker]
      exact hx b
    simp [e]

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## GlowPin: Canonical reflection of pins
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

def pin (i : g.Step) (p : Pin) : Sb (g.deck i).space :=
  kPin q (g.deck i).label (g.deck i).w p

variable [TorsionData] [TorsionLaws] [PencilExtension.{0}]
  [SecondCountableTopology T.K] [KnobAPI] [PennantAPI]

lemma filtering_pin {p : Pin} (hp : 0 ≤ p) (h : p.Fits q) :
    g.ray.Filtering (fun i => g.pin i p) where
  send i j s _ := by
    rw [Mor.sends_iff_push]
    refine ((g.deck i).valid.knob (g.deck_pos i).le).slots
      (g.deck j).valid (g.deck_pos j).le (g.trip.penRay.go i j s) ?_ hp h
    refine Filter.Eventually.of_forall fun f hf _ => ?_
    have hf' : g.OK f := by rw [OK,← (g.trip.pennant i).slotOK]; exact hf
    exact ⟨_,(g.slide_eval hf' _ _ _).symm⟩
  test {i j v} hw := by
    let m := g.trip.penRay.tube i j (rowPair v)
    intro x hx
    rw [pin, ← ((g.deck i).valid.knob (g.deck_pos i).le).reflect
      (g.deck j).valid (g.deck_pos j).le (m false) (m true) ?_ hp h]
    · exact ⟨hx false,hx true⟩
    refine Filter.Eventually.of_forall fun f hf _ => ?_
    have hf' : g.OK f := by rw [OK,← (g.trip.pennant i).slotOK]; exact hf
    exact ⟨_,_, (g.slide_eval hf' _ _ _).symm,(g.slide_eval hf' _ _ _).symm,
      g.slide_short hf' (F := B.R.obj) (fun _ _ _ _ _ h => h) hw⟩

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## FilterClose: Closure of ray filters
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion Filter Topology
variable {d S : Type} [Fintype d] [Division] [TorsionData]
variable {C : Ac} [Abel C] {w : S → Width d} {X : S → C} {a : Ray w X}

namespace Ray.Filtering

variable {A B : ∀ s, Sb (X s)}

lemma inf (h : a.Filtering A) (k : a.Filtering B) : a.Filtering (fun s => A s ⊓ B s) where
  send _ _ _ hf _ hx := ⟨h.send _ _ _ hf hx.1, k.send _ _ _ hf hx.2⟩
  test hw x hx := ⟨h.test hw x fun i => (hx i).1,k.test hw x fun i => (hx i).2⟩

variable [Measured C] {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ∀ s, Sb (X s)}

attribute [local instance] RankMetric.orderClosedTopology RankMetric.topologicalLattice

lemma limit (h : ∀ᶠ i in l, a.Filtering (F i))
    (hf : ∀ s, Tendsto (fun i => F i s) l (𝓝 (A s))) : a.Filtering A where
  send s t f hw := by
    rw [Mor.sends_iff_push]
    exact le_of_tendsto_of_tendsto
      (((a.go s t f).continuous_push.tendsto _).comp (hf s)) (hf t)
      (h.mono fun _ hi => Mor.sends_iff_push.mp (hi.send _ _ _ hw))
  test {s t v} hw := by
    let f := a.tube s t (rowPair v)
    have H b := ((f b).continuous_pull.tendsto _).comp (hf t)
    have he := le_of_tendsto_of_tendsto ((H false).inf_nhds (H true)) (hf s)
    intro x hx
    refine he (h.mono fun i hi y hy => hi.test hw y ?_) ⟨hx false,hx true⟩
    rintro (_|_)
    · exact hy.1
    · exact hy.2

end Ray.Filtering

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## GlowKer: Filtering at all anchor kernels
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

open Filter Topology

lemma ker_laws (i : g.Step) : Tape.IsKernel (g.ker i) 1 := by
  let X := g.deck i
  rw [← X.mult]
  exact X.valid.label.kernel_laws X.valid.tape (g.deck_pos i).le

variable [Jet.SetupAPI] [SetupPricesAPI] [PennantAPI]
  [TorsionData] [TorsionLaws] [PencilExtension.{0}]

lemma filtering_ker (f : Profile q.G) : g.ray.Filtering (fun i => g.ker i f) := by
  let := g.trip.run.ambient
  refine Box.cover_induction (P := fun f => g.ray.Filtering fun i => g.ker i f)
    (show (0:ℝ) < 1/50 by norm_num) ?_ ?_ f
  · intro C a ha
    obtain ⟨p,hp,h⟩ := g.trip.run.toPhase.jetSetup.dense
      (P₀ := .slot C) (show 0 < max a.mass 1 by positivity) (le_max_left ..) ha
    have hx n : g.OK (p n) :=
      let hn := (h n).2
      ⟨hn.toFirm, Or.inr ⟨_,hn.broad⟩⟩
    exact Ray.Filtering.limit (.of_forall fun n => g.filtering_ker_slot (hx n))
      (fun i => ((g.ker_laws i).continuous.tendsto _).comp hp)
  · intro a b _ ha hb
    simp_rw [(g.ker_laws _).sup]
    exact ha.inf hb

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
