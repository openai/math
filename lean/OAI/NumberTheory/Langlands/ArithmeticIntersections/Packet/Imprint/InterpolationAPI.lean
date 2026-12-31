module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Pane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.RankPP.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotBase

/-!
# Producing a stabilized system (transfer:height)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Imprint

open Langlands

open Set Filter Strata Langlands.TimeGroup
open scoped Langlands.Ac Topology NNReal ENNReal

/-- Genuine packet: rank n+2. -/
@[ext] structure PacketName where
  n : ℕ
  copy : Copy

/-- d+1 unit coordinates. -/
def bundle : ℕ → Mat
  | 0 => Mat.one
  | d+1 => bip Mat.one (bundle d)

namespace PacketName

def wire (p : PacketName) : Wire := ⟨.inl (p.n + 2), p.copy⟩

/-- The packet ambient: n+2 unit coordinates. -/
def shape (p : PacketName) : Mat := bundle (p.n + 1)

def width (p : PacketName) : ℝ := p.n + 2

instance : SMul Sym PacketName := ⟨fun g p => ⟨p.n, g p.wire.tag p.copy⟩⟩

end PacketName

/-- Predicates supported in a finite context of genuine packets. -/
def Raw (S : Space) {a} (x : S.pred a) : Prop :=
  ∃ s : Set Wire, s.Finite ∧ s ⊆ range PacketName.wire ∧ Supports s x

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Variables to test indiscernibility. -/
inductive Symbol (κ : Type) : Mat → Type
  | slot (p : PacketName) (f : MP G κ) : Symbol κ p.shape

variable {G} in
def value {κ : Type} (S : Space)
    (slot : (p : PacketName) → MP G ℝ → S.pred p.shape) (e : κ → ℝ) :
    ∀ {a}, Symbol G κ a → S.pred a
  | _, .slot p f => slot p (f.mapDomain e)

/-- Stabilized system with real epochs. Words use predicates supported
by their wire names, in actual (not normalized) units, each corner the
first coordinate; stabilized system uses the whole common space. -/
structure Book where
  carrier : Space
  gauge : ℝ → carrier.Gauge
  recover (j : ℝ) {a} (x : carrier.pred a) :
    ∃ r : ℕ → carrier.pred a, (∀ n, Raw carrier (r n)) ∧
      Tendsto r atTop (𝓝 x) ∧ Tendsto (fun n => gauge j (r n)) atTop (𝓝 (gauge j x))

  slot : (p : PacketName) → MP G ℝ → carrier.pred p.shape
  supports (p f) : Supports {p.wire} (slot p f)
  slot_smul (g : Sym) (p f) : slot (g • p) f = g • slot p f
  union (p f g) : slot p (f ⊔ g) = slot p f ⊔ slot p g
  rank (p f) : carrier.len (slot p f) = min p.width f.mass
  full (p : PacketName) : carrier.len (⊤ : carrier.pred p.shape) = p.width
  fresh (j : ℝ) (p) (f : MP G ℝ) (hf : ∀ i ∈ f.support, i < j) :
    gauge j (slot p f) = 0
  indisc {κ : Type} [LinearOrder κ] [Finite κ]
      {e e' : κ → ℝ} (he : StrictMono e) (he' : StrictMono e') {a}
      (t : PPTerm (Symbol G κ) a) :
    carrier.len (t.eval (value carrier slot e)) =
    carrier.len (t.eval (value carrier slot e'))
  fee (p : PacketName) (c : Cell G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ℝ,
      ∃ X, Supports {p.wire} X ∧ dist (slot p (.single j (c.strip a))) X ≤ a * ε ∧
        gauge j X ≤ ENNReal.ofReal (p.width * (c.strip a).moment + a * ε)

  pane (j i : ℝ) (h : i < j) : Pane G carrier
  compat {i j : ℝ} (h : i < j) (g : Sym) (hg : {w : Wire | g • w ≠ w}.Finite) :
    (pane j i h).Compat (pane j i h) (carrier.rename g)
  rect {i j : ℝ} (h : i < j) (b d) : (pane j i h b d).Rect
  pays (j : ℝ) {κ : Type} [Fintype κ] (i : κ → ℝ) (b : κ → Bin G) (d : κ → ℝ≥0)
      (hi : ∀ k, i k < j)
      (hb : Pairwise fun k l => i k = i l → Disjoint (b k).set (b l).set) :
    (gauge j).Pays (fun _ => 1) (fun k => pane j (i k) (hi k) (b k) (d k))
  early {i j : ℝ} (h : i < j) (p) (s t : Strip G)
      (b : Bin G) {d : ℝ≥0} (hd : 0 < d) (hm : b.Early s t d) :
    (pane j i h b d).sp (slot p (.single i s.profile)) ≤
      (pane j i h b d).sp (slot p (.single j t.profile))
  late {i j : ℝ} (h : i < j) (p) (s t : Strip G)
      (b : Bin G) {d : ℝ≥0} (hd : 0 < d) (hm : b.Late s t d) :
    (pane j i h b d).sp (slot p (.single j s.profile)) ≤
      (pane j i h b d).sp (slot p (.single i t.profile))

/-- The function h is realized as slot costs at each residual width,
in the stabilized system. -/
def ExistsBook (h : ℝ → Profile G → ℝ≥0∞) : Prop :=
  ∃ T : Book G, ∀ (j : ℝ) (p : PacketName) (b : MP G ℝ)
    (_ : ∀ i ∈ b.support, i < j) (f : Profile G),
    T.gauge j (T.slot p (b + Finsupp.single j f)) = h (p.width - b.mass) f

end Imprint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
