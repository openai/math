module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Envelope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws

/-! A kernel source for producing recovery tapes. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open Filter WireSys ArithmeticIntersections Arith
open scoped Ac

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]

variable {R : Arith} [R.NeutralTensor]
variable {S : WireSys R.N} {I M : Type}
variable {k : KernelSource R G} {w e : ℝ}

abbrev bus (H : k.RankLaws) (hw : 0 ≤ w) : R.N :=
  ⟨k.T w,H.source.neutral hw⟩

/-- Native tape slot in ambient wires. -/
abbrev notch (H : k.RankLaws) (hw : 0 ≤ w) (f : Profile G) :
    R.wires.pred (bus H hw) :=
  k.ker w f

/-- The source carries radial maps, pulling back all kernels. -/
def Radial (k : KernelSource R G) : Prop :=
  ∀ {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w), x ≤ w →
    ∀ (H : k.RankLaws), ∃ q : Mor (bus H hx) (bus H hw),
      ∀ f, R.wires.pre q (notch H hw f) = notch H hx f

variable (v : I → R.Place) (u : S.Emb R.wires)
variable (r : M → S.Emb S) (z : M → TimeGroup G)

/-- Native slots are horizontal, translating under motion. -/
def Carried (k : KernelSource R G) : Prop :=
  ∀ (H : k.RankLaws) {w : ℝ} (hw : 0 ≤ w) (f : Profile G),
    ∃ p : S.pred (bus H hw),
      u p = notch H hw f ∧ ∀ a, u (r a p) = notch H hw (f.right (z a))

variable (t : Request M I) (l : Filter M)

/-- Crossing at this window. -/
def crosses (k : KernelSource R G) (w : ℝ) (g f : Profile G) (b a : M) (i : I) (L : ℝ) : Prop :=
  (v i).canSpec.sp 0 L (k.T w) (k.ker w (g.right (z b))) ≤
  (v i).canSpec.sp 0 L (k.T w) (k.ker w (f.right (z a)))

/-- Low profile and placements, allowing substantial payment with crossings
of all focusing slots. -/
structure Hut (k : KernelSource R G) (e w : ℝ)
    (g : Profile G) {n : ℕ} (b : Fin n → M) : Prop where
  low : ∀ i, t.low (b i)
  fit : g.mass ≤ w
  used : n * g.mass ≤ (1 + 4 * e) * w
  collects : ∀ᶠ f in k.focusing w 1, ∀ᶠ a in l,
    ∃ d, t.allows b a d ∧ (1 + e) * (w * (z a).scale) ≤ total v d ∧
      ∀ i ∈ d.entries, crosses v z k w g f (b (d.label i)) a i (d.width i)

def Housing (k : KernelSource R G) : Prop :=
  ∀ (e : ℝ), 0 < e → e ≤ 1/10 →
    ∃ᶠ w in atTop, ∃ g n, ∃ (b : Fin n → M), Hut v z t l k e w g b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
