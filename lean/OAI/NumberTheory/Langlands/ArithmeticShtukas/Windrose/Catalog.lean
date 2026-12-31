module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Race
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Coord.Collimate

/-!
# Chamber catalog and qualification

Packaging the 'read-anywhere' and row-verification tasks.
A catalog is a menu of chambers at coordinates.
Besides availability we care about

* Racing (at any mixer)
* Matching of scores across catalog entries
* Redemption of the exchange value (on generating orbit vectors!)

One can take the catalog specific to a particular principal measurement.
In particular the chamber where a measurement is taken need not
itself be the one in which we redeem or race.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Aero Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]


universe t
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {Y X : Galaxy g K} {q p : Pole g K}


variable (bank : Bank S) (Ω : M) (s : Droit)
    (wy : Aero.Budget Y) (wx : Aero.Budget X) (b : Spark g) (a : Pilot q p)

/-- Home coordinate for this Pilot. -/
abbrev base := Coord.home (a.box b)

/-- Permitted coordinates. -/
abbrev lot (w : Coord g) := w.In (a.box b) (porch a.v)

lemma lot_base (v : a.Valid b) : lot b a (base b a) :=
  Coord.home_in (porch_box v)

lemma lot_rational {b a} {w : Coord g} (h : lot (q := q) (p := p) b a w) :
    w.xy.Rational :=
  fun i hi => (porch_fits (h.all i hi)).rat

structure Catalog (S : Ac.{0}) [Tensor S] [Abel S] [Measured S]
    (M : Type) (Y X : Galaxy g K) (q p : Pole g K) where
  entry : Coord g → Meeting.{t} S M Y X q p → Prop

namespace Catalog

variable (c : Catalog.{t} S M Y X q p)

/-- Nonempty on every permitted lot. -/
def Covers : Prop :=
  ∀ ⦃w⦄, lot b a w → ∃ m, c.entry w m

/-- Same score at any enlargement. -/
def Shared : Prop :=
  ∀ ⦃w z⦄, lot b a w → lot b a z → w ≤ z →
    ∀ ⦃m m'⦄, c.entry w m → c.entry z m' → m.score bank Ω = m'.score bank Ω

/-- Racing on every permitted lot. -/
def Fleet : Prop :=
  ∀ ⦃w⦄, lot b a w → ∃ m, c.entry w m ∧ m.Race bank Ω s wy wx b a w

/-- Redeem one row verification through a collimated mixer.
This asks for one successful issuer at this mixer (later: via
XP exchange and via movement of Wh away from this chamber). -/
def Redeems : Prop :=
  ∀ ⦃w⦄, lot b a w → w.Collimation →
    ∀ ⦃k⦄, p.Site k a.v → ∀ ⦃x⦄, Fresh b x → Coord.home (p.atLag k x) ≤ w →
      ∃ m, c.entry w m ∧
        m.score bank Ω (q.orbit Y).z (p.z X k) = s.unit b * (p.orbit X).row (p.z X k)

/-- Qualifications used in principal measurement. -/
structure Issued : Prop where
  fleet : c.Fleet bank Ω s wy wx b a
  shared : c.Shared bank Ω b a
  redeems : c.Redeems bank Ω s b a

variable {bank Ω s wy wx b a c}

lemma Fleet.covers (h : c.Fleet bank Ω s wy wx b a) :
    c.Covers b a :=
  fun _ hw => let ⟨_,t,_⟩ := h hw; ⟨_,t⟩

lemma Issued.qualify (h : c.Issued bank Ω s wy wx b a)
    (v : a.Valid b) (f : a.Full Y X)
    {m} (main : c.entry (base b a) m) (plays : m.deal.Plays bank) :
    m.Qualified bank Ω s wy wx b a where
  plays := plays
  tour w hw :=
    let ⟨_,r,t⟩ := h.fleet hw
    ⟨_,t,h.shared (lot_base b a v) hw hw.extensions main r⟩
  row z := by
    have span := f.right
    have hz : z ∈ Submodule.span ℂ ((p.z X) '' {k | p.Site k a.v}) :=
      by rw [show Submodule.span ℂ _ = ⊤ from span]; exact trivial
    induction hz using Submodule.span_induction with
    | zero => rw [map_zero,map_zero,mul_zero]
    | add _ _ _ _ ix iy => rw [map_add,map_add,ix,iy,mul_add]
    | smul _ _ _ ih => rw [map_smul,map_smul,ih,mul_smul_comm]
    | mem _ g =>
      obtain ⟨k,hk,rfl⟩ := g
      obtain ⟨x,fx⟩ := exists_fresh v.short
      obtain ⟨w,hw,⟨cw⟩,l⟩ := Coord.insert_pair (porch_box v) (porch_all hk fx.short)
        fx.slot fx.disjoint.symm
      obtain ⟨_,r,e⟩ := h.redeems hw cw hk fx l
      rw [h.shared (lot_base b a v) hw hw.extensions main r,e]

lemma Issued.exist (h : c.Issued bank Ω s wy wx b a)
    (v : a.Valid b) (f : a.Full Y X) :
    ∃ m : Meeting.{t} S M Y X q p, m.Qualified bank Ω s wy wx b a := by
  obtain ⟨_,r,t⟩ := h.fleet (lot_base b a v)
  exact ⟨_,h.qualify v f r t.plays⟩

variable [TensorMeasured S] [ValueAPI.{max t 1,max t 1}] [PlotAPI.{max t 1,max t 1,max t 1}]

lemma Issued.heard (h : c.Issued bank Ω s wy wx b a)
    (bal : Balance g) (v : a.Valid b) (f : a.Full Y X)
    {m} (main : c.entry (base b a) m) (plays : m.deal.Plays bank)
    {u z} (signal : Signal wy wx b s.dial a u z) :
    s.threshold b ≤ ‖m.deal.color bank Ω (m.back.pay u) (m.front.pay z)‖ :=
  (h.qualify v f main plays).heard bal v signal

lemma test (bal : Balance g)
    (h : ∀ {q p : Pole g K} (a : Pilot q p), a.Valid b → a.Full Y X →
      ∃ c : Catalog.{t} S M Y X q p, c.Issued bank Ω s wy wx b a) :
    Test wy wx b s.dial :=
  Meeting.test (bank := bank) (Ω := Ω) bal (fun a v f =>
    let ⟨_,h⟩ := h a v f; h.exist v f)

end Catalog
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
