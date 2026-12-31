module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Rapids.Crestline
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Swan
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Hardy

/-! Concrete vertical canal and local interpolation. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Ripple
open scoped Ac

variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L}
  {σ : Shirt Y G} {b : Bobbin σ Unit} {p q : Nat.Primes}
  (z : b.Pod p q) (I : Box L) (v : ℝ)


abbrev hull := z.tape.S I v

abbrev keelMDS : MDS (z.hull I v).gen :=
  z.d.spindle I (b.base+v) (b.grid.index ())

abbrev keel : Canal (z.hull I v) :=
  ⟨(z.keelMDS I v).pkt⟩

lemma keel_width : (z.keelMDS I v).w = 1 := Rat.cast_one


lemma keel_law : (z.keel I v).Law where
  mono P := (z.keelMDS I v).mono P
  measure P {_} l u := by
    change rk ((z.keelMDS I v).pkt ..) = _
    rw [MDS.mass,keel_width,min_eq_right u,max_eq_right l,div_one,Sb.rk_top]
    rfl
  rat P t := by
    have i : (z.d.clean I (b.base+v)).Rational ((z.keel I v).jet P t) := by
      change (z.d.clean _ _).Rational ((σ.active ..).incl.pull _)
      erw [←(z.d.rational I (b.base+v)).subbundle_map]
      exact (Y.laws.rational ..).pull _ _
    obtain ⟨f,eq⟩ := z.good.enter z.d I (b.base+v)
    have r := i.push _ f
    rw [eq,Mor.aid_push] at r
    exact r

lemma hull_rank : (z.hull I v).rank = σ.mass I := z.d.rank ..

lemma keel_good [B.Regular] [GroupingKit B.R] (s : Span B) (hp : s.r ∈ σ.split) (big : 5 ≤ s.r.val) :
    (z.keel I v).Good s where
  toLaw := z.keel_law ..
  fill {ι} _ {P d} dot j n sum := by
    let k : Stencil (z.keelMDS I v).w ι := ⟨P,j,d,n,sum.trans (z.keel_width I v).symm⟩
    exact (z.good.polished z.d hp big s.a s.b I (b.base+v) (b.grid.index ()) k dot).after.full


variable [ETape.StructureAPI]

abbrev spar : Loom (z.hull I v).gen Unit :=
  b.heddle z.d (Tax.tight I) v

open Shutter

lemma spar_band [Grouping B.R] (s : Span B) (hp : s.r ∈ σ.split) (t : s.a ≤ s.b)
    (x) : ((z.spar I v).base.band.pre x).Persists (Rapids.sp s _) := by
  refine (reflects (z.good.slip_monic z.d hp s.a s.b I (b.base+v))
    _ (Y.band_persists (Place.sector_self (B.prime s.r)) I (b.base+v) t x) _
    (z.good.saved z.d hp s.a s.b _ _
      ((z.d.closed (b.base+v) b.grid.index (Tax.tight I)).peel.back.band x).1)
    (z.good.saved z.d hp s.a s.b _ _
      ((z.d.closed (b.base+v) b.grid.index (Tax.tight I)).peel.back.band x).2)).1


lemma spar_age {t} (heavy : I.band.upper * I.age ≤ t) :
    (z.spar I v).base.age t = ⊤ := by
  apply top_unique
  apply le_trans _ ((z.spar I v).base.mono heavy)
  change ⊤ ≤ (σ.active ..).incl.pull
    ((SlotBand.panel (Y.valid 1) I (b.base+v)).tile I.band.lower I.band.upper
      ((Tax.tight I).clock ((Tax.tight I).freq.hi*I.age)))
  rw [(Tax.tight I).clock_eq I.pos.le le_rfl, Fresco.tile_full,Mor.pull_top]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
