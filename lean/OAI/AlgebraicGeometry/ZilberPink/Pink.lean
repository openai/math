module

public import Mathlib.Topology.IsLocalHomeomorph
public import OAI.AlgebraicGeometry.ZilberPink.Varieties
public import OAI.AlgebraicGeometry.ZilberPink.PinkDatum
public import OAI.NumberTheory.Transcendence.Groups.Arith.Adelic
public import OAI.NumberTheory.Transcendence.Geo.An.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-!
# Complex mixed Shimura varieties

Follows Pink (1990), Definitions 3.1 (double quotient complex spaces)
and 9.25 with Remark 9.26 (normal quasi-projective system with that
analytification and functoriality for the maps of §3.4).
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix

/-! ## Level -/

namespace QGrp

/-- Points over the finite adeles. -/
abbrev af (G : QGrp) : Type := G.rational.afGroup
/-- Diagonal inclusion. -/
abbrev diag (G : QGrp) : G.pts ℚ →* G.af := G.rational.diagonal

theorem Hom.reg {G H : QGrp} (f : G.Hom H) : Regular (fun g => (f g).val) :=
  regular_subtype_val.comp f.regular

theorem Hom.rat {G H : QGrp} (f : G.Hom H) : RationalOn ℚ (fun g => (f g).val) :=
  fun σ _ g hg _ => congrArg Subtype.val (f.gal σ ⟨g,hg⟩).symm

def Hom.af {G H : QGrp} (f : G.Hom H) : G.af → H.af :=
  f.reg.mapModel f.rat G.rational (fun g => (f g).property)

/-- Compact open subgroup at the finite adeles. -/
def Level (G : QGrp) : Type :=
  {K : Subgroup G.af // DefinedOver.IsLevel K}

end QGrp

open Analytic Topology Filter

namespace Datum

abbrev Level (D : Datum) := D.P.Level

/-- Rational points act via inclusion. -/
def rationalLift (D : Datum) : (D.P.pts ℚ) →* D.plus :=
  (D.P.pts ℚ).subtype.codRestrict D.plus (fun g => by
    have : g.val ∈ D.P.pts ℝ :=
      mem_subpoints.mpr ((mem_subpoints.mp g.property).of_rat ℝ)
    exact (show D.P.pts ℝ ≤ D.plus from le_sup_left) this)

open scoped Matrix.Norms.Elementwise

/-- Complex structure on X: pullback from its flags. Locally an open
subset of the complex orbit, with its homogeneous complex structure.
Here are the plots explicitly; a map into an orbit is holomorphic
(respectively smooth) if locally given by holomorphic (smooth)
maps to the group acting on a fixed flag. -/
instance (D : Datum) : Plots D.X where
  PlotAt k {n} f z :=
    (∀ᶠ y in 𝓝 z, ContinuousAt f y) ∧
    ∃ (x : D.X) (g : Cn n → D.P), ModelRegAt k (fun y => (g y).val.val) z ∧
      ∀ᶠ y in 𝓝 z, ∀ j v,
        v ∈ (D.h x).F j ↔ (g y).val.val *ᵥ v ∈ (D.h (f y)).F j
  congr := by
    rintro k n f f' z ⟨hc,x,g,hr,hm⟩ he
    refine ⟨?_,x,g,hr,?_⟩
    · filter_upwards [hc, eventually_eventually_nhds.mpr he] with y hy hey
      exact hy.congr hey
    · filter_upwards [hm, he] with y h hey
      rwa [← hey]
  eventually := by
    rintro k n f z ⟨hc,x,g,hr,hm⟩
    filter_upwards [eventually_eventually_nhds.mpr hc, hr.eventually,
      eventually_eventually_nhds.mpr hm] with y hc' hr' hm'
    exact ⟨hc',x,g,hr',hm'⟩
  continuousAt h := h.1.self_of_nhds
  const := by
    intro k n z c
    exact ⟨.of_forall fun _ => continuousAt_const, c, (fun _ => 1), .const, by simp⟩
  mono := by
    rintro k l n f z ⟨hc,x,g,hr,hm⟩ h
    exact ⟨hc,x,g,hr.mono h,hm⟩
  precomp := by
    rintro k m n f h z ⟨hc,x,g,hr,hm⟩ hh
    refine ⟨?_,x,g ∘ h,hr.comp hh,hh.continuousAt.eventually hm⟩
    filter_upwards [hh.eventually, hh.continuousAt.eventually hc] with y hy hcy
    exact hcy.comp hy.continuousAt

end Datum

/-! ## Model at complex level -/

open _root_.AlgebraicGeometry AG

/-- An algebraic variety with analytic identification with the mixed
Shimura variety as a normal complex space. For the identification we
only insist on:
* The points are a double quotient with the quotient topology
* Projections from X are holomorphic
* Analytic structure sheaf pulls back as expected wherever such a
  projection is a local homeomorphism

Thus weakening the identification at ramified points. -/
structure Space (D : Datum) (K : D.Level) where
  carrier : Type
  [varInst : Var carrier]
  normal : ∀ x, IsDomain ((model carrier).X.Os x) ∧
    IsIntegrallyClosed ((model carrier).X.Os x)
  qp : IsQuasiProjective (model carrier).π
  proj : D.P.af → D.X → carrier
  quotient : IsQuotientMap (Function.uncurry proj)
  proj_eq (x y : D.X) (a b : D.P.af) :
    proj a x = proj b y ↔
    ∃ g : D.P.pts ℚ, D.rationalLift g • x = y ∧ b⁻¹ * D.P.diag g * a ∈ K.val
  hol (a x) : HolAt (points carrier ∘ proj a) x
  stalk (a x) : IsLocalHomeomorphOn (proj a) ({x} : Set D.X) →
    Function.Bijective
      ((HolOs.pull _ (hol a x)).comp ((model carrier).π.anHolOs _))

attribute [instance] Space.varInst
instance {D : Datum} {K : D.Level} : CoeSort (Space D K) Type := ⟨Space.carrier⟩

/-- A Pink system over ℂ, in the sense of Remark 9.26 after Definition
9.25. It is convenient to keep the maps. They are fully specified on points. -/
structure System where
  S (D : Datum) (K : D.Level) : Space D K
  /-- Right translation for suitable levels `K ≤ r L r⁻¹`. -/
  hecke (D : Datum) (K L : D.Level) (r : D.P.af)
    (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) :
    S D K → S D L
  morph_hecke (D : Datum) (K L : D.Level) (r : D.P.af)
    (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) :
    Morph (hecke D K L r h)
  hecke_proj (D : Datum) (K L : D.Level) (r : D.P.af)
    (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) (a x) :
    hecke D K L r h ((S D K).proj a x) = (S D L).proj (a*r) x
  /-- Action of morphisms of data, for suitable levels. -/
  map {D E : Datum} (f : D.Hom E) (K : D.Level) (L : E.Level)
    (h : ∀ k ∈ K.val, f.φ.af k ∈ L.val) :
    S D K → S E L
  morph_map {D E : Datum} (f : D.Hom E) (K : D.Level) (L : E.Level)
    (h : ∀ k ∈ K.val, f.φ.af k ∈ L.val) : Morph (map f K L h)
  map_proj {D E : Datum} (f : D.Hom E) (K : D.Level) (L : E.Level)
    (h : ∀ k ∈ K.val, f.φ.af k ∈ L.val) (a x) :
    map f K L h ((S D K).proj a x) = (S E L).proj (f.φ.af a) (f.map x)

/-! ## Special loci -/

/-- A map from a Shimura subdatum followed by a Hecke translation. -/
structure FromSub (E : Datum) (L : E.Level) where
  D : Datum
  K : D.Level
  K' : E.Level
  f : D.Hom E
  emb : f.Emb
  r : E.P.af
  hf : ∀ k ∈ K.val, f.φ.af k ∈ K'.val
  hr : ∀ k ∈ K'.val, r⁻¹ * k * r ∈ L.val

def FromSub.map {E : Datum} {L : E.Level} (e : FromSub E L) (s : System) :
    s.S e.D e.K → s.S E L :=
  s.hecke E e.K' L e.r e.hr ∘ s.map e.f e.K e.K' e.hf

/-- Special subvariety. -/
def System.Special (s : System) (E : Datum) (L : E.Level) (Z : Set (s.S E L)) : Prop :=
  ∃ (e : FromSub E L) (z : s.S e.D e.K), Z = e.map s '' connectedComponent z

/-- Points obtained using torus data. No condition on rational weight here! -/
def System.cm (s : System) (E : Datum) (L : E.Level) : Set (s.S E L) :=
  {x | ∃ e : FromSub E L, IsTorus e.D.P.sub ∧ x ∈ Set.range (e.map s)}

/-- Mixed Shimura variety with its special loci: allow arbitrary union of
connected components in addition to the full variety at the given level.

`cm` stands just for the locus from torus points (without any weight condition).
This suffices for referencing an embedding over the algebraic numbers on the
canonical model in the second theorem, avoiding carrying the full descent data.
-/
def IsMixed (S : Type) [Var S] (special : Set S → Prop) (cm : Set S) : Prop :=
  ∃ (s : System) (D : Datum) (K : D.Level) (ι : S → s.S D K),
    Imm ι ∧ ZC (Set.range ι) ∧ ZO (Set.range ι) ∧
    (∀ Z, special Z ↔ s.Special D K (ι '' Z)) ∧
    cm = ι ⁻¹' (s.cm D K)

end OAI.AlgebraicGeometry.ZilberPink.Pink
