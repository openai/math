module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Realization
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KStep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete

/-!
# Cohomology in motion

When the cohomology of the fibres is governed by a lisse system,
journeys act on it. We need a small package of consequences.
`Motion` collects these on one family. `Mobile` asserts motion
is available after shrinking the base.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open CategoryTheory Cohomology

set_option autoImplicit false

def hop {B : Spc} (p q : etale.Pt B)
    (w : etale.space q.probe ⟶ etale.space p.probe) (e : w ≫ p.x = q.x) :
    Journey p q :=
  Site.Pt.Step.journey ⟨w,e⟩

variable {R : Type} [CommRing R] (X : Var R)

/-- A square presenting the fibre. -/
structure Vertex (p : etale.Pt (spec R)) where
  U : Spc
  top : U ⟶ X.obj.left
  base : U ⟶ etale.space p.probe
  sq : IsPullback top base X.obj.hom p.x

variable [Cohomology]

/-- Motion law for one variety. -/
structure Motion (l : ℕ) [Fact l.Prime] (i : ℕ) where
  V (p : etale.Pt (spec R)) : ModuleCat.{1} ℚ_[l]
  tr {p q} (a : Journey p q) : V p ≃ₗ[ℚ_[l]] V q
  trans {p q r} (a : Journey p q) (b : Journey q r) (x) :
    tr (a.trans b) x = tr b (tr a x)
  continuous (p) (x : V p) (f : V p →ₗ[ℚ_[l]] ℚ_[l]) :
    Continuous (fun a : Loop p => f (tr a x))
  endo (g : End X.obj) (p) : Module.End ℚ_[l] (V p)
  nat (g) {p q} (a : Journey p q) :
    Matches (tr a) (endo g p) (endo g q)
  fibre {p} (v : X.Vertex p) : V p ≃ₗ[ℚ_[l]] space l i v.U
  endo_fibre (g) {p} (v : X.Vertex p)
    (h : v.U ⟶ v.U) (ht : h ≫ v.top = v.top ≫ g.left) (hb : h ≫ v.base = v.base) :
    Matches (fibre v) (endo g p) (act l i h)
  hop_fibre {p q} (v : X.Vertex p) (v' : X.Vertex q) (w) (e)
    (h : v'.U ⟶ v.U) (ht : h ≫ v.top = v'.top) (hb : h ≫ v.base = v'.base ≫ w)
    (x) :
    fibre v' (tr (hop p q w e) x) = act l i h (fibre v x)

/-- Availability of motion. -/
class Mobile : Prop where
  shrink {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (X : Var R) (l : ℕ) [Fact l.Prime] (i : ℕ) (hl : IsUnit (l : R)) :
    ∃ d : R, d ≠ 0 ∧
      ∀ (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S]
        (f : R →+* S), IsUnit (f d) →
        ∀ Y, X.BaseOver f Y → Nonempty (Y.Motion l i)

section Points

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

def node (x : R →+* Ω) : etale.Pt (spec R) :=
  ⟨GeoFld.of Ω, sp x⟩

def BaseOver.vertex {x : R →+* Ω} {Y} (b : X.BaseOver x Y) :
    X.Vertex (node x) :=
  ⟨_,_,_,b.sq⟩

variable {K : Type} [Field K] [Algebra K Ω]

def visit (x : R →+* K) (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] :
    etale.Pt (spec R) :=
  node ((algebraMap K Ω).comp x)

omit [Cohomology] in
lemma turn_square (x : R →+* K) (σ : Ω ≃ₐ[K] Ω) :
    sp (σ : Ω →+* Ω) ≫ (visit x Ω).x = (visit x Ω).x :=
  congrArg sp (show (σ : Ω →+* Ω).comp ((algebraMap K Ω).comp x) = (algebraMap K Ω).comp x
    from RingHom.ext fun _ => σ.commutes _)

def turn (x : R →+* K) (σ : Ω ≃ₐ[K] Ω) :
    Loop (visit x Ω) :=
  hop _ _ _ (turn_square x σ)

end Points

section Points

variable {K : Type} [Field K]
variable {X} {l : ℕ} [Fact l.Prime] {i : ℕ} (m : X.Motion l i)
  {x : R →+* K} {Y : Var K} (b : X.BaseOver x Y)
  (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

def BaseOver.probe : X.Vertex (visit x Ω) :=
  (b.trans (Y.changeOver (algebraMap K Ω))).vertex X

variable [FiniteDimensionality] [NeZero (l : Ω)]

namespace Motion

def identify :
    m.V (visit x Ω) ≃ₗ[ℚ_[l]] Y.realization l i Ω :=
  (m.fibre (b.probe Ω)).trans (Y.actual l i Ω).symm

lemma identify_endo (g : End X.obj) (h : End Y.obj)
    (e : h.left ≫ b.top = b.top ≫ g.left) :
    Matches (m.identify b Ω) (m.endo g _) (Var.pull l i Ω h).toLinearMap := by
  refine (m.endo_fibre g (b.probe Ω) (fiberMap Ω h) ?_ rfl).trans
    (Y.actual_pull l i Ω h).symm
  let c := Y.changeOver (algebraMap K Ω)
  exact congrArg (c.top ≫ ·) e

variable {Ω}

lemma identify_gal (σ : Ω ≃ₐ[K] Ω) :
    Matches (m.identify b Ω) (m.tr (turn x σ)).toLinearMap
      ((Y.realization l i Ω).ρ σ) := by
  refine Matches.trans ?_ (Y.actual_gal l i Ω σ).symm
  exact m.hop_fibre (b.probe Ω) (b.probe Ω) _ (turn_square x σ) (Y.galMap σ) rfl rfl

end Motion

end Points

namespace Motion

variable {X} {l : ℕ} [Fact l.Prime] {i : ℕ} (m : X.Motion l i)
  {p q : etale.Pt (spec R)}

lemma conjugate (a : Journey p q) (g : Loop p) (h : Loop q)
    (comm : g.trans a = a.trans h) :
    Matches (m.tr a) (m.tr g).toLinearMap (m.tr h).toLinearMap := by
  intro x
  change m.tr a (m.tr g x) = m.tr h (m.tr a x)
  rw [← m.trans,← m.trans,comm]

lemma tr_one (x : m.V p) : m.tr (1 : Loop p) x = x :=
  (m.tr (1 : Loop p)).injective (m.trans (1 : Loop p) (1 : Loop p) x).symm

def rep (p) : Loop p →* Module.End ℚ_[l] (m.V p) where
  toFun g := (m.tr g).toLinearMap
  map_one' := LinearMap.ext m.tr_one
  map_mul' g h := LinearMap.ext (m.trans h g)

end Motion

section

variable [Mobile]

lemma field_motion {K : Type} [Field K] (X : Var K)
    (l : ℕ) [Fact l.Prime] [NeZero (l : K)] (i : ℕ) :
    Nonempty (X.Motion l i) := by
  obtain ⟨_,hd,h⟩ := Mobile.shrink X l i (NeZero.ne _).isUnit
  exact h K (RingHom.id _) hd.isUnit X (.same _)

variable {K : Type} [Field K] [CharZero K] [Spread]

lemma moving_model (X : Var K) (g : End X.obj) (i : ℕ)
    (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] :
    ∃ (R : Stage K) (m : Model X g R),
      IsUnit (l : R) ∧ IsUnit (l' : R) ∧
      Nonempty (m.var.Motion l i) ∧ Nonempty (m.var.Motion l' i) := by
  obtain ⟨R₀, ⟨m₀⟩⟩ := Spread.model X g
  obtain ⟨R₁,e₀,h⟩ := Stage.invert (show (l : R₀) * l' ≠ 0 from mul_ne_zero
    (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
    (Nat.cast_ne_zero.mpr (Fact.out : l'.Prime).ne_zero))
  rw [map_mul,map_natCast,map_natCast,IsUnit.mul_iff] at h
  obtain ⟨m₁,_⟩ := m₀.rise e₀
  obtain ⟨d,hd,s⟩ := Mobile.shrink m₁.var l i h.1
  obtain ⟨d',hd',s'⟩ := Mobile.shrink m₁.var l' i h.2
  obtain ⟨R,e,u⟩ := Stage.invert (mul_ne_zero hd hd')
  rw [map_mul, IsUnit.mul_iff] at u
  obtain ⟨m, ⟨b⟩⟩ := m₁.rise e
  exact ⟨R,m, by simpa using h.1.map (Stage.up e), by simpa using h.2.map (Stage.up e),
    s _ _ u.1 _ b, s' _ _ u.2 _ b⟩

end


section

omit [Cohomology]
variable {A B : Spc}

lemma hop_trans (p q r : etale.Pt A) w e w' e' :
    (hop p q w e).trans (hop q r w' e') =
    hop p r (w' ≫ w) (by rw [Category.assoc, e, e']) := by
  exact (Site.Pt.Step.journey_trans (p := p) (q := q) (r := r) ⟨w,e⟩ ⟨w',e'⟩).symm

lemma hop_push (p q : etale.Pt A) w e (f : A ⟶ B) :
    (hop p q w e).push f =
    hop (p.map f) (q.map f) w (by
      change _ ≫ p.x ≫ f = q.x ≫ f
      rw [← Category.assoc,e]) := by
  exact (Site.Pt.Step.map_journey (p := p) (q := q) ⟨w,e⟩ f).symm

def Carries {p q : etale.Pt A} (a : Journey p q)
    (g : Loop p) (h : Loop q) : Prop :=
  g.trans a = a.trans h

lemma carries_hop (p q : etale.Pt A) w e g eg h eh
    (comm : w ≫ g = h ≫ w) :
    Carries (hop p q w e) (hop p p g eg) (hop q q h eh) := by
  rw [Carries,hop_trans,hop_trans]
  congr 1

lemma Carries.trans {p q r : etale.Pt A} {a : Journey p q} {b : Journey q r}
    {g h i} (e : Carries a g h) (d : Carries b h i) :
    Carries (a.trans b) g i :=
  (congrArg (fun x => Journey.trans x b) e).trans (congrArg a.trans d)

end

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
