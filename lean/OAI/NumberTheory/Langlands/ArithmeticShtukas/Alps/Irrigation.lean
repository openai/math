module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Test
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Ramp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Irrigate
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-!
# Transporting sown units through a direct motion

In widening the guard (and keeping the relief factor fixed),
transfer sown unit conclusions from high to low, assuming:
* sowing in low with a nice green coin respects the high guard;
* units among the high horizontal generators give units among
  the corresponding low generators.

The second condition follows from having a direct motion; it does
not need that motion to be reversible.

Thus we can use `Production.greenery` for low; we want it to turn
the direct motion coming from widening the guard.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory DG Cart LatticeModifications PIT

variable {I D ι : Type} {M : Machine I}

/-- Low sown shoots narrow to high. -/
lemma narrow_sown {T : Turnip M} {H : Hedge M} {G : Guard M}
    (per : ∀ {Y} (g : Coins M Y), T.green g → permitsSow H.st.U G g)
    {a b} {f : Shoot M a b} (s : T.Sown H f) :
    T.Sown (H.withGuard G) f ∧ permits H.st.U G f := by
  cases s with
  | intro x g d n k s =>
    have p := per g n.green
    have n' : T.Nice (H.withGuard G) x g :=
      ⟨⟨n.usage,n.width⟩,n.blank,n.green,n.supports,p⟩
    refine ⟨.intro _ _ _ _ n' k s, ?_⟩
    filter_upwards [s, p.sow rfl k] with i e h
    rwa [e]

variable [AddCommGroup D] {eff : D → Prop} {T : Turnip M}
variable {C C' : Type} [SmallCategory C] [SmallCategory C']

@[expose] public def Sprouts (T : Turnip M) (A : Grove M) (X : (A.seeds eff).Rep C) :=
  ∀ d {a b} (f : A.edge a b),
    T.Sown A.hedge f.shoot → IsIso (X.map (.horizontal f d))

public lemma sprouts_widen {H : Hedge M} {G : Guard M}
    (n : G.Narrower H.guard H.st.U)
    {X : ((H.withGuard G).grove.seeds eff).Rep C}
    {Y : (H.grove.seeds eff).Rep C'}
    (walk : ∀ {a b} f, IsIso (X.map (i := a) (j := b) f) →
      IsIso (Y.map (((Hedge.widen (H := H) n).box (.id _)).map f)))
    (per : ∀ {Y} (g : Coins M Y), T.green g → permitsSow H.st.U G g)
    (s : Sprouts T _ X) :
    Sprouts T _ Y := by
  intro d a b f v
  obtain ⟨v',p⟩ := narrow_sown per v
  let up (a : H.grove.V) : (H.withGuard G).grove.V :=
    ⟨a.val, Hedge.withGuard_grown a.property⟩
  let f' : (H.withGuard G).grove.edge (up a) (up b) :=
    ⟨f.shoot,f.legal.width,f.legal.supports,p⟩
  exact walk _ (s d f' v')

variable {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}

lemma via_iso {A : Graph} {X Y : A.Rep C} (e : X ≅ Y)
    {a b} {f : A.edge a b} (h : IsIso (X.map f)) : IsIso (Y.map f) := by
  rw [← isIso_comp_left_iff (e.hom.app a), ← e.hom.naturality]
  infer_instance

public lemma direct_walk {A B : Scene L} {u g} (p : Direct A B u g)
    {a b} (f : A.seed.edge a b) (h : IsIso ((gens A).map f)) :
    IsIso ((gens B).map (u.map f)) :=
  via_iso p.gen.some (f := f) (g.h.map_isIso _)

variable [CastLaw] [CanvasLaw] {high low : Playbill M D ι} {k : ℕ}

-- Explicit graph parameters as in LatticeModifications.PIT.Playbill.Irrigate, for speed.
public lemma TwinTest.sprouts (h : TwinTest high low T)
    (p : high.Production L k) :
    Sprouts T high.grove (gens (high.scene L)) :=
  fun d {i} {j} f v => p.map_iso .direct
    (@Graph.BoxEdge.horizontal high.grove.graph (relief high.edict.head.eff) i j f d)
    (h.unit f v d)

public lemma TwinTest.greenery (h : TwinTest high low T)
    (p : low.Production L k) (b : low.grove.hedge.Basic) (soil : low.grove.hedge.Soil)
    (s : Sprouts T low.grove (gens (low.scene L))) (peel : Prop) :
    low.grove.Greenery (gens (low.scene L)) peel high.grove.hedge.guard :=
  p.greenery .direct b soil (fun d => {
    unit := s d
    agrees {i j} f g t := p.map_eq .direct
      (@Graph.BoxEdge.horizontal low.grove.graph (relief low.edict.head.eff) i j f d)
      (@Graph.BoxEdge.horizontal low.grove.graph (relief low.edict.head.eff) i j g d)
      (h.agrees f g t d)
  }) (h.strong peel)

public lemma turn_of_resolves [SealLaw] {A : Scene L}
    (a : Trim A) (p : low.Production L k) {u f}
    (d : Direct A (low.scene L) u f)
    (r : (gens (low.scene L)).Resolves u) :
    IsIso f :=
  d.isIso a (trim p) (p.valid.dense .direct r)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
