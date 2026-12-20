module

public import OAI.NumberTheory.BSD.C03.Transport.Control
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
public import OAI.NumberTheory.BSD.C04.RLim.Basic

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

variable {ι : Type*}

/-- Convergence of all penalized slope laws. The penalty can involve
arbitrary families of cuts; the scores and finiteness are fixed. -/
def LawLim (u : Ultrafilter ι) {A : ι → AC} {B : AC}
    (X : ∀ i, (A i).Bundle) (x : B.Bundle)
    (q : (∀ i, (X i).Cut) → x.Cut) : Prop :=
  ∀ p : Penalty (∀ i, (X i).Cut),
    Tendsto (fun i => ((X i).D.penalize (p.push (fun U => U i))).law)
      u (𝓝 (x.D.penalize (p.push q)).law)

/-- Passage of price data. Besides convergence of all penalized slope laws,
we include two consequences: the upper bound on degree and the UI criterion
for recovery. -/
structure Prices (u : Ultrafilter ι) {A : ι → AC} {B : AC}
    (X : ∀ i, (A i).Bundle) (x : B.Bundle)
    (q : (∀ i, (X i).Cut) → x.Cut) : Prop where
  law : LawLim u X x q
  upper (U : ∀ i, (X i).Cut) (r : ℝ)
    (h : ∀ s < r, ∀ᶠ i in (u : Filter ι), (X i).Good (U i) ∧ s ≤ (X i).price (U i)) :
    x.Good (q U) ∧ r ≤ x.price (q U)
  criterion (U : ∀ i, (X i).Cut) (h : ∀ i, (X i).Good (U i)) :
    (x.Good (q U) ∧ Tendsto (fun i => (X i).price (U i)) u (𝓝 (x.price (q U)))) ↔
    (UI u (fun i => (X i).sub (U i) (h i)) ∧ UI u (fun i => (X i).quot (U i) (h i)))

namespace Transport

/-- Generic part of a transport; also used in versions of the constructor. -/
structure Generic (u : Ultrafilter ι) (A : ι → AC) (B : AC)
    [∀ i, (A i).Tensor] [B.Tensor] where
  stable : UIStable u A
  G : Stage.Transport (fun i => (A i).G) B.G
  [exactG : G.Exact]
  [monoidalG : G.Monoidal]
  limit : G.Limit u
  admG {X : ∀ i, (A i).G.Obj}
    (h : ∃ r, ∀ᶠ i in (u : Filter ι), (X i).vol ≤ r) : G.adm X

attribute [instance] Generic.exactG Generic.monoidalG

variable {u : Ultrafilter ι} {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]

/-- Coherent part of a transport. -/
structure Extended (g : Generic u A B) where
  C : Stage.Transport (fun i => (A i).C) B.C
  [monoidalC : C.Monoidal]
  square : Stage.Transport.Square (fun i => i) (fun i => (A i).η) B.η C g.G
  monoidalSquare : square.IsMonoidal
  admC {X} : C.adm X ↔ Controlled u X
  short {X Y Z x y z} (l : C.Link X x) (m : C.Link Y y) (n : C.Link Z z)
    (f : ∀ i, X i ⟶ₒ Y i) (f' : ∀ i, Y i ⟶ₒ Z i)
    (h : ∀ i, (f i).Short (f' i)) : (l.map m f).Short (m.map n f')
  tendsto_degree {X x} (l : C.Link X x) :
    Tendsto (fun i => (A i).degree (X i)) u (𝓝 (B.degree x))
  free {X : ∀ i, (A i).Bundle} (h : UI u X) {x}
    (l : C.Link (fun i => (X i).obj) x) : TF x
  prices {X : ∀ i, (A i).Bundle} (h : UI u X) (x : B.Bundle)
    (l : C.Link (fun i => (X i).obj) x.obj)
    (m : g.G.Link (fun i => (X i).fiber) x.fiber)
    (hc : square.Compat (fun i => (X i).link) x.link l m) :
    Prices u X x m.cut

attribute [instance] Extended.monoidalC

end Transport

/-- Transport of families of bundles with uniformly integrable slopes. -/
structure Transport (u : Ultrafilter ι) (A : ι → AC) (B : AC)
    [∀ i, (A i).Tensor] [B.Tensor]
    extends Transport.Generic u A B, Transport.Extended toGeneric

namespace Transport

variable {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

/-- A choice of identification of the image bundle. -/
structure Link (X : ∀ i, (A i).Bundle) (x : B.Bundle) where
  ui : UI u X
  obj : P.C.Link (fun i => (X i).obj) x.obj
  fiber : P.G.Link (fun i => (X i).fiber) x.fiber
  comm : P.square.Compat (fun i => (X i).link) x.link obj fiber

/-- Linked pair of bundles. -/
structure External where
  fin : ∀ i, (A i).Bundle
  lim : B.Bundle
  link : P.Link fin lim

namespace Link

variable {P} {X : ∀ i, (A i).Bundle} {x : B.Bundle}
variable (l : P.Link X x)

/-- Recover a cut's degree (both upstairs and down must be rational). -/
structure Recover (U : ∀ i, (X i).Cut) (u₀ : x.Cut := l.fiber.cut U) : Prop where
  all : ∀ i, (X i).Good (U i)
  rel : l.fiber.relCut U u₀
  good : x.Good u₀
  tendsto : Tendsto (fun i => (X i).price (U i)) u (𝓝 (x.price u₀))

end Link

/-- The lifting properties of a limit. -/
class IsOnto : Prop where
  ultra : P.G.Ultra u
  lift (x : B.Bundle) : ∃ X, Nonempty (P.Link X x)
  lift_recover {X x} (l : P.Link X x) {u₀ : x.Cut} (h : x.Good u₀) :
    ∃ U, l.Recover U u₀

class IsLimit : Prop extends P.IsOnto where
  ufree : UFree u

export IsOnto (ultra lift)
export IsLimit (ufree)

theorem Link.lift_recover {P : Transport u A B} [P.IsOnto] {X x} (l : P.Link X x) {u₀ : x.Cut}
    (h : x.Good u₀) : ∃ U, l.Recover U u₀ :=
  IsOnto.lift_recover l h

theorem adm_ui {X : ∀ i, (A i).Bundle} (h : UI u X) :
    P.C.adm (fun i => (X i).obj) :=
  P.admC.mpr (P.stable.controlled h)

namespace Link

variable {P} {X : ∀ i, (A i).Bundle} {x : B.Bundle}
variable (l : P.Link X x)
include l

theorem tendsto_rank : Tendsto (fun i => (X i).rank) u (𝓝 x.rank) := by
  simpa only [Bundle.rank, Pi.one_apply, one_mul] using P.limit.tendsto_vol l.fiber

theorem tendsto_mass : Tendsto (fun i => (X i).mass) u (𝓝 x.mass) :=
  P.tendsto_degree l.obj

theorem prices : Prices u X x l.fiber.cut :=
  P.prices l.ui x l.obj l.fiber l.comm

theorem tendsto_penalized (p : Penalty (∀ i, (X i).Cut)) :
    Tendsto (fun i => ((X i).D.penalize (p.push (fun U => U i))).law)
      u (𝓝 (x.D.penalize (p.push l.fiber.cut)).law) :=
  l.prices.law p

theorem tendsto_law : Tendsto (fun i => (X i).law) u (𝓝 x.law) := by
  simpa only [Penalty.zero_push, Degree.penalize_zero, Bundle.law_D] using l.tendsto_penalized 0

theorem upper (U : ∀ i, (X i).Cut) (r : ℝ)
    (h : ∀ s < r, ∀ᶠ i in (u : Filter ι), (X i).Good (U i) ∧ s ≤ (X i).price (U i)) :
    x.Good (l.fiber.cut U) ∧ r ≤ x.price (l.fiber.cut U) :=
  l.prices.upper U r h

theorem upper_tendsto (U : ∀ i, (X i).Cut) {r : ℝ}
    (hg : ∀ᶠ i in (u : Filter ι), (X i).Good (U i))
    (h : Tendsto (fun i => (X i).price (U i)) u (𝓝 r)) :
    x.Good (l.fiber.cut U) ∧ r ≤ x.price (l.fiber.cut U) :=
  l.upper U r (fun _ hs => hg.and (h.eventually (le_mem_nhds hs)))

theorem eventually_price_lt (U : ∀ i, (X i).Cut) {r : ℝ}
    (h : x.Good (l.fiber.cut U) → x.price (l.fiber.cut U) < r) :
    ∀ᶠ i in (u : Filter ι), (X i).Good (U i) → (X i).price (U i) < r := by
  by_contra he
  have h' : ∀ᶠ i in (u : Filter ι), (X i).Good (U i) ∧ r ≤ (X i).price (U i) := by
    simpa using (u.eventually_not.mpr he)
  obtain ⟨hg, hp⟩ := l.upper U r (fun _ hs =>
    h'.mono (fun _ h' => ⟨h'.1, hs.le.trans h'.2⟩))
  exact (h hg).not_ge hp

theorem recover_iff (U : ∀ i, (X i).Cut) (h : ∀ i, (X i).Good (U i)) :
    l.Recover U ↔
      (UI u (fun i => (X i).sub (U i) (h i)) ∧ UI u (fun i => (X i).quot (U i) (h i))) := by
  rw [← l.prices.criterion U h]
  exact ⟨fun r => ⟨r.good, r.tendsto⟩, fun ⟨hg,ht⟩ => ⟨h, rfl, hg, ht⟩⟩

theorem recover_rel_iff {U : ∀ i, (X i).Cut} {u₀ : x.Cut} :
    l.Recover U u₀ ↔ l.Recover U ∧ l.fiber.relCut U u₀ := by
  constructor
  · intro r
    have e : _ = u₀ := r.rel
    subst u₀
    exact ⟨r, rfl⟩
  · rintro ⟨r,h⟩
    have e : _ = u₀ := h
    subst u₀
    exact r

variable {l} {U : ∀ i, (X i).Cut} {u₀ : x.Cut}

theorem Recover.ui_sub (r : l.Recover U u₀) :
    UI u (fun i => (X i).sub (U i) (r.all i)) :=
  ((l.recover_iff _ r.all).mp (l.recover_rel_iff.mp r).1).1

theorem Recover.ui_quot (r : l.Recover U u₀) :
    UI u (fun i => (X i).quot (U i) (r.all i)) :=
  ((l.recover_iff _ r.all).mp (l.recover_rel_iff.mp r).1).2

end Link
end Transport
end OAI.NumberTheory.BSD.AC
