module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Snug
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Bell
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Seawall

/-!
# Gondola settlement through surf and stone

Let the chosen ray be the through-zero beam used at the start
and end. A Warm and Snug crossing then meets the Seawall dues.
This gives surfing lines and a Stone for each high y, plus safety
at the chosen satellite.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open DG LatticeModifications Cache Sweep Probe Filter _root_.CategoryTheory UpperHalfPlane

variable {L : Type} {W : UFrame L}

open Seawall

section Transport
variable {C D : DGCat.{0}} {c d : L → DGCat.{0}} [∀ i, Stable (c i)] [∀ i, Stable (d i)]
variable {R : BUP W c} {S : BUP W d} {f : C ⟶ R.cat} {g : D ⟶ S.cat}
variable {M : Type}

lemma of_surf {J : DG.Shape} {r : Nick M C (J ⤇ D)}
    {p q : ∀ i, Set (Nick M (c i) (J ⤇ d i))}
    (a : Surf R S f g r p) (e : ∀ᶠ i in W.f, p i ⊆ q i) :
    Gift.Panel R S f g r q := by
  obtain ⟨_, _, _, h, k, j, t⟩ := a
  exact ⟨_, _, k, j, (e.and h).mono fun i x => ⟨_, x.1 x.2, t i⟩⟩

lemma of_stone {r : Nick M C D}
    {p q : ∀ i, Set (Nick M (c i) (d i))}
    (a : Stone R S f g r p) (e : ∀ᶠ i in W.f, p i ⊆ q i) :
    Gift.Sample R S f g r q :=
  Gift.Sample.mono a e

end Transport

open Supply PIT Emission Stereo
open scoped Ac

lemma AtCenter.of_factor {X : Dial} {f : Enh X.C X.C} {r : ℝ}
    (g : (X.price I).Factor (X.price I) f.ob r) :
    AtCenter X (.mk f) r := by
  have t : (X.price I).Strict (X.price I) f.h 0 := by
    constructor <;> intro p x h
    · rw [sub_zero]
      exact g.high h
    · rw [add_zero]
      exact g.low h
  exact ⟨t.sends.of_iso (DMap.hMk _).symm,
    fun v => (Price.mass_iso _ (DMap.objMk _ _)).trans (g.mass v)⟩

variable {s : ℕ → ℕ}

lemma Beam.Positive.ray {F : Face} {b : Beam F} (p : b.Positive) {d}
    (e : F.light s = d) :
    RayOK s F (b.lot d) := by
  refine ⟨p.lot e, fun c => ?_⟩
  change 0 < F.extend b.ray c
  simpa using p c

namespace Gondola

variable {J Z : Type} {K : Ac.{0}} [Tensor K] {V : UFrame J} {T : Theme J}
variable {H : L → Type} {R : ∀ i, UFrame (H i)}
variable {t : Twin} {w : Years K T} {n : T.Records}
variable [Serre.Available.{0}] [GeneralizedBooleanAlgebra Z]

variable {o : Thermo t} {τ : Task Z} {h : Perch w V t.fx t.fy n}
    {π : (W.bind R).Reindex V}

variable (a : Gondola h π o τ)

abbrev trolley := o.trolley h a.g τ a.l
abbrev roll (i) := o.trolley (row π h i) (a.pay i) τ (a.moon i)

variable {a} [MintLaw]

lemma Stops.due (e : a.Stops s) (g : a.Snug) :
    DueS (π := π) (h := h) a.roll (o.X.lot o.d) := by
  refine ⟨_, e.permit.ready.x.slice I, _, e.permit.ready.y.slice I, fun u => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, u = fun _ => x := ⟨u (), by ext ⟨⟩; rfl⟩
  exact g.S x

variable [RoofLaw] [Forge.DialLaw]

lemma Stops.settled (e : a.Stops s) (g : a.Snug)
    (r : Ready (π := π) a.trolley a.roll s)
    (unlock : a.trolley.Safe → o.Unlocked h a.g τ) :
    a.Settled := by
  obtain ⟨safe, p, d⟩ := r.swing _ (e.permit.ready.x.ray e.permit.ready.dx) (e.due g)
  refine ⟨unlock safe, ⟨⟨_, ⟨_, e.satellite, p, rfl⟩, of_surf d ?_⟩, ?_⟩⟩
  · filter_upwards [e.satellites] with i b
    rintro _ ⟨q, rfl⟩
    exact ⟨_, b, q, rfl⟩
  intro y hy
  obtain ⟨q, t, u⟩ := e.permit.tack y a.l
  obtain ⟨c, x⟩ := g.T y hy
  have v := e.permit.ready.x.slice I
  refine ⟨_, ⟨hy, _, e.satellite, _, t, rfl⟩,
    of_stone (r.tap q (a.tacks y) _ _ c safe
      (e.permit.ready.hot e.permit.pos e.satellite hy t) v v ?_) ?_⟩
  · filter_upwards [x, e.nonempty y, e.satellites] with i t n b
    obtain ⟨q', hq⟩ := n
    refine ⟨_, hq, ?_, e.permit.ready.hot e.permit.pos b hy hq.1, t _ hq⟩
    exact hq.2.trans ((Thermo.tack_row ..).trans (congrArg (rowSheet _) u.symm))
  · filter_upwards [e.satellites] with i b
    rintro _ ⟨q', hq, rfl⟩
    exact ⟨hy, _, b, q', hq.1, rfl⟩

end Gondola

/-!
## Annual clock

The raw billed size replays even before release (does not depend
on recipe). After release, to bound the source costs in bulk
we will use the identity of cost scales with this bill at the
replayed tack.

Only the center price and only unit tack packets would be needed
for that estimate.
-/

variable {J Z : Type} {K : Ac.{0}} [Tensor K] {V : UFrame J} {T : Theme J}
variable {H : L → Type} {R : ∀ i, UFrame (H i)}
variable {t : Twin} {w : Years K T} {n : T.Records}
variable [Serre.Available.{0}] [GeneralizedBooleanAlgebra Z] [MintLaw]

namespace Thermo

def Clocked (o : Thermo t) (h : Perch w V t.fx t.fy n) (g : Grant Z w V n)
    (τ : Task Z) : Prop :=
  ∀ ⦃l y⦄ ⦃q : h.tY.Packet⦄, o.Satellite h τ l → o.High τ y →
    (o.kite h g τ l).y.Tuned q y →
    ∃ r, Tendsto (Fanfare.annualSize (o.trolley h g τ l) q) V.f (nhds r) ∧
      (o.Unlocked h g τ → AtCenter (o.dialX h)
        (DMap.mk ((o.kite h g τ l).rack.T q).src) r)

lemma Clocked.src {o : Thermo t} {h : Perch w V t.fx t.fy n} {g : Grant Z w V n}
    {τ : Task Z} (k : o.Clocked h g τ) (u : o.Unlocked h g τ)
    {y r} (mem : r ∈ (o.gift h g τ).T y)
    (v) (d) (z : ((o.dialX h).price I).Ge d v) :
    ((o.dialX h).price I).Ge d (r.src.h.obj v) := by
  obtain ⟨p, _, b, _, t, rfl⟩ := mem
  obtain ⟨_, _, x⟩ := k b p t
  have f := ((x u).sends.of_iso (DMap.hMk _)).ge z
  rw [sub_zero] at f
  exact f

end Thermo

namespace Gondola
variable {o : Thermo t} {τ : Task Z} {h : Perch w V t.fx t.fy n}
    {π : (W.bind R).Reindex V}
variable {a : Gondola h π o τ}

open Fanfare

lemma annual {y} {q : h.tY.Packet} (u : q.val = o.tack a.p h y)
    {i q'} (v : q' ∈ a.tacks y i) (j) :
    annualSize (a.roll i) q' j = annualSize a.trolley q (π.piece i j) := by
  have e : q'.val = rowSheet (π.piece i) q.val :=
    v.2.trans ((Thermo.tack_row ..).trans (congrArg _ u.symm))
  unfold annualSize Trolley.wy
  rw [e]
  rfl

variable [RoofLaw] [PricingAPI] [Forge.DialLaw] {m : Meter}

lemma Warm.budget (p : a.Warm s m) (x : o.Clocked h a.g τ)
    (y : ∀ᶠ i in W.f, o.Clocked (row π h i) (a.pay i) τ) :
    a.Budget := by
  apply budget_of
  intro z hz
  obtain ⟨q, t, u⟩ := p.permit.tack z a.l
  obtain ⟨c, b, _⟩ := x p.satellite hz t
  have l : c < c + 1 := lt_add_one _
  refine ⟨c + 1, ?_⟩
  filter_upwards [y, p.satellites, p.released,
    rows π (b.eventually (ge_mem_nhds l))] with i k e g w
  intro q' hq
  obtain ⟨_, n, f⟩ := k e hz hq.1
  exact ⟨_, le_of_tendsto n (w.mono fun j hj => (annual u hq j).trans_le hj), f g.unlocked⟩

end Gondola
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
