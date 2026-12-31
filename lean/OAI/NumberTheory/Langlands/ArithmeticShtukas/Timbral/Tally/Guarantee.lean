module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally.OK.TwoSides

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac

variable {a : t.Tally l y} {m : Cabin}

variable (a m)
abbrev Purse := a.Box m a.v.inside
abbrev entry := a.offer m a.v.inside
abbrev Inlay := (a.host m).Above → a.Note
abbrev paste (u : a.Inlay m) : a.Purse m := t.tile (a.host m) u

def Guarantee (q : a.Purse m) (r : ℝ) : Prop :=
  ∀ b, a.Takes m b → gap (a.entry m b) q ≤ r

def Check (z : a.Raw) (k : a.Note) (r : ℝ) : Prop :=
  ∀ p, a.Listens p → gap (a.paper p z) k ≤ r

def Lining (u : a.Inlay m) (r : ℝ) : Prop :=
  ∀ᶠ i in m.V.f, ∀ p, a.Listens p → ∀ᶠ z in a.v.a.g.f,
    gap (a.paper p (a.v.inc (a.v.a.trim z))) (u (i,z)) ≤ r

abbrev Seen (pos : 0 < a.H) (q : a.Purse m) :=
  (t.scene a.v.a m).act.door.On (X := a.topic m a.v.inside) pos q

variable {a m}

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
private lemma every {Y : Type} {P : Y → Prop} {Q : m.J → Y → Prop}
    (h : ∀ p : m.J → Y, (∀ᶠ i in m.V.f, P (p i)) → ∀ᶠ i in m.V.f, Q i (p i)) :
    ∀ᶠ i in m.V.f, ∀ y, P y → Q i y := by
  rcases isEmpty_or_nonempty Y with _|_
  · exact .of_forall (fun _ y => isEmptyElim y)
  apply m.V.eventually_forall.mpr
  intro p
  rcases m.V.ultra.eventually_or.mp (.of_forall fun i => em (P (p i))) with k|k
  · exact (h p k).mono fun _ hi _ => hi
  · exact k.mono fun _ hi hy => (hi hy).elim

lemma Guarantee.mono {q : a.Purse m} {r r'} (h : a.Guarantee m q r)
    (le : r ≤ r') : a.Guarantee m q r' := fun b hb => (h b hb).trans le

namespace OK

variable {ε : ℝ} (s : a.OK ε) {r r' : ℝ}
include s

lemma lining {u : a.Inlay m} (h : a.Guarantee m (a.paste m u) r)
    (hr : a.loss ε + r < r') :
    a.Lining m u r' := by
  apply every
  intro b hb
  have ok := (a.takes_iff m b).mpr hb
  have ht : gap (a.ambient m a.v.inside b) (a.paste m u) < r' :=
    lt_of_le_of_lt ((gap_triangle ..).trans (add_le_add
      (s.matchAmbient a.v.inside ok).left (h b ok))) hr
  exact m.V.eventually_prod.mp
    (((a.both m a.v.inside).gap_lim (X := a.topic m a.v.inside)
        (a.page m a.v.inside b) u).eventually (ge_mem_nhds ht))

lemma of_lining {u : a.Inlay m} (h : a.Lining m u r) :
    a.Guarantee m (a.paste m u) (a.loss ε + r) := by
  intro b hb
  refine (gap_triangle ..).trans (add_le_add (s.matchAmbient a.v.inside hb).right
    (le_of_tendsto ((a.both m a.v.inside).gap_lim (X := a.topic m a.v.inside)
        (a.page m a.v.inside b) u) ?_))
  exact m.V.eventually_prod.mpr
    (((a.takes_iff m b).mp hb).mp (Eventually.mono h (fun i hi => hi _)))

lemma loft {u : a.Inlay m}
    (h : ∀ᶠ j in (a.host m).air.f,
      a.Check (a.v.inc (a.v.a.trim j.2)) (u j) r) :
    a.Guarantee m (a.paste m u) (a.loss ε + r) :=
  s.of_lining ((m.V.eventually_prod.mp h).mono
    fun _ hi p hp => hi.mono fun _ g => g p hp)

lemma replay {m' : Cabin} (j : m'.Reindex m) {p : a.Purse m} {q : a.Purse m'}
    (e : t.Replays (a.host m) j p q) (h : a.Guarantee m p r)
    (hr : a.loss ε + (a.loss ε + r) < r') :
    a.Guarantee m' q r' := by
  obtain ⟨u,rfl⟩ := (a.both m a.v.inside).onto p
  have g := s.lining (u := u) h (lt_sub_iff_add_lt'.mpr hr)
  rw [e u rfl]
  exact (s.of_lining (u := fun i => u (j i.1,i.2)) (j.tendsto.eventually g)).mono (by linarith)

lemma ep {p : a.Purse m} (h : a.Guarantee m p r) (hp : a.Seen m s.pos p)
    (z : (a.host m).Ends) (q : m.J → a.Note)
    (eq : s.wash a.v.inside z p = t.pave (a.host m) q)
    (hr : a.loss ε + r < r') :
    ∀ᶠ i in m.V.f, a.Check (a.v.inc (z i)) (q i) r' := by
  apply every
  intro b hb
  have ok := (a.takes_iff m b).mpr hb
  have low : gap (a.EP m a.v.inside z b) (s.wash a.v.inside z p) ≤ a.loss ε + r :=
    (gap_triangle ..).trans (add_le_add (s.matchEP a.v.inside ok z).left
      (((washer _ _ s.h z).gap_le (s.offer_on a.v.inside b) hp).trans (h b ok)))
  rw [eq] at low
  exact ((a.half m a.v.inside).gap_lim (D := m.V.brew fun _ => d.A)
    (X := a.topic m a.v.inside) (fun i => a.paper (b i) (a.v.inc (z i))) q).eventually
    (ge_mem_nhds (low.trans_lt hr))

end OK
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally
