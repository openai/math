module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Season.Fair.SeasonHits

/-! Season Fits comparison via stitch lengths (independent of race). -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
open Capsule
open Ordinary

namespace Tally

variable (a : t.Tally l y) {m : Cabin}

omit [VelocityKit]
lemma paste_len (u : a.Inlay m) :
    Tendsto (fun j => rk (u j)) (a.host m).air.f (𝓝 (rk (a.paste m u))) :=
  (a.both m a.v.inside).length (X := a.topic m a.v.inside) _

lemma replays_len {m' : Cabin} (j : m'.Reindex m)
    {p : a.Purse m} {q : a.Purse m'}
    (e : t.Replays (a.host m) j (L := a.lab) p q) :
    rk p = rk q := by
  obtain ⟨u,rfl⟩ := (a.both m a.v.inside).onto p
  rw [e u rfl]
  let f : (a.host m').Above → (a.host m).Above := fun i => (j i.1,i.2)
  have le : Tendsto f (a.host m').air.f (a.host m).air.f := by
    rw [tendsto_def]
    intro S h
    exact m'.V.eventually_prod.mpr (j.tendsto.eventually (m.V.eventually_prod.mp h))
  exact tendsto_nhds_unique ((a.paste_len u).comp le) (a.paste_len (m := m') (u ∘ f))

lemma ep_len (v : t.Valid) (pos : 0 < a.H) (z : (a.host m).Ends)
    {p : a.Purse m} {q : m.J → a.Note}
    (seen : a.Seen m pos p)
    (e : washYear (a.host m) v (L := a.lab) z pos p = t.pave (a.host m) q) :
    Tendsto (fun j => rk (q j)) m.V.f (𝓝 (rk p)) := by
  have eq : rk (t.pave (a.host m) (L := a.lab) q) = rk p := by
    rw [← e]
    exact (washer _ _ v z).size seen
  rw [← eq]
  exact (a.half m a.v.inside).length (X := a.topic m a.v.inside) _

end Tally

namespace Season.Fair


variable {I : Type} {U : UFrame I} {s : t.Season l y U}
variable (h : s.Fair) (m : I → Cabin)
include h
variable {r : ℝ}

lemma replay_valid (m' : I → Cabin) (j : ∀ i, (m' i).Reindex (m i))
    {p : s.purses m} {q : s.purses m'}
    (e : ∀ᶠ i in U.f, t.Replays (s.hosts m i) (j i) (L := (s.base i).lab) (p i) (q i))
    (w : Ordinary.Valid U s.P s.D r (s.lineup m) p) :
    Ordinary.Valid U s.P s.D r (s.lineup m') q := by
  refine ⟨?_, h.replay_hits m m' j e w.hits⟩
  intro δ hd
  filter_upwards [w.fits δ hd,e] with i hi e
  exact ((s.base i).replays_len (j i) e).symm.trans_le hi

lemma air_valid {p : s.purses m} {k : s.inlays m}
    (e : ∀ᶠ i in U.f, p i = (s.base i).paste (m i) (fun j => k ⟨i,j⟩))
    (w : Ordinary.Valid (s.loft m) (s.Ph m) (s.Dh m) r (s.air m) k) :
    Ordinary.Valid U s.P s.D r (s.lineup m) p := by
  refine ⟨?_, h.air_hits m e w.hits⟩
  intro δ hd
  filter_upwards [U.eventually_bind.mp (w.fits δ hd),e] with i hi e
  rw [e]
  exact le_of_tendsto ((s.base i).paste_len (m := m i) _) hi

lemma ep_valid (z : s.posts m) (v : t.Valid) (pos : ∀ i, 0 < (s.base i).H)
    {p : s.purses m} {q : s.notes m}
    (seen : ∀ᶠ i in U.f, (s.base i).Seen (m i) (pos i) (p i))
    (e : ∀ᶠ i in U.f, washYear (s.hosts m i) v (L := (s.base i).lab) (s.row m z i) (pos i) (p i) =
      t.pave (s.hosts m i) (fun j => q ⟨i,j⟩))
    (w : Ordinary.Valid U s.P s.D r (s.lineup m) p) :
    Ordinary.Valid (Cabin.era U m) (s.Pe m) (s.De m) r (s.raw m z) q := by
  refine ⟨?_, h.ep_hits m z v pos seen e w.hits⟩
  intro δ hd
  apply U.eventually_bind.mpr
  filter_upwards [seen,e,h.money,w.fits _ (half_pos hd)] with i hi ei hm w
  exact ((s.base i).ep_len v _ _ hi ei).eventually
    (ge_mem_nhds (w.trans_lt (mul_lt_mul_of_pos_right
      (add_lt_add_right (half_lt_self hd) _) hm)))

end Season.Fair
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
