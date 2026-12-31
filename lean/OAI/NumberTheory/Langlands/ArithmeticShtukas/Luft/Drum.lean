module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Stalk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Chart
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Finance

/-!
# Two-scale preparation

Given a D bench with an assembly of active arrows on component wires,
issue raw kite materials that fuel both levels simultaneously.

`Bundle`: data (spine auxiliaries; ink for both sides at each
component). For a choice of trim maps into the gear, this runs the
pattern both on D (`layer`) and on each component (`model`).

`prepare`: quality assurances on these materials. The D layer is
good if the recipe was charted and the region banked. All the
components have their kite models genuine when scale units agree.

The gear and trim maps (arbitrary split projections) can be specified
after the fact. In particular one bundle can serve many different
specialisations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

open LatticeModifications Supply PIT Insert Kite Kite.Draw
open Filter Topology
open scoped Ac

structure Drum (D A : Bench) (I : Type) where
  part : D.N → I → A.N
  arrow {X Y} (f : ∀ i, A.Arr (part X i) (part Y i)) : D.Arr X Y
  slot {X} (c : ∀ i, Coin A (part X i)) : Coin D X

variable {D A : Bench} {I : Type}

structure Drum.Full (d : Drum D A I) (U : UFrame I) : Prop where
  rank (X) : Tendsto (fun i => A.rank (d.part X i)) U.f (𝓝 (D.rank X))
  create {f : I → ℝ} {x : ℝ} : Tendsto f U.f (𝓝 x) → (∀ i, 0 ≤ f i) →
    ∃ X, D.rank X = x ∧ ∀ i, A.rank (d.part X i) = f i
  funds {J : Type} [Fintype J] (X : J → D.N) {r} : D.S.Bank r →
    ∃ c : ∀ i j, Coin A (d.part (X j) i),
      (∀ i, Fund (c i)) ∧ Fund (fun j => d.slot fun i => c i j) ∧
      (∀ j, D.s.Supports r (d.slot fun i => c i j))
  spray {X Z : D.N} {n : ℕ} {r} : D.S.Bank r →
    (∀ i, n * A.rank (d.part X i) ≤ A.rank (d.part Z i)) →
    ∃ p : ∀ i, Fin n → A.Arr (d.part Z i) (d.part X i),
      (∀ i, Scattered (p i)) ∧ Scattered (fun l => d.arrow fun i => p i l) ∧
      (∀ l, D.s.Supports r (d.arrow fun i => p i l))

variable (d : Drum D A I)
variable {T : Grade → D.N} {R : Graded D.N Grade}

structure Trim (T : Grade → D.N) (R : Graded D.N Grade) where
  send (g) : Mor (T g) (R.v g)
  split (g) : ∃ q, q ≫ₐ send g = aid _

variable {b : Bank} {m n : Marker} {s : Scale}
    {k : Fin b.n → ℕ} {X Y : D.N} {Z : Fin b.n → D.N}

variable (D) (T b m k X Z) in
abbrev Vial :=
  Ink D k (T (deg (tip b m))) (fun j => T (deg (tab b m j))) X Z

def pour (u : Vial D T b m k X Z) (t : Trim T R) : Pattern D R b m k X Z :=
  u.trim (t.send _) (fun _ => t.send _)

theorem pour_sound {u : Vial D T b m k X Z} {r}
    (h : u.Rich r) (t : Trim T R) : (pour u t).Sound r :=
  h.sound (t.split _) (fun _ => t.split _)

namespace Drum

variable (T b m n s k X Y Z)

abbrev Vials := ∀ i, Vial A (fun g => d.part (T g) i) b m k
  (d.part X i) (fun j => d.part (Z j) i)

variable {T b m k X Z} in
def mix (u : d.Vials T b m k X Z) : Vial D T b m k X Z where
  point j := d.slot fun i => (u i).point j
  dabs jl := d.slot fun i => (u i).dabs jl
  payout jl := d.arrow fun i => (u i).payout jl

structure Bundle where
  aux : Fin b.n → D.N
  left : d.Vials T b m (b.copies s m) X aux
  right : d.Vials T b n (b.copies s n) Y aux

instance : Nonempty (d.Bundle T b m n s X Y) :=
  ⟨⟨fun _ => X,Classical.ofNonempty,Classical.ofNonempty⟩⟩

variable {d T b m n s k X Y Z}

namespace Bundle

variable (u : d.Bundle T b m n s X Y)

@[instance_reducible]
def layer (t : Trim T R) : Layer D R b m n s X Y :=
  (pour (d.mix u.left) t).layer (pour (d.mix u.right) t)

@[instance_reducible]
def model (i) {R : Graded A.N Grade} (t : Trim (fun g => d.part (T g) i) R) :
    Model A R (rubber m (d.part X i)) (rubber n (d.part Y i)) :=
  (pour (u.left i) t).model (pour (u.right i) t)

structure Ready (K : Kit) (r : D.S.Region) : Prop where
  home {R : _} (t : Trim T R) : (u.layer t).Good (annual D R) () r
  away (i) {R : _} (t : Trim (fun g => d.part (T g) i) R)
    (v : Scale) : Sync K s v → Genuine b m n v (u.model i t) ⊤

end Bundle

variable {U : UFrame I} {r : D.S.Region}

private theorem fill (h : d.Full U) (hr : D.S.Bank r)
    (rank : ∀ j i, k j * A.rank (d.part X i) ≤ A.rank (d.part (Z j) i)) :
    ∃ u : d.Vials T b m k X Z, (d.mix u).Rich r ∧ ∀ i, (u i).Rich ⊤ := by
  choose p p1 p2 p3 using fun j => h.spray hr (rank j)
  obtain ⟨c,c1,c2,c3⟩ := h.funds (fun _ : One => T (deg (tip b m))) hr
  obtain ⟨a,a1,a2,a3⟩ := h.funds (fun jl : Bill k => T (deg (tab b m jl.1))) hr
  exact ⟨(fun i => ⟨c i,a i,fun jl => p jl.1 i jl.2⟩),
    ⟨c3,a3,fun _ => p3 _ _,c2,a2,p2⟩,
    fun i => ⟨fun _ => A.s.supports_top _,fun _ => A.s.supports_top _,
      fun _ => A.s.supports_top _,c1 i,a1 i,fun j => p1 j i⟩⟩

private theorem stocks (h : d.Full U) (hr : D.S.Bank r)
    {K} (p : Chart b m K) (q : Chart b n K) :
    ∃ u : d.Bundle T b m n s X Y, u.Ready K r := by
  choose Z rank sub using fun j => h.create
    (tendsto_scale b m n s (h.rank X) (h.rank Y) j)
    (fun i => scale_nonneg _ _ _ _ (A.rank_nonneg _) _)
  obtain ⟨l,l1,l2⟩ := fill (T := T) (m := m) h hr
    (fun j i => (scale_left b m n s (A.rank_nonneg (d.part X i)) j).trans_eq (sub j i).symm)
  obtain ⟨e,e1,e2⟩ := fill (T := T) (m := n) h hr
    (fun j i => (scale_right b m n s (A.rank_nonneg (d.part Y i)) j).trans_eq (sub j i).symm)
  refine ⟨⟨Z,l,e⟩, ?_, ?_⟩
  · intro R t
    exact (pour_sound l1 t).good (pour_sound e1 t) p.slots q.slots rank
  · intro i R t v sync
    exact (pour_sound (l2 i) t).genuine (pour_sound (e2 i) t) p.slots q.slots
      (fun j => by rw [← p.rank sync q]; exact sub j i) (p.copies sync) (q.copies sync)

variable (d T b m n s X Y) in
def pack (K : Kit) (r : D.S.Region) : d.Bundle T b m n s X Y :=
  Classical.epsilon fun u => u.Ready K r

theorem prepare (h : d.Full U) (hr : D.S.Bank r)
    {K} (p : Chart b m K) (q : Chart b n K) :
    (d.pack T b m n s X Y K r).Ready K r :=
  Classical.epsilon_spec (stocks h hr p q)

end Drum
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft
