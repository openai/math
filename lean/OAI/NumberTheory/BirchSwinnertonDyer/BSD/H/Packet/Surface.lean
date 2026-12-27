module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Sector.Sector

@[expose] public section
noncomputable section

/-!
Interface to the packet arithmetic. A surface is a book of feasible
entropy/height quotes. Here are the basic capacities and cutting laws.
This interface will isolate the numerical iteration and angular geometry
from the field-dependent part of the construction.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

def Stamp.Sub (s t : Stamp) : Prop :=
  s.band.sub t.band ∧ s.m ≤ t.m

namespace Request

/-- Conditions enabling the sharp sector cap at this side. -/
def Regular (r : Request) : Prop :=
  0 < r.side ∧ ∃ p : ℕ, p.Prime ∧
    p ^ r.stamp.m ∣ r.side ∧ r.stamp.band.b ≤ p * r.stamp.band.a

def cut (r : Request) (v : Base) : Request := { r with sector := r.sector.cut v }

def resize (r : Request) (N : ℕ) : Request := { r with side := N }

end Request

/-- Basics that do not presuppose any special basis geometry. -/
structure Surface where
  d : ℝ
  feasible : Request → Quote → Prop
  one_le_d : 1 ≤ d
  zero (r : Request) (h : 0 < r.side) : feasible r ⟨0,0⟩
  E_nonneg {r q} (h : feasible r q) : 0 ≤ q.E
  E_le {r q} (h : feasible r q) (hn : 0 < r.side) :
    q.E ≤ r.sector.share * (d * r.width)
  X_nonneg {r q} (h : feasible r q) : 0 ≤ r.X d q
  D_nonneg {r q} (h : feasible r q) (hr : r.Regular) : 0 ≤ r.D d q
  restamp {r q} (h : feasible r q) {s : Stamp} (hs : s.Sub r.stamp) :
    feasible {r with stamp := s} q
  enlarge {r q} (h : feasible r q) {N} (hN : r.side ≤ N) : feasible (r.resize N) q
  restrict_wide {r q} (h : feasible r q) {s : Sector} (he : s.axis = r.sector.axis)
    (hdirs : ∀ v ∈ s.dirs, v ≠ 0 → v ∈ r.sector.dirs) :
    feasible {r with sector := s} q
  cut {r q} (h : feasible r q) (v) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₁ q₂, feasible (r.cut v) q₁ ∧ feasible (r.cut (-v)) q₂ ∧
      q₁.E + q₂.E = q.E ∧ q₁.h + q₂.h ≤ q.h + ε
  merge_cut {r v q₁ q₂} (hv : v ≠ 0)
    (h₁ : feasible (Request.cut r v) q₁) (h₂ : feasible (r.cut (-v)) q₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q, feasible (r.resize (2*r.side)) q ∧
      q.E = q₁.E + q₂.E ∧ q.h ≤ q₁.h + q₂.h + ε
  descend {r q} (h : feasible r q) {b n : ℕ} (hb : 2 ≤ b)
    (hr : 0 < r.side) (hn : r.side ≤ (b-1)*n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p, feasible (r.resize n) p ∧
      (r.resize n).X d p ≤ r.X d q + ε ∧
      q.E ≤ p.E + r.sector.share * (d * Real.log b) + ε
  merge_band {S n m I J p q}
    (hp : feasible ⟨S,⟨I,m⟩,n⟩ p) (hq : feasible ⟨S,⟨J,m⟩,n⟩ q)
    {V U : Band} (hI : V.sub I) (hJ : V.sub J) (ha : I.a ≤ U.a) (hb : U.b ≤ J.b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p' q', feasible ⟨S,⟨V,m⟩,2*n⟩ p' ∧ feasible ⟨S,⟨U,m⟩,n⟩ q' ∧
      p'.E + q'.E = p.E + q.E ∧ p'.h + q'.h ≤ p.h + q.h + ε
  turn {S n m I q} (hq : feasible ⟨S,⟨I,m⟩,n⟩ q)
    {T : Sector} (ht : T.dirs ⊆ S.dirs) {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (h₁ : l • T.axis.val - S.axis.val ∈ S.dirs)
    (h₂ : S.axis.val - u • T.axis.val ∈ S.dirs)
    {J : Band} (ha : I.a ≤ l * J.a) (hb : u * J.b ≤ I.b) :
    ∃ p, feasible ⟨T,⟨J,m⟩,n⟩ p ∧ q.E ≤ u * p.E ∧ p.h ≤ q.h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
