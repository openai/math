module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Zone.Supports

/-!
# Slot validity for plate seam
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Zone

open scoped NNReal
open Pad ED
variable {P D R V : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable [AddCommMonoid D] [Module ℝ≥0 D] [AddCommGroup V]
variable [CommRing R] [Algebra K0 R] [Division] [TorsionData]

variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R] [B.Resonates E] [B.FiniteLength E]
variable {c : Catalog D P} {μ : Mix D V} {h : V → ℝ} {m : ℕ → V → Mark R} {g : Turn V}
variable {I : Band} {s p : Cost P}

variable (k : Zone A w B E c μ h m g I s p)
include k

open Aspect

variable {d : D} {ρ : Rate}

/-- Mixed test on the two-axis plate, with the passive axis absorbed
into the spectator factor. -/
theorem mixed (hr : Ready c μ h d g.u g.v ρ)
    {a : Fin 3 → P} (hz : 0 ≤ k.box.z a) (neg : Bool) (L : ℝ)
    (hm : μ d g.u g.v neg (k.box.x a + 4*h g.u) (k.box.y a + 4*h g.v) L) :
    ∃ r, Edges.Box.Has r (k.box.mixedLength (k.socket hr) neg a) ∧
      r ≤ L * (k.box.rate * k.box.z a) := by
  let q := p + seat g.placed a
  have v := k.solid.toValid
  obtain ⟨t,b,ht,e⟩ := v.seat_row g.activePair q
  have ax : k.box.x a = A.width (b false) := by
    rw [← v.side_eq ht b, ← e]
    exact (v.side_eq k.origin a 0).symm
  have ay : k.box.y a = A.width (b true) := by
    rw [← v.side_eq ht b, ← e]
    exact (v.side_eq k.origin a 1).symm
  have az : (ribbon A w I s).side g.z q = k.box.z a := v.side_eq k.origin a 2
  have ar : (ribbon A w I s).rest (row g.activePair) t = k.box.rate * k.box.z a := by
    rw [← v.add (on_seat g.activePair b), ← e, v.rest_pair k.active, k.rest, az,
        max_eq_left hz]

  let b' : Bool → P := b + Pi.single false ((4*h g.u) • A.H)
    + Pi.single true ((4*h g.v) • A.H)
  have tx : b' false = b false + (4*h g.u) • A.H := by simp [b']
  have ty : b' true = b true + (4*h g.v) • A.H := by simp [b']
  have hm' : μ d g.u g.v neg (c.width (b' false)) (c.width (b' true)) L := by
    simpa only [k.width,tx,ty,map_add,map_smul,A.width_H,smul_eq_mul,mul_one,ax,ay] using hm
  have pl := k.panels g.activePair k.pos k.active.pair (d := t)
    (fun j => ht _ (seat_mem_row _ j))
  obtain ⟨r,hr0,eq,le⟩ := pl.upper hr.good (p := b) tx ty hm'
  have e' : t + seat g.activePair b' =
      p + seat g.placed (a + k.box.cost 0 4 + k.box.cost 1 4) := by
    unfold b'
    simp only [map_add, ← add_assoc, seat_single, ← e, Edges.Box.cost]
    rfl
  rw [c.z_seat, e', ← e] at eq
  rw [← ar]
  exact ⟨r,⟨hr0,eq⟩,le⟩

theorem expand {a : Fin 3 → P} {x y : ℝ} (hx : k.box.x a ≤ x) (hy : k.box.y a ≤ y) :
    ∃ b, a ≤ b ∧ b 2 = a 2 ∧ k.box.x b = x ∧ k.box.y b = y := by
  have step (e : P) (r : ℝ) (hle : A.width e ≤ r) :
      ∃ f, e ≤ f ∧ A.width f = r :=
    ⟨e + (r - A.width e) • A.H,
      le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr hle) k.nonneg),
      by rw [map_add,map_smul,A.width_H,smul_eq_mul,mul_one,add_sub_cancel]⟩
  obtain ⟨l,al,wl⟩ := step (a 0) _ hx
  obtain ⟨r,ar,wr⟩ := step (a 1) _ hy
  refine ⟨![l,r,a 2],fun i => ?_,rfl,wl,wr⟩
  fin_cases i
  · exact al
  · exact ar
  · exact le_rfl

theorem socket_valid (hr : Ready c μ h d g.u g.v ρ) :
    k.box.SlotValid (k.socket hr) where
  supports := k.supports_socket hr
  thresholdX_nn := hr.threshold
  thresholdY_nn := hr.threshold
  both := hr.both
  pull a b le := by
    have e := k.pull k.pos k.active hr.good (sub_nonneg.mpr le)
      (p := p + seat g.placed a)
    rw [map_sub,add_assoc,add_sub_cancel] at e
    exact Submodule.toAddSubgroup_injective e.symm
  volume a hw := by
    rw [← k.loss a hr hw]
    exact ⟨E.loss_nonneg .., (ENNReal.ofReal_toReal ((k.solid.ok _).h_finite _)).symm⟩
  upper neg a hw t := by
    obtain ⟨x,y,hx,hy,L,hm,le⟩ := hr.reach neg (max t (max (k.box.x a) (k.box.y a)))
    simp only [max_lt_iff] at hx hy
    obtain ⟨b,hab,bz,rfl,rfl⟩ := k.expand hx.2.1.le hy.2.2.le
    refine ⟨b,hab,bz,hx.1,hy.1,?_⟩
    have hz : 0 ≤ k.box.z b := by rw [Edges.Box.z,bz]; exact hw.2.2.le
    obtain ⟨r,rh,bl⟩ := k.mixed hr hz neg L hm
    refine ⟨r,rh,bl.trans ?_⟩
    refine (mul_le_mul_of_nonneg_right le (mul_nonneg k.rate_nn hz)).trans ?_
    change (k.box.fee (k.socket hr) b + 2*(k.socket hr).q neg) * _ ≤ _
    rw [Edges.Box.slotVolume]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Zone
