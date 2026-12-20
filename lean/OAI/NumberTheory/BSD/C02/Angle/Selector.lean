module
public import OAI.NumberTheory.BSD.C02.Angle.Guide
public import OAI.NumberTheory.BSD.C02.Packet.Library

/-!
# Selecting packets for the comparison

Assume nonnegative copy deficit under clearance at one measured place.
Use simultaneous production, budgeting, and the panel selector. The
output is a frame and one packet per occurrence. The budget includes
the copy deficits.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Angle

open Mill Packet Filter

variable {K : NF} {c : Constants} {cold : Quote K} {fin : K.Pl → Quote K}
variable {free : Freedoms K} {L : Slot}

@[expose] public section

/-- Data used at a single occurrence. -/
structure Bundle (L : Slot) (r : Request K) where
  slice : Slice r.band
  t : ℝ
  x : Batch L r

namespace Bundle
variable {r : Request K} (b : Bundle L r)

def expense (W : ℝ) : ℝ :=
  b.x.weight + W * b.t * (quoteCap r b.slice - b.x.rate)

structure Ready (free : Freedoms K) (Cap : Slip K → Prop) : Prop where
  nonneg : 0 ≤ b.t
  tagged : b.x.Tagged free b.slice.B
  cap : Cap b.x.toSlip

end Bundle

def RateBound (free : Freedoms K) (Cap : Slip K → Prop) : Prop :=
  ∀ {L : Slot} {r : Request K} (b : Bundle L r), b.Ready free Cap →
    ∀ v : K.Pl, Cleared r v → b.x.rate ≤ quoteCap r b.slice

end

private def Fulfilled (c : Constants) (free : Freedoms K) (Cap : Slip K → Prop)
    (j : Job K) (L : Slot) : Prop :=
  ∃ x : j.I → Batch L j.req, j.Meets c free Cap x

private lemma laneFilter (lib : Library c cold fin free) :
    ∃ F : Filter Slot, F.NeBot ∧ ∀ j, ∀ᶠ L in F, Fulfilled c free lib.Cap j L := by
  classical
  have : ∀ S : Finset (Job K), ∃ L, ∀ j ∈ S, Fulfilled c free lib.Cap j L := by
    intro S
    let e := (Fintype.equivFin S).symm
    obtain ⟨L,h⟩ := lib.produce (fun i => (e i).val)
    refine ⟨L, fun j hj => ?_⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
    rw [← show (e i).val = j by rw [hi]]
    exact h i
  choose lane meets using this
  refine ⟨atTop.map lane, inferInstance, fun j => eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop ({j} : Finset (Job K))] with S h
  exact meets S j (h (Finset.mem_singleton_self _))

variable {Cap : Slip K → Prop} {W : ℝ} {n : ℕ+} {s : Scale}

namespace Guide

variable {P : Stamp K s} (G : Guide P n)

private def bundle (B : Sector) (x : Batch L G.req) : Bundle L G.req :=
  ⟨G.slice B, G.t, x⟩

private def offer (free : Freedoms K) (Cap : Slip K → Prop) (W : ℝ)
    (L : Slot) (u q : ℝ) : Prop :=
  ∃ x : Batch L G.req, (G.bundle (G.sector u) x).Ready free Cap ∧
    q = P.baseCount n * (G.bundle (G.sector u) x).expense W

private lemma on_track (bound : RateBound free Cap) (hw : 0 ≤ W)
    {v : K.Pl} (dvd : Cleared G.req v)
    {F : Filter Slot} (supply : ∀ j, ∀ᶠ L in F, Fulfilled c free Cap j L)
    {l bill : ℝ} (budget : G.step * l^2 * G.budget c W ≤ bill) :
    (rails n).OnTrack F (G.offer free Cap W) (l^2) (P.baseCount n * bill) G.p := by
  have step : 0 ≤ G.step := ((rails n).step_pos G.p.pos).le
  intro z
  obtain ⟨sector,formula,part⟩ := track_partition G.p z G.e G.θ step
  let j : Job K :=
    { req := G.req
      I := Fin G.p ⊕ Bool
      sector := sector
      partition := part
      g := G.g
      precision := G.precision }
  filter_upwards [supply j] with L data
  obtain ⟨x,h⟩ := data
  let b (i : Fin G.p ⊕ Bool) := G.bundle (sector i) (x i)
  have ready i : (b i).Ready free Cap := ⟨G.nonneg, h.tagged i, h.cap i⟩
  have nonneg i : 0 ≤ (b i).expense W :=
    add_nonneg (b i).x.weight_nonneg
      (mul_nonneg (mul_nonneg hw G.nonneg)
        (sub_nonneg.mpr (bound _ (ready i) _ dvd)))
  have caps : ∑ i, quoteCap G.req (b i).slice = gross G.req G.inner G.save := by
    change ∑ i, (sector i).mass * gross G.req G.inner G.save = _
    rw [← Finset.sum_mul, part.mass, one_mul]
  have total : ∑ i, (b i).expense W ≤ G.budget c W := by
    unfold Bundle.expense
    simp only [show ∀ i, (b i).t = G.t by exact fun i => rfl]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, caps]
    have y := h.yield
    rw [show Fintype.card j.I = G.p + 2 by simp [j]] at y
    exact add_le_add h.weight
      (mul_le_mul_of_nonneg_left (sub_le_sub_left y _) (mul_nonneg hw G.nonneg))
  refine ⟨fun i => P.baseCount n * (b (.inl i)).expense W, fun i =>
    ⟨mul_nonneg P.baseCount_nonneg (nonneg _), x (.inl i), ?_⟩, ?_⟩
  · rw [show G.sector _ = sector (.inl i) from (formula i).symm]
    exact ⟨ready (.inl i), rfl⟩
  rw [Fintype.sum_sum_type] at total
  have bd := (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => nonneg (.inr i))).trans total
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ = P.baseCount n * (G.step*l^2 * ∑ i, (b (.inl i)).expense W) := by
      unfold Guide.step; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left bd (mul_nonneg step (sq_nonneg _))).trans budget)
      P.baseCount_nonneg

end Guide

variable {ι : Type} [Fintype ι]

/-- Choose a frame and packets for all the middle boxes. -/
public theorem select (lib : Library c cold fin free) (bound : RateBound free lib.Cap)
    (P : ι → Stamp K s) (bill : ι → ℝ) {J w lam : ℝ} (hw : 0 ≤ W)
    (h : ∀ i, Prepared (P i) n c W J w lam (bill i))
    (v : K.Pl) (dvd : ∀ i (s : Sleeve (P i) n), Cleared s.req v) :
    ∃ (R : Turn) (L : Slot)
      (s : (i : ι) → (P i).Occ grid n → Sleeve (P i) n)
      (b : (i : ι) → (k : (P i).Occ grid n) → Bundle L (s i k).req),
      (∀ i k, (b i k).Ready free lib.Cap ∧
        ((P i).midbox k R J w lam).Served (b i k).slice (b i k).t) ∧
      ∑ i, ∑ k, (b i k).expense W ≤ ∑ i, allot (P i) n (bill i) := by
  obtain ⟨F,inst,supply⟩ := laneFilter lib
  choose G serves bd using fun i => (h i).2
  obtain ⟨L,u,-,f,snap,q,got,price⟩ :=
    ((rails n).select F (fun i j => (G i j).offer free lib.Cap W)
      (fun i => (P i).baseCount n * bill i)
      (fun i => mul_nonneg (P i).baseCount_nonneg (h i).1)
      (fun i j => ⟨_, (G i j).on_track bound hw (dvd i _) supply (bd i j)⟩)).exists
  choose x ready eq using fun i k => (got i k).2
  let b i k := (G i (f k)).bundle ((G i (f k)).sector u) (x i k)
  refine ⟨turn u, L,
    fun i k => (G i (f k.1.2.1)).toSleeve,
    fun i k => b i k.1.2.1,
    fun i k => ⟨ready i _, ?_⟩, ?_⟩
  · exact serves i (f k.1.2.1) k u ⟨by positivity, (snap _).1, (snap _).2⟩
  · apply le_of_eq_of_le _ price
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eq]
    exact (P i).sum_occ (fun k => (b i k).expense W)

end OAI.NumberTheory.BSD.C02.Angle
