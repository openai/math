module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Gleam

/-!
# Exchange geometry, assembled
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- The small parameter relative to both masses. -/
structure Margin (p : Seam K) (e : ℝ) : Prop where
  nn : 0 ≤ p
  pos : 0 < e
  a : 3*e < p.mass
  b : e < p.flip.mass

structure Straw (p : Seam K) (e s : ℝ) where
  n : ℕ
  y : Fin n → Pole K
  x : Fin n → Pole K
  loose : Loose y
  total : ∑ k, mass (y k) = s + e
  grip k : p.Grip (x k) (y k)
  coupon k : Coupon p.mass e (x k)

/-- Second comparison (one z probe). Comparing to a y penalty B. -/
def Spot (p : Seam K) (e m : ℝ) (B : Pole K) : Prop :=
  ∃ i y, p.Grip i y ∧ mass i = m ∧ y ≤ B ∧ mass y = p.flip.mass - e

variable [Fine K] [T2Space K] [HaveEdgeGeometry]
variable {p : Seam K} {e : ℝ} (g : Margin p e)
include g

theorem Margin.spot :
    ∃ B, Minted B ∧ mass B = p.flip.mass ∧ ∃ d > 0, ∀ m : ℝ, 0 ≤ m → m ≤ d →
      Spot p e m B := by
  obtain ⟨b⟩ := bite g.nn (sub_nonneg.mpr g.b.le) (.inr (sub_lt_self _ g.pos))
  obtain ⟨d,hd,all⟩ := nipSmall b.nb b.pos
  obtain ⟨X,mx,w⟩ := Mint.generate (K := K) g.pos.le
  have my := b.mint 1
  have mt : Mint (b.Y 1 + X) := ⟨add_nonneg my.nn mx.nn, my.cont.add mx.cont⟩
  refine ⟨_, ⟨_, mt, rfl⟩, by rw [mass_anchor, map_add, b.width, w, sub_add_cancel],
    d, hd, fun m hm le => ?_⟩
  obtain ⟨_,_,nip,eq,_⟩ := all m hm le 1
  exact ⟨_, _, b.grip nip, (mass_anchor _).trans eq,
    ⟨le_rfl, le_add_of_nonneg_right mx.nn⟩, (mass_anchor _).trans (b.width _)⟩

theorem Margin.straw (s : ℝ) (hs : 0 ≤ s) : Nonempty (Straw p e s) := by
  have lim : e ≤ p.mass := by linarith [g.a,g.pos]
  obtain ⟨b⟩ := bite (Seam.flip_nonneg.mpr g.nn) (sub_nonneg.mpr lim)
    (.inr (by rw [p.flip_flip]; exact sub_lt_self _ g.pos))
  obtain ⟨n,Y,total,apart,ok⟩ := needles b.nb b.pos (add_nonneg hs g.pos.le) 0
  choose z nip using fun k => (ok k).2.2
  refine ⟨⟨n, fun k => Pole.anchor (Y k), fun k => Pole.anchor (b.Y (z k)),
    ⟨fun k => anchor_nn (nip k).1.nn, fun _ _ h => Apart.anchor (apart h)⟩, by
      simpa only [mass_anchor], fun k => by simpa using (b.grip (nip k).1).flip, fun k => ?_⟩⟩
  have w := (mass_anchor _).trans (b.width (z k))
  exact ⟨⟨_, b.mint _, rfl⟩, w.ge, w.trans_le (sub_le_self _ g.pos.le)⟩
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Receipt for one box of y-width s (s+p.flip.mass ambient). -/
def Receipt (R : Rates K) (p : Seam K) (e s : ℝ) (S : Pole K) (F : Profile K) : Prop :=
  ∃ w : Straw p e s, ∑ k, w.y k ≤ S ∧ ∀ k, ∃ y, Rebate R F p.mass e (w.x k) y

structure Sale (R : Rates K) (p : Seam K) (e m : ℝ) (A S : Pole K)
    (F : Profile K) : Prop extends Margin p e where
  nnA : 0 ≤ A
  widthA : mass A = p.mass
  disc : Disc R e m F
  rebate : ∃ y, Rebate R F p.mass e A y
  many : Dazzle p e m F A S

variable (R : Rates K) [R.Valid] [Fine K] [HaveEdgeGeometry]

/-- Uniform comparison tests, for a finite diagram (index by boxes). -/
theorem Margin.market {p : Seam K} {e d : ℝ} {A : Pole K} (g : Margin p e)
    (mint : Minted A) (massA : mass A = p.mass) (hd : 0 < d)
    {ι : Type*} [Fintype ι] {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    ∃ m ≤ d, ∃ S F, Sale R p e m A S F ∧ ∀ i, Receipt R p e (s i) S F := by
  classical
  let w (i) := (g.straw (s i) (hs i)).some
  let S := ∑ i, ∑ k, (w i).y k
  have nn i : 0 ≤ ∑ k, (w i).y k := Finset.sum_nonneg (fun k _ => (w i).loose.nn k)
  let xs := insert A (Finset.univ.biUnion (fun i => Finset.univ.image (w i).x))
  have mem x : x ∈ xs ↔ x = A ∨ ∃ i k, (w i).x k = x := by simp [xs]
  have ok x (hx : x ∈ xs) : Coupon p.mass e x := by
    rcases (mem x).mp hx with rfl|⟨i,k,rfl⟩
    · exact ⟨mint, massA.symm ▸ sub_le_self _ g.pos.le, massA.le⟩
    · exact (w i).coupon k
  obtain ⟨b⟩ := bite g.nn (sub_nonneg.mpr g.b.le) (.inr (sub_lt_self _ g.pos))
  obtain ⟨m,md,F,l,cap,near,all⟩ := rebates R g.pos g.a ok b.nb b.pos hd
  have lt : m < F.mass := by rw [l.width]; nlinarith [mul_pos g.pos l.pos]
  exact ⟨m, md, S, F, ⟨g, mint.nn, massA, l, all _ (Finset.mem_insert_self ..),
    dazzle b l.rate.gentle l.pos.le lt cap near mint.nn
      (Finset.sum_nonneg (fun i _ => nn i))⟩,
    fun i => ⟨w i, Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ _),
      fun k => all _ ((mem _).mpr (.inr ⟨i,k,rfl⟩))⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
