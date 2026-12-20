module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Const
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic

/-!
# Strip tests sandwich paired cones

A strip rectangle: restriction to any full-band prefix,
vertical label tuple from a finite grid, fixed vertical depths,
horizontal depth sum at most budget minus slope times prefix age.
Its **strip** budget disregards the vertical depths.

If the vertical depths cost at most δ throughout, and the grid
is adequate at a lower level, the meet of strip rectangles at t
is between paired cones at levels t+δ and t−δ.

Here we index horizontal depths by horizontal axes; we assume that
all horizontal axes are paired.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones

open Set

variable {Λ L : Type*}

def Grant.strip (B : Box) (p : Pairing Λ) (D : ℕ → ℝ)
    (u : ℝ) (g : ℕ → Λ) (d : ℕ → ℝ) : Grant Λ :=
  ⟨B.band.box u, g, D, fun i => d (p.j i)⟩

variable {B : Box} {p : Pairing Λ} {sh : Shape} {D : ℕ → ℝ}
  {t δ a u : ℝ} {d : ℕ → ℝ} {g : ℕ → Λ}

theorem Grant.strip_valid {Y Z} (pair : p.Valid Y Z)
    (nD : ∀ i ∈ p.s, 0 ≤ D i)
    (hu : u ≤ B.h) (nd : ∀ i ∈ Z, 0 ≤ d i) :
    (strip B p D u g d).Valid B p.s :=
  ⟨Box.band_box_le hu, nD, fun _ hi => nd _ (pair.right _ hi)⟩

namespace Net.Law

variable [Lattice L] [InfSet L] [SupSet L]
  {n : Net Λ L} {rank : L → ℝ} {m : ℝ}
  (h : n.Law B sh rank m p)
include h

theorem cone_const_antitone (a : ℝ) :
    Antitone fun t => n.cone B p (.const p.s t a) :=
  fun _ _ le => h.cone_mono le_rfl (Finset.Subset.refl _) (Finset.Subset.refl _)
    fun _ _ => sub_le_sub_right le _

theorem cone_const_nonpos (a : ℝ) (ht : t ≤ 0) (hne : p.s.Nonempty) :
    n.cone B p (.const p.s t a) = n.hi := by
  refine le_antisymm (h.cone_mem le_rfl (Finset.Subset.refl _)).2 ?_
  refine h.le_cone le_rfl (Finset.Subset.refl _) le_rfl fun r hr hall => ?_
  have c := hall (r.b.lo, 0) ⟨⟨le_rfl, r.b.lo_lt_hi.le⟩, le_rfl, r.b.h_nonneg⟩
  simp only [Grant.cost, Test.s_const, Test.price_const, Price.surplus_const,
    mul_zero, sub_zero] at c
  obtain ⟨i, hi⟩ := hne
  have pos j (hj : j ∈ p.s) := mul_nonneg (Real.exp_pos r.b.lo).le (hr.y j hj)
  have zi : r.z i = 0 := by
    refine le_antisymm ?_ (hr.z i hi)
    exact le_trans (le_add_of_nonneg_left (pos i hi))
      ((Finset.single_le_sum (fun j hj => add_nonneg (pos j hj) (hr.z j hj)) hi).trans
        (c.trans ht))
  refine le_trans ?_ (Net.z_le_rect hi)
  rw [zi, (h.horiz hi).zero]

variable (onto : SurjOn p.j p.s sh.Z)
  (slack : ∀ v ∈ B.cc, Real.exp v * ∑ i ∈ p.s, D i ≤ δ)
include onto slack

theorem cone_le_strip (nD : ∀ i ∈ p.s, 0 ≤ D i) (ha : 0 ≤ a)
    (hu : u ∈ Icc 0 B.h) (nd : ∀ i ∈ sh.Z, 0 ≤ d i)
    (hd : ∑ i ∈ sh.Z, d i ≤ t - a * u) :
    n.cone B p (.const p.s (t+δ) a) ≤ n.rect p p.s (.strip B p D u g d) := by
  refine h.cone_le_rect le_rfl (Finset.Subset.refl _)
    (Grant.strip_valid h.pairing nD hu.2 nd) fun x hx => ?_
  change ∑ i ∈ p.s, (Real.exp x.1 * D i + d (p.j i)) ≤ t + δ - a*x.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_nbij (g := d) p.j h.pairing.right h.pairing.inj onto (fun _ _ => rfl)]
  have hx' : x.2 ≤ u := hx.2.2.trans (max_le le_rfl hu.1)
  linarith only [slack x.1 hx.1, hd, mul_le_mul_of_nonneg_left hx' ha]

theorem strip_le_cone {U : ℕ → Finset Λ} {w : L}
    (pair : n.Paired B sh rank m p) (ha : B.nuHi ≤ a)
    (budget : Net.Budget sh B p (.const p.s (t-δ) a) U D)
    (hw : w ≤ n.hi)
    (strip : ∀ u ∈ Icc 0 B.h, ∀ g : ℕ → Λ, (∀ i ∈ p.s, g i ∈ U i) →
      ∀ d : ℕ → ℝ, (∀ i ∈ sh.Z, 0 ≤ d i) → ∑ i ∈ sh.Z, d i ≤ t - a * u →
        w ≤ n.rect p p.s (.strip B p D u g d)) :
    w ≤ n.cone B p (.const p.s (t-δ) a) := by
  have sub := Finset.Subset.refl p.s
  refine le_trans ?_ (pair.subdivision (Test.valid_const sub ha) budget)
  refine h.le_span sub (fun _ hr => hr.1) hw ?_
  rintro r ⟨hr, hg, hy, hz⟩
  let d := r.z ∘ p.inv
  have di i (hi : i ∈ p.s) : r.z i = d (p.j i) := by
    unfold d
    rw [Function.comp_apply, h.pairing.inv_j hi]
  have nd i (hi : i ∈ sh.Z) : 0 ≤ d i := by
    obtain ⟨j,hj,rfl⟩ := onto hi
    rw [← di j hj]
    exact hr.z j hj
  have v : r.b.lo ∈ r.b.cc := ⟨le_rfl, r.b.lo_lt_hi.le⟩
  have c := hz (r.b.lo,r.b.h) ⟨v,r.b.h_nonneg,le_rfl⟩
  simp only [Test.s_const, Test.price_const, Price.surplus_const] at c
  have hd : ∑ i ∈ sh.Z, d i ≤ t - a * r.b.h := by
    rw [← Finset.sum_nbij p.j h.pairing.right h.pairing.inj onto di]
    linarith only [c, slack _ (Band.cc_mono hr.sub.1 v)]
  refine (strip _ ⟨r.b.h_nonneg,hr.sub.2⟩ r.g hg d nd hd).trans ?_
  exact h.rect_mono sub (Box.band_box_le hr.sub.2)
    ⟨hr.sub.1,le_max_left ..⟩ sub
    (fun _ _ => rfl) (fun _ hi => (hy _ hi).le) (fun _ hi => (di _ hi).le)

end Net.Law
end OAI.NumberTheory.BSD.RADCOM.Cones
