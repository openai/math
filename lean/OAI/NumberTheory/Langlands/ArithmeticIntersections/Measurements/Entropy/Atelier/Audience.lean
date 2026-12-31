module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Mesa
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Faces
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Audiences

Joint readings. The spectrum needn't be that of a single Window.
For instance a joint spectrum has member views (individual
samples, allowed to vary through scales).
Besides the Spectrum laws themselves we require a
holding criterion with respect to a team of views, and the
digit copying law.

No prime-match requirement here, no nonemptiness requirement
on the set of views (the criterion is an **iff**, though).

Quietness across an audience will require a *common*
short copy distance.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

open Filter
open Real (log exp)
set_option autoImplicit false

variable {lens : Unit} [Observer lens]

open Desk Thin
open scoped RealInnerProductSpace ENNReal Topology

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]

structure Audience (s : Raster V L) where
  team : Set (View V)
  p : Nat.Primes
  holds : Book V.N → Set L → Prop
  test : Spectrum p holds
  criterion {X : Type} (v) (x : L → X) :
    Bits holds v x ↔ ∀ w ∈ team, w.Sees s v (info x)
  copy_mod {X : Type} [Finite X]
      {x : L → X} (hx : Bits holds (0,0) x)
      {a : Apt V.N} {v : Plane} {u : Plane} (hu : u ≠ 0) {r : ℝ} (hr : 0 < r)
      {k : ℕ} {y : X → ℤ}
      (h : ∀ q ∈ slab u r (p*r), ENNReal.ofReal ⟪v,q⟫ ≤
        test.profile a 0 x (Reading.digit k (fun i => y i)) q) :
    Bits holds (a.atTime 0 v) (fun l => (y (x l) : ZMod (p.val^k)))



def solo [SaveAPI] (w : View V) (s : Raster V L) : Audience s where
  team := {w}
  p := w.p
  holds := w.window.holds (w.screen s)
  test := w.spectrum s
  criterion v x := by simpa using (w.sees_iff s v x).symm
  copy_mod h _ _ _ hu _ hr _ _ k := w.window.copy_mod h hu hr (.of_forall k)

namespace Audience

omit [Nonempty L]
variable {s : Raster V L} (G : Audience s)

def Sees (v : Book V.N) (x : Code L) :=
  ∀ w ∈ G.team, w.Sees s v x

abbrev Home := G.Sees (0,0)
def Face (a : Apt V.N) (d : Plane) (x : Code L) :=
  ∀ r : ℝ, 0 ≤ r → G.Sees (a.site (r • d)) x

abbrev On (b : Pole) (x : Code L) (r : ℝ) := G.Sees (V.ap.site (r • b.axis)) x

def Quiet (b : Pole) (x : Code L) :=
  ∀ᶠ r in 𝓝[≥] (0 : ℝ), G.On b x r

variable {X : Type}

lemma sees_iff (v) (x : L → X) : G.Sees v (info x) ↔ Bits G.holds v x :=
  (G.criterion ..).symm
lemma sees_bot (v) : G.Sees v ⊥ := fun _ _ => View.sees_bot ..

lemma quiet_bot (b : Pole) : G.Quiet b ⊥ := .of_forall fun _ => G.sees_bot _

lemma face_iff (a d x) :
    G.Face a d x ↔ ∀ w ∈ G.team, w.Face s a d x :=
  ⟨fun h _ i _ r => h _ r _ i,fun h _ r _ i => h _ i _ r⟩


variable {G} {v : Book V.N} {x y : Code L} {b : Pole} {d : Plane} {a : Apt V.N}

lemma Sees.held {x : L → X} (h : G.Sees v (info x)) : Bits G.holds v x :=
  (G.sees_iff ..).mp h

lemma Sees.range {x : L → X} (h : G.Sees v (info x)) :
    G.Sees v (info (Set.rangeFactorization x)) :=
  fun _ i => (h _ i).range

lemma Sees.mono (h : G.Sees v x) (k : y ≤ x) : G.Sees v y :=
  fun _ i => (h _ i).mono k

lemma Sees.sup (h : G.Sees v x) (k : G.Sees v y) : G.Sees v (x ⊔ y) :=
  fun _ i => (h _ i).sup (k _ i)

lemma Sees.iSup [Finite X] {x : X → Code L} (h : ∀ i, G.Sees v (x i)) :
    G.Sees v (⨆ i, x i) :=
  fun _ i => .iSup fun j => h j _ i

lemma Face.home (h : G.Face a d x) : G.Home x := by
  have := h 0 le_rfl
  simp at this
  exact this
lemma Face.mono (h : G.Face a d x) (k : y ≤ x) : G.Face a d y :=
  fun _ i => (h _ i).mono k
lemma Face.mul (h : G.Face a d x) {r : ℝ} (k : 0 ≤ r) : G.Face a (r • d) x :=
  fun t i => by rw [smul_smul]; exact h _ (mul_nonneg i k)


lemma Face.plus (h : G.Face a d x) {e} (k : G.Face a e x) : G.Face a (d + e) x := by
  rw [face_iff] at *
  exact fun _ i => (h _ i).plus (k _ i)

variable {J : Type}

lemma Quiet.home (h : G.Quiet b x) : G.Home x := by
  have := mem_of_mem_nhdsWithin (show (0:ℝ) ∈ Set.Ici 0 from Set.self_mem_Ici) h
  simp [On] at this
  exact this

lemma Quiet.short (h : G.Quiet b x) : ∃ r : ℝ, 0 < r ∧ G.On b x r :=
  by
    have t : ∀ᶠ r in 𝓝[>] (0:ℝ), G.On b x r := nhdsWithin_mono _ Set.Ioi_subset_Ici_self h
    exact ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and t).exists

lemma Sees.quiet (h : G.Home x) {r} (hr : 0 < r) (k : G.On b x r) : G.Quiet b x := by
  filter_upwards [Icc_mem_nhdsGE hr] with d hd
  exact fun _ i => ((h _ i).zero _).arc (k _ i) (d := d/r)
    ⟨div_nonneg hd.1 hr.le, (div_le_one hr).mpr hd.2⟩
    (by rw [smul_zero, zero_add, smul_smul,div_mul_cancel₀ _ hr.ne'])

lemma Quiet.mono (h : G.Quiet b x) (k : y ≤ x) :
    G.Quiet b y := Eventually.mono h fun _ hh => hh.mono k

lemma Quiet.sup (h : G.Quiet b x) (k : G.Quiet b y) :
    G.Quiet b (x ⊔ y) := (h.and k).mono fun _ hh => hh.1.sup hh.2

lemma Quiet.iSup [Finite J] {x : J → Code L} (h : ∀ j, G.Quiet b (x j)) :
    G.Quiet b (⨆ j, x j) :=
  join_all (G.quiet_bot ..) (fun _ _ => Quiet.sup) h



lemma record_depth [ProfileAPI] {Y : Type} [Finite X] {x : L → X} (hx : G.Home (info x))
    {y : X → Y} {v} (hy : G.Sees (a.atTime 0 v) (info (y ∘ x)))
    (f : Y → AinfC G.p) (k : ℕ) (q) :
    ENNReal.ofReal ⟪v,q⟫ ≤ G.test.profile a 0 x (Reading.digit k (fun j => f (y j))) q := by
  let z := Set.rangeFactorization y
  have hz : G.Sees (a.atTime 0 v) (info (z ∘ x)) := hy.mono (fun _ _ h => Subtype.ext h)
  have hr := Reading.valid_digit k (fun j : Set.range y => f j)
  have h := G.test.profile_site (hx.held.comp z) hz.held hr q
  rw [G.test.profile_comp hx.held _ _ hr,Reading.pull_digit] at h
  exact h

/-- Integer separation. -/
lemma recover {x : L → ℤ} (h : ∀ k : ℕ, Bits G.holds v
    (fun l => (x l : ZMod (G.p.val^k)))) : G.Sees v (info x) := by
  intro w i
  rw [w.sees_iff]
  refine Glass.recover (fun k => ((G.sees_iff ..).mpr (h k) w i).held) ?_

  intro i j e
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (x j-x i).natAbs G.p.prop.one_lt
  by_contra ne
  have b := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (e k))
    (sub_ne_zero.mpr (Ne.symm ne))
  rw [Int.natAbs_natCast] at b
  exact hk.not_ge b

end Audience

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
