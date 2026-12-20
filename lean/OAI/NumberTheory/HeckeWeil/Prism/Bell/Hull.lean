module

public import OAI.NumberTheory.HeckeWeil.Prism.Root
import OAI.NumberTheory.HeckeWeil.Prism.PL.Match

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Bell

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [SaleAPI]
variable {P : Price Site T}
variable {A : Type} [CommRing A] [Algebra K A]

lemma Moves.between {f : ℝ → Feat A} (h : Moves f) {w : Bell P A}
    (h0 : bell P (f 0) ≤ w) (h1 : bell P (f 1) ≤ w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    bell P (f t) ≤ w := by
  apply le_def.mpr; intro L
  have m : Moves (fun u => L.onF (f u)) := (Moves.const L).both h _
  have k := m.chord P 0 1 ht
  rw [mul_zero, zero_add, mul_one] at k
  refine k.trans ?_
  have ha : 0 ≤ ((1 - t : ℝ) : EReal) := EReal.coe_nonneg.mpr (sub_nonneg.mpr ht.2)
  have hb : 0 ≤ (t : EReal) := EReal.coe_nonneg.mpr ht.1
  refine (add_le_add (mul_le_mul_of_nonneg_left (le_def.mp h0 L) ha)
    (mul_le_mul_of_nonneg_left (le_def.mp h1 L) hb)).trans ?_
  rw [← EReal.right_distrib_of_nonneg ha hb, ← EReal.coe_add, sub_add_cancel,
    EReal.coe_one, one_mul]

namespace Bell

lemma Has.convex {w : Bell P A} {x} {a b}
    (ha : w.Has x a) (hb : w.Has x b)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    w.Has x (s • a + t • b) := by
  obtain rfl : s = 1 - t := by linarith
  cases w; rename_i F
  apply Has.of_tap
  rw [Prism.tap, ← bell_mul]
  refine ((Moves.const F).mul (Moves.tapping x (Rides.segment a b))).between
    ?_ ?_ ⟨ht, sub_nonneg.mp hs⟩
  · simpa [bell_mul, Prism.tap] using ha.tap
  · simpa [bell_mul, Prism.tap] using hb.tap

local notation "PairS" => Pair Site

/-- Has taps below this convex profile. -/
def Tapped (w : Bell P A) (x : A) (f : PL Site) :=
  f.Cvx ∧ ∀ a : PairS, a.pl ≤ f → w.Has x a

variable {w : Bell P A} {x y : A} {f g : PL Site} {ι : Type*}

lemma has_hull {s : Finset PairS} (h : ∀ a ∈ s, w.Has x a)
    {a : PairS} (ha : a ∈ convexHull ℝ (s : Set PairS)) : w.Has x a :=
  convexHull_min (t := {b | w.Has x b}) (fun _ hb => h _ hb)
    (fun _ ha _ hb _ _ => Has.convex ha hb) ha

/-- A finite set of taps gives all taps under the corresponding profile.
Uses the downward convex hull characterization. -/
lemma tapped_sup'_pl {s : Finset PairS} (hs : s.Nonempty) (h : ∀ a ∈ s, w.Has x a) :
    w.Tapped x (s.sup' hs Pair.pl) := by
  refine ⟨⟨s, hs, rfl⟩, fun a ha => ?_⟩
  obtain ⟨b, hb, e, le⟩ := Pair.dominated_of_le hs ha
  exact (has_hull h hb).lower e.symm le

lemma Has.tapped {a : PairS} (hx : w.Has x a) : w.Tapped x a.pl := by
  simpa using tapped_sup'_pl (w := w) (x := x) (Finset.singleton_nonempty a) (by simpa)

lemma Tapped.sup (hf : w.Tapped x f) (hg : w.Tapped x g) :
    w.Tapped x (f ⊔ g) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf.1
  obtain ⟨u, hu, rfl⟩ := hg.1
  rw [← Finset.sup'_union hs hu]
  refine tapped_sup'_pl _ fun a ha => ?_
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hf.2 a (Finset.le_sup' _ ha)
  · exact hg.2 a (Finset.le_sup' _ ha)

lemma Tapped.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL Site}
    (h : ∀ i ∈ s, w.Tapped x (f i)) : w.Tapped x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h

lemma Tapped.finSup [Finite ι] [Nonempty ι] {f : ι → PL Site}
    (h : ∀ i, w.Tapped x (f i)) : w.Tapped x (finSup f) :=
  finSup_induction (fun _ _ => Tapped.sup) h

/-- Products of tapped reads, via finitely many matches. -/
lemma Tapped.mul (hx : w.Tapped x f) (hy : w.Tapped y g)
    {p : PL Site} (hp : ∀ a b, p (a + b) ≤ f a + g b) :
    ∃ h, w.Tapped (x * y) h ∧ p ≤ h := by
  obtain ⟨s, hs, rfl⟩ := hx.1
  obtain ⟨t, ht, rfl⟩ := hy.1
  obtain ⟨u, hu, hu₁, hu₂⟩ := Pair.matches_cover hs ht hp
  let k (i : PairS × PairS) := (Pair.mk i.1.site (i.1.b + i.2.b)).pl
  refine ⟨u.sup' hu k, Tapped.sup' hu (fun i hi => ?_), fun a => ?_⟩
  · obtain ⟨h₁, h₂, e⟩ := hu₁ i hi
    have l := has_hull (fun _ hb => hx.2 _ (Finset.le_sup' _ hb)) h₁
    have r := has_hull (fun _ hb => hy.2 _ (Finset.le_sup' _ hb)) h₂
    exact (l.mul r e).tapped
  · obtain ⟨i, hi, le⟩ := hu₂ a
    refine le.trans (le_trans ?_ (Finset.le_sup' k hi a))
    exact (add_assoc ..).le

end Bell

end OAI.NumberTheory.HeckeWeil.Prism
