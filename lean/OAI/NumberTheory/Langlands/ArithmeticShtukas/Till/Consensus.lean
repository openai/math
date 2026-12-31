module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Read
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Serial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Blurring
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Bell
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Asymptotic pin consensus

For our comparison at slots the pin system includes *all*
permutations as indices; instead of predetermining distinguished
colors for the stage, we're going to postprocess readings by averaging
as for the MS color pins (`law:pins` sum). Here we formalize
consensus of those readings, without needing any sum of functors.
We ask for a uniquely determined extension to be read on the color
category per permutation, compatible across any proxy square. For
those readings we ask for blurring (asymptotic equality after
pin-averaging). This is our analogue of pinEq; colors may vary with
the finite-group index right up to the limit.

Any bounded charge pulled through a pin is covered if its proxy
charge is covered. Finally, consensus implies the gap-detection
criterion used for our nonvanishing application.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

open _root_.CategoryTheory UpperHalfPlane DG Stitch Glyph Laureate Detect Orbit
open Galley LatticeModifications.Supply

private lemma faithful {C D : TriCat.{0}} {P : Price C} {Q : Price D}
    {F : D ⥤ C} (h : Bill.Reflects Q P F)
    {f g} (a : Bill.Sensor P f) (b : Bill.Sensor P g)
    (e : ∀ X, f (F.obj X) = g (F.obj X)) :
    f = g := by
  obtain ⟨fa, p, hp⟩ := a
  obtain ⟨gb, q, hq⟩ := b
  have s : Bill.Sensor P (f-g) := by
    refine ⟨?_, p+q, fun X => ?_⟩
    · intro _ _ _ t
      simp only [Pi.sub_apply]
      rw [fa t, gb t]
      ring
    · rw [add_mul]
      exact (abs_sub ..).trans (add_le_add (hp X) (hq X))
  funext X
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨_, _, u, v⟩ := P.bounded X
  obtain ⟨Y, _, _, d⟩ := h _ s ⟨fun _ t => P.high_mono u t.le, v⟩ pos
  simpa only [Pi.sub_apply, e, sub_self, zero_sub, abs_neg, zero_add] using d

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L}

def Known (c : Cup r) (σ : Bill.Index) (v : r.o.D.Obj → ℝ) (f : c.C.Obj → ℝ) : Prop :=
  Bill.Sensor (c.priceC (hue F I)) f ∧
    ∀ X Y, ((c.u σ).ob X ≅ c.d.ob Y) → f X = v Y

def Consensus {G W : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : Cup r) (t : Climate G W) (k : Set W) (v : W →ₗ[ℝ] (r.o.D.Obj → ℝ)) : Prop :=
  (∀ σ a, ∃! f, Known c σ (v a) f) ∧
  ∀ a, t.Booked a k →
    ∀ f, (∀ σ, Known c σ (v a) (f σ)) →
      Blurs (c.priceC (hue F I)).mass f

theorem known_of_upgrade {c : Cup r} (h : c.Clear) (σ : Bill.Index)
    {f : c.P.Obj → ℝ} (s : Bill.Sensor (c.priceP (hue F I)) f) :
    Known c σ (f ∘ c.d.ob) (f ∘ (c.u σ).ob) := by
  obtain ⟨hf, k, b⟩ := s
  refine ⟨⟨?_, k, fun X => ?_⟩, fun _ _ i => hf.iso i⟩
  · intro _ _ _ t
    exact hf (t.map (h.pin (hue F I) σ).exact)
  · rw [← (h.pin _ σ).mass]
    exact b _

variable {G W : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {c : Cup r}
  {t : Climate G W} {k : Set W} {v : W →ₗ[ℝ] (r.o.D.Obj → ℝ)}

theorem Consensus.refuses (s : Consensus c t k v) :
    ∀ q, Reads t k v q → ¬Arch.Burst r.o q c.d c.u := by
  choose f hf using fun σ a => (s.1 σ a).exists
  rintro q hq ⟨X, w, n, reach⟩
  have r := hq.color (C := c.C.triCat) (fun i : Bill.Index => i 0 = 0) f
    (fun σ a => (hf σ a).1.1) X _ n
  obtain ⟨a, m, Z, j, p, gap⟩ := r fun i => by
    obtain ⟨Y, ⟨u⟩, y⟩ := reach i
    exact ⟨Y, fun w => (hf i w).2 _ _ u, y⟩
  exact (s.2 a m _ (fun i => hf i a)).prevents Z j p gap

variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}
  {H : Glyph.Form c}
  {b : Glyph.Binder H} {a : Fonts c} {l : Lyre p c}
  {s : Stroke S} {plain : H.cat.Obj → Prop}
  {chalk : Bill.Index → W →ₗ[ℝ] (c.C.Obj → ℝ)}

theorem consensus (bright : (b.cast a l s plain).Bright)
    (paid : Bill.Paid (b.cast a l s plain) v chalk)
    (copies : Copies c v chalk)
    (blur : ∀ w, t.Booked w k →
      Blurs (c.priceC (hue F I)).mass (fun σ => chalk σ w)) :
    Consensus c t k v := by
  have ok σ w : Known c σ (v w) (chalk σ w) := by
    obtain ⟨B, h⟩ := paid.bound
    exact ⟨⟨paid.charge σ w, _, h σ w⟩, copies σ w⟩
  have uniq σ w f (hf : Known c σ (v w) f) : f = chalk σ w :=
    faithful bright.reflect hf.1 (ok σ w).1 fun X =>
      (hf.2 _ _ (H.glue σ X)).trans (paid.compare σ w X).symm
  refine ⟨fun σ w => ⟨_, ok σ w, uniq σ w⟩, fun w m f h => ?_⟩
  rw [show f = _ from funext fun σ => uniq σ w _ (h σ)]
  exact blur _ m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
