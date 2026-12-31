module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sunlight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plot

/-!
# Infinity crop of one lane

A lane is a sequence of pages (one vertex, one coordinate); Clips
means prefix compatibility. Blindness says its finite-place readings
are zero. `crop` extracts an archimedean pulse selecting the infinity
prefix of width t. It only needs the indicated one page as input.
On compatible lanes any sufficiently deep page works; see Sunrise.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (d : Desk K) {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E) (x : ℕ)

abbrev Ray := ∀ k, B.Plot T (d.page x k)

def Clips (z : d.Ray B T x) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → d.snipper (B.cut T) x i j (z j) = z i

def Blind (z : d.Ray B T x) : Prop :=
  ∀ ⦃t : ℝ⦄, d.width x ≤ t → ∀ ⦃k⦄, d.flush x t ≤ d.run k →
    d.slicer (B.cut T) x (d.flush x t) (d.run k) (z k) = 0

def cropAt (t : ℝ) (k : ℕ) : B.Plot T (d.page x k) →ₗ[T.target.R] B.Plot T (d.sun x t) :=
  (B.cut T _ _ (d.dome x k t - Finsupp.single x (glow K t))).comp
    (B.rise T _ (d.dome x k t))

@[no_expose]
def crop (t : ℝ) : d.Ray B T x →ₗ[T.target.R] B.Plot T (d.sun x t) :=
  (d.cropAt B T x t ⌈t⌉₊).comp (LinearMap.proj ⌈t⌉₊)

lemma crop_def (t : ℝ) (z : d.Ray B T x) :
    d.crop B T x t z = d.cropAt B T x t ⌈t⌉₊ (z ⌈t⌉₊) := by
  rw [crop, LinearMap.comp_apply, LinearMap.proj_apply]

lemma Clips.zero : d.Clips B T x 0 := fun _ _ _ => map_zero _

lemma Blind.zero : d.Blind B T x 0 := fun _ _ _ _ => map_zero _

variable {d B T x} {z w : d.Ray B T x}

namespace Clips

lemma add (h : d.Clips B T x z) (g : d.Clips B T x w) : d.Clips B T x (z + w) := by
  intro i j le
  rw [Pi.add_apply, Pi.add_apply, map_add, h le, g le]

lemma sub (h : d.Clips B T x z) (g : d.Clips B T x w) : d.Clips B T x (z - w) := by
  intro i j le
  rw [Pi.sub_apply, Pi.sub_apply, map_sub, h le, g le]

lemma smulR (h : d.Clips B T x z) (a : T.target.R) : d.Clips B T x (a • z) := by
  intro i j le
  rw [Pi.smul_apply, Pi.smul_apply, map_smul, h le]

lemma smul (h : d.Clips B T x z) (a : T.target.M) : d.Clips B T x (a • z) :=
  h.smulR (T.target.of a)

end Clips

namespace Blind

lemma add (h : d.Blind B T x z) (g : d.Blind B T x w) : d.Blind B T x (z + w) := by
  intro t ht k le
  erw [Pi.add_apply, map_add, h ht le, g ht le, add_zero]

lemma sub (h : d.Blind B T x z) (g : d.Blind B T x w) : d.Blind B T x (z - w) := by
  intro t ht k le
  erw [Pi.sub_apply, map_sub, h ht le, g ht le, sub_zero]

lemma smulR (h : d.Blind B T x z) (a : T.target.R) : d.Blind B T x (a • z) := by
  intro t ht k le
  erw [Pi.smul_apply, map_smul, h ht le, smul_zero]

lemma smul (h : d.Blind B T x z) (a : T.target.M) : d.Blind B T x (a • z) :=
  h.smulR (T.target.of a)

end Blind

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
