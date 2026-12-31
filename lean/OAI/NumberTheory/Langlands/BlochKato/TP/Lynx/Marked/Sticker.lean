module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Seal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Paw

/-!
# Sticker price on arrow arrays

These are prices *before* the log and dimension normalization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price
open Tensor

variable {X I J : Type} {p : Tensor.Price X ℚ} {D : Room k (Set.univ : Set X)}

open scoped Ac

namespace Marked
variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [QLinear C]
variable {x y : X} {w : ℝ} (m : Marked C w D x y) (s : Seal p D)
variable {U V Z : C}

/-- Price on arrays of arrows of a common type. -/
def sticker [Finite I] (F : Format X I) (f : I → Mor U V) : ℝ :=
  s.cost F fun i => m.m.val (f i)

lemma sticker_nn [Finite I] (F : Format X I) (f : I → Mor U V) :
    0 ≤ m.sticker s F f :=
  s.cost_nn _ _

lemma single (F : Format X Unit) (f : Unit → Mor U V) :
    m.sticker s F f = ((len C).rk (f ()) : ℝ) ^ w :=
  (s.single ..).trans (m.price _)

variable [Fintype I] [Fintype J]

lemma scalar (F : Format X I) (f : Mor U V) (a : I → ℚ) :
    m.sticker s F (fun i => a i • f) = wexp (p.eval F a) * ((len C).rk f : ℝ) ^ w := by
  unfold sticker
  simp_rw [m.smul]
  rw [s.scalar, m.price]

lemma product (F : Format X I) (G : Format X J) (f : I → Mor U V) (a : J → ℚ) :
    m.sticker s (F.prod G) (fun z => a z.2 • f z.1) = m.sticker s F f * wexp (p.eval G a) := by
  unfold sticker
  simp_rw [m.smul]
  exact s.product _ _ (fun i => m.m.val (f i)) _

lemma merge [DecidableEq J]
    {F : Format X I} {G : Format X J} {f : I → Mor U V} {g : J → Mor U V}
    (u : I → J)
    (hu : ∀ z i i', F.eqAt z i i' → G.eqAt z (u i) (u i'))
    (hg : ∀ j, g j = ∑ i, if u i = j then f i else 0) :
    m.sticker s G g ≤ m.sticker s F f := by
  unfold sticker
  apply s.merge u hu
  intro j
  simp [hg, apply_ite]

lemma mask (F : Format X I) (f : I → Mor U V)
    (q : I → Prop) [DecidablePred q]
    (box : ∀ i, (∀ z, ∃ j, q j ∧ F.eqAt z i j) → q i) :
    m.sticker s F (fun i => if q i then f i else 0) ≤ m.sticker s F f := by
  simpa only [sticker, apply_ite, map_zero] using s.mask F (fun i => m.m.val (f i)) q box

lemma pre (F : Format X I) (f : I → Mor U V)
    (a : I → Mor Z U) (ha : ∀ i j, F.eqAt y i j → a i = a j) :
    m.sticker s F (fun i => a i ≫ₐ f i) ≤ m.sticker s F f := by
  unfold sticker
  simp_rw [m.m.pre]
  exact s.act _ _ _ _ fun i j h => by rw [ha i j h]

lemma post (F : Format X I) (f : I → Mor U V)
    (a : I → Mor V Z) (ha : ∀ i j, F.eqAt x i j → a i = a j) :
    m.sticker s F (fun i => f i ≫ₐ a i) ≤ m.sticker s F f := by
  unfold sticker
  simp_rw [m.m.post]
  exact s.act _ _ _ _ fun i j h => by rw [ha i j h]

end Marked
end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
