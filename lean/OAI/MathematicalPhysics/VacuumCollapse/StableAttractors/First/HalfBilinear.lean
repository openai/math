module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glass.HalfBilinearSlot -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRaySolve
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.StatVert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPExtension

/-!
# Bilinear normal-form estimate ([V] D1.5)

`bilinear_gain`, and also filtering commutator estimates used along the way.
See [V].
Proof, with the geometric argument at `Divide`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open scoped StableAttractors.Price

variable [Run]
attribute [local instance] Run.curr

open Stat

variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

variable {b : ℋ Cell}

section Filtering

variable {p q e : ℝ} {m : Mode} {t : ℋ ℝ}

theorem Packet.loPass_symm {f : ℋ Met} (hf : Packet p q f)
    (hs : Ev (∀ x, (f x).Symm)) (ht : Ev (1 ≤ t)) :
    Ev (∀ x, (DSS.loPass t f x).Symm) := /-impl-/
  (Glass.filteredLo ht).symm hf hs

theorem Packet.dyPass_symm {f : ℋ Met} (hf : Packet p q f)
    (hs : Ev (∀ x, (f x).Symm)) (k : ℋ ℕ) :
    Ev (∀ x, (DSS.dyPass k f x).Symm) := /-impl-/
  (Glass.filteredDy k).symm hf hs

variable {f : ℋ (P → A → B → Met)}

theorem Price.comm_loPass (hf : Price p q m e f) (hb : Roll.Background b)
    (hA : Few N A) (hB : Few N B) (ht : Ev (1 ≤ t)) :
    Price p q m (e + q) (fun z i j =>
      Tay.Lop b.g b.g (DSS.loPass t (f z i j)) - DSS.loPass t (Tay.Lop b.g b.g (f z i j))) := /-impl-/
  (Glass.filteredLo ht).comm hb hA hB hf

theorem Price.comm_dyPass (hf : Price p q m e f) (hb : Roll.Background b)
    (hA : Few N A) (hB : Few N B) (k : ℋ ℕ) :
    Price p q m (e + q) (fun z i j =>
      Tay.Lop b.g b.g (DSS.dyPass k (f z i j)) - DSS.dyPass k (Tay.Lop b.g b.g (f z i j))) := /-impl-/
  (Glass.filteredDy k).comm hb hA hB hf

end Filtering

variable {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]

/-- Apply the right solution to the dyadic part of a quadratic interaction.
Naive estimate starting at sum of normalized input prices `e`, `e'`:
add absolute input frequency exponent gap (plus Vertex fee)
and receive an output-frequency gain. Here, when the first frequency is higher,
we gain an additional power of the lowest frequency thanks to the null form.
In the other ordering a gap loss is allowed.

In deterministic mode, the sup norm goes always on the first input (important
in the proof: angular Fourier phases are used only on the other two ports).
For the equation on the second input we may charge slab rather than slice cost.
-/
theorem bilinear_gain {p q r : ℝ} {k : ℋ ℕ}
    {m n o : Mode} {fee e e' : ℝ}
    {u : ℋ (P → I → B → Met)} {v : ℋ (P → A → I → Met)}
    (hb : Roll.Background b)
    (hvx : Vertex p q r m n o fee)
    (hA : Few N A) (hB : Few N B) (hI : Few N I)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hr' : r ≤ 2)
    (hk : N.Mag r (DSS.level k))
    (hu : Price p p m (e - p) u)
    (huL : Price p p m e (fun z i j => Tay.Lop b.g b.g (u z i j)))
    (hv : Price q q (if n = .slab then .slice else n) (e' - q) v)
    (hvL : Price q q n e' (fun z i j => Tay.Lop b.g b.g (v z i j))) :
    Price r r (if o = .slab then .slice else o)
      (e + e' + fee + |p - q| + 2 * (max p q - p) - min p (min q r) - r)
      (fun z i j => raySolve b.g (DSS.dyPass k
        (∑ l, Tay.Qop b.g (u z l j) (v z i l)))) := /-impl-/ by
  obtain ⟨t, W, hz⟩ := Glass.Horizon.exists_setup hp hq hr
  have hf : Glass.Frame p q r t W m n o fee A B I := ⟨hz, hvx, hA, hB, hI⟩
  have ht : Glass.Target b k r o A B := ⟨hb, hr, hr', hk, hf.out, hA, hB⟩
  have hs : Glass.Setting b k p q r (e - p) (e' - q) m n o fee t W u v :=
    ⟨ht, hf, hp, hq, hu, by simpa using huL, hv, by simpa using hvL⟩
  have he : e + e' + fee + |p - q| + 2 * (max p q - p) - min p (min q r) =
      Glass.expense p q r (e - p) (e' - q) fee := by
    unfold Glass.expense Glass.beta
    price only
  rw [he]
  exact hs.gain

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
