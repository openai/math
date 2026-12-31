module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers.Register
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers.Grid

/-!
# Comparing a catalyst room with a scalar price

Deal in H: labelled columns of Q carrying g are simultaneously
turned into those of P carrying f. Test this deal against a scalar
sheet evaluation. Shifting the deal through square labels gives
a two-site transformation of the resulting arrays, with all
evaluation coordinates as spectators. So grid pricing gives
exactly the conflict inequality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers

open Price Price.Counter
open Tensor
open scoped Classical

variable {X : Type}
variable {s : Set X} {x y : s}

namespace Square

variable (B : Square x y)

private lemma stamps : Displays B.face (fun i => narrow (B.stamp i)) := by
  intro z i j
  simp only [face, Format.prod_eqAt, Format.single_eqAt, narrow_here]
  by_cases hx : x.val = z
  · subst z; simp [Subtype.coe_inj, B.ne, B.at_x]
  by_cases hy : y.val = z
  · subst z; simp [Subtype.coe_inj, B.ne.symm, B.at_y]
  simp [Ne.symm hx, Ne.symm hy, B.outside _ hx hy]

variable (z : ℕ → Page X) (P : Pencil k X) (D : Finset (Mark (world X)))

/-- Plug in scalar tensors, row by row in the square, then tabulate. -/
def tab (i : B.Pair × D) : k := plug z (P (B.stamp i.1)) i.2

def spots := Finset.univ.biUnion (fun i => (plug z (P (B.stamp i))).support)

lemma eval_price (p : Tensor.Price X k) (h : B.Fits P) (cover : B.spots z P ⊆ D) :
    total p ((cashPre X).eval P z) =
    wexp (p.eval (B.face.prod (pattern D)) (B.tab z P D)) := by
  rw [← total_fold p (B.stamps.prod (displays D))]
  congr 1
  rw [fold, Fintype.sum_prod_type, Pre.eval_eq,
    B.sum_rect h (fun m a => (cashPre X).label m (plug z a)) (by simp)]
  apply Finset.sum_congr rfl
  intro i hi
  have s : (plug z (P (B.stamp i))).support ⊆ D :=
    fun m hm => cover (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)
  rw [← fold_finset _ s, label_fold]
  rfl

end Square

lemma conflict_bound {p : Tensor.Price X ℚ} (hp : p.Law .trivial)
    {H : Room k s} (ne : x ≠ y) (cases : ∀ i : s, i = x ∨ i = y)
    (play : Play p H x y) {P Q : Pencil k X} (hP : P.On s) (hQ : Q.On s)
    {g f} (deal : H.toPre.Deal Q g P f) (z : ℕ → Page X) :
    total (scalar p) ((cashPre X).eval P z) * H.h f ≤
    total (scalar p) ((cashPre X).eval Q z) * H.h g := by
  obtain ⟨B, hB, fp, fq⟩ := Square.exists_fits ne cases hP hQ
  obtain ⟨b, a, h⟩ := B.shift H.toPre fp fq deal
  let D := B.spots z P ∪ B.spots z Q
  have e (v) : H.h (H.t H.u v) = H.h v := by rw [H.h_t, H.h_u, one_mul]
  rw [B.eval_price z P D _ fp Finset.subset_union_left,
    B.eval_price z Q D _ fq Finset.subset_union_right, ← e f, ← e g]
  exact B.grid hp play hB (pattern D) (B.tab z P D) (B.tab z Q D) _ _ b a
    (fun i j => h (Finsupp.lapply j.val ∘ₗ plug z) i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers
