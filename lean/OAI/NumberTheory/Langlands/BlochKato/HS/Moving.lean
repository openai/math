module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Gallery
public import OAI.NumberTheory.Langlands.BlochKato.HS.Stair
public import OAI.NumberTheory.Langlands.RankedDegree
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Moving the reference flag

SR:19: The optimizing cuts on a gallery chamber. Local hypotheses for
each moving flag, leading to the secant inequality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Moving

variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- The cut at which F is optimized, with largest-cut tie breaking. -/
structure Winner (F : L → EReal) (a : L) : Prop where
  bot : F a ≠ ⊥
  top : F a ≠ ⊤
  best (x) : F x ≤ F a
  largest (x) : F a ≤ F x → x ≤ a

/-- A step `[a,b]` at score `t` with one-sided caps on D. -/
structure Quiet (D : Degree L) (h t : ℝ) (a b : L) : Prop where
  left : D a ≠ ⊥
  right : D b ≠ ⊥
  up (x) : a ≤ x → D.net t x ≤ D.net t a
  dn (x) : x ≤ b → D.net (t-h) x ≤ D.net (t-h) b

variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Pointwise HN characterization and quiet-grid inequality. -/
structure Local (d : L → H) (D : Degree L) (z : Score2 L) (B : ℝ → ℝ) : Prop where
  ready : Stair.Ready d z
  win (t) : Winner (D.net t) (z.ge t)
  mean : z.mean = D.total
  budget (h : ℝ) : 0 < h → Stair.Budget (Quiet D h) d (B h)

/-- Moving one input flag: cut degree is perturbed by pairing the
reference with weight γ. -/
def Varies (γ : ℝ) (D : Score2 L → Degree L) : Prop :=
  ∀ {n} (C : FlagChain L n) {x y}, Antitone x → Antitone y → ∀ a,
    D (C.point y) a = D (C.point x) a +
      (↑(γ * ∑ i, (y i - x i) * rk (RankIcc.cut (C.le i) a)) : EReal)

section Shift
omit [Ranked L] [CutOK L]

/-- Relative preference. -/
structure Rise (F G : L → EReal) : Prop where
  fin (a) : G a ≠ ⊥ → F a ≠ ⊥
  forward {a b} : a ≤ b → F a ≤ F b → G a ≤ G b
  backward {a b} : a ≤ b → G b ≤ G a → F b ≤ F a

variable {F G : L → EReal}

lemma Rise.of_add {g : L → ℝ} (he : ∀ a, G a = F a + g a) (hm : Monotone g) :
    Rise F G where
  fin a ha := (EReal.add_ne_bot_iff.mp ((he a) ▸ ha)).1
  forward h k := by rw [he,he]; exact add_le_add k (EReal.coe_le_coe_iff.mpr (hm h))
  backward {a b} h k := by
    rw [he,he] at k
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp
      ((add_le_add (le_refl (F b)) (EReal.coe_le_coe_iff.mpr (hm h))).trans k)

lemma Rise.winners {a b} (h : Rise F G) (hf : Supermodular F)
    (ha : Winner F a) (hb : Winner G b) : a ≤ b := by
  refine le_trans le_sup_left (hb.largest (a ⊔ b) (h.forward le_sup_right ?_))
  have c : AddLECancellable (F a) := by
    rw [← EReal.coe_toReal ha.top ha.bot]
    exact EReal.addLECancellable_coe _
  apply c.add_le_add_iff_left.mp
  exact ((hf a b).trans (add_le_add le_rfl (ha.best _))).trans (add_comm ..).le

lemma Winner.eq {a b} (ha : Winner F a) (hb : Winner F b) : a = b :=
  le_antisymm (hb.largest _ (ha.best _)) (ha.largest _ (hb.best _))

end Shift

private lemma staircase {d : L → H} {m}
    (D : Fin (m+1) → Degree L) (z : Fin (m+1) → Score2 L) (B : Fin (m+1) → ℝ → ℝ)
    (h : ∀ j, Local d (D j) (z j) (B j)) {r} (hr : 0 < r)
    (he : ∀ t, (D (Fin.last m)).net t = (D 0).net (t-r))
    (hm : ∀ t, ∀ i j, i ≤ j → Rise ((D i).net t) ((D j).net t)) :
    Stair.Good (Quiet (D 0) r) d z r (B 0 r) where
  pos := hr
  ready j := (h j).ready
  budget := (h 0).budget r hr
  shift t := by
    have w := (h (Fin.last m)).win (t+r)
    rw [he, add_sub_cancel_right] at w
    exact w.eq ((h 0).win t)
  step t i := by
    have f j : D 0 ((z j).ge t) ≠ ⊥ :=
      ((D 0).net_ne_bot t _).mp ((hm t 0 j (Fin.zero_le _)).fin _ ((h j).win _).bot)
    let a := i.castSucc
    let b := i.succ
    have wa := (h a).win t
    have wb := (h b).win t
    refine ⟨(hm t a b Fin.castSucc_lt_succ.le).winners ((D a).net_supermod t) wa wb,
      f a, f b, fun x hx => (hm t 0 a (Fin.zero_le _)).backward hx (wa.best x), ?_⟩
    intro x hx
    rw [← he]
    exact (hm t b _ (Fin.le_last b)).forward hx (wb.best x)

variable {d : L → H} {γ : ℝ}
  (D : Score2 L → Degree L) {z : Score2 L → Score2 L} {B : Score2 L → ℝ → ℝ}

lemma bound (hγ : 0 < γ)
    (h : ∀ x : Score2 L, x.FiniteStep → Local d (D x) (z x) (B x))
    (hv : Varies γ D) :
    Gallery.Bound (layer d ∘ z) (fun δ x => γ^2 * B x (γ*δ)) := by
  intro m C _ δ hδ k hk
  change Tri.Code m at k
  let x j := C.point (k.vertex δ j)
  have a j : Antitone (k.vertex δ j) := k.anti hk hδ (k.corner_mem j)
  have hx j := h (x j) (C.finiteStep_point _)
  have he t : (D (x (Fin.last _))).net t = (D (x 0)).net (t - γ*δ) := by
    funext p
    unfold Degree.net x
    rw [hv C (a 0) (a _) p]
    simp only [k.vertex_last, add_sub_cancel_left, ← Finset.mul_sum,
      C.sum_rk_cut]
    simp only [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
    congr 2
    ring
  have mx : Monotone (k.vertex δ) := Fin.monotone_iff_le_succ.mpr (fun i l => by
    rw [k.vertex_succ]
    exact le_add_of_nonneg_right (by split <;> simp [hδ.le]))
  have hm t i j (hij : i ≤ j) : Rise ((D (x i)).net t) ((D (x j)).net t) := by
    apply Rise.of_add (g := fun p => γ * ∑ l, (k.vertex δ j l - k.vertex δ i l) *
      rk (RankIcc.cut (C.le l) p))
    · intro p; unfold Degree.net x
      rw [hv C (a i) (a j), sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
    · exact fun _ _ h => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
          (rk_mono (RankIcc.cut_mono _ h)) (sub_nonneg.mpr (mx hij l))) hγ.le
  have dm (i : Fin m) :
      (z (x i.succ)).mean - (z (x i.castSucc)).mean = γ*(δ*C.mass (k.π i)) := by
    rw [(hx _).mean,(hx _).mean,sub_eq_iff_eq_add']
    unfold x
    rw [← EReal.coe_eq_coe_iff, EReal.coe_add, Degree.coe_total, Degree.coe_total,
      hv C (a i.castSucc) (a i.succ)]
    simp_rw [k.vertex_succ, add_sub_cancel_left, C.rk_cut_cell]
    simp [FlagChain.mass]
  have u := (staircase (fun j => D (x j)) (fun j => z (x j)) (fun j => B (x j))
    hx (mul_pos hγ hδ) he hm).energy
  simp only [dm] at u
  calc
    _ = γ/δ * (∑ i : Fin m,
          ‖layer d (z (x i.succ)) - layer d (z (x i.castSucc))‖^2 /
            (γ*(δ*C.mass (k.π i)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change ‖layer d (z (x i.succ)) - layer d (z (x i.castSucc))‖^2 /
            (C.mass (k.π i)*δ^2) = _
      field_simp
      rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_left u (div_nonneg hγ.le hδ.le)).trans
      (le_of_eq (show _ = γ^2 * B (x 0) (γ*δ) by field_simp))

end OAI.NumberTheory.Langlands.BlochKato.HS.Moving
