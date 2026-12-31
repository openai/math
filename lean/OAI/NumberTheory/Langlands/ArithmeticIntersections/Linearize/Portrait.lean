module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Ready
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.UpgradeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Ready.AtlasPrices

/-!
# A portrait in an arithmetic

Here we use upgrading and wrapping to get the full arithmetic category.
Places and LMS embeddings will be extracted subsequently.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Elim Arith

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C}
  [∀ A, LampOK (G A)] {I : Type} [Fintype I]
  {n : I → ℝ} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
  {H : G.Height n L R}

/-- The input height is modeled in `E`: a tensor functor on bundles, an atlas
embedding, form for each bounded reference tuple. The degrees that `E` assigns to
the images of lamps dominate those of `H`; we also know degree changes where
the `H` degree is finite, and we know total degrees exactly. -/
structure Portrait (m : Tuner H) (E : Arith) where
  F : TFun C E.B
  atlas : Atlas G (E.wireOver F)
  form {A} : Ref L A → Form (E.gen (F A.obj))
  form_zero (A) : form (0 : Ref L A) = E.genForm (F A.obj)
  form_act {A B} (e : Row.Iso A B) (z : Ref L A) :
    form (z.act e) = (form z).reframe ((F.seq E.genT).iso e.toIsoA)
  form_sum {A B} (h : Row.Same A B) (z : Ref L A) (w : Ref L B) :
    form (z.sum h w) = ((form z).bip (form w)).reframe
      ((F.seq E.genT).bipIso A.obj B.obj).symm
  form_mul {A B} (z : Ref L A) (w : Ref L B) :
    form (z.mul w) = ((form z).tensor (form w)).reframe
      ((F.seq E.genT).mul A.obj B.obj)
  lower {A} (a : Lamp (G A)) :
    ↑A.dim * H.d a.val ≤ Bundle.d (F A.obj) (atlas.cut a)
  top (A) : Bundle.d (F A.obj) ⊤ = ↑(A.dim * H.top A)
  form_top {A} (z : Ref L A) : (form z).d ⊤ = ↑(A.dim * H.adjTop .univ z)
  change {A} (z : Ref L A) (a : Lamp (G A)) (ha : H.d a.val ≠ ⊥) :
    (form z).d (atlas.cut a) =
      Bundle.d (F A.obj) (atlas.cut a) + ↑(A.dim * Ready.charge n R z a.val)
  mute {A} {z : Ref L A} (hz : m.mute z) (p) : (form z).d p ≤ 0

namespace Portrait

variable {m : Tuner H} {E : Arith} (P : Portrait m E) {A : Row C}

theorem lower_ne_bot (a : Lamp (G A)) (ha : H.d a.val ≠ ⊥) :
    Bundle.d (P.F A.obj) (P.atlas.cut a) ≠ ⊥ := by
  have h := P.lower a
  rw [← EReal.coe_toReal (H.ne_top _) ha, ← EReal.coe_mul] at h
  exact ((EReal.bot_lt_coe _).trans_le h).ne'

end Portrait

section

variable {D : Ac.{0}} [Tensor D] {S : Symbols D} {W V : WireSys D} [V.Complete]
  {J : Initial S W} {Q : Pricing S V} {e : W.Emb V} {A : D}

theorem Improves.change_of_add (h : Improves J Q e) (x y : S.sym A) (p : W.pred A)
    (a b : ℝ) (hx : J.P.degree x p = ↑a) (hy : J.P.degree y p = ↑(a + b)) :
    Q.degree y (e p) = Q.degree x (e p) + ↑b := by
  have hx' : J.P.degree x p ≠ ⊥ := hx ▸ EReal.coe_ne_bot _
  have hp := (J.P.rational_iff x p).mpr hx'
  have fin (z) : Q.degree z (e p) ≠ ⊥ := ne_bot_of_le_ne_bot (hp.ne_bot z) (h.lower z p)
  have eq := h.change x y hp
  rw [hx, hy, EReal.toReal_coe, EReal.toReal_coe] at eq
  rw [← EReal.coe_toReal ((Q.degree y).ne_top _) (fin y),
    ← EReal.coe_toReal ((Q.degree x).ne_top _) (fin x), ← EReal.coe_add]
  congr 1; linarith only [eq]

end

namespace Ready

variable [Rows.Regular C] (h : Ready H) {W : WireSys C}
  [W.Complete] [W.Independent] {T : Atlas G W} (t : T.Onto) (m : Tuner H)

include h t in
theorem portrait [QLinear C] [UpgradeAPI] [WrapAPI] :
    ∃ E, Full E ∧ Trimmed E ∧ Nonempty (Portrait m E) := by
  obtain ⟨V, cv, Q, e, hi, hQ⟩ := UpgradeAPI.upgrade (h.initial t m)
  obtain ⟨E, hf, ht, ⟨Y⟩⟩ := WrapAPI.realize Q hQ
  have total {A} (z : Ref L A) :
      Q.degree (Ref.lab z) ⊤ = ↑(A.dim * H.adjTop .univ z) := by
    rw [← Degree.coe_total, hi.total, initial_degree, degree_total]
  refine ⟨E, hf, ht, ⟨{
    F := Y.F
    atlas := (T.push e).push Y.e
    form := fun z => Y.form (Ref.lab z)
    form_zero := ?_
    form_act := ?_
    form_sum := ?_
    form_mul := ?_
    lower := ?_
    top := ?_
    form_top := ?_
    change := ?_
    mute := ?_
  }⟩⟩
  · intro A; rw [Ref.lab_zero, Y.form_base]
  · intro A B f z; exact (Y.form_match (Ref.lab_act f z)).symm
  · intro A B k z w; rw [Ref.lab_sum]; exact Y.form_sum ..
  · intro A B z w; rw [Ref.lab_mul]; exact Y.form_tensor ..
  · intro A a
    rw [Atlas.push_cut, Atlas.push_cut, Y.d_base, ← Ref.lab_zero]
    have b := hi.lower (Ref.lab (0 : Ref L A)) (T.cut a)
    rwa [initial_degree, degree_cut, h.adj_zero] at b
  · intro A
    have b := Y.d_base A.obj ⊤
    rwa [Y.e.app_top, ← Ref.lab_zero, total, adjTop_zero] at b
  · intro A z
    have b := Y.d_form (Ref.lab z) ⊤
    rwa [Y.e.app_top, total] at b
  · intro A z a ha
    rw [Atlas.push_cut, Atlas.push_cut, Y.d_form, Y.d_base, ← Ref.lab_zero]
    apply hi.change_of_add _ _ _ (A.dim * (H.d a.val).toReal)
    · rw [initial_degree, degree_cut, h.adj_zero, EReal.coe_mul,
        EReal.coe_toReal (H.ne_top _) ha]
    · rw [initial_degree, degree_finite _ _ _ ha, mul_add]
  · intro A z hz p
    obtain ⟨q, rfl⟩ := Y.surj p
    rw [Y.d_form]
    exact (hi.neutral ((h.initial_N t m z).mpr hz)).1 _

end Ready
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
