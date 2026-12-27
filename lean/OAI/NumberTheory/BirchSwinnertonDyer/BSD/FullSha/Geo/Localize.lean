module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Cert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Act
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Cost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.RIso.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.BoxLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.ToScoreMetric

/-!
# Localization: movement estimate

Undo the desired gate and let C be the total pole of the remaining
motion on the charged lattice. The Harder–Narasimhan flag of that lattice
moves by at most 2C in d₁. It approximates the signal with its offset, up
to scaling and a constant shift. After rescaling and adding the two
approximation errors, `Mask.loc` bounds the d₁ distance to the desired
gate action by `s.P ^ (-2 * d.x k)` for grain `d`.

* `Mask.loc`: main statement from the localization certificate.
* `Mask.loc_static`: cancel the offset by block commutation.
* `Mask.loc_scale`: conjugate the spectator comparison.

The bounds hold stagewise (no filter hypotheses).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open _root_.CategoryTheory CategoryTheory MonoidalCategory
open SharedCat P2 P2.H
open scoped Score SimpleScore

variable {A : Arith} {X M V N : A.C}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {k : Knob} {s : Stage k} {K : Level}
variable {α Y : Type} [AddCommGroup Y]

section Block

lemma act_off (B : Blocks κ (End M)) (w) (r : RIso M M)
    (hr : ∀ k, Commute r.hom (B.rat.p k)) :
    r ▶ᵣ (B.off w) = B.off w := by
  refine SimpleScore.ext fun t ↦ ?_
  rw [RIso.level_act, Blocks.off, Blocks.level_score, B.push_gen_sub r hr]

lemma cancel_off (B : Blocks κ (End M)) (w) (r : RIso (X ⊗ M) (X ⊗ M))
    (h : ∀ k, Commute r.hom ((B.rat.p k).left X)) (F : SimpleScore (Cut X)) :
    (r ▶ᵣ (F ⊠ₐ B.off w)).d₁ (F ⊠ₐ B.off w) =
    (r ▶ᵣ (F.cylL M)).d₁ (F.cylL M) := by
  have hr k : Commute r.hom ((B.whisker X).rat.p k) := by rw [B.whisker_rat_p]; exact h k
  have hf : (B.whisker X).gen.Splits (F.cylL M) :=
    fun _ ↦ B.gen.split_top.tensorCut _
  have hg : (B.whisker X).gen.Splits (r ▶ᵣ F.cylL M) :=
    fun t ↦ (hf t).push_rat hr
  have o : (B.off w).cylR X = (B.whisker X).off w :=
    SimpleScore.ext fun t ↦ (B.level_whisker_off ..).symm
  rw [SimpleScore.tensor, o, RIso.act_add, act_off _ _ r hr]
  exact hg.d₁_add_score hf w

end Block

lemma box_score (F : SimpleScore (Cut X)) (G : SimpleScore (Cut M)) :
    (F ⊠ₐ G).toScore = F.toScore ⊠ₛ G.toScore :=
  SimpleScore.toScore_add _ _

lemma box_close (F : SimpleScore (Cut X)) (G : SimpleScore (Cut M))
    {w a c : ℝ} (hm : mass M = 1)
    (U : Score (Cut X)) (hu : U.L1) (U' : Score (Cut M))
    (h : U' = (G.toScore.scale w).shift c) :
    (U ⊠ₛ U').d₁ (((F ⊠ₐ G).scale w).shift (c + a)).toScore ≤
      U.d₁ ((F.toScore.scale w).shift a) := by
  have eq : ((F ⊠ₐ G).scale w).shift (c+a) =
      (F.scale w).shift a ⊠ₐ (G.scale w).shift c := by
    rw [SimpleScore.scale_tensor, SimpleScore.tensor_shift, SimpleScore.shift_tensor]
    apply SimpleScore.ext
    intro t
    rw [SimpleScore.level_shift, SimpleScore.level_shift, SimpleScore.level_shift, sub_sub]
  rw [eq, box_score,
    SimpleScore.toScore_shift, SimpleScore.toScore_shift,
    SimpleScore.toScore_scale, SimpleScore.toScore_scale, h]
  have hf := ((F.bounded_toScore.l1).scale w).shift a
  have hg := ((G.bounded_toScore.l1).scale w).shift c
  apply (Score.d₁_boxtimes_le hu hg hf hg).trans
  rw [hm, one_mul, Score.d₁_self, mul_zero, add_zero]

lemma motion [TensorSlope A] [Bundle X] [Bundle M]
    (Z : Subobject X) (P : Subobject M) (hz : liftCut Z = ⊤) (hp : liftCut P = ⊤)
    (F : SimpleScore (Cut (X ⊗ M))) (r : RIso (X ⊗ M) (X ⊗ M)) :
    (r ▶ᵣ F).d₁ F ≤
      2 * ((((RIso.lattice Z hz).symm.tensor (RIso.lattice P hp).symm).conj r.hom).pole ⊤)
        + 2 * ((tone Z ⊠ₛ tone P).d₁ F.toScore) := by
  have h := ((RIso.lattice Z hz).tensor (RIso.lattice P hp)).d₁_on r
  rw [pitch_tensor, RIso.slide_tensor, RIso.slide_lattice, RIso.slide_lattice] at h
  have hf := F.bounded_toScore.l1
  have ht := (l1_tone hz).boxtimes (l1_tone hp)
  rw [← SimpleScore.d₁_toScore (r ▶ᵣ F) F, RIso.toScore_act]
  refine (Score.d₁_triangle (hf.slide r) (ht.slide r) hf).trans ?_
  refine (add_le_add le_rfl ((Score.d₁_triangle (ht.slide r) ht hf).trans
    (add_le_add h le_rfl))).trans ?_
  rw [RIso.d₁_slide, Score.d₁_comm F.toScore, two_mul ((tone Z ⊠ₛ tone P).d₁ _), add_left_comm]
  exact le_rfl

namespace Mask

variable [Shifts A] {b : BinGame s K Y}
variable (m : Mask V N α b)

/-- After controlling by site labels, the comparison moves a score
approximately like the endpoint gate. -/
@[expose] public def Tracks (d : Grain) (y : ι → Y) (B : Blocks ι (End M))
    (R : RIso M M) (e : Y) (β : α → Fin s.r)
    (F : SimpleScore (Cut ((V ⊗ N) ⊗ M))) : Prop :=
  let S := RIso.map (B.console fun i ↦ m.gate (fun a ↦ (β a).val • y i))
  let T := (RIso.map (m.gate (fun a ↦ (β a).val • e))).right M
  ((S⁻¹ * R.left _ * S) ▶ᵣ F).d₁ (T ▶ᵣ F) ≤ s.P ^ (-2 * d.x k)

variable {d : Grain} {y : ι → Y} {B : Blocks ι (End M)}
  {R : RIso M M} {e : Y} {β : α → Fin s.r}

lemma tracks_iff (F : SimpleScore (Cut ((V ⊗ N) ⊗ M))) :
    m.Tracks d y B R e β F ↔
      (m.adjust β y B R e ▶ᵣ F).d₁ F ≤ s.P ^ (-2 * d.x k) := by
  simp only [adjust, Tracks]
  rw [RIso.act_mul _ (_⁻¹) (_ * _ * _), RIso.d₁_act_eq (_⁻¹)]
  rfl

variable (β y B e)

lemma inter {R' : RIso M M} (r : RHom M M) (h : SemiconjBy r R.hom R'.hom)
    (hb : ∀ i, Commute r (B.rat.p i)) :
    SemiconjBy (r.left (V ⊗ N)) (m.adjust β y B R e).hom (m.adjust β y B R' e).hom := by
  simp only [adjust, RIso.mul_hom, RIso.left_hom]
  refine SemiconjBy.mul_right ?_ (SemiconjBy.mul_right (SemiconjBy.mul_right ?_ ?_) ?_)
  · exact RIso.commute_inv_of_commute_hom (RHom.commute_right_left _ _).symm
  · exact RIso.commute_inv_of_commute_hom (B.commute_left_map_console _ hb)
  · exact h.map (RHom.leftEnd _ _)
  · exact B.commute_left_map_console _ hb

lemma conj_adjust (Q : RIso M M) (hb : ∀ i, Commute Q.hom (B.rat.p i)) :
    m.adjust β y B (Q.conjIso R) e =
      (Q.left _).conjIso (m.adjust β y B R e) := by
  apply RIso.ext
  rw [RIso.conjIso_hom]
  symm
  rw [RIso.conj_eq_iff]
  have q : SemiconjBy Q.hom R.hom (Q.conjIso R).hom := (RIso.conj_eq_iff ..).mp rfl
  exact m.inter _ _ _ _ _ q hb

variable {β y B e}
variable [TensorSlope A] [Bundle (V ⊗ N)] [Bundle M]

public theorem loc (hx : mass (V ⊗ N) = 1) (hm : mass M = 1)
    {off : SimpleScore (Cut M)} (hc : Cert b d y B off R e) (β : α → Fin s.r) :
    m.Tracks d y B R e β (m.W.cylR V ⊠ₐ off) := by
  obtain ⟨Z, hw⟩ := m.proof
  obtain ⟨P, δ, h⟩ := hc
  obtain ⟨c, eq⟩ := h.pitch
  have close := (box_close (m.W.cylR V) off hm (tone Z) (l1_tone hw.full) (tone P) eq
      (a := -(2 * strength s * s.L))).trans hw.error
  have fee := Localize.adjust_cost m β hw h hx hm
  have goal := motion Z P hw.full h.full (((m.W.cylR V ⊠ₐ off).scale (strength s)).shift
      (c + -(2 * strength s * s.L))) (m.adjust β y B R e)
  have pos : 0 < strength s := by unfold strength; positivity
  rw [RIso.act_shift, SimpleScore.d₁_shift, RIso.act_scale, SimpleScore.d₁_scale _ _ pos.le] at goal
  rw [tracks_iff]
  apply le_of_mul_le_mul_left _ pos
  exact goal.trans ((add_le_add (by gcongr) (by gcongr)).trans (Localize.absorb s d))

/-- If the comparison commutes with each offset block, the movement is
low even without the offset. -/
public theorem loc_static (hx : mass (V ⊗ N) = 1) (hm : mass M = 1)
    {C : Blocks κ (End M)} {w}
    (hc : Cert b d y B (C.off w) R e)
    (bc : ∀ i j, Commute (B.rat.p i) (C.rat.p j))
    (rc : ∀ j, Commute R.hom (C.rat.p j))
    (β : α → Fin s.r) :
    m.Tracks d y B R e β ((m.W.cylR V).cylL M) := by
  have h := m.loc hx hm hc β
  rw [tracks_iff, cancel_off] at h
  · exact (tracks_iff ..).mpr h
  · intro j
    exact Commute.symm (m.inter _ _ _ _ _ (rc j).symm fun i ↦ (bc i j).symm)

/-- Also after conjugating the comparison by a spectator-only iso
that commutes with sites and offset blocks. -/
public theorem loc_scale (hx : mass (V ⊗ N) = 1) (hm : mass M = 1)
    {C : Blocks κ (End M)} {w}
    (hc : Cert b d y B (C.off w) R e)
    (Q : RIso M M) (hb : ∀ i, Commute Q.hom (B.rat.p i))
    (hq : ∀ j, Commute Q.hom (C.rat.p j))
    (β : α → Fin s.r) :
    m.Tracks d y B (Q.conjIso R) e β (m.W.cylR V ⊠ₐ C.off w) := by
  let F := m.W.cylR V ⊠ₐ C.off w
  have h : Q.left (V ⊗ N) ▶ᵣ F = F := by unfold F; rw [RIso.act_left, act_off C w Q hq]
  change m.Tracks _ _ _ _ _ _ F
  rw [tracks_iff, conj_adjust _ _ _ _ _ Q hb, ← h, RIso.d₁_conjIso_act]
  exact (tracks_iff ..).mp (m.loc hx hm hc β)

end Mask
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
