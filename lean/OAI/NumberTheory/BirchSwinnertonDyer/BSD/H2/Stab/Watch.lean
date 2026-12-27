module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Stab.BudRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.StableDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HSystem.Direct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HEmbedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Theory
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Stab.Garage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HUL

/-!
# Stabilizing by watching minima

After growth (ample for a class of spectators), any compatible family
of objective functions with unique minimizers, on the space of states of
register A extended by varying spectators, has minimum attained jointly,
and indeed at a state of register A. The two ingredients are:

* countable parking: attain the joint minimum by moving a coinitial
  set of contestants onto one spectator;
* descent: once attained, uniqueness forces agreement under fresh
  duplication.

Application: stability if the class of spectators includes all bare ones.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device

open CAT
variable {G : Rig} {X Y : Raw G} {A Z W : G}

/-- A compatible family of objectives. -/
structure Watch (Y : Raw G) (A : G) where
  cost {Z : G} : Y.pt (A ⊗ Z) → WithTop ℝ
  cost_act {Z W : G} (e : Z ≅ W) (x) : cost ((A ◁ᵢ e) ◃ x) = cost x
  cost_pad {Z : G} (W : G) (x : Y.pt (A ⊗ Z)) : cost (pad W x) = cost x
  best (Z : G) : Y.pt (A ⊗ Z)
  best_iff {Z : G} (x) : cost x ≤ cost (best Z) ↔ x = best Z

namespace Watch

variable (F : Watch Y A) {S : Allows G} (g : Growth S X Y)

lemma min_le (x : Y.pt (A ⊗ Z)) : F.cost (F.best Z) ≤ F.cost x := by
  rcases le_total (F.cost x) _ with h | h
  · rw [(F.best_iff x).mp h]
  · exact h

lemma cost_eq (e : Z ⊗ W ≅ W ⊗ Z)
    (x : Y.pt (A ⊗ Z)) (y : Y.pt (A ⊗ W))
    (h : slots A e ◃ (x ⊗ₛ 0) = y ⊗ₛ 0) :
    F.cost x = F.cost y := by
  rw [slots, act_trans, act_trans, act_eq_iff] at h
  rw [← F.cost_pad W x, ← F.cost_pad Z y, ← F.cost_act e]
  exact congrArg F.cost h

include g in
lemma represent (ok : S.ok Z) (u : Y.pt (A ⊗ Z)) :
    ∃ W, S.ok W ∧ ∃ x : X.pt (A ⊗ W), F.cost (g.map x) = F.cost u := by
  obtain ⟨W,hW,x,h⟩ := g.owns u
  exact ⟨_, S.ten ok hW, α_ A Z W ◃ x, by rw [g.map_act, ← h]; exact F.cost_pad ..⟩

private lemma dense {α : Type} [Nonempty α] (f : α → WithTop ℝ) :
    ∃ a : ℕ → α, ∀ c, (∀ n, c ≤ f (a n)) → ∀ x, c ≤ f x := by
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_dense_seq (Set.range f)
  choose a ha using fun n => (b n).property
  refine ⟨a,fun c h x => ?_⟩
  exact hb.induction_on (p := fun y => c ≤ y.val) ⟨f x, x, rfl⟩
    (isClosed_le continuous_const continuous_subtype_val)
    (fun n => (h n).trans_eq (ha n))

include g in
lemma joint (ha : Ample S X) :
    ∃ W, S.ok W ∧ ∃ x : X.pt (A ⊗ W),
      ∀ Z, S.ok Z → ∀ u : Y.pt (A ⊗ Z), F.cost (g.map x) ≤ F.cost u := by
  have : Nonempty {Z // S.ok Z} := ⟨_,S.unit⟩
  obtain ⟨Z,hZ⟩ := dense (fun Z : {Z // S.ok Z} => F.cost (F.best Z))
  choose W hW x hx using fun n => F.represent g (Z n).property (F.best (Z n))
  obtain ⟨T,hT,h⟩ := ha W hW
  obtain ⟨U,hU,y,hy⟩ := F.represent g hT (F.best T)
  refine ⟨U,hU,y,fun B hB u => ?_⟩
  rw [hy]
  refine le_trans (hZ _ ?_ ⟨B,hB⟩) (F.min_le u)
  intro n
  obtain ⟨e,k⟩ := h n
  obtain ⟨z,hz⟩ := k A (x n)
  rw [← hx n, F.cost_eq e _ (g.map z) (by simpa using congrArg g.map hz)]
  exact F.min_le _

include g in
lemma stabilizes (ha : Ample S X) :
    ∃ u : Y.pt A, ∀ Z, S.ok Z → u ⊗ₛ 0 = F.best Z := by
  obtain ⟨W,hW,x,h⟩ := F.joint g ha
  have k : Agree (g.map x) (g.map x) := by
    rw [Agree, slots, act_trans, act_trans, act_eq_iff]
    change _ ◃ pad W (g.map x) = pad W (g.map x)
    refine Eq.trans ((F.best_iff _).mp ?_) ((F.best_iff _).mp ?_).symm
    · rw [F.cost_act, F.cost_pad]
      exact h _ (S.ten hW hW) _
    · rw [F.cost_pad]
      exact h _ (S.ten hW hW) _
  obtain ⟨u,hu⟩ := g.descends hW ((g.agree_map ..).mp k)
  refine ⟨u,fun Z hZ => (F.best_iff _).mp ?_⟩
  rw [F.cost_eq (β_ Z W) _ _ (Agree.cyl u Z W), hu]
  exact h Z hZ _

end Watch


variable {P : Places} (V : HSystem P G)
variable (T : Finset P) {ι : Type} [Fintype ι]
variable (z : ∀ v, (V.loc v).pt A) (f : ι → V.gen.pt A)

def cyl (Z : G) : V.gen.pt (A ⊗ Z) → WithTop ℝ :=
  expenses P.weight (V.solar (A ⊗ Z)) V.h T (fun v => z v ⊗ₛ 0) (fun i => f i ⊗ₛ 0)

lemma cyl_on (Z : G) (x : V.gen.pt A) :
    cyl V T z f Z (x ⊗ₛ 0) = expenses P.weight (V.solar A) V.h T z f x := by
  rw [cyl, V.expenses_ten, ((V.isAR _).isExpense_expenses ..).zero]
  simp [HSystem.expectedVol]

private lemma objective_cyl (Z : G) (x : V.gen.pt A) :
    objective (cyl V T z f Z) (x ⊗ₛ 0) =
      objective (expenses P.weight (V.solar A) V.h T z f) x := by
  rw [objective, objective, cyl_on, ← V.gen.ten_zero_zero A Z, dist_ten_right]

private def bill : Watch V.gen A where
  cost {Z} := objective (cyl V T z f Z)
  cost_act {Z W} e x := by
    simpa [cyl] using V.objective_act T (A ◁ᵢ e) (fun v => z v ⊗ₛ 0)
      (fun i => f i ⊗ₛ 0) x
  cost_pad {Z} W x := by
    have h := objective_cyl V T (fun v => z v ⊗ₛ 0) (fun i => f i ⊗ₛ 0) W x
    unfold cyl at h
    rw [← V.objective_act T (α_ A Z W)] at h
    simpa [cyl, pad] using h
  best Z := prox (cyl V T z f Z)
  best_iff {Z} x := by
    have h := ((V.isAR (A ⊗ Z)).isExpense_expenses T
      (fun v => z v ⊗ₛ 0) (fun i => f i ⊗ₛ 0)).cone
    unfold cyl
    rw [h.prox_value, h.objective_le_min_iff]

variable {S : Allows G} (g : Growth S X V.gen) (ha : Ample S X)
variable (hs : ∀ Z, cnt Z = 1 → S.ok Z)

include g ha hs in
private lemma stable_prox (B : G) :
    prox (cyl V T z f B) =
      prox (expenses P.weight (V.solar A) V.h T z f) ⊗ₛ 0 := by
  obtain ⟨u,hu⟩ := (bill V T z f).stabilizes g ha
  change ∀ Z, S.ok Z → u ⊗ₛ 0 = prox (cyl V T z f Z) at hu
  have eu : prox (expenses P.weight (V.solar A) V.h T z f) = u := by
    have h := V.prox_expenses_act T (ρ_ A) (fun v => z v ⊗ₛ 0) (fun i => f i ⊗ₛ 0)
    have k := hu _ S.unit
    unfold cyl at k
    rw [← k] at h
    simpa using h
  rw [eu]
  induction B using Rig.induction with
  | bare Z h => exact (hu Z (hs Z h)).symm
  | @sum B C D s hb hc =>
    unfold cyl at *
    have h := V.prox_expenses_blk T (s.left A) (fun v => z v ⊗ₛ 0)
      (fun v => z v ⊗ₛ 0) (fun i => f i ⊗ₛ 0) (fun i => f i ⊗ₛ 0)
    rw [hb,hc] at h
    simpa only [← Raw.ten_blk, Raw.blk_zero] using h

-- Also in [Indicators](../Raw/Indicators.lean). Proved here to avoid that import.
private lemma threshold_cyl (B : G) (t : ℝ) (x : V.gen.pt A) :
    (threshold t (x ⊗ₛ (0 : V.gen.pt B))).val = (threshold t x).val ⊗ₛ 0 := by
  have eq (n : ℝ) : ramp n t (x ⊗ₛ (0 : V.gen.pt B)) = ramp n t x ⊗ₛ 0 := by
    have k := Raw.ten_scale n (shift (-t) x) (0 : V.gen.pt B)
    simp [Raw.shift_ten] at k
    simp only [ramp, Raw.sup_ten, Raw.inf_ten, Raw.shift_ten, Raw.ten_zero_zero, k]
  apply tendsto_nhds_unique (tendsto_ramp ..)
  simp only [eq]
  exact ((isometry_ten_right A (0 : V.gen.pt B)).continuous.tendsto _).comp (tendsto_ramp t x)

include g ha hs in
theorem growth_stable : Stable V where
  prox_ten {_} B T z {_} _ f := stable_prox V T z f g ha hs B
  indicator {A} B T z {ι} _ f t := by
    refine ⟨(threshold t (prox (expenses P.weight (V.solar A) V.h T z f))).val,
      Inds.isInd _, fun x hx => ?_⟩
    have h := ((V.isAR (A ⊗ B)).isExpense_expenses T
      (fun v => z v ⊗ₛ 0) (fun i => f i ⊗ₛ 0)).opt_ind t x hx
    change cyl V T z f B (threshold t (prox (cyl V T z f B))).val +
      ↑(t * vol (threshold t (prox (cyl V T z f B))).val) ≤ _ at h
    rwa [stable_prox V T z f g ha hs B, threshold_cyl, cyl_on, Raw.vol_ten,
      vol_zero, add_zero] at h

open _root_.Filter Filter

theorem stabilize_impl (U : HSystem P G) :
    ∃ (H : Rig) (V : HSystem P H), Stable V ∧
      (∀ L, U.gen.Obeys L → V.gen.Obeys L) ∧ Nonempty (U.Embedding V 1) := by
  obtain ⟨l,hl⟩ : ∃ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop := ⟨_, Ultrafilter.of_le _⟩
  let B := HSystem.ul l (fun _ => U)
  have hr : Room (Allows.pi (fun _ => .bare G)) B.toSystem :=
    room_ul hl (fun _ _ => id) _
  obtain ⟨V,⟨c⟩⟩ := crown hr
  refine ⟨_,V, growth_stable V c.gen hr.gen pi_bare, fun L h =>
    c.law L (HSystem.obeys_ul (.of_forall fun _ => h)),
    ⟨(HSystem.ulDiag l U).trans c.embed (one_mul _).symm⟩⟩

end Stab
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
