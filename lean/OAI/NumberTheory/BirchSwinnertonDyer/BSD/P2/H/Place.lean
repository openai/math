module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GapTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open Filter Topology

universe u
variable {A : Arith.{u}} {X Y : A.C} {S T U : Subobject X}

namespace Depth
variable (d : Depth A)

/-- Length of the reduction of S mod (intersection with) T. Unlike `gap`
this doesn't use embedding into the ambient object to take the reduction. -/
def redGap (S T : Subobject X) : ℝ := dgap S (T ⊔ d.onSub S)

lemma redGap_push (f : X ⟶ Y) (S : Subobject X) (V : Subobject Y) :
    d.redGap (S.push f) V = d.redGap S (V.pull f) := by
  rw [redGap, redGap, onSub_push, dgap_push, Subobject.pull_sup_push]

lemma redGap_top (T : Subobject X) : d.redGap ⊤ T = d.gap ⊤ T := by
  rw [redGap, onSub_top, dgap_sup_down]

lemma redGap_eq (S T : Subobject X) : d.redGap S T = d.gap ⊤ (T.pull S.arrow) := by
  rw [← redGap_top, ← redGap_push, Subobject.push_arrow_top]

lemma redGap_nonneg (S T : Subobject X) : 0 ≤ d.redGap S T := by
  rw [redGap_eq]; apply gap_nonneg

lemma redGap_zero (h : S ≤ T) : d.redGap S T = 0 := dgap_zero (h.trans le_sup_left)

lemma redGap_le (h : liftCut S ≤ liftCut T) : d.redGap S T ≤ dgap S T :=
  dgap_mono h le_rfl le_sup_left

lemma redGap_of_paid (h : d.onSub S ≤ T) : d.redGap S T = dgap S T := by
  rw [redGap, sup_eq_left.mpr h]

lemma redGap_mono {d e : Depth A} (h : d ≤ e) (S T : Subobject X) :
    d.redGap S T ≤ e.redGap S T := by
  rw [redGap_eq, redGap_eq]
  exact gap_mono _ _ h

lemma redGap_right (S : Subobject X) (h : T ≤ U) :
    d.redGap S U ≤ d.redGap S T :=
  dgap_mono (by rw [liftCut_sup, liftCut_onSub]; exact le_sup_right) le_rfl (sup_le_sup h le_rfl)

lemma redGap_sup (S T : Subobject X) : d.redGap (S ⊔ T) T = d.redGap S T := by
  rw [redGap, onSub_sup, sup_comm (d.onSub S), ← sup_assoc,
    sup_eq_left.mpr (onSub_le _ T), redGap, dgap, sup_assoc, ← sup_assoc T, sup_idem, dgap]

lemma redGap_inf (S T : Subobject X) : d.redGap S (S ⊓ T) = d.redGap S T := by
  have h : S.pull S.arrow = ⊤ := top_le_iff.mp
    (Subobject.push_le_iff_le_pull.mp (Subobject.push_arrow_top S).le)
  rw [redGap_eq, redGap_eq, Subobject.pull_inf, h, top_inf_eq]

lemma redGap_sum {ι : Type*} {s : Finset ι} {f : ι → Depth A}
    (h : (s : Set ι).Pairwise (fun i j => (f i).Coprm (f j))) (S T : Subobject X) :
    (∑ i ∈ s, f i).redGap S T = ∑ i ∈ s, (f i).redGap S T := by
  simp only [redGap_eq, gap_sum _ _ h]

lemma redGap_of_sat [Bundle X] (h : Saturated T) (ts : T ≤ S) :
    d.redGap S T = (size (liftCut S) - size (liftCut T)) * d.cost := by
  have inter : T ⊓ d.onSub S = d.onSub T :=
    le_antisymm
      (by rw [onSub_of_saturated _ _ h, inf_comm _ T]
          exact inf_le_inf le_rfl (onSub_le_down ..))
      (le_inf (onSub_le ..) (d.onSub_mono ts))
  have m := subdeg_modular T (d.onSub S)
  rw [inter, subdeg_onSub, subdeg_onSub] at m
  rw [redGap, dgap_of_le (sup_le ts (onSub_le ..)), size_liftCut, size_liftCut]
  linarith

lemma redGap_bound [Bundle X] {B : Subobject X} (h : Saturated B)
    (bs : B ≤ S) (bt : B ≤ T) :
    d.redGap S T ≤ (size (liftCut S) - size (liftCut B)) * d.cost :=
  (d.redGap_right S bt).trans_eq (d.redGap_of_sat h bs)

lemma dgap_onSub_le (h : liftCut S ≤ liftCut T) :
    dgap (d.onSub S) (d.onSub T) ≤ dgap S T := by
  have g := (dgap_le h).tensor_top d.obj
  rw [Subobject.tensor_top, Subobject.tensor_top, mass_obj, mul_one] at g
  rw [onSub_eq_push_fmap, onSub_eq_push_fmap]
  exact (g.push (d.transition.app X)).le

/-- Reduced quotient + image. -/
lemma redGap_balance (S T : Subobject X) :
    d.redGap S T + dgap (d.onSub S) T = dgap S T := by
  rw [redGap, dgap, sup_comm T, ← sup_assoc, sup_eq_left.mpr (onSub_le ..), dgap, dgap]
  ring

lemma redGap_chain_le (ts : T ≤ S) (ut : U ≤ T) :
    d.redGap S U ≤ d.redGap S T + d.redGap T U := by
  rw [redGap, redGap]
  have key : dgap T (U ⊔ d.onSub S) ≤ d.redGap T U :=
    dgap_mono (by rw [liftCut_sup, liftCut_onSub]; exact le_sup_right) le_rfl
      (sup_le_sup le_rfl (d.onSub_mono ts))
  rw [dgap_of_le (sup_le (ut.trans ts) (d.onSub_le _)),
      dgap_of_le (sup_le ts (d.onSub_le _))]
  rw [dgap, ← sup_assoc, sup_eq_left.mpr ut] at key
  linarith

lemma le_redGap_chain (e : Depth A) (ts : T ≤ S) (ut : U ≤ T)
    (h : liftCut S ≤ liftCut U) :
    d.redGap S T + e.redGap T U ≤ (d+e).redGap S U := by
  have l : liftCut (d.onSub S) ≤ liftCut T := by
    rw [liftCut_onSub]; exact h.trans (liftCut_mono ut)
  have image : dgap ((d+e).onSub S) U ≤ dgap (d.onSub S) T + dgap (e.onSub T) U := by
    rw [add_onSub]
    refine le_trans (dgap_triangle ?_ ?_) (add_le_add (e.dgap_onSub_le l) le_rfl)
    · rwa [liftCut_onSub, e.liftCut_onSub]
    · rw [liftCut_onSub]
      exact (liftCut_mono ts).trans h
  have total : dgap S U = dgap S T + dgap T U := by
    rw [dgap_of_le (ut.trans ts), dgap_of_le ts, dgap_of_le ut]
    ring
  linarith [redGap_balance d S T, redGap_balance e T U, redGap_balance (d+e) S U]

lemma redGap_top_bot (X : A.C) : d.redGap (⊤ : Subobject X) ⊥ = deg (d.red X) := by
  rw [redGap, onSub_top, bot_sup_eq, dgap_of_le le_top, subdeg_top, deg_quot]

end Depth

namespace Shift

variable (v : Shift A)

/-- Local degree gap: local length of S mod T (i.e., mod intersection).
Just like `dgap`, intended when `liftCut S ≤ liftCut T`. -/
def localGap (S T : Subobject X) : ℝ := ⨆ s, (v s).redGap S T

def localLength (X : A.C) : ℝ := ⨆ s, deg ((v s).red X)

lemma localGap_push (f : X ⟶ Y) (S : Subobject X) (U : Subobject Y) :
    v.localGap (S.push f) U = v.localGap S (U.pull f) := by
  simp only [localGap, Depth.redGap_push]

lemma localGap_zero (h : S ≤ T) : v.localGap S T = 0 := by
  simp [localGap, Depth.redGap_zero _ h]

lemma localGap_nonneg (S T : Subobject X) : 0 ≤ v.localGap S T :=
  Real.iSup_nonneg (fun _ => Depth.redGap_nonneg ..)

lemma localGap_le (h : liftCut S ≤ liftCut T) : v.localGap S T ≤ dgap S T :=
  ciSup_le (fun s => (v s).redGap_le h)

private lemma redGap_bdd (h : liftCut S ≤ liftCut T) :
    BddAbove (Set.range fun s => (v s).redGap S T) :=
  ⟨dgap S T, Set.forall_mem_range.mpr fun s => (v s).redGap_le h⟩

lemma redGap_le_localGap (h : liftCut S ≤ liftCut T) (s : ℝ) :
    (v s).redGap S T ≤ v.localGap S T := le_ciSup (v.redGap_bdd h) s

lemma tendsto_localGap (h : liftCut S ≤ liftCut T) :
    Tendsto (fun s => (v s).redGap S T) atTop (𝓝 (v.localGap S T)) :=
  tendsto_atTop_ciSup (fun _ _ le => Depth.redGap_mono (v.monotone le) S T) (v.redGap_bdd h)

lemma localGap_right (h : liftCut S ≤ liftCut T) (tu : T ≤ U) :
    v.localGap S U ≤ v.localGap S T :=
  ciSup_le (fun s => ((v s).redGap_right S tu).trans (v.redGap_le_localGap h s))

lemma localGap_chain (ts : T ≤ S) (ut : U ≤ T) (h : liftCut S ≤ liftCut U) :
    v.localGap S U = v.localGap S T + v.localGap T U := by
  have h₁ := h.trans (liftCut_mono ut)
  have h₂ := (liftCut_mono ts).trans h
  refine le_antisymm (ciSup_le fun s => ((v s).redGap_chain_le ts ut).trans
    (add_le_add (v.redGap_le_localGap h₁ s) (v.redGap_le_localGap h₂ s))) ?_
  refine le_of_tendsto ((v.tendsto_localGap h₁).add (v.tendsto_localGap h₂)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  refine ((v s).le_redGap_chain (v s) ts ut h).trans ?_
  rw [← v.map_add hs hs]
  exact v.redGap_le_localGap h _

lemma localGap_sup (S T : Subobject X) : v.localGap (S ⊔ T) T = v.localGap S T := by
  simp only [localGap, Depth.redGap_sup]

lemma localGap_inf (S T : Subobject X) : v.localGap S (S ⊓ T) = v.localGap S T := by
  simp only [localGap, Depth.redGap_inf]

lemma localGap_filtration (ts : T ≤ S) (h : liftCut S ≤ liftCut U) :
    v.localGap S U = v.localGap S (T ⊔ U) + v.localGap T U := by
  have e : (S ⊔ U) = S ⊔ (T ⊔ U) := by rw [← sup_assoc, sup_eq_left.mpr ts]
  rw [← v.localGap_sup S U, v.localGap_chain (sup_le_sup ts le_rfl) le_sup_right
    (by rw [liftCut_sup]; exact sup_le h le_rfl), e, localGap_sup, localGap_sup]

lemma localGap_left (h : liftCut S ≤ liftCut U) (ts : T ≤ S) :
    v.localGap T U ≤ v.localGap S U := by
  rw [v.localGap_filtration ts h]
  exact le_add_of_nonneg_left (v.localGap_nonneg ..)

lemma localGap_mono {S' T' : Subobject X} (h : liftCut S ≤ liftCut T)
    (hs : S' ≤ S) (ht : T ≤ T') :
    v.localGap S' T' ≤ v.localGap S T :=
  (v.localGap_right ((liftCut_mono hs).trans h) ht).trans (v.localGap_left h hs)

lemma localGap_triangle (h : liftCut S ≤ liftCut T) (k : liftCut T ≤ liftCut U) :
    v.localGap S U ≤ v.localGap S T + v.localGap T U := by
  have g : liftCut (S ⊔ T) ≤ liftCut T := by rw [liftCut_sup]; exact sup_le h le_rfl
  apply (v.localGap_left (g.trans k) le_sup_left).trans
  rw [v.localGap_filtration le_sup_right (g.trans k), ← v.localGap_sup S T]
  exact add_le_add (v.localGap_right g le_sup_left) le_rfl

lemma localGap_full {s : ℝ} (h : (v s).onSub S ≤ T) :
    v.localGap S T = dgap S T := by
  have l : liftCut S ≤ liftCut T := (v s).liftCut_onSub S ▸ liftCut_mono h
  exact le_antisymm (v.localGap_le l)
    (((v s).redGap_of_paid h).ge.trans (v.redGap_le_localGap l s))

lemma localGap_invisible {d : Depth A} (cop : ∀ s, (v s).Coprm d) (h : d.onSub S ≤ T) :
    v.localGap S T = 0 := by
  refine le_antisymm (ciSup_le fun s => ?_) (v.localGap_nonneg ..)
  have le := ((cop s).symm.onSub_sup S).ge.trans (sup_le_sup h le_rfl)
  exact (dgap_zero le).le

lemma localGap_balance (h : liftCut S ≤ liftCut T) (s : ℝ) :
    v.localGap S T = (v s).redGap S T + v.localGap ((v s).onSub S) T := by
  rw [v.localGap_filtration ((v s).onSub_le S) h, v.localGap_full (s := s) le_sup_left,
      sup_comm, Depth.redGap]

lemma localGap_annihilated (h : liftCut S ≤ liftCut T) (s : ℝ) :
    v.localGap ((v s).onSub S) T = 0 ↔ v.localGap S T = (v s).redGap S T := by
  rw [v.localGap_balance h s, add_eq_left]

lemma localGap_top (X : A.C) : v.localGap (⊤ : Subobject X) ⊥ = v.localLength X := by
  simp only [localGap, localLength, Depth.redGap_top_bot]

lemma localLength_quot (S : Subobject X) : v.localLength S.quot = v.localGap ⊤ S := by
  have h := v.localGap_push S.proj ⊤ ⊥
  rwa [Subobject.push_top, Subobject.image_eq_top_iff.mpr inferInstance, localGap_top,
    Subobject.pull_proj_bot] at h

lemma localGap_subquot (S T : Subobject X) :
    v.localGap S T = v.localLength (T.pull S.arrow).quot := by
  rw [localLength_quot, ← localGap_push, Subobject.push_arrow_top]

/-- This ensures `localGap_subquot` computes the local length of a *torsion*
object in the intended situation. -/
lemma subquot_torsion (h : liftCut S ≤ liftCut T) : Torsion (T.pull S.arrow).quot := by
  rw [← liftCut_eq_top, liftCut_pull, ← top_le_iff, ← pushCut_le_iff,
      ← liftCut_top, ← liftCut_push, Subobject.push_arrow_top]
  exact h

lemma localLength_nonneg (X : A.C) : 0 ≤ v.localLength X :=
  v.localGap_top X ▸ v.localGap_nonneg _ _

lemma liftCut_torsion [Torsion X] (S T : Subobject X) : liftCut S ≤ liftCut T := by
  rw [(liftCut_eq_bot S).mpr inferInstance]; exact bot_le

lemma localLength_le (X : A.C) [Torsion X] : v.localLength X ≤ deg X := by
  rw [← localGap_top]; simpa [dgap] using v.localGap_le (liftCut_torsion (X := X) ⊤ ⊥)

lemma tendsto_localLength (X : A.C) [Torsion X] :
    Tendsto (fun s => deg ((v s).red X)) atTop (𝓝 (v.localLength X)) := by
  simpa only [Depth.redGap_top_bot, localGap_top] using
    v.tendsto_localGap (liftCut_torsion (X := X) ⊤ ⊥)

lemma localLength_fst (f : X ⟶ Y) [Mono f] :
    v.localLength X = v.localGap (imageSubobject f) ⊥ := by
  rw [← Subobject.push_top, localGap_push, Subobject.pull_bot,
      Subobject.kernel_eq_bot_iff.mpr inferInstance, localGap_top]

lemma localLength_snd (g : X ⟶ Y) [Epi g] :
    v.localLength Y = v.localGap ⊤ (kernelSubobject g) := by
  rw [← Subobject.pull_bot, ← localGap_push, Subobject.push_top,
      Subobject.image_eq_top_iff.mpr inferInstance, localGap_top]

lemma localLength_exact {Z : A.C} [Torsion Y]
    (f : X ⟶ Y) [Mono f] (g : Y ⟶ Z) [Epi g]
    (h : imageSubobject f = kernelSubobject g) :
    v.localLength Y = v.localLength X + v.localLength Z := by
  rw [v.localLength_fst f, v.localLength_snd g, h, ← localGap_top, add_comm]
  exact v.localGap_chain le_top bot_le (liftCut_torsion ..)

lemma localLength_iso (e : X ≅ Y) : v.localLength X = v.localLength Y := by
  rw [v.localLength_fst e.hom, Subobject.image_eq_top_iff.mpr inferInstance, localGap_top]

lemma localLength_full {s : ℝ} (h : (v s).Kills X) : v.localLength X = deg X := by
  rw [← localGap_top, v.localGap_full (s := s)]
  · simp [dgap]
  · rw [Depth.onSub_top]
    exact ((v s).kills_iff_down.mp h).le

lemma localLength_tensor (X Y : A.C) [Torsion X] [Bundle Y] :
    v.localLength (X ⊗ Y) = v.localLength X * mass Y := by
  apply tendsto_nhds_unique (v.tendsto_localLength _)
  refine ((v.tendsto_localLength _).mul_const (mass Y)).congr (fun s => ?_)
  rw [deg_iso ((v s).redLeft X Y), deg_tensor_right,
    mass_eq_zero.mpr (inferInstance : Torsion ((v s).red X)), zero_mul, zero_add]

end Shift

namespace Arith
variable [Shifts A] (F : Level)

lemma sum_localGap_le (h : liftCut S ≤ liftCut T) (W : Finset (Place F)) :
    ∑ w ∈ W, (A.shiftAt F w).localGap S T ≤ dgap S T := by
  apply le_of_tendsto (tendsto_finsetSum W (fun w _ => (A.shiftAt F w).tendsto_localGap h))
  apply Eventually.of_forall
  intro s
  rw [← Depth.redGap_sum (fun _ _ _ _ ne => A.shiftAt_coprm F ne s s)]
  exact Depth.redGap_le _ h

lemma summable_localGap (h : liftCut S ≤ liftCut T) :
    Summable (fun w => (A.shiftAt F w).localGap S T) :=
  summable_of_sum_le (fun _ => Shift.localGap_nonneg ..) (sum_localGap_le F h)

lemma tsum_localGap_le (h : liftCut S ≤ liftCut T) :
    ∑' w, (A.shiftAt F w).localGap S T ≤ dgap S T :=
  (summable_localGap F h).tsum_le_of_sum_le (sum_localGap_le F h)

variable {F} {P : Pole}

lemma hasSum_redGap (h₀ : 0 ≤ P) (hp : P.IsPin) (hl : P.AtLevel F) (S T : Subobject X) :
    HasSum (fun w => (A.shiftAt F w (P.down F w)).redGap S T)
      ((A.depth P).redGap S T) := by
  let W := (P.finite_support_down F).toFinset
  have g (w) (hw : w ∉ W) : P.down F w = 0 := by simpa [W] using hw
  rw [A.depth_eq_sum h₀ hp hl W g,
      Depth.redGap_sum (fun _ _ _ _ ne => A.shiftAt_coprm F ne _ _)]
  refine hasSum_sum_of_ne_finset_zero (fun w hw => ?_)
  rw [g w hw, Shift.map_zero, Depth.redGap_eq, Depth.zero_gap]

lemma localGap_eq_of_paid (h₀ : 0 ≤ P) (hp : P.IsPin) (hl : P.AtLevel F)
    (paid : (A.depth P).onSub S ≤ T) (w : Place F) :
    (A.shiftAt F w).localGap S T = (A.shiftAt F w (P.down F w)).redGap S T := by
  have l : liftCut S ≤ liftCut T := (A.depth P).liftCut_onSub S ▸ liftCut_mono paid
  have le (w) := (A.shiftAt F w).redGap_le_localGap l (P.down F w)
  refine le_antisymm (le_of_not_gt (fun gt => ?_)) (le w)
  have lt := hasSum_lt le gt (hasSum_redGap h₀ hp hl S T) (summable_localGap F l).hasSum
  rw [Depth.redGap_of_paid _ paid] at lt
  exact (tsum_localGap_le F l).not_gt lt

lemma hasSum_localGap_of_paid (h₀ : 0 ≤ P) (hp : P.IsPin) (hl : P.AtLevel F)
    (paid : (A.depth P).onSub S ≤ T) :
    HasSum (fun w => (A.shiftAt F w).localGap S T) (dgap S T) := by
  simp_rw [localGap_eq_of_paid h₀ hp hl paid]
  rw [← Depth.redGap_of_paid _ paid]
  exact hasSum_redGap h₀ hp hl S T

lemma localGap_bound_of_paid [Bundle X] (h₀ : 0 ≤ P) (hp : P.IsPin) (hl : P.AtLevel F)
    (paid : (A.depth P).onSub S ≤ T) {B : Subobject X} (sat : Saturated B)
    (bs : B ≤ S) (bt : B ≤ T) (w : Place F) :
    (A.shiftAt F w).localGap S T ≤
      (size (liftCut S) - size (liftCut B)) * (F.mass w * P.down F w) := by
  rw [localGap_eq_of_paid h₀ hp hl paid, ← A.weight_shiftAt,
      ← Shift.cost_apply _ (Pole.down_nonneg h₀ w)]
  exact Depth.redGap_bound _ sat bs bt

lemma hasSum_localGap_chain (ts : T ≤ S) (ut : U ≤ T) (h : liftCut S ≤ liftCut U)
    (exh : HasSum (fun w => (A.shiftAt F w).localGap S U) (dgap S U)) :
    HasSum (fun w => (A.shiftAt F w).localGap S T) (dgap S T) ∧
    HasSum (fun w => (A.shiftAt F w).localGap T U) (dgap T U) := by
  have h₁ := h.trans (liftCut_mono ut)
  have h₂ := (liftCut_mono ts).trans h
  have sum₁ := (summable_localGap F h₁).hasSum
  have sum₂ := (summable_localGap F h₂).hasSum
  have g : dgap S U = dgap S T + dgap T U := by
    rw [dgap_of_le (ut.trans ts), dgap_of_le ts, dgap_of_le ut]; ring
  simp_rw [Shift.localGap_chain _ ts ut h] at exh
  have eq := ((sum₁.add sum₂).unique exh).trans g
  have le₁ := tsum_localGap_le F h₁
  have le₂ := tsum_localGap_le F h₂
  constructor
  · rw [← le_antisymm le₁ (by linarith)]
    exact sum₁
  · rw [← le_antisymm le₂ (by linarith)]
    exact sum₂

end Arith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
