module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Transfer.Hull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ReductionLocal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
open P2

open P2.H _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory BSD.SharedCat
open scoped SimpleScore

variable {A : Arith} [Shifts A] {V N : A.C} {k : Knob} {s : Stage k} {K : Level}
    {Y α : Type} [AddCommGroup Y] {b : BinGame s K Y}

set_option maxHeartbeats 50000
namespace Transfer
attribute [-simp] End.one_def End.mul_def

open SimpleScore
open scoped RHom

variable {X M : A.C} {m : Mask V N α b} {ι : Type} [Fintype ι]

/-!
# Local congruence for rational motions

In particular, a pair of motions intertwined under translation
in a projected sense (`Lock`) can be multiplied while keeping
the intertwining.
-/

section
omit [Shifts A]
variable {d : Depth A} {f g f' g' : RHom M M}

/-- Congruence after depth reduction. -/
structure Agree (d : Depth A) (f g : RHom M M) : Prop where
  lv : f.Valid d.zone
  rv : g.Valid d.zone
  eq : f.red d = g.red d

namespace Agree

lemma refl (h : f.Valid d.zone) : Agree d f f := ⟨h,h,rfl⟩

@[symm]
lemma symm (h : Agree d f g) : Agree d g f := ⟨h.rv,h.lv,h.eq.symm⟩

lemma trans (h : Agree d f g) (h' : Agree d g g') : Agree d f g' :=
  ⟨h.lv,h'.rv,h.eq.trans h'.eq⟩

variable [Bundle M]

lemma mul (h : Agree d f g) (h' : Agree d f' g') : Agree d (f*f') (g*g') :=
  ⟨h.lv.mul h'.lv, h.rv.mul h'.rv, by rw [RHom.red_mul h.lv h'.lv,
    RHom.red_mul h.rv h'.rv, h.eq, h'.eq]⟩

lemma add (h : Agree d f g) (h' : Agree d f' g') : Agree d (f+f') (g+g') :=
  ⟨h.lv.add h'.lv, h.rv.add h'.rv, by rw [RHom.red_add h.lv h'.lv,
    RHom.red_add h.rv h'.rv, h.eq, h'.eq]⟩

lemma sum {ι : Type} (s : Finset ι) {f g : ι → RHom M M}
    (h : ∀ i, Agree d (f i) (g i)) :
    Agree d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl (M := M) (.zero d.zone)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

variable (X) [Bundle X]

lemma left (h : Agree d f g) : Agree d (f.left X) (g.left X) :=
  ⟨h.lv.left X, h.rv.left X, by rw [RHom.red_left h.lv, RHom.red_left h.rv, h.eq]⟩

end Agree

/-- Translated intertwining after projecting onto the low half. -/
structure Lock (d : Depth A) (p H : RHom M M) (U W : RIso M M) : Prop where
  west : U.Valid d.zone
  east : W.Valid d.zone
  half : p * W.hom * p = p * W.hom
  square : Agree d (p * H * U.hom) (p * W.hom * H)

variable [Bundle M]

namespace Lock
variable {p H : RHom M M} {U W U' W' : RIso M M}

lemma steady (p2 : p*p = p) (hp : p.Valid d.zone) (hh : H.Valid d.zone)
    (hv : U.Valid d.zone)
    (hc : Commute U.hom p) (hk : Commute U.hom H) :
    Lock d p H U U where
  west := hv
  east := hv
  half := by rw [← hc.eq, mul_assoc, p2]
  square := by
    rw [mul_assoc, ← hk.eq, ← mul_assoc]
    exact Agree.refl ((hp.mul hv.hom).mul hh)

/-- Compose the pairs. The intertwining multiplies thanks to triangularity. -/
lemma mul (hp : p.Valid d.zone) (h : Lock d p H U W) (h' : Lock d p H U' W') :
    Lock d p H (U*U') (W*W') where
  west := h.west.mul h'.west
  east := h.east.mul h'.east
  half := by
    rw [RIso.mul_hom, ← mul_assoc, ← h.half, mul_assoc _ p, mul_assoc _ (p*_),
      h'.half]

  square := by
    have two := (Agree.refl (hp.mul h.east.hom)).mul h'.square
    simp only [← mul_assoc, h.half] at two
    simpa only [RIso.mul_hom, ← mul_assoc] using
      (h.square.mul (Agree.refl h'.west.hom)).trans two

lemma left (X : A.C) [Bundle X] (h : Lock d p H U W) :
    Lock d (p.left X) (H.left X) (U.left X) (W.left X) where
  west := h.west.left X
  east := h.east.left X
  half := by simp only [RIso.left_hom, ← RHom.left_mul, h.half]
  square := by
    simp only [RIso.left_hom, ← RHom.left_mul]
    exact h.square.left X

end Lock

end

namespace Hull

variable [Bundle M] [Bundle X]
variable (r : Hull m X) (B : Blocks ι (End M)) (a : ι → α → Y)
variable {d : Depth A} {p H : RHom M M} {U W : RIso M M}

lemma ship_lock (p2 : p*p = p) (hp : p.Valid d.zone) (hh : H.Valid d.zone)
    (bp : ∀ i, Commute p (B.rat.p i)) (bh : ∀ i, Commute H (B.rat.p i))
    (h : Lock d p H U W) :
    Lock d (p.left X) (H.left X) (r.ship B a U) (r.ship B a W) := by
  have cp : Commute (p.left X) (r.helm B a).hom :=
    B.commute_left_map_console _ bp
  have ch : Commute (H.left X) (r.helm B a).hom :=
    B.commute_left_map_console _ bh
  have ok := r.valid_helm B a d.zone
  have pp : p.left X * p.left X = p.left X := by rw [← RHom.left_mul, p2]
  rw [ship_apply, ship_apply]
  refine Lock.mul (hp.left X) (Lock.mul (hp.left X) ?_ (h.left X))
    (Lock.steady pp (hp.left X) (hh.left X) ok cp.symm ch.symm)
  exact Lock.steady pp (hp.left X) (hh.left X) ok.symm
    (RIso.commute_inv_of_commute_hom cp).symm
    (RIso.commute_inv_of_commute_hom ch).symm

/-- Local commutation with a console modulo depth.
Each component commutes if the corresponding site projector does. -/
lemma agree_helm {D : RHom M M}
    (ha : ∀ i, Agree d (D * B.rat.p i) (B.rat.p i * D)) :
    Agree d (D.left X * (r.helm B a).hom) ((r.helm B a).hom * D.left X) := by
  rw [helm, Blocks.map_console_control, Blocks.control_def, Finset.sum_mul, Finset.mul_sum]
  apply Agree.sum
  intro i
  rw [Blocks.whisker_rat_p, ← mul_assoc, ← (RHom.commute_right_left _ _).eq,
    mul_assoc, mul_assoc, ← RHom.left_mul, ← RHom.left_mul]
  exact .mul (.refl ((RHom.Valid.map ..).right _)) ((ha i).left X)

/-- Away from bad rows where we discard the result, a controlled
spectator motion still just acts on the spectator modulo depth. -/
lemma agree_discard {J : RHom M M}
    (hj : ∀ i, Commute J (B.rat.p i))
    (ha : ∀ i, Agree d (J * U.hom * B.rat.p i) (B.rat.p i * (J * U.hom))) :
    Agree d (J.left X * (r.ship B a U).hom) ((J * U.hom).left X) := by
  have h : Commute (J.left X) (r.helm B a).inv :=
    RIso.commute_inv_of_commute_hom (e := r.helm B a) (B.commute_left_map_console _ hj)
  have g := (Agree.refl (r.valid_helm B a d.zone).inv).mul (r.agree_helm B a ha)
  simp only [← mul_assoc, RIso.inv_mul_hom, one_mul, RHom.left_mul, ← h.eq] at g
  simpa only [ship_apply, RIso.mul_hom, RIso.left_hom, ← mul_assoc, RHom.left_mul]

end Hull

section
omit [Shifts A]

variable (F : SimpleScore (Cut X)) (s t u v : RIso X X)

/-- Multiplying pairs, with the right target able to pass both left motions. -/
lemma gap_mul (hst : Commute s t) (hut : Commute u t) :
    ((s*t) ▶ᵣ F).d₁ ((u*v) ▶ᵣ F) ≤
      (s ▶ᵣ F).d₁ (u ▶ᵣ F) + (t ▶ᵣ F).d₁ (v ▶ᵣ F) := by
  refine (d₁_triangle _ ((u*t) ▶ᵣ F) _).trans_eq (congrArg₂ _ ?_ ?_)
  · rw [hst.eq, hut.eq, RIso.act_mul, RIso.act_mul, RIso.d₁_act]
  · rw [RIso.act_mul, RIso.act_mul, RIso.d₁_act]

lemma gap_inv (h : Commute s t) :
    (s⁻¹ ▶ᵣ F).d₁ (t⁻¹ ▶ᵣ F) = (s ▶ᵣ F).d₁ (t ▶ᵣ F) := by
  rw [← RIso.d₁_act (s*t), ← RIso.act_mul, ← RIso.act_mul, mul_inv_cancel_right,
    h.eq, mul_inv_cancel_right, d₁_comm]

/-- When moving the gates through a list of transfers, we needn't assume
commutation among the transfers. -/
lemma gap_mul_gate (hsv : Commute s v) (huv : Commute u v) :
    ((s*t) ▶ᵣ F).d₁ ((u*v) ▶ᵣ F) ≤
      (s ▶ᵣ F).d₁ (u ▶ᵣ F) + (t ▶ᵣ F).d₁ (v ▶ᵣ F) := by
  rw [d₁_comm, d₁_comm (s ▶ᵣ F), d₁_comm (t ▶ᵣ F)]
  exact gap_mul F u v s t huv hsv

end


open Limits in
omit [Shifts A] in
/-- Losing a small row space after applying a motion.
If levels are respected after such a loss, d₁ cost is bounded accordingly. -/
lemma discarded [Torsion X] (U : X ≅ X) (E : X ⟶ X)
    {c : ℝ} (hc : 0 < c) {f : SimpleScore (Subobject X)} (h0 : 0 ≤ f)
    (h1 : f ≤ SimpleScore.const c)
    (hm : f.Maps (U.hom ≫ (𝟙 X - E)) f) :
    (f.move U).d₁ f ≤ 2 * c * size (imageSubobject E) := by
  let err := (ind (imageSubobject E)).scale c
  have pos : 0 ≤ err := by
    intro t
    rw [level_zero, level_scale _ hc, level_ind]
    split
    · rw [_root_.ite_eq_left (div_nonpos_of_nonpos_of_nonneg ‹_› hc.le)]
    · exact bot_le
  have sub : f.move U ≤ f ⊔ err := by
    intro t
    rw [level_move, level_sup, level_scale _ hc, level_ind]
    by_cases ht : t ≤ c
    · split
      · simp
      rw [_root_.ite_eq_left ((div_le_iff₀ hc).mpr (by simpa))]
      rw [show U.hom = (U.hom ≫ (𝟙 X - E)) + (U.hom ≫ E) by simp]
      refine (Subobject.push_add_le ..).trans (sup_le_sup (hm _) ?_)
      rw [Subobject.push_comp]
      exact Subobject.push_le_image ..
    · have := h1 t
      rw [level_const, _root_.ite_eq_right ht, le_bot_iff] at this
      rw [this, Subobject.push_bot]
      exact bot_le
  rw [d₁_trace_sup, trace_move_torsion]
  have h := trace_mono (le_inf h0 pos)
  rw [trace_zero] at h
  have eq : err.trace = c * size (imageSubobject E) := by rw [trace_scale _ hc.le, trace_ind]
  linarith only [trace_modular f err, h, eq, trace_mono (sup_le sub le_sup_left)]

end Transfer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
