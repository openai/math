module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Hub

/-!
# Moving snapshots
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable {R : Realization} {n m : ℕ} {I : Type} [Finite I] {p : Nat.Primes}

abbrev moveAt (g : R.Γ) : Equiv.Perm (At R m) :=
  (R.modAction m).endPerm g

abbrev moveSub (g : R.Γ) :
    Subobject (Power (R.Wmod m) I) ≃o Subobject (Power (R.Wmod m) I) :=
  (((R.modAction m).act g).power I).sub

lemma move_picture (g : R.Γ) (x : At R m) :
    moveSub g (picture x) = picture (moveAt g x) :=
  ((R.modAction m).act g).sub_graphRel _

lemma move_push (g : R.Γ) (d : m ∣ n) (A : Subobject (Power (R.Wmod n) I)) :
    moveSub g (A.push (powerMap _ (R.trans d))) =
      (moveSub g A).push (powerMap _ (R.trans d)) := by
  unfold moveSub
  rw [Relabel.Iso.sub_push (((R.modAction n).act g).power I),
    Relabel.Iso.power_powerMap, conj_trans]

lemma move_pull (g : R.Γ) (d : m ∣ n) (A : Subobject (Power (R.Wmod m) I)) :
    moveSub g (A.pull (powerMap _ (R.trans d))) =
      (moveSub g A).pull (powerMap _ (R.trans d)) := by
  unfold moveSub
  rw [Relabel.Iso.sub_pull _ (((R.modAction m).act g).power I),
    Relabel.Iso.power_powerMap, conj_trans]

lemma preserves_move (g : R.Γ) (x : At R m) (A : Subobject (Power (R.Wmod m) I)) :
    Preserves (moveAt g x).asHom (moveSub g A) ↔ Preserves x.asHom A :=
  ((R.modAction m).act g).preserves_iff _ _

lemma edefect_moveSub (g : R.Γ) (A B : Subobject (Power (R.Wmod m) I)) :
    edefect (moveSub g A) (moveSub g B) = edefect A B := by
  have t (A B : Subobject (Power (R.Wmod m) I)) :
      edefect A B = h A.part B.part := erk_proj_eq A B
  simp [t, moveSub, Relabel.Iso.h_part]

lemma edist_moveSub (g : R.Γ) (A B : Subobject (Power (R.Wmod m) I)) :
    edist (moveSub g A) (moveSub g B) = edist A B := by
  simp only [edist_eq_edefect_add, edefect_moveSub]

lemma moveAt_mul (g h : R.Γ) (x : At R m) :
    moveAt (g * h) x = moveAt g (moveAt h x) := by
  rw [moveAt, map_mul]; rfl

lemma moveAt_one (x : At R m) : moveAt (R := R) 1 x = x := by
  rw [moveAt, map_one]; rfl

lemma moveAt_inv (g : R.Γ) :
    moveAt (m := m) (g⁻¹) = (moveAt g)⁻¹ := map_inv _ _

lemma moveSub_mul (g h : R.Γ) (A : Subobject (Power (R.Wmod m) I)) :
    moveSub (g * h) A = moveSub g (moveSub h A) :=
  ((R.modAction m).power I).sub_mul _ _ _

lemma moveSub_one (A : Subobject (Power (R.Wmod m) I)) :
    moveSub (R := R) 1 A = A :=
  ((R.modAction m).power I).sub_one _

lemma moveSub_inv (g : R.Γ) :
    moveSub (m := m) (I := I) (g⁻¹) = (moveSub g).symm :=
  OrderIso.ext <| by
    have h := congrArg DFunLike.coe (map_inv ((R.modAction m).power I).subPerm g)
    exact h

/-! ## Moving words -/
-- Moving a word preserves rationality and tameness.

variable (R)

lemma part_QL (g : R.Γ) : (R.archAction.act g).part R.W.QL = R.W.QL := by
  have e : R.W.QL = ⨆ n : {n : ℕ // 0 < n}, R.W.L.preimage (n.val • 𝟙 _) := by
    ext U x
    rw [Lat.QL_iff, Part.iSup_apply]
    simp
  rw [e, _root_.map_iSup]
  refine iSup_congr fun n ↦ ?_
  rw [Relabel.Iso.part_preimage _ (R.archAction.act g), R.part_W_L, map_nsmul,
      Relabel.Iso.conj_id]

lemma D_move (g : R.Γ) (f : End R.W.arch) :
    Lat.D R.W R.W (R.archAction.oper g f).asHom = Lat.D R.W R.W f.asHom := by
  unfold Lat.D
  have e := (R.archAction.act g).h_part R.W.L (R.W.L.preimage f.asHom.hom)
  rw [Relabel.Iso.part_preimage _ (R.archAction.act g), R.part_W_L] at e
  exact e.trans (by simp)

lemma rational_move (g : R.Γ) {f : End R.W.arch}
    (hf : Lat.Rational R.W R.W f.asHom) :
    Lat.Rational R.W R.W (R.archAction.oper g f).asHom where
  ne_top := by rw [D_move]; exact hf.ne_top
  maps := by
    have t := ((R.archAction.act g).part.le_iff_le).mpr hf.maps
    rwa [Relabel.Iso.part_preimage _ (R.archAction.act g), part_W_L, part_QL] at t

variable {R}

def shiftWord (g : R.Γ) (f : Word R) : Word R :=
  End.of (show R.W ⟶ R.W from
    ⟨_, rational_move R g (f := arch R f) f.asHom.rational⟩)

theorem arch_shiftWord (g : R.Γ) (f : Word R) :
    arch R (shiftWord g f) = R.archAction.operPerm g (arch R f) := rfl

def wordPerm (R : Realization) : R.Γ →* Equiv.Perm (Word R) where
  toFun g :=
    { toFun := shiftWord g
      invFun := shiftWord g⁻¹
      left_inv _ := arch_injective R (by
        rw [arch_shiftWord, arch_shiftWord, map_inv]; exact Equiv.symm_apply_apply _ _)
      right_inv _ := arch_injective R (by
        rw [arch_shiftWord, arch_shiftWord, map_inv]; exact Equiv.apply_symm_apply _ _) }
  map_one' := Equiv.ext fun f =>
    (show shiftWord 1 f = _ from arch_injective R (by rw [arch_shiftWord, map_one]; rfl))
  map_mul' g h := Equiv.ext fun f =>
    (show shiftWord (g * h) f = shiftWord g (shiftWord h f) from
      arch_injective R (by rw [arch_shiftWord, arch_shiftWord, arch_shiftWord, map_mul]; rfl))

abbrev moveWord (g : R.Γ) : Equiv.Perm (Word R) := wordPerm R g

lemma moveWord_mul (g h : R.Γ) (f : Word R) :
    moveWord (g * h) f = moveWord g (moveWord h f) := by rw [moveWord, map_mul]; rfl

lemma moveWord_one (f : Word R) : moveWord (R := R) 1 f = f := by rw [moveWord, map_one]; rfl

lemma moveWord_inv (g : R.Γ) : moveWord g⁻¹ = (moveWord g)⁻¹ := map_inv _ _

lemma arch_moveWord (g : R.Γ) (f : Word R) :
    arch R (moveWord g f) = R.archAction.oper g (arch R f) := rfl

section
open Ban

theorem ocost_arch (g : R.Γ) (x : End R.W.arch) :
    ocost (R.archAction.oper g x).asHom = ocost x.asHom := by
  funext t
  exact ((R.archAction.reiso g).ocost_arrow (R.archAction.reiso g) x.asHom t).trans (by simp)

theorem continuous_arch (g : R.Γ) : Continuous (R.archAction.oper g) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  change Tendsto (fun y ↦ (R.archAction.oper g y).asHom) _ (𝓝 (R.archAction.oper g x).asHom)
  rw [tendsto_iff_ocost]
  change ∀ t, Tendsto (fun y ↦ ocost (R.archAction.oper g y - R.archAction.oper g x).asHom t) _ _
  simp only [← map_sub, ocost_arch]
  exact tendsto_iff_ocost.mp (show Tendsto End.coeHom (𝓝 x) (𝓝 x.coeHom) from tendsto_id)

end

lemma Word.tame_move (g : R.Γ) {f : Word R} (h : f.asHom.IsTame) :
    (moveWord g f).asHom.IsTame := by
  refine Lat.Tame.of_le h (fun _ t ↦ ?_) (fun m _ _ ↦ ?_)
  · exact (congrFun (ocost_arch g (arch R f)) t).le
  · change Lat.D R.W R.W (m • R.archAction.oper g (arch R f)).asHom ≤ _
    rw [← map_nsmul, D_move]
    exact le_rfl

theorem Standard.move (g : R.Γ) {f : Word R} (h : Standard f) :
    Standard (moveWord g f) := R.paint_operator_move g h

theorem move_disc (g : R.Γ) (f : Word R) :
    moveSub g (disc f) = disc (moveWord g f) := by
  rw [moveSub, disc, Relabel.Iso.sub_pull _ ((R.archAction.act g).power Bool),
    Relabel.Iso.sub_graphRel, Relabel.Iso.power_powerMap, conj_wincl]
  rfl

theorem move_snap (g : R.Γ) (m : ℕ) (f : Word R) :
    moveSub g (snap m f) = snap m (moveWord g f) := by
  rw [snap, move_push, move_disc]; rfl

theorem Integral.move (g : R.Γ) {f : Word R} (h : Integral f) :
    Integral (moveWord g f) := by
  let x : At R 0 := End.of (show R.Wmod 0 ⟶ R.Wmod 0 from f.asHom.disc h)
  refine ⟨(moveAt g x).asHom, ?_⟩
  let d := (R.modAction 0).act g
  let a := R.archAction.act g
  change d.conj d x.asHom ≫ R.wincl = R.wincl ≫ a.conj a f.asHom.arch.hom
  have eq : d.conj a R.wincl = R.wincl := R.conj_wincl g
  rw [← eq, ← Relabel.Iso.conj_comp, ← Relabel.Iso.conj_comp]
  exact congrArg _ (f.asHom.hasDisc h)

theorem ink_move (g : R.Γ) (m : ℕ) {f : Word R} (h : Integral f) :
    ink m (h.move g) = moveAt g (ink m h) := by
  have t : picture (ink m (h.move g)) = picture (moveAt g (ink m h)) := by
    rw [← snap_ink, ← move_snap, snap_ink _ h, move_picture]
  exact graphRel_injective t

/-! ## Coils and approximation -/

def Coil.move (κ : Coil R p) (g : R.Γ) : Coil R p where
  entry j := moveAt g (κ.entry j)
  red h := by rw [moveAt, red_modAction, κ.red h]

lemma Coil.entry_move (κ : Coil R p) (g : R.Γ) (j) :
    (κ.move g).entry j = moveAt g (κ.entry j) := rfl

lemma Coil.move_one (κ : Coil R p) : κ.move 1 = κ :=
  Coil.ext (funext fun _ => moveAt_one _)

lemma Coil.move_mul (κ : Coil R p) (g h : R.Γ) :
    κ.move (g * h) = (κ.move h).move g :=
  Coil.ext (funext fun _ => moveAt_mul ..)

lemma Coil.Acts.move (g : R.Γ) {κ : Coil R p} {f : Word R} (h : κ.Acts f) :
    (κ.move g).Acts (moveWord g f) := by
  intro j
  rw [← move_snap, h j, move_picture]; rfl

lemma CloseTo.move (g : R.Γ) {μ : ℕ → ℕ} {a b : ∀ i, Bin R (μ i)}
    (h : CloseTo μ a b) :
    CloseTo μ (fun i => moveSub g (a i)) (fun i => moveSub g (b i)) := by
  simp_rw [CloseTo, loss, edist_moveSub]
  exact h

lemma Tracks.move (g : R.Γ) {P Q : ∀ j : ℕ, Bin R (p.val ^ j) → Prop} {κ : Coil R p}
    (h : Tracks P κ)
    (hq : ∀ j A, P j A → Q j (moveSub g A)) :
    Tracks Q (κ.move g) := by
  obtain ⟨k,a,h,t,c⟩ := h
  refine ⟨k,fun i => moveSub g (a i),fun i => hq _ _ (h i),t,?_⟩
  simpa only [Coil.entry_move, move_picture] using c.move g

lemma Shadows.move (g : R.Γ) {P Q : ∀ q : Nat.Primes, ∀ j : ℕ, Bin R (q.val^j) → Prop}
    {f : Word R} (h : Shadows P f)
    (hq : ∀ q j A, P q j A → Q q j (moveSub g A)) :
    Shadows Q (moveWord g f) := by
  obtain ⟨q,k,a,h,t,c⟩ := h
  refine ⟨q,k,fun i => moveSub g (a i),fun i => hq _ _ _ (h i),t,?_⟩
  simpa only [move_snap] using c.move g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
