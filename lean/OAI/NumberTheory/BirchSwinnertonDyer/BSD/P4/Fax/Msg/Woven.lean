module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Audio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FiSensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsAvail

/-!
# Woven compatibility on sensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat
open scoped Kronecker


variable {R : Realization} [R.World] {ℓ : Nat.Primes} {I : Type}

abbrev uu (x : Wrd I) := WW.Weave.rUnit x

def fan (m : Msg) (i : I) (s : Cut ℝ) (c : ℝ) (d : ℕ) :=
  ((WOp.weave (uu 1)).comp (m.op i s c d)).comp
    (WOp.weave (uu _).symm)

variable {m : Msg} {i : I} {s : Cut ℝ} {c : ℝ} {d : ℕ}

lemma keys_fan :
    (m.fan i s c d).keys = [.glob,m.key i s,.glob] := by
  rw [fan,WOp.keys_comp,WOp.keys_comp,op_keys]; rfl

lemma cost_fan : (m.fan i s c d).cost = 0 := by rw [fan,WOp.cost_comp,WOp.cost_comp,op_cost]; simp


private lemma pad_unit {A : Type*} [Semiring A] {x y : Wrd I} (F : Matrix y.ι x.ι A) :
    F.submatrix (uu y).e (uu x).e = F ⊗ₖ 1 := by
  ext ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩
  rw [Matrix.kroneckerMap_apply,Matrix.one_apply_eq,mul_one]
  rfl

lemma fan_test (p : Nat.Primes) (n) (g) :
    (m.fan i s c d).testMat p n g =
      ((m.op i s c d).testMat p n g).submatrix (uu (m.word i c)).e (uu 1).e := by
  have w {x y : Wrd I} (v : WW.Weave x y) :
      (WOp.weave v).testMat p n g = v.mat.castInt _ := by ext; simp [WOp.testMat]
  rw [fan,WOp.testMat_comp,WOp.testMat_comp,w,w,
    WW.Weave.mul_cast_mat, WW.Weave.cast_mat_mul]
  rfl

variable [Finite I] [LinearOrder I]

lemma fan_ready (S : Sense R ℓ I) (p : m.Paid d) (e : ℓ ≠ m.p) :
    (m.fan i s c d).Ready S :=
  (((WOp.weave_avail _).ready S).comp (m.op_ready _ _ _ _ _ p e)).comp
    ((WOp.weave_avail _).ready S)


lemma weave_send (S : Sense R ℓ I) {ps} (p : m.Paid d) (e : ℓ ≠ m.p)
    (h : m.Dials S ps i s) (c : ℝ) :
    S.slotWeave (uu 1) ps ≫ m.send S ps i c d =
      (((m.fan i s c d).eval S ps).relax (by rw [cost_fan]; simp)).nat ≫
        S.slotWeave (uu (m.word i c)) ps := by
  have heard : (m.fan i s c d).Heard S ps :=
    ⟨fan_ready S p e,by rw [keys_fan]; simp; exact h.listens⟩
  have v (x) : Visible (m.pinScene i) (S.slotWeave (uu x) ps)
      (fun _ => (uu x).mat.castInt _) :=
    Visible.coeff (WOp.weave_avail _) (.inl rfl)
  apply Visible.eq (accurate e h.listens)
    ((v 1).comp (visible_send p e h.listens c (scene_pin ..)))
    ((Visible.eval heard _ _).comp (v _))
  · intro g _
    erw [fan_test,WW.Weave.cast_mat_mul,WW.Weave.mul_cast_mat]
    ext u z
    rw [Matrix.submatrix_apply,Matrix.submatrix_apply,Matrix.submatrix_apply]
    simp
    rfl
  · rw [keys_fan]
    simp [show m.pinScene i .glob from .inl rfl]

variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
  {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}
  (S : Sense R ℓ I)
  (e : I ↪ K) (l : J ↪ K) (h : S.B.Sub e C) (k : B.Sub l C)
  (hd : Disjoint S.B.s B.s)


private lemma pt_paste {I : Type} [Finite I] [LinearOrder I]
    {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {P : Type*} [Category* P] [Abelian P] [HasVectors P]
    {X Y Z W : Sh I T P} {r : X ⟶ Y} {s : Y ⟶ Z}
    {k : X ⟶ W} {u : W ⟶ Z} (e : r ≫ s = k ≫ u)
    {x : Pt X} {w : Pt W}
    (d : w = x.ap k) : (x.ap r).ap s = w.ap u := by
  rw [d,← Pt.ap_comp,← Pt.ap_comp,e]

private lemma pt_nat {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    {T U : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {P Q : Type*} [Category* P] [Abelian P] [HasVectors P]
    [Category* Q] [Abelian Q] [HasVectors Q]
    {X Y : Sh I T P} {Z W : Sh J U Q} (F : Pt Y → Pt W)
    {a : Sat X Y 0} {b : Sat Z W 0} {x : Pt X} {z : Pt Z}
    (h : F (a.pt x) ≤ b.pt z) : F (x.ap a.nat) ≤ z.ap b.nat := by
  rwa [Sat.ap_nat,Sat.ap_nat]

lemma woven_send {ps qs} (g : m.Loaded s c d)
    (u : m.Dials S ps i s) (v : m.Dials (S.withB C) qs (e i) s)
    (rx : ∀ x, QSlot.Regular (S.X x) ps)
    (rz : ∀ x, QSlot.Regular ((S.withB C).X x) qs)
    (a : (S.stack e l h k hd 1 1).Descends ps [] qs)
    (b : (S.stack e l h k hd (m.word i c) 1).Descends ps [] qs)
    (x y) :
    (S.woven e l h k hd a (uu 1) x y).ap (m.send (S.withB C) qs (e i) c d) =
      S.woven e l h k hd b (uu (m.word (e i) c)) (x.ap (m.send S ps i c d)) y := by
  by_cases n : ℓ = m.p
  · subst ℓ
    obtain ⟨z,p⟩ := g.clear
    rw [send_here u.flood p, send_here v.flood p]
    exact S.woven_tints e l h k hd a b _ _ (rx _) (rx _) (by simp) (rz _) (rz _)
      u.flood.moored v.flood.moored (S.tints_puff ..) ((S.withB C).tints_puff ..)
      (pad_unit _) x y

  have zone : (m.key i s).zone.WFAt ℓ :=
    (WKey.wfAt_zone ..).mpr ((WKey.wfAt_pin ..).mpr (by simpa using Ne.symm n))
  rewrite [send_op g.paid n u.listens s]
  unfold Sense.woven
  refine pt_paste (weave_send _ g.paid n v c) (Pt.eq_of_le ?_ rfl)
  refine pt_nat (fun z => ((S.stack _ _ _ _ _ _ _).qslot b).pt z y) ?_
  exact S.pt_eval_stack_left_le e l h k hd (rx _) (by simp) a b zone
    (by rwa [WKey.scuts_zone]) (by rwa [WKey.reaxis_zone,WKey.scuts_zone])
    (m.op_ready _ _ _ _ _ g.paid n) (fan_ready _ g.paid n)
    (by rw [op_keys]; simpa using WZone.fits_zone (m.key i s))
    (by erw [keys_fan,WKey.reaxis_zone]; simp; exact WZone.fits_zone (m.key (e i) s))
    (by intro _ _; exact (fan_test ..).trans (pad_unit _)) _ _ (by simp) x y


private lemma weave_π {x y : Wrd I} (w : WW.Weave x y) (ps) :
    S.slotWeave w [] ≫ QSlot.π _ ps = QSlot.π _ ps ≫ S.slotWeave w ps := by
  have h : (WOp.weave w).Heard S [] := ⟨(WOp.weave_avail w).ready S, by simp⟩
  unfold Sense.slotWeave
  rw [← h.qslot_eval (ps := ps),← Sat.relax_qslot,Sat.nat_qslot]
  exact (QSlot.π_map ..).symm

lemma woven_π {x : Wrd I} {z : Wrd J} {t : Wrd K}
    (w : WW.Weave (x.reaxis e * z.reaxis l) t)
    {ps qs} (a : (S.stack e l h k hd x z).Descends ps [] qs) (r p) :
    (S.woven e l h k hd (Stack.nil_descends _) w r p).ap (QSlot.π _ qs) =
      S.woven e l h k hd a w (r.ap (QSlot.π _ ps)) p := by
  exact pt_paste (weave_π _ w qs) (by
    rw [Stack.nil_qslot]
    have h := ((S.stack e l h k hd x z).natRel_π a).pt r p
    erw [QSlot.π_nil,Pt.ap_id] at h
    exact h.symm)


lemma woven_cast {ps qs} (g : m.Loaded s c d)
    (u : m.Dials S ps i s) (v : m.Dials (S.withB C) qs (e i) s)
    (rx : ∀ x, QSlot.Regular (S.X x) ps)
    (rz : ∀ x, QSlot.Regular ((S.withB C).X x) qs)
    (a : (S.stack e l h k hd 1 1).Descends ps [] qs)
    (b : (S.stack e l h k hd (m.word i c) 1).Descends ps [] qs)
    (x y) :
    (S.woven e l h k hd (Stack.nil_descends _) (uu 1) x y).ap
        (m.castOn (S.withB C) qs (e i) c d) =
      S.woven e l h k hd b (uu (m.word (e i) c)) (x.ap (m.castOn S ps i c d)) y := by
  unfold castOn
  rewrite [Pt.ap_comp, Pt.ap_comp]
  refine (congrArg (Pt.ap (m.send _ _ _ c d)) (woven_π S e l h k hd (uu 1) a x y)).trans ?_
  exact woven_send S e l h k hd g u v rx rz a b _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
