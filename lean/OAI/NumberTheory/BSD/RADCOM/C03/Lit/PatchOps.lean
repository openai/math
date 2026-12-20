module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Patch
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-! # Patch operations -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Budget Mold Mold.Mat

variable (W : Coh) [W.Coords] {r : RP} {S : Zone r} {h k c d : ℝ}
variable {X Y Z T : Mold} {A A' : X.Mat Y}

lemma patch_add (p : 0 ≤ h) (ha : A.Local S c) (ha' : A'.Local S c) :
    W.patch S h c (A+A') = W.patch S h c A + W.patch S h c A' := by
  obtain ⟨_,m⟩ := ha.masked p
  obtain ⟨_,n⟩ := ha'.masked p
  apply W.patch_eq (m.add n)
  rw [W.lit.map_add m.gl n.gl]
  exact (W.specializes_patch p m).add (W.specializes_patch p n) (W.extended r)

lemma patch_zero (S : Zone r) (p : 0 ≤ h) (c : ℝ)
    (hx : X.Good ⊤) (hy : Y.Good ⊤) (e : X.grade = Y.grade) :
    W.patch S h c (0 : X.Mat Y) =
      ((W.place r).red h (W.lit.obj X)).zero
        ((W.place r).red h ((W.place r).shift c (W.lit.obj Y))) := by
  have z : (0 : X.Mat Y).Local S c := local_zero hx hy e
  have i := W.patch_add p z z
  rw [add_zero] at i
  chase only [i,W.patch_on S h c (0 : X.Mat Y)]

lemma patch_neg (p : 0 ≤ h) (ha : A.Local S c) :
    W.patch S h c (-A) = -W.patch S h c A := by
  have i := W.patch_add p ha ha.neg
  rw [add_neg_cancel, W.patch_zero S p c ha.src ha.tgt ha.grade] at i
  chase only [i,W.patch_on S h c A,W.patch_on S h c (-A)]

lemma patch_sub (p : 0 ≤ h) (ha : A.Local S c) (ha' : A'.Local S c) :
    W.patch S h c (A-A') = W.patch S h c A - W.patch S h c A' := by
  rw [sub_eq_add_neg, W.patch_add p ha ha'.neg, W.patch_neg p ha']
  rfl

lemma patch_eq_zero (p : 0 ≤ h) (ha : A.Local S (c-h)) :
    W.patch S h c A =
      ((W.place r).red h (W.lit.obj X)).zero
        ((W.place r).red h ((W.place r).shift c (W.lit.obj Y))) := by
  rw [← W.patch_zero S p c ha.src ha.tgt ha.grade]
  exact W.patch_congr p (ha.mono (sub_le_self _ p)) (by simpa using ha.low)

lemma patch_comp {B : Z.Mat X} (p : 0 ≤ h) (ha : A.Local S c) (hb : B.Local S d) :
    W.patch S h (c+d) (A ⊚ₘ B) =
      (W.place r).shiftArr d (W.patch S h c A) ⊚ W.patch S h d B := by
  obtain ⟨_,m⟩ := ha.masked p
  obtain ⟨_,n⟩ := hb.masked p
  apply W.patch_eq (m.comp n p)
  rw [W.lit.map_comp m.gl n.gl, add_comm c d, Place.shift_add]
  exact ((W.specializes_patch p m).shift (W.extended r) (W.place r) d).comp
    (W.specializes_patch p n) (W.extended r)

lemma patch_ten {B : Z.Mat T} (p : 0 ≤ h) (ha : A.Local S c) (hb : B.Local S d) :
    W.patch S h (c+d) (A.ten B) = W.patch S h c A * W.patch S h d B := by
  obtain ⟨_,m⟩ := ha.masked p
  obtain ⟨_,n⟩ := hb.masked p
  apply W.patch_eq (m.ten n p)
  rw [W.lit.map_ten m.gl n.gl, W.lit.obj_mul, W.lit.obj_mul, ← Place.shift_mul_shift]
  exact (W.specializes_patch p m).mul (W.specializes_patch p n) (W.extended r)

lemma patch_comp_zero {B : Z.Mat X} (p : 0 ≤ h) (ha : A.Local S c) (hb : B.Local S 0) :
    W.patch S h c (A ⊚ₘ B) = W.patch S h c A ⊚ W.patch S h 0 B := by
  simpa using W.patch_comp p ha hb

lemma patch_ten_zero {B : Z.Mat T} (p : 0 ≤ h) (ha : A.Local S c) (hb : B.Local S 0) :
    W.patch S h c (A.ten B) = W.patch S h c A * W.patch S h 0 B := by
  simpa using W.patch_ten p ha hb

lemma patch_specializes (S : Zone r) (ha : A.Global ⊤)
    (hl : A.Local (⊤ : Zone r) c) {g : W.C.Arr}
    (s : (W.place r).Specializes h (W.lit.obj X) ((W.place r).shift c (W.lit.obj Y))
      (W.lit.map A) g) :
    W.patch S h c A =
      W.project S ((W.place r).red h ((W.place r).shift c (W.lit.obj Y))) ⊚ g :=
  W.patch_of_model (Models.self ha hl) s

lemma patch_specializes_zero (S : Zone r) (ha : A.Global ⊤)
    (hl : A.Local (⊤ : Zone r) 0) {g : W.C.Arr}
    (s : (W.place r).Specializes h (W.lit.obj X) (W.lit.obj Y) (W.lit.map A) g) :
    W.patch S h 0 A = W.project S ((W.place r).red h (W.lit.obj Y)) ⊚ g := by
  simpa using W.patch_specializes S ha hl (g := g) (by simpa)

lemma patch_id (S : Zone r) (p : 0 ≤ h) (hx : X.Good ⊤) :
    W.patch S h 0 X.id = W.project S ((W.place r).red h (W.lit.obj X)) := by
  have s := (W.place r).specializes_id p (W.lit.bundle hx)
  rw [← W.lit.map_id hx] at s
  rwₒ [W.patch_specializes_zero S (global_id hx) (local_id hx) s, Arr.comp_id]

lemma patch_id_top (r : RP) (p : 0 ≤ h) (hx : X.Good ⊤) :
    W.patch (⊤ : Zone r) h 0 X.id = ((W.place r).red h (W.lit.obj X)).id := by
  rw [W.patch_id _ p hx, W.project_top ((W.place r).killed_red p _).isLocal]

lemma patch_paid (p : 0 ≤ h) (ha : A.Good ⊤)
    (hp : Pays (c • Bill.atRP r) (entries A)) :
    W.patch (⊤ : Zone r) h c A =
      (W.place r).redArr h
        (W.lift (W.lit.obj X) ((W.place r).shift c (W.lit.obj Y)) (W.lit.map A)) := by
  have i := W.lit.integral ha (by simp) hp
  rw [W.lit_line, ← Place.shift] at i
  exact (W.specializes_patch_top p (ha.global hp)
    (ha.loc hp (by simp))).unique (i.specializes (W.place r) p)

lemma patch_paid_zero (r : RP) (p : 0 ≤ h) (ha : A.Good ⊤) (hp : Pays 0 (entries A)) :
    W.patch (⊤ : Zone r) h 0 A =
      (W.place r).redArr h (W.lift (W.lit.obj X) (W.lit.obj Y) (W.lit.map A)) := by
  simpa using W.patch_paid (r := r) (c := 0) p ha (by simpa)

lemma patch_down (p : 0 ≤ k) (le : k ≤ h) (ha : A.Local S c) :
    W.patch S k c A ⊚ (W.place r).down h k (W.lit.obj X) =
      (W.place r).down h k ((W.place r).shift c (W.lit.obj Y)) ⊚ W.patch S h c A := by
  obtain ⟨_,m⟩ := ha.masked (p.trans le)
  exact (W.specializes_patch (p.trans le) m).down
    (W.specializes_patch p (m.down le)) (W.extended r) le

lemma red_patch (p : 0 ≤ k) (le : k ≤ h) (ha : A.Local S c) :
    (W.place r).redArr k (W.patch S h c A) = W.patch S k c A := by
  obtain ⟨_,m⟩ := ha.masked (p.trans le)
  exact (W.patch_eq (m.down le)
    ((W.specializes_patch (p.trans le) m).red (W.extended r) p le)).symm

lemma patch_down_zero (p : 0 ≤ k) (le : k ≤ h) (ha : A.Local S 0) :
    W.patch S k 0 A ⊚ (W.place r).down h k (W.lit.obj X) =
      (W.place r).down h k (W.lit.obj Y) ⊚ W.patch S h 0 A := by
  simpa using W.patch_down p le ha

lemma patch_step (p : 0 ≤ h) (ha : A.Local S c) (le : c ≤ d) :
    W.patch S h d A =
      (W.place r).step c d ((W.place r).red h (W.lit.obj Y)) ⊚ W.patch S h c A := by
  obtain ⟨_,m⟩ := ha.masked p
  apply W.patch_eq (m.mono le)
  have s := (W.place r).specializes_step (W.place r) p (W.lit.bundle ha.tgt) le
  have i := s.comp (W.specializes_patch p m) (W.extended r)
  rwa [Place.redArr_step,Arr.id_comp] at i
  exact W.lit.map_tgt _

lemma patch_shift_on (S : Zone r) (h c : ℝ) (A : X.Mat Y) :
    W.patch S h c A :ₒ (W.place r).red h (W.lit.obj X) ⟶
      (W.place r).shift c ((W.place r).red h (W.lit.obj Y)) := by
  rw [← Place.red_shift]
  exact W.patch_on ..

namespace Map
variable {W} {V : Coh} [V.Coords] (F : W.Map V) [F.Coords]

lemma patch (p : 0 ≤ h) (ha : A.Local S c) :
    F.c.arr (W.patch S h c A) = V.patch S h c A := by
  obtain ⟨_,m⟩ := ha.masked p
  have s := (W.specializes_patch p m).push (F.place r)
  rw [(F.place r).shift, F.lit_obj ha.src, F.lit_obj ha.tgt, F.lit_map m.gl] at s
  exact (V.patch_eq m s).symm

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
