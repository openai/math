module

public import OAI.NumberTheory.BSD.C04.Ambient.Basic

@[expose] public section

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.Ambient

variable {V : Type*}

structure Surj (A : Ambient V) (B : Ambient V) where
  push : A.L → B.L
  pull : B.L → A.L
  gc : GaloisConnection push pull
  push_pull y : push (pull y) = y
  pull_push' x : pull (push x) = x ⊔ pull ⊥
  gap_pull y z : gap (pull y) (pull z) = gap y z
  ht_pull y : A.ht (pull y) = B.ht y
  localGap_pull v d y z : A.localGap v d (pull y) (pull z) = B.localGap v d y z

namespace Surj

attribute [simp] push_pull

variable {A : Ambient V} {B : Ambient V} {C : Ambient V} {D : Ambient V}

@[ext] theorem ext {P Q : Surj A B} (h : ∀ x, P.push x = Q.push x) : P = Q := by
  have hp : P.push = Q.push := funext h
  have hq : P.pull = Q.pull := funext fun _ => P.gc.u_unique Q.gc h
  cases P; cases Q
  congr

theorem ext_pull {P Q : Surj A B} (h : ∀ x, P.pull x = Q.pull x) : P = Q :=
  ext fun _ => P.gc.l_unique Q.gc h

variable (P : Surj A B)

def ker : A.L := P.pull ⊥

theorem push_surjective : Function.Surjective P.push :=
  fun y => ⟨_, P.push_pull y⟩

theorem pull_injective : Function.Injective P.pull :=
  Function.LeftInverse.injective P.push_pull

theorem push_mono : Monotone P.push := P.gc.monotone_l
theorem pull_mono : Monotone P.pull := P.gc.monotone_u

@[simp] theorem push_bot : P.push ⊥ = ⊥ := P.gc.l_bot
@[simp] theorem pull_bot : P.pull ⊥ = P.ker := rfl

theorem pull_push (x) : P.pull (P.push x) = x ⊔ P.ker :=
  P.pull_push' x

@[simp] theorem ht_ker : A.ht P.ker = 0 := (P.ht_pull ⊥).trans B.ht_bot

@[simp] theorem push_ker : P.push P.ker = ⊥ := P.push_pull _

@[simp] theorem pull_top : P.pull ⊤ = ⊤ := P.gc.u_top
@[simp] theorem push_top : P.push ⊤ = ⊤ := by rw [← P.pull_top, push_pull]

theorem push_le {x y} : P.push x ≤ y ↔ x ≤ P.pull y := P.gc _ _

theorem push_eq_bot {x} : P.push x = ⊥ ↔ x ≤ P.ker :=
  le_bot_iff.symm.trans P.push_le

theorem pull_le_pull {y y'} : P.pull y ≤ P.pull y' ↔ y ≤ y' := by
  rw [← P.push_le, push_pull]

theorem ker_le (y) : P.ker ≤ P.pull y := P.pull_mono bot_le

theorem pull_push_of_le {x} (h : P.ker ≤ x) : P.pull (P.push x) = x := by
  rw [pull_push, sup_eq_left.mpr h]

theorem push_sup (x x') : P.push (x ⊔ x') = P.push x ⊔ P.push x' :=
  P.gc.l_sup

theorem push_iSup {ι : Sort*} (x : ι → A.L) :
    P.push (⨆ i, x i) = ⨆ i, P.push (x i) :=
  P.gc.l_iSup

theorem push_finset_sup {ι : Type*} (s : Finset ι) (x : ι → A.L) :
    P.push (s.sup x) = s.sup (fun i => P.push (x i)) := by
  simp only [Finset.sup_eq_iSup, push_iSup]

theorem pull_sup (y y') : P.pull (y ⊔ y') = P.pull y ⊔ P.pull y' := by
  have h : P.ker ≤ P.pull y ⊔ P.pull y' := (P.ker_le _).trans le_sup_left
  rw [← P.pull_push_of_le h, push_sup, push_pull, push_pull]

theorem pull_inf (y y') : P.pull (y ⊓ y') = P.pull y ⊓ P.pull y' := P.gc.u_inf

theorem pull_iInf {ι : Sort*} (y : ι → B.L) :
    P.pull (⨅ i, y i) = ⨅ i, P.pull (y i) :=
  P.gc.u_iInf

theorem pull_iSup {ι : Sort*} [Nonempty ι] (y : ι → B.L) :
    P.pull (⨆ i, y i) = ⨆ i, P.pull (y i) := by
  inhabit ι
  have h : P.ker ≤ ⨆ i, P.pull (y i) := (P.ker_le _).trans (le_iSup (fun i => P.pull (y i)) default)
  rw [← P.pull_push_of_le h, push_iSup]
  simp

theorem push_inf_pull (x y) : P.push (x ⊓ P.pull y) = P.push x ⊓ y := by
  apply P.pull_injective
  rw [pull_push, pull_inf, pull_push]
  rw [sup_comm x, sup_inf_assoc_of_le _ (P.ker_le y), sup_comm]

theorem len_push (x) : len (P.push x) = gap x P.ker := by
  calc
    _ = gap (P.push x) ⊥ := by simp [gap_eq]
    _ = _ := by rw [← P.gap_pull, pull_push]; simp

theorem len_pull (y) : len (P.pull y) = len y + len P.ker := by
  have h := P.len_push (P.pull y)
  rwa [push_pull, gap_of_ge (P.ker_le _), eq_sub_iff_add_eq, eq_comm] at h

theorem len_ker : len P.ker = total A.L - total B.L := by
  rw [eq_sub_iff_add_eq, add_comm]
  simpa using (P.len_pull ⊤).symm

theorem ker_eq_bot : P.ker = ⊥ ↔ total A.L = total B.L := by
  rw [← len_eq_zero, len_ker, sub_eq_zero]

theorem len_push_add_len_inf_ker (x) :
    len (P.push x) + len (x ⊓ P.ker) = len x := by
  rw [len_push, gap_eq, sub_add_cancel]

theorem overlap_pull (v d y z) :
    A.overlap v d (P.pull y) (P.pull z) =
    B.overlap v d y z + max d 0 * len P.ker := by
  unfold overlap
  rw [len_pull, localGap_pull]
  ring

theorem gap_push (x x') :
    gap (P.push x) (P.push x') ≤ gap x x' := by
  rw [← P.gap_pull, pull_push, pull_push]
  exact gap_sup_right_le ..

theorem ht_push_le (x) : B.ht (P.push x) ≤ A.ht x := by
  rw [← P.ht_pull, P.pull_push]
  have h := A.ht_submod x P.ker
  rw [ht_ker, add_zero] at h
  exact le_trans (le_add_of_nonneg_left (A.ht_nonneg _)) h

theorem dist_push_le (x x') : dist (P.push x) (P.push x') ≤ dist x x' := by
  simp only [dist_eq_d1, d1_eq]
  exact add_le_add (P.gap_push ..) (P.gap_push ..)

theorem continuous_push : Continuous P.push :=
  (show LipschitzWith 1 P.push from lipschitzWith_iff_dist_le_mul.2 (by simpa using P.dist_push_le)).continuous

theorem isometry_pull : Isometry P.pull := by
  simp [isometry_iff_dist_eq, dist_eq_d1, d1_eq, gap_pull]

theorem isPush : ShaFiniteness.Push 1 P.push where
  nonneg := zero_le_one
  bot := P.push_bot
  top := P.push_top
  gap_le y z := by rw [one_mul]; exact P.gap_push ..

/-- Pushforward on flags. -/
def flag : ShaFiniteness.F A.L → ShaFiniteness.F B.L := ShaFiniteness.pushF P.push

theorem cut_flag (f t) : cut (P.flag f) t = P.push (cut f t) :=
  P.isPush.cut_pushF f t

theorem scut_flag (f t) : scut (P.flag f) t = P.push (scut f t) := by
  simp only [scut, cut_flag]
  rw [push_iSup]
  exact iSup_congr (fun _ => (P.push_iSup _).symm)

theorem flag_mono : Monotone P.flag := P.isPush.pushF_mono

theorem flag_sup (f g) : P.flag (f ⊔ g) = P.flag f ⊔ P.flag g :=
  P.isPush.pushF_sup_of_sup P.push_sup f g

theorem flag_zero : P.flag 0 = 0 := P.isPush.pushF_zero
theorem flag_shift (f t) : P.flag (shift f t) = shift (P.flag f) t :=
  P.isPush.pushF_shift ..
theorem flag_dil (s f) : P.flag (dil s f) = dil s (P.flag f) :=
  P.isPush.pushF_dil ..

variable (A) in
def id : Surj A A where
  push x := x
  pull x := x
  gc _ _ := Iff.rfl
  push_pull _ := rfl
  pull_push' x := (sup_bot_eq x).symm
  gap_pull _ _ := rfl
  ht_pull _ := rfl
  localGap_pull _ _ _ _ := rfl

@[simp] theorem id_push (x) : (id A).push x = x := rfl
@[simp] theorem id_pull (x) : (id A).pull x = x := rfl
@[simp] theorem id_ker : (id A).ker = ⊥ := rfl
@[simp] theorem id_flag (f) : (id A).flag f = f := ShaFiniteness.pushF_id f

def comp (Q : Surj B C) (P : Surj A B) : Surj A C where
  push x := Q.push (P.push x)
  pull z := P.pull (Q.pull z)
  gc x z := Q.push_le.trans P.push_le
  push_pull _ := by rw [push_pull, push_pull]
  pull_push' x := by
    rw [pull_push, pull_sup, pull_push, sup_assoc, sup_eq_right.mpr (P.ker_le _)]
    rfl
  gap_pull _ _ := by rw [gap_pull, gap_pull]
  ht_pull _ := by rw [ht_pull, ht_pull]
  localGap_pull _ _ _ _ := by rw [localGap_pull, localGap_pull]

@[simp] theorem id_comp : (id B).comp P = P := ext fun _ => rfl
@[simp] theorem comp_id : P.comp (id A) = P := ext fun _ => rfl

theorem comp_assoc (R : Surj C D) (Q : Surj B C) (P : Surj A B) :
    (R.comp Q).comp P = R.comp (Q.comp P) := ext fun _ => rfl

theorem comp_injective : Function.Injective (fun Q : Surj B C => Q.comp P) := by
  intro Q R e
  apply ext
  rintro y
  obtain ⟨x,rfl⟩ := P.push_surjective y
  exact congrArg (fun f => f.push x) e

theorem comp_push (Q : Surj B C) (P : Surj A B) (x) : (Q.comp P).push x = Q.push (P.push x) := rfl
theorem comp_pull (Q : Surj B C) (P : Surj A B) (z) : (Q.comp P).pull z = P.pull (Q.pull z) := rfl
theorem comp_ker (Q : Surj B C) (P : Surj A B) : (Q.comp P).ker = P.pull Q.ker := rfl
theorem comp_flag (Q : Surj B C) (P : Surj A B) (f) : (Q.comp P).flag f = Q.flag (P.flag f) := by
  apply cut_ext
  intro t
  rw [cut_flag, cut_flag, cut_flag, comp_push]

variable (R : Surj A C) (h : P.ker ≤ R.ker)

/-- Descend through a surjection contained in the kernel. -/
def desc (h : P.ker ≤ R.ker) : Surj B C where
  push y := R.push (P.pull y)
  pull z := P.push (R.pull z)
  gc y z := by
    rw [R.push_le, ← P.pull_le_pull, pull_push_of_le _ (h.trans (R.ker_le z))]
  push_pull z := by
    rw [P.pull_push_of_le (h.trans (R.ker_le z)), push_pull]
  pull_push' y := by
    rw [pull_push, push_sup, push_pull]
    rfl
  gap_pull _ _ := by
    rw [← P.gap_pull, P.pull_push_of_le (h.trans (R.ker_le _)),
      P.pull_push_of_le (h.trans (R.ker_le _)), gap_pull]
  ht_pull _ := by
    rw [← P.ht_pull, P.pull_push_of_le (h.trans (R.ker_le _)), ht_pull]
  localGap_pull _ _ _ _ := by
    rw [← P.localGap_pull, P.pull_push_of_le (h.trans (R.ker_le _)),
      P.pull_push_of_le (h.trans (R.ker_le _)), localGap_pull]

theorem desc_push (y) : (P.desc R h).push y = R.push (P.pull y) := rfl
theorem desc_pull (z) : (P.desc R h).pull z = P.push (R.pull z) := rfl
theorem desc_ker : (P.desc R h).ker = P.push R.ker := rfl

theorem desc_comp : (P.desc R h).comp P = R := by
  apply ext_pull
  intro z
  rw [comp_pull, desc_pull, P.pull_push_of_le (h.trans (R.ker_le _))]

theorem desc_push_push (x) : (P.desc R h).push (P.push x) = R.push x := by
  rw [← comp_push, desc_comp]

theorem desc_flag_flag (f) : (P.desc R h).flag (P.flag f) = R.flag f := by
  rw [← comp_flag, desc_comp]

theorem desc_ker_eq_bot (h : P.ker = R.ker) : (P.desc R h.le).ker = ⊥ := by
  rw [desc_ker, ← h, push_ker]

/-- Inverting a surjection with trivial kernel. -/
def inv (h : P.ker = ⊥) : Surj B A := P.desc (id A) (by simp [h])

theorem inv_push (h y) : (P.inv h).push y = P.pull y := rfl
theorem inv_pull (h x) : (P.inv h).pull x = P.push x := rfl
theorem inv_comp (h) : (P.inv h).comp P = id A := P.desc_comp ..
theorem comp_inv (h) : P.comp (P.inv h) = id B := ext P.push_pull
theorem inv_ker (h) : (P.inv h).ker = ⊥ := P.push_bot

/-- Package as rank-lattice isomorphism in the case of trivial kernel. -/
def iso (h : P.ker = ⊥) : ShaFiniteness.RIso A.L B.L where
  toOrderIso := {
    toFun := P.push
    invFun := P.pull
    right_inv := P.push_pull
    left_inv _ := P.pull_push_of_le (by simp [h])
    map_rel_iff' := by
      intro x y
      change P.push x ≤ P.push y ↔ _
      rw [push_le, P.pull_push_of_le (by simp [h])]
  }
  len_eq x := by
    change len (P.push x) = _
    simp [len_push, h, gap_eq]

theorem iso_apply (h x) : P.iso h x = P.push x := rfl
theorem iso_symm_apply (h y) : (P.iso h).symm y = P.pull y := rfl

end Surj

variable (A : Ambient V)

/-- The quotient by any cut of height zero. -/
def q (x) (h : A.ht x = 0) : Surj A (A.above x h) where
  push := toAbove x
  pull := Subtype.val
  gc _ z := ⟨fun h => le_sup_left.trans h, fun h => sup_le h z.property⟩
  push_pull z := Subtype.ext (sup_eq_left.mpr z.property)
  pull_push' _ := rfl
  ht_pull _ := rfl
  gap_pull _ _ := (ShaFiniteness.gap_Ici ..).symm
  localGap_pull _ _ _ _ := rfl

theorem q_push (x h y) : (A.q x h).push y = toAbove x y := rfl
theorem q_pull (x h y) : (A.q x h).pull y = y.1 := rfl
@[simp] theorem q_ker (x h) : (A.q x h).ker = x := rfl

namespace Surj

variable {A} {B : Ambient V} (P : Surj A B)

/-- Induced surjection from a quotient of the source. -/
def fromAbove (x) (h : A.ht x = 0) (hx : x ≤ P.ker) :
    Surj (A.above x h) B := (A.q x h).desc P hx

theorem fromAbove_push (x h hx u) : (P.fromAbove x h hx).push u = P.push u.1 := rfl
theorem fromAbove_comp (x h hx) : (P.fromAbove x h hx).comp (A.q x h) = P := desc_comp ..
theorem fromAbove_ker (x h hx) : (P.fromAbove x h hx).ker.1 = P.ker := sup_eq_left.mpr hx
theorem fromAbove_ker_eq_bot (x h) (hx : x = P.ker) :
    (P.fromAbove x h hx.le).ker = ⊥ := desc_ker_eq_bot (A.q x h) P hx

/-- Rank-lattice isomorphism from the quotient by the kernel. -/
def aboveIso (x) (hx : x = P.ker) :
    ShaFiniteness.RIso (Set.Ici x) B.L :=
  (P.fromAbove x (by rw [hx,ht_ker]) hx.le).iso (P.fromAbove_ker_eq_bot x _ hx)

theorem aboveIso_apply (x hx u) : P.aboveIso x hx u = P.push u.1 := rfl

theorem coe_aboveIso_symm_apply (x hx y) :
    ((P.aboveIso x hx).symm y).1 = P.pull y :=
  sup_eq_left.mpr (hx.le.trans (P.ker_le _))

end Surj
end OAI.NumberTheory.BSD.C04.Ambient
