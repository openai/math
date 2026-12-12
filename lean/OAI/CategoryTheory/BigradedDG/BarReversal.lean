import OAI.CategoryTheory.BigradedDG.BarInterchange

/-!
Reversal exchanges the modules over the opposite semicategory. The chain isomorphism carries a
Koszul sign for reversing the word and a sign depending on its length.
-/

namespace OAI.CategoryTheory.BigradedDG.BarReversal

open OAI.Algebra.BigradedComplex
noncomputable section

/-- Opposite exchanges arm data and reverses cylinder pairs. -/
abbrev opposite (I : Semicategory) : Semicategory :=
  { Obj := I.Obj, homComplex := fun b a => I.homComplex a b, comp := fun a b c => (I.comp c b a).braided
    assoc' := @fun a b c d z y x => @I.op.assoc' a b c d z y x }

abbrev opBar (M : BarData) : BarData where
  D := opposite M.D
  R := {
    C := M.L.C
    act := fun a b => (M.L.act b a).braided
    assoc' := by
      intro a b c z y x
      exact Pairing.braided_assoc (M.D.comp c b a) _ _ _
        (fun _ _ _ => (M.L.assoc' ..).symm) x y z
  }
  L := {
    C := M.R.C
    act := fun a b => (M.R.act b a).braided
    assoc' := by
      intro a b c z y x
      exact Pairing.braided_assoc (M.R.act b a) _ _ _
        (fun _ _ _ => (M.R.assoc' ..).symm) x y z
  }

variable (M : BarData)
abbrev T := M.L.T
abbrev U := (opBar M).L.T

abbrev SplitLayer (m n : ℕ) := tensorSum (U M m) (T M n)

abbrev pair (m n : ℕ) (a : M.Obj) :
    Pairing (U M m a) (T M n a) (SplitLayer M m n) := TensorSum.wrap _ _ a
abbrev putR (m : ℕ) (a b : M.Obj) :
    Pairing (M.D.homComplex a b) (U M m b) (U M (m+1) a) :=
  (opBar M).L.cons m b a
abbrev putL (n : ℕ) (a b : M.Obj) := M.L.cons n a b

lemma splitLayer_induction {m n} (p : SplitLayer M m n → Prop) (z)
    (h : ∀ (a : M.Obj) x y, p ((pair M m n a).e x y))
    (u : p 0)
    (a : ∀ x y, p x → p y → p (x+y)) : p z :=
  TensorSum.induction p z u h a

def transferHead (m n : ℕ) : Hom (SplitLayer M m (n+1)) (SplitLayer M (m+1) n) :=
  TensorSum.cases fun b => M.L.head
    (fun a => (putR M m a b).braided)
    (pair M (m+1) n)

lemma transferHead_apply {a b m n i j x y} (k)
    (hx : x ∈ (M.D.homComplex a b).G i)
    (hy : y ∈ (U M m b).G j) :
    transferHead M m n ((pair M m (n+1) b).e y ((putL M n a b).e x k)) =
      koszulSign i j • ((pair M (m+1) n a).e ((putR M m a b).e x y) k) := by
  rw [transferHead]
  dsimp only [putL, pair]
  rw [TensorSum.cases_wrap, M.L.head_cons, Pairing.braided_apply (putR M m a b) hx hy, map_smul]
  rfl

def restoreHead (m n : ℕ) : Hom (SplitLayer M (m+1) n) (SplitLayer M m (n+1)) :=
  TensorSum.cases fun a =>
    ((opBar M).L.head
      (fun (b : M.Obj) => (putL M n a b).braided)
      (fun b => (pair M m (n+1) b).braided)).braided

lemma restoreHead_apply {a b m n i j l x y k}
    (hx : x ∈ (M.D.homComplex a b).G i)
    (hy : y ∈ (U M m b).G j)
    (hk : k ∈ (T M n a).G l) :
    restoreHead M m n ((pair M (m+1) n a).e ((putR M m a b).e x y) k) =
      koszulSign i j • ((pair M m (n+1) b).e y ((putL M n a b).e x k)) := by
  let f (b) := (putL M n a b).braided
  let g := fun b => (pair M m (n+1) b).braided
  let Q := (opBar M).L.head f g
  rw [restoreHead]
  refine (TensorSum.cases_wrap (B:=T M n) (fun a => _) _ _ _).trans ?_
  change Q.braided.e ((putR M m a b).e x y) k = _
  rw [Q.braided_apply hk ((putR M m a b).deg hx hy)]; dsimp only [Q]; rw [(opBar M).L.head_cons]
  change koszulSign l (i+j) • (pair M m (n+1) b).braided.e ((putL M n a b).braided.e k x) y = _
  rw [(putL M n a b).braided_apply hx hk, map_smul _ _ _,LinearMap.smul_apply,
      Pairing.braided_apply _ hy ((putL M n a b).deg hx hk), smul_smul, smul_smul]
  rw [koszulSign_add, koszulSign_add, koszulSign_comm l i, koszulSign_comm l j, koszulSign_comm i j,
    show koszulSign i l * koszulSign j l * koszulSign i l * (koszulSign j i * koszulSign j l) = koszulSign j i from ?_]
  calc
    _ = (koszulSign i l * koszulSign i l) * (koszulSign j l * koszulSign j l) * koszulSign j i := by ring
    _ = _ := by rw [koszulSign_sq,koszulSign_sq]; simp

lemma transferHead_restoreHead {m n} (x) : transferHead M m n (restoreHead M m n x) = x := by
  induction x using splitLayer_induction with
  | u => simp
  | a => simp [*]
  | h a x k =>
    induction x using (opBar M).L.cons_induction with
    | _add =>
      simp [map_add, LinearMap.add_apply, *]
    | _zero => simp
    | _cons b x y =>
      induction x using (M.D.homComplex a b).cx.toGrading.induction with
      | A => simp [map_add, LinearMap.add_apply, *]
      | H i x hx =>
        induction y using (U M m b).cx.toGrading.induction with
        | A => simp [*]
        | H j y hy =>
          induction k using (T M n a).cx.toGrading.induction with
          | A => simp [*]
          | H l k hk =>
            rw [restoreHead_apply M hx hy hk, CochainMap.map_smul, transferHead_apply M k hx hy, smul_smul, koszulSign_sq, one_smul]

lemma restoreHead_transferHead {m n} (x) : restoreHead M m n (transferHead M m n x) = x := by
  induction x using splitLayer_induction with
  | u => simp
  | a => simp [*]
  | h b y x =>
    induction x using M.L.cons_induction with
    | _add => simp [*]
    | _zero => simp
    | _cons a x k =>
      induction x using (M.D.homComplex a b).cx.toGrading.induction with
      | A => simp [*]
      | H i x hx =>
        induction y using (U M m b).cx.toGrading.induction with
        | A => simp [*]
        | H j y hy =>
          induction k using (T M n a).cx.toGrading.induction with
          | A => simp [*]
          | H l k hk =>
            rw [transferHead_apply M k hx hy, CochainMap.map_smul, restoreHead_apply M hx hy hk, smul_smul, koszulSign_sq, one_smul]

lemma bijective_transferHead {m n} : Function.Bijective (transferHead M m n) :=
  ⟨Function.LeftInverse.injective (restoreHead_transferHead M),
   Function.RightInverse.surjective (transferHead_restoreHead M)⟩

end

end OAI.CategoryTheory.BigradedDG.BarReversal

namespace OAI.CategoryTheory.BigradedDG.BarReversal

open OAI.Algebra.BigradedComplex
noncomputable section

variable (M : BarData)

def dropR (m n : ℕ) : Hom (SplitLayer M (m+1) n) (SplitLayer M m n) :=
  TensorSum.cases fun a => (pair M m n a).arg₁ ((opBar M).L.τ m a)

def dropL (m n : ℕ) : Hom (SplitLayer M m (n+1)) (SplitLayer M m n) :=
  TensorSum.cases fun a => (pair M m n a).arg₂ (M.L.τ n a)

def face (m n : ℕ) : Hom (SplitLayer M m (n+1)) (SplitLayer M m n) :=
  ((dropR M m n).comp (transferHead M m n)).sub (dropL M m n)

lemma dropR_pair {a m n} (x y) :
    dropR M m n ((pair M (m+1) n a).e x y) =
      (pair M m n a).e ((opBar M).L.τ m a x) y := by
  rw [dropR]; refine (TensorSum.cases_wrap (B:=T M n) _ _ _ _).trans rfl
lemma dropL_pair {a m n} (x y) :
    dropL M m n ((pair M m (n+1) a).e x y) =
      (pair M m n a).e x (M.L.τ n a y) := by
  rw [dropL]; refine (TensorSum.cases_wrap (B:=T M (n+1)) _ _ _ _).trans rfl

lemma face_apply {m n} (x) : face M m n x =
    dropR M m n (transferHead M m n x) - dropL M m n x := by
  unfold face; rw [CochainMap.sub_apply, CochainMap.comp_apply]

def seam (m n : ℕ) : Hom (SplitLayer M m (n+1)) (SplitLayer M m n) :=
  TensorSum.cases fun b =>
    M.L.head (fun a => ((opBar M).L.TailAction m b a).braided) (pair M m n)

lemma seam_pair {a b m n i j x y} (k)
    (hx : x ∈ (M.D.homComplex a b).G i)
    (hy : y ∈ (U M m b).G j) :
    seam M m n ((pair M m (n+1) b).e y ((putL M n a b).e x k))
      = koszulSign i j • ((pair M m n a).e (((opBar M).L.TailAction m b a).e x y) k) := by
  rw [seam]; dsimp only [putL, pair]
  rw [TensorSum.cases_wrap, M.L.head_cons,
    Pairing.braided_apply ((opBar M).L.TailAction m b a) hx hy, map_smul]
  rfl

lemma transferHead_dropR {m n} (x) :
    dropR M (m+1) n (transferHead M (m+1) n x) =
      seam M (m+1) n x - transferHead M m n (dropR M m (n+1) x) := by
  induction x using splitLayer_induction with
  | u => simp
  | a => simp only [CochainMap.map_add, *]; abel
  | h b y x =>
    induction x using M.L.cons_induction with
    | _zero => simp
    | _add => simp only [map_add,CochainMap.map_add, *]; abel
    | _cons a x k =>
      induction x using (M.D.homComplex a b).cx.toGrading.induction with
      | A =>
        simp only [map_add, LinearMap.add_apply, CochainMap.map_add, *]; abel
      | H i x hx =>
        induction y using (U M (m+1) b).cx.toGrading.induction with
        | A =>
          simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]; abel
        | H j y hy =>
          rw [transferHead_apply M k hx hy, CochainMap.map_smul,dropR_pair,
            (opBar M).L.τ_cons, seam_pair M k hx hy, dropR_pair,
            transferHead_apply M k hx (show ((opBar M).L.τ m b y) ∈ (U M m b).G j from
                ((opBar M).L.τ m b).preservesDegree hy)]
          simp [smul_sub]

lemma transferHead_dropL {m n} (z) :
    transferHead M m n (dropL M m (n+1) z) =
      seam M (m+1) n (transferHead M m (n+1) z) -
      dropL M (m+1) n (transferHead M m (n+1) z) := by
  induction z using splitLayer_induction with
  | u => simp
  | a => simp only [CochainMap.map_add, *]; abel
  | h c u x =>
    induction x using M.L.cons_induction with
    | _zero => simp
    | _add => simp only [map_add, CochainMap.map_add, *]; abel
    | _cons b x y =>
      induction y using M.L.cons_induction with
      | _zero => simp
      | _add => simp only [map_add, CochainMap.map_add, *]; abel
      | _cons a y k =>
        induction x using (M.D.homComplex b c).cx.toGrading.induction with
        | A => simp only [map_add, LinearMap.add_apply, CochainMap.map_add, *]; abel
        | H i x hx =>
          induction y using (M.D.homComplex a b).cx.toGrading.induction with
          | A => simp only [map_add, LinearMap.add_apply, CochainMap.map_add, *]; abel
          | H j y hy =>
            induction u using (U M m c).cx.toGrading.induction with
            | A => simp only [map_add, LinearMap.add_apply, CochainMap.map_add, *]; abel
            | H l u hu =>
              rw [dropL_pair, M.L.τ_cons, M.L.act_cons,
                map_sub, CochainMap.map_sub, transferHead_apply M k ((M.D.comp a b c).deg hx hy) hu,
                transferHead_apply M _ hx hu, transferHead_apply M _ hx hu,
                CochainMap.map_smul, CochainMap.map_smul, dropL_pair,
                seam_pair M k hy ((putR M m b c).deg hx hu), (opBar M).L.act_cons]
              change
                koszulSign _ _ • _ - koszulSign _ _ • _ = koszulSign i l • (koszulSign j (i+l) •
                  (pair M _ _ _).e ((putR M _ _ _).e ((M.D.comp a b c).braided.e y x) u) k)
                  - koszulSign i l • _
              rw [(M.D.comp a b c).braided_apply hx hy, map_smul _ _ _,LinearMap.smul_apply,
                  map_smul _ _ _,LinearMap.smul_apply, smul_smul, smul_smul]
              refine congrArg₂ (· - ·) ?_ rfl
              suffices hli :
                koszulSign (i+j) l = koszulSign i l * (koszulSign j (i+l) * koszulSign i j) from ?_
              · rw [hli,mul_assoc]
              rw [add_koszulSign, koszulSign_add, koszulSign_comm j i]
              calc
                _ = koszulSign i l * koszulSign j l * (koszulSign i j * koszulSign i j) := by rw [koszulSign_sq,mul_one]
                _ = _ := by ring

lemma transferHead_face {m n} (x) :
    transferHead M m n (face M m (n+1) x) =
      -(face M (m+1) n (transferHead M m (n+1) x)) := by
  rw [face_apply,face_apply,CochainMap.map_sub,transferHead_dropR M,transferHead_dropL M]
  abel

set_option maxHeartbeats 1000000 in
lemma face_zero {n} (x) : face M 0 n x = M.faceSum n x := by
  let fs : Hom (SplitLayer M 0 (n+1)) (SplitLayer M 0 n) := M.faceSum n
  change _ = fs x
  induction x using splitLayer_induction with
  | u => simp
  | a => simp [*]
  | h b y x =>
    induction x using M.L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons a x k =>
      induction x using (M.D.homComplex a b).cx.toGrading.induction with
      | A => simp [*]
      | H i x hx =>
        induction y using (U M 0 b).cx.toGrading.induction with
        | A => simp [*]
        | H j y hy =>
          change _ = M.faceSum n ((M.pairLayer (n+1) b).e y ((M.L.cons n a b).e x k))
          rw [M.face_pairLayer n b y, M.first_cons n y x k]
          rw [face_apply, dropL_pair M y _, transferHead_apply M k hx hy,
            CochainMap.map_smul,dropR_pair M _ k,(opBar M).L.τ_zero]
          change koszulSign i j • ((pair M 0 n a).e ((M.R.act a b).braided.e x y) k) -
              (pair M 0 n b).e y (M.L.τ n b _) = _
          rw [Pairing.braided_apply _ (show y ∈ (M.R.C _).G _ from hy) hx]
          change koszulSign i j • ((M.pairLayer n a).e (koszulSign j i • ((M.R.act a b).e y x)) k) -
              (M.pairLayer n b).e y (M.L.τ n b _) = _
          rw [map_smul, LinearMap.smul_apply, smul_smul,
            koszulSign_comm i j,koszulSign_sq,one_smul]

end

end OAI.CategoryTheory.BigradedDG.BarReversal

namespace OAI.CategoryTheory.BigradedDG.BarReversal

open OAI.Algebra.BigradedComplex
noncomputable section

variable (M : BarData)

def swapEnds (m : ℕ) : Hom (SplitLayer M m 0) ((opBar M).layer m) :=
  TensorSum.cases fun b : M.Obj => ((opBar M).pairLayer m b).braided

lemma swapEnds_pair {m b x k i j}
    (hx : x ∈ (U M m b).G i) (hk : k ∈ (T M 0 b).G j) :
    swapEnds M m ((pair M m 0 b).e x k) =
      koszulSign j i • (((opBar M).pairLayer m b).e k x) := by
  rw [swapEnds]
  refine (TensorSum.cases_wrap (B:=T M 0) _ _ _ _).trans (Pairing.braided_apply _ ?_ hx)
  exact hk

def swapEndsInv (m : ℕ) : Hom ((opBar M).layer m) (SplitLayer M m 0) :=
  TensorSum.cases fun b : M.Obj => (pair M m 0 b).braided

lemma swapEndsInv_pair {m b x k i j}
    (hx : x ∈ (U M m b).G i) (hk : k ∈ (T M 0 b).G j) :
    swapEndsInv M m (((opBar M).pairLayer m b).e k x) =
      koszulSign i j • ((pair M m 0 b).e x k) := by
  rw [swapEndsInv]
  refine (TensorSum.cases_wrap (A:=(T M 0)) (B:=U M m) _ _ _ _).trans (Pairing.braided_apply _ hx hk)

lemma swapEnds_both {m} :
    Function.LeftInverse (swapEndsInv M m) (swapEnds M m) ∧
    Function.RightInverse (swapEndsInv M m) (swapEnds M m) := by
  constructor <;> intro x
  · induction x using splitLayer_induction with
    | u => simp
    | a => simp [*]
    | h b x y =>
      induction x using (U M m b).cx.toGrading.induction with
      | A => simp [*]
      | H i x hx =>
        induction y using (T M 0 b).cx.toGrading.induction with
        | A => simp [*]
        | H j k hk =>
          rw [swapEnds_pair M hx hk, CochainMap.map_smul,swapEndsInv_pair M hx hk, smul_smul,koszulSign_comm j i,koszulSign_sq,one_smul]
  induction x using (opBar M).layer_induction with
  | _zero => simp
  | _add => simp [*]
  | _box b y x =>
    induction x using (U M m b).cx.toGrading.induction with
    | A => simp [*]
    | H i x hx =>
      induction y using ((opBar M).R.C b).cx.toGrading.induction with
      | A => simp [*]
      | H j k hk =>
        rw [swapEndsInv_pair M hx (show k ∈ (T M 0 b).G j from hk), CochainMap.map_smul,
          swapEnds_pair M hx (show k ∈ (T M 0 b).G j from hk),
          smul_smul,koszulSign_comm j i,koszulSign_sq,one_smul]

lemma swapEnds_step {m} (x) :
    swapEnds M m (face M m 0 x) =
      -((opBar M).faceSum m (swapEnds M (m+1) (transferHead M m 0 x))) := by
  induction x using splitLayer_induction with
  | u => simp
  | a => simp only [CochainMap.map_add, *]; abel
  | h b y x =>
    induction x using M.L.cons_induction with
    | _zero => simp
    | _add => simp only [map_add, CochainMap.map_add, *]; abel
    | _cons a x k =>
      induction x using (M.D.homComplex a b).cx.toGrading.induction with
      | A => simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]; abel
      | H i x hx =>
        induction y using (U M m b).cx.toGrading.induction with
        | A => simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]; abel
        | H j y hy =>
          induction k using (T M 0 a).cx.toGrading.induction with
          | A => simp only [map_add,CochainMap.map_add, *]; abel
          | H l k hk =>
            let w := (putR M m a b).e x y
            have hw : w ∈ (U M (m+1) a).G (i+j) := (putR M m a b).deg hx hy
            have hl : M.L.τ 0 b ((M.L.cons 0 a b).e x k) ∈ (T M 0 b).G (i+l) :=
              (M.L.τ 0 b).preservesDegree ((putL M 0 a b).deg hx hk)
            rw [face_apply M (m:=m) (n:=0), transferHead_apply M k hx hy,CochainMap.map_smul,dropL_pair,dropR_pair, CochainMap.map_sub, CochainMap.map_smul,
              CochainMap.map_smul, swapEnds_pair M
                (show ((opBar M).L.τ m a w) ∈ _ from ((opBar M).L.τ m a).preservesDegree hw) hk,
              swapEnds_pair M hy hl, swapEnds_pair M hw hk,
              CochainMap.map_smul, CochainMap.map_smul]
            erw [(opBar M).face_pairLayer m a k w]
            dsimp only [w]
            erw [(opBar M).first_cons]

            have he_step : ((opBar M).R.act b a).e k x =
                koszulSign i l • ((M.L.act a b).e x k) :=
              Pairing.braided_apply _ hx (show k ∈ (M.L.C a).G l from hk)
            rw [he_step]
            have he_cluster : M.L.τ 0 b ((M.L.cons 0 a b).e x k) =
                (M.L.act a b).e x k := M.L.τ_zero x k
            rw [he_cluster, map_smul, LinearMap.smul_apply, smul_sub, smul_sub]
            simp only [neg_sub,smul_smul]
            refine congrArg₂ (· - ·) ?_ ?_
            ·
              rw [mul_comm]
            ·
              congr 1
              rw [koszulSign_add, add_koszulSign, koszulSign_comm l i]
              have eqn (a b d : ℂ) (h : d*d=1) :
                  a*b = a*((d*b)*d) := by rw [show a*((d*b)*d)=a*b*(d*d) from by ring,h,mul_one]
              exact eqn _ _ _ (koszulSign_sq i l)

end

end OAI.CategoryTheory.BigradedDG.BarReversal

/-! ## Forward and backward, including length-shift signs -/

namespace OAI.CategoryTheory.BigradedDG.BarReversal

open OAI.Algebra.BigradedComplex
noncomputable section
variable (M : BarData)

inductive IteratedTransfer : (m n k : ℕ) → Hom (SplitLayer M m n) (SplitLayer M k 0) → Prop
| still (m) : IteratedTransfer m 0 m (CochainMap.id _)
| step {m n k f} : IteratedTransfer (m+1) n k f → IteratedTransfer m (n+1) k (f.comp (transferHead M m n))

omit M in
lemma iteratedTransfer_unique {M m n k f g} (hf : IteratedTransfer M m n k f) (hg : IteratedTransfer M m n k g) : f = g := by
  induction hf with
  | still => cases hg; rfl
  | step _ ih =>
    cases hg with
    | step j =>
      rw [ih j]

lemma exists_iteratedTransfer (m n) :
    ∃ f, IteratedTransfer M m n (m+n) f := by
  induction n generalizing m with
  | zero => exact ⟨_,.still m⟩
  | succ n ih =>
    obtain ⟨f,h⟩ := ih (m+1)
    rw [show m+(n+1)=m+1+n by omega]; exact ⟨_, .step h⟩

lemma iteratedTransfer_bijective {m n k f} (h : IteratedTransfer M m n k f) : Function.Bijective f := by
  induction h with
  | still => apply Function.bijective_id
  | step _ ih =>
    exact ih.comp (bijective_transferHead M)

lemma succ_transfer {m n k f} (h : IteratedTransfer M m n k f) :
    ∃ g, IteratedTransfer M m (n+1) (k+1) g ∧ ∀ x,
        swapEnds M k (f (face M m n x)) =
        (-1 : ℂ)^(n+1) • (opBar M).faceSum k (swapEnds M (k+1) (g x)) := by
  induction h with
  | still m => exact ⟨_, IteratedTransfer.step (.still _), fun x => by simp [swapEnds_step]⟩
  | @step m n k f _ ih =>
    obtain ⟨g,u,p⟩ := ih
    refine ⟨_, IteratedTransfer.step u, ?_⟩
    intro x
    rw [CochainMap.comp_apply,CochainMap.comp_apply,transferHead_face M,CochainMap.map_neg,CochainMap.map_neg,
      p]
    simp only [pow_succ,mul_neg,mul_one,neg_neg,neg_smul]

lemma exists_transferAll (n) :
    ∃ f, IteratedTransfer M 0 n n f := by
  have := exists_iteratedTransfer M 0 n
  rw [Nat.zero_add] at this
  exact this
def transferAll (n : ℕ) :=
  (exists_transferAll M n).choose
/-- Unsigned map. Includes Koszul opposite but no signs from length. -/
def oppositeLength (n : ℕ) :
    Hom (M.layer n) ((opBar M).layer n) :=
  (swapEnds M n).comp (transferAll M n)

/-- Orientation from reversing n-simplex. Two lengths differ by `(-1)^n`. -/
def lengthSign : ℕ → ℂ
| 0 => 1
| n+1 => lengthSign n * (-1)^(n+1)

lemma lengthSign_ne (n) : lengthSign n ≠ 0 := by
  induction n with
  | zero => simp [lengthSign]
  | succ n ih =>
    rw [lengthSign]
    exact mul_ne_zero ih (pow_ne_zero _ (by norm_num))
def scale (r : ℂ) {X Y : Cochain} (f : Hom X Y) : Hom X Y where
  map := r • f.map
  comm x := by rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, f.comm]
  preservesDegree i x h := (Y.G _).smul_mem _ (f.preservesDegree h)

lemma scale_elem (r : ℂ) {X Y : Cochain} (f : Hom X Y) (x) :
    scale r f x = r • f x := rfl

lemma reversal_faceSum (n x) :
    oppositeLength M n (M.faceSum n x) =
    (-1:ℂ)^(n+1) • (opBar M).faceSum n (oppositeLength M (n+1) x) := by
  obtain ⟨g,h,p⟩ := succ_transfer M ((exists_transferAll M n).choose_spec)
  have he := iteratedTransfer_unique h ((exists_transferAll M (n+1)).choose_spec)
  have hh := p x
  rw [he] at hh
  exact (congrArg (oppositeLength M n) (face_zero M (n:=n) x).symm).trans hh

def arrow : DoubleComplex.Arrow M.lengthComplex (opBar M).lengthComplex where
  f n := scale (lengthSign n) (oppositeLength M n)
  down := by
    intro n x
    change (opBar M).faceSum n (scale _ (oppositeLength M (n+1)) (x : M.layer (n+1))) =
      scale _ (oppositeLength M n) (M.faceSum n x)
    erw [scale_elem, scale_elem, CochainMap.map_smul, lengthSign, reversal_faceSum, mul_smul]

lemma bijective_length (n) : Function.Bijective (oppositeLength M n) :=
  let h := swapEnds_both M (m:=n)
  let e : Function.Bijective (swapEnds M n) := ⟨h.1.injective,h.2.surjective⟩
  e.comp (iteratedTransfer_bijective M (exists_transferAll M n).choose_spec)

lemma layer_bijective (n) : Function.Bijective ((arrow M).f n) := by
  let h := lengthSign_ne n
  change Function.Bijective (scale (X:=M.layer n) (lengthSign n) _)
  constructor
  · intro x y e
    apply (bijective_length M n).1
    exact (smul_right_injective (M:=(opBar M).layer n) h) e
  intro y
  obtain ⟨x,e⟩ := (bijective_length M n).2 ((lengthSign n)⁻¹ • y)
  refine ⟨x, ?_⟩
  rw [scale_elem,e,smul_inv_smul₀ h]

section Back
variable {X Y : Cochain}

def isoOfBijective (f : Hom X Y) (h : Function.Bijective f) : Iso X.cx Y.cx := by
  let e : X ≃ₗ[ℂ] Y := LinearEquiv.ofBijective f.map h
  refine ⟨f, ⟨e.symm.toLinearMap, ?_, ?_⟩, e.left_inv, e.right_inv⟩
  · intro i y k
    obtain ⟨x,rfl⟩ := e.surjective y
    dsimp only [LinearEquiv.coe_coe]
    rw [e.symm_apply_apply]
    apply X.cx.mem_component.mpr
    apply e.injective
    change f.map (X.cx.proj i x) = _
    rw [X.cx.map_proj Y.cx.toGrading f.map (@fun _ _ hx => f.preservesDegree hx)]
    exact Y.cx.mem_component.mp k
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  dsimp only [LinearEquiv.coe_coe]
  rw [e.symm_apply_apply]
  apply e.injective
  rw [e.apply_symm_apply]
  exact (f.comm x).symm

end Back

section Stair

variable {D E : DoubleComplex} (p : DoubleComplex.Arrow D E)
    (h : ∀ n, Function.Bijective (p.f n))

abbrev layerInverse (n : ℕ) :=
  (isoOfBijective (X:=D.lv n) (Y:=E.lv n) (p.f n) (h n)).inv

lemma layerInverse_left (n : ℕ) (x) : layerInverse p h n (p.f n x) = x :=
  (isoOfBijective (X:=D.lv n) (Y:=E.lv n) _ (h n)).inv_hom_apply x
lemma layerInverse_right (n : ℕ) (x) : p.f n (layerInverse p h n x) = x :=
  (isoOfBijective (X:=D.lv n) (Y:=E.lv n) _ (h n)).hom_inv_apply x

def invert : DoubleComplex.Arrow E D where
  f := layerInverse p h
  down n x := by
    apply (h n).1
    rw [← p.down,layerInverse_right,layerInverse_right]

def lift : Iso D.tot.cx E.tot.cx where
  hom := p.onTot
  inv := (invert p h).onTot
  inv_hom_apply x := by
    induction x using D.induction with
    | _zero => simp
    | _add => simp [*]
    | _inc =>
      rename_i n x
      rw [DoubleComplex.Arrow.onTot_inc,DoubleComplex.Arrow.onTot_inc]
      exact congrArg (D.inc n) (layerInverse_left p h n x)
  hom_inv_apply x := by
    induction x using E.induction with
    | _zero => simp
    | _add => simp [*]
    | _inc =>
      rename_i n x
      rw [DoubleComplex.Arrow.onTot_inc,DoubleComplex.Arrow.onTot_inc]
      exact congrArg (E.inc n) (layerInverse_right p h n x)

end Stair

def transfer : Iso M.bar.cx (opBar M).bar.cx :=
  lift (arrow M) (layer_bijective M)

theorem transfer_inc n x :
    (transfer M).hom (M.inc n x) =
      lengthSign n • (opBar M).inc n (swapEnds M n ((transferAll M n) x)) := by
  change (arrow M).onTot (M.lengthComplex.inc _ x) = _
  erw [DoubleComplex.Arrow.onTot_inc]
  change (opBar M).inc n (lengthSign n • oppositeLength M n x) = _
  rw [map_smul]; rfl

/-- In particular length zero markings, with both R and L. -/
theorem transfer_atZero {a i j x y} (hx : x ∈ (M.R.C a).G i) (hy : y ∈ (M.L.C a).G j) :
    (transfer M).hom ((M.at0 a).e x y) =
    koszulSign i j • (((opBar M).at0 a).e y x) := by
  change (transfer M).hom (M.inc 0 ((pair M 0 0 a).e x y)) =
      koszulSign i j • ((opBar M).inc 0 (((opBar M).pairLayer 0 a).e y x))
  erw [transfer_inc]
  have e : transferAll M 0 = CochainMap.id _ := iteratedTransfer_unique (exists_transferAll M 0).choose_spec (.still _)
  rw [e]
  change (1:ℂ) • _ = _
  rw [one_smul, CochainMap.id_apply,swapEnds_pair M (show x ∈ (U M 0 a).G i from hx)
    (show y ∈ (T M 0 a).G j from hy),map_smul,koszulSign_comm]

end

end OAI.CategoryTheory.BigradedDG.BarReversal

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

open OAI.Algebra.BigradedComplex

namespace BarWord

variable {D : Semicategory}

def revOnto : ∀ {n m k : ℕ} {a b c}, BarWord D n a b → BarWord D.op m c b →
    n + m = k → BarWord D.op k c a
  | _ , _, _, _, _, _, .nil _, t, l => by
    rw [zero_add] at l; subst l; exact t
  | _ , _, _, _, _, _, .cons x s, t, l =>
    revOnto s (.cons x t) (by omega)

def rev {n a b} (s : BarWord D n a b) : BarWord D.op n b a :=
  s.revOnto (@BarWord.nil D.op b) rfl

inductive HasReversalSign : ∀ {n a b}, BarWord D n a b → Degree → ℂ → Prop
  | nil (a) : HasReversalSign (.nil a) 0 1
  | cons {n a b c} {x : D.homComplex b c} {s : BarWord D n a b} {d e σ}
      (h : x ∈ (D.homComplex b c).G d) (g : HasReversalSign s e σ) :
      HasReversalSign (.cons x s) (d + e) (koszulSign d e * σ)

variable {n m k : ℕ} {a b c : D.Obj} {s : BarWord D n a b}
  {d : Degree} {σ : ℂ}

lemma Homogeneous.hasReversalSign (g : s.Homogeneous d) : ∃ σ, s.HasReversalSign d σ := by
  induction g with
  | nil => exact ⟨_,.nil _⟩
  | cons h _ ih =>
    obtain ⟨_,ig⟩ := ih
    exact ⟨_,.cons h ig⟩

lemma HasReversalSign.homogeneous (g : s.HasReversalSign d σ) : s.Homogeneous d := by
  induction g with
  | nil => exact .nil _
  | cons h _ ih => exact .cons h ih

end BarWord

namespace BarReversal

variable (M : BarData)

def wordSign (σ : ℂ) (p r q : Degree) : ℂ :=
  koszulSign r p * σ * koszulSign q (r+p)

lemma wordSign_cons (σ : ℂ) (p d e q : Degree) :
    wordSign (koszulSign d e * σ) p (d+e) q =
      koszulSign d p * wordSign σ (d+p) e q := by
  rw [wordSign,wordSign,add_koszulSign,koszulSign_add e d p,koszulSign_comm d e, add_comm d e,
    add_assoc]
  ring

set_option backward.isDefEq.respectTransparency false in
private lemma transfer_barWord {c k} {x : M.R.C c}
    {n a b} {s : BarWord M.D n a b} {r σ}
    (g : s.HasReversalSign r σ)
    {m : ℕ} {t : BarWord M.D.op m c b}
    {p} (hx : t.applyTo (opBar M).L x ∈ (U M m b).G p)
    {y : M.L.C a} {q} (hy : y ∈ (M.L.C a).G q)
    {f} (hf : IteratedTransfer M m n k f) (l : n + m = k) :
    swapEnds M k
      (f ((pair M m n b).e (t.applyTo (opBar M).L x) (s.applyTo M.L y))) =
      wordSign σ p r q • (opBar M).word (s.revOnto t l) y x := by
  induction g generalizing m p with
  | nil =>
    cases hf
    simp only [BarWord.applyTo_nil, CochainMap.id_apply, BarWord.revOnto, wordSign,
      zero_add,(show koszulSign 0 p = 1 by simp [koszulSign]),mul_one, one_mul]
    exact swapEnds_pair M hx hy
  | @cons n a b c' z s d e σ h _ ih =>
    cases hf with
    | step hf =>
      rw [BarWord.applyTo_cons, CochainMap.comp_apply,
        transferHead_apply M _ h hx, CochainMap.map_smul, CochainMap.map_smul,
        wordSign_cons, mul_smul, BarWord.revOnto]
      apply congrArg (koszulSign d p • ·)
      rw [show (putR M m b c').e z (t.applyTo (opBar M).L x) =
        (BarWord.cons (D := M.D.op) z t).applyTo (opBar M).L x by erw [BarWord.applyTo_cons]]
      refine ih ?_ hy hf _
      erw [BarWord.applyTo_cons]
      exact (putR M m b c').deg h hx

lemma transfer_word {n a b} {s : BarWord M.D n a b} {r σ}
    (g : s.HasReversalSign r σ)
    {x p} (hx : x ∈ (M.R.C b).G p)
    {y q} (hy : y ∈ (M.L.C a).G q) :
    (transfer M).hom (M.inc n (M.word s x y)) =
      (lengthSign n * wordSign σ p r q) • (opBar M).inc n ((opBar M).word s.rev y x) := by
  rw [transfer_inc, mul_smul, ← map_smul _ (wordSign σ p r q)]
  congr 2
  exact transfer_barWord M (t := @BarWord.nil M.D.op b) (x := x) g hx hy (exists_transferAll M n).choose_spec rfl

end BarReversal

end

end OAI.CategoryTheory.BigradedDG
