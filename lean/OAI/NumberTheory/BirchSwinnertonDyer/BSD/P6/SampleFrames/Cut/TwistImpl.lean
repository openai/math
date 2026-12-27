module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.WP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Cut.Interstice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Change

/-!
# Polarized twist: frame keys
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P6.SampleFrames.Cut
open P4 Common Log Lambda SampleSeed

/-!
## Using the WP identities on columns

Strip off the padding index and clip to source and target idempotents.
For copairings we will use the cases of a pure tensor and a difference of
two pure tensors.
-/

section
open Graph
open Collar Hodge
open scoped _root_.Matrix

section
variable {R : P2.Realization}
    (X Y : Raw R.A) (M : Matrix Y.shape X.shape R.W.AQ)

def clip : X.rational ⟶ Y.rational :=
  Raw.hom (Y.rational.proj * (M * X.rational.proj))
    (by rw [Matrix.mul_assoc, Matrix.mul_assoc, X.rational.proj_idem])
    (by rw [← Matrix.mul_assoc, Y.rational.proj_idem])

variable {X Y}

lemma clip_col {v : Side}
    {x : (BC v).obj (Raw.unit R.A).rational ⟶ (BC v).obj X.rational}
    {y : (BC v).obj (Raw.unit R.A).rational ⟶ (BC v).obj Y.rational}
    (h : M.map (enter R v) * pad x.matrix = pad y.matrix) :
    x ≫ (BC v).map (clip X Y M) = y := by
  have h' : M.map (enter R v) * x.matrix = y.matrix :=
    congrArg (cutCol (b := 1)) h
  apply Proj.Hom.ext_matrix
  change (Y.rational.proj * (M * X.rational.proj)).map (enter R v) * x.matrix = y.matrix
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, (show (X.rational.proj).map
    (enter R v) * x.matrix = x.matrix from x.left_matrix), h']
  exact y.left_matrix

end

variable {C : Context} {P Q : Pool C}
    {X Y Z : Primary}
    {r : Z.obj ⟶ X.obj.tensor Y.obj}
    {T : Matrix ((P.D X).shape * (Q.D Y).shape : Log.Shape) (Q.D Z).shape C.R.W.AQ}
    (hr : Pool.IsDecouple P Q X Y Z r T)
    (p : Nat.Primes)
    (z : Z.dR p)

include hr

lemma de_pure
    (x : X.dR p) (y : Y.dR p)
    (h : r.matrix.castInt (BDR p) *ᵥ Periods.col p z.val =
      Polar.product X Y p x y) :
    (T.map (C.R.af p)) * pad ((Q.jetD Z p).col z).matrix =
      mkron ((P.jetD X p).col x).matrix ((Q.jetD Y p).col y).matrix := by
  have hd : Polar.Disperses X Y Z p r z (fun _ : Unit => x) (fun _ => y) := by
    rw [Polar.Disperses, Fintype.sum_unique]
    exact h
  rw [hr.finite p z _ _ hd, Fintype.sum_unique]

lemma de_sub
    (x x' : X.dR p) (y y' : Y.dR p)
    (h : r.matrix.castInt (BDR p) *ᵥ Periods.col p z.val =
      Polar.product X Y p x y + Polar.product X Y p (-x') y') :
    (T.map (C.R.af p)) * pad ((Q.jetD Z p).col z).matrix =
      mkron ((P.jetD X p).col x).matrix ((Q.jetD Y p).col y).matrix -
        mkron ((P.jetD X p).col x').matrix ((Q.jetD Y p).col y').matrix := by
  have hd : Polar.Disperses X Y Z p r z ![x, -x'] ![y, y'] := by
    rw [Polar.Disperses, Fin.sum_univ_two]
    exact h
  rw [hr.finite p z _ _ hd, Fin.sum_univ_two, sub_eq_add_neg]
  have neg : (P.jetD X p).col (-x') = -(P.jetD X p).col x' :=
    map_neg (P.jetD X p).colLinear x'
  congr 1
  ext
  simp [neg]
end

/-!
## Mixed products on calibrated columns

Shift isomorphism and the two polarization arrows.
-/

section
variable [HighOn] {C : Context} (P Q : Pool C) (h : Disjoint P.supp Q.supp)

lemma turn_bridge (Y : SampleSeed) (n : ℕ) :
    Nonempty (Bridge ((panel P Y 0).tensor (panel Q tate n) h)
      (panel Q Y (n+1)).frame (Equiv.prodPUnit _)) := by
  obtain ⟨M,m⟩ := P.exists_couple Q (Y.primary 0) (tate.primary n) (Y.primary (n+1)) h
    (Y.turn n).hom
  obtain ⟨N,b⟩ := P.exists_decouple Q (Y.primary 0) (tate.primary n) (Y.primary (n+1)) h
    (Y.turn n).inv
  refine Bridge.build (clip _ _ M) (clip _ _ N) ?_ ?_
  · rintro v ⟨i,⟨⟩⟩
    apply clip_col
    rw [pad_tensor]
    cases v with
    | none =>
      exact m.arch _ ((tate.bc n).col ()) ((Y.bc (n+1)).col i) (Y.bc_real 0 i) (Y.turn_c n i)
    | some p =>
      exact m.finite p (Y.bp 0 p i) (tate.bp n p ()) (Y.bp _ p i) (Y.turn_p n p i)
  · rintro p ⟨i,⟨⟩⟩
    apply clip_col
    rw [pad_tensor]
    exact de_pure b p (Y.bp _ p i) (Y.bp 0 p i) (tate.bp n p ()) (Y.turn_inv_p n p i)

open Collar

omit [HighOn] in
lemma pad_sub {a d : Log.Shape} {R : Type} [Ring R] (A B : Matrix a d R) :
    pad (A - B) = pad A - pad B := rfl

lemma splice (E : EC ℚ) (n : ℕ) :
    Nonempty (Splice ((panel P (ell E) 0).tensor (panel Q (ell E) n) h)
      (idx E) (panel Q tate n).frame) := by
  obtain ⟨M,m⟩ := P.exists_couple Q ((ell E).primary 0) ((ell E).primary n)
    (tate.primary n) h (cross E n)
  obtain ⟨N,b⟩ := P.exists_decouple Q ((ell E).primary 0) ((ell E).primary n)
    (tate.primary n) h (cocross E n)
  refine ⟨⟨clip _ _ M, clip _ _ N, fun v => ?_, fun v => ?_, fun p => ?_⟩⟩
  · apply clip_col
    rw [pad_tensor]
    cases v with
    | none =>
      exact m.arch _ (((ell E).bc n).col (idx E 1)) ((tate.bc n).col ())
        ((ell E).bc_real 0 (idx E 0)) (cross_c E n)
    | some p =>
      exact m.finite p ((ell E).bp 0 p (idx E 0)) ((ell E).bp n p (idx E 1))
        (tate.bp n p ()) (cross_p E n p)
  · apply clip_col
    rw [pad_tensor]
    cases v with
    | none =>
      have r := m.arch _ (((ell E).bc n).col (idx E 1)) 0
        ((ell E).bc_real 0 (idx E 1)) (cross_c_zero E n)
      rw [Pool.cCol_zero] at r
      exact r
    | some p =>
      have r := m.finite p ((ell E).bp 0 p (idx E 1)) ((ell E).bp n p (idx E 1)) 0
        (cross_p_zero E n p)
      rw [Columns.col_zero] at r
      exact r
  · apply clip_col
    rw [Proj.Hom.matrix_sub, pad_sub, pad_tensor, pad_tensor]
    exact de_sub b p (tate.bp n p ()) ((ell E).bp 0 p (idx E 0)) ((ell E).bp 0 p (idx E 1))
      ((ell E).bp n p (idx E 1)) ((ell E).bp n p (idx E 0)) (cocross_p E n p)

end

/-! ## Keys; interior line; conclusion -/

section
variable {R : P2.Realization}
    {X T : Raw R.A} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : Frame X ι} {u : Fin 2 ≃ ι} {t : Frame T κ}

lemma Bridge.key {e : ι ≃ κ} (b : Bridge f t e) : f.key = t.key :=
  Frame.key_col f t b.iso e (b.col none) (fun p => b.col (some p))

variable [Unique κ]

def flip : Unit ⊕ κ ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 1) (fun _ => 0)
  invFun := ![.inr default, .inl ()]
  left_inv
  | .inl _ => rfl
  | .inr _ => congrArg Sum.inr (Subsingleton.elim _ _)
  right_inv i := by fin_cases i <;> rfl

lemma Lens.key (L : Lens f u t) : f.key = L.frame.key + t.key := by
  refine Frame.key_ses L.frame f t L.i.rational L.π ⟨{
    r := L.r.rational
    s := L.sectionπ
    zero := L.i_π
    i_r := L.ir
    s_p := L.section_π
    total := L.sum }⟩ (flip.trans u) (fun _ => L.col_i none) ?_
    (fun p _ => L.col_i (some p)) ?_
  · intro j
    rw [Unique.eq_default j]
    exact L.onto none
  · intro p j
    rw [Unique.eq_default j]
    exact L.onto (some p)

end

variable [HighOn] {C : Context} (P Q : Pool C) (h : Disjoint P.supp Q.supp)

lemma shift (Y : SampleSeed) (n : ℕ) :
    ((panel P Y 0).tensor (panel Q tate n) h).key = (panel Q Y (n+1)).frame.key := by
  obtain ⟨b⟩ := turn_bridge P Q h Y n
  exact b.key

variable (E : EC ℚ) (n : ℕ)

def dent : Dent (panel P (ell E) 0) (idx E) (face P E) where
  proj := P.projJ _
  inc := P.incJ _
  hp := (Pool.shows_projJ C _).over P
  hi := (Pool.shows_incJ C _).over P
  fac := P.incJ_projJ _
  onto
  | none => proj_arch P E
  | some p => proj_fin P E p
  off
  | none => proj_arch_zero P E
  | some p => proj_fin_zero P E p

lemma flagged (p : Nat.Primes) :
    Picks (panel Q (ell E) n).frame (idx E)
      (Q.retain ((ell E).primary n) n).rational (some p) := by
  have a := Q.retains ((ell E).primary n) n p
  constructor
  · refine a.left ((ell E).bp n p (idx E 1)) ((flag_iff E n p _).mpr ?_)
    simp
  · exact a.lands (((ell E).bp n p).coord (idx E 0))
      (fun x hx => (flag_iff E n p x).mp hx)

lemma polar :
    let D := panel Q (ell E) (n+1)
    let J := face P E
    ∃ (X : Raw C.R.A) (F : Canvas X Unit Q.supp),
      D.frame.key = F.frame.key + (J.tensor (panel Q tate n) h).key ∧
      (J.tensor F h).key = (panel Q tate (n+1)).frame.key := by
  intro D J
  obtain ⟨b⟩ := turn_bridge P Q h (ell E) n
  let L : Lens (κ := Unit × Unit) D.frame (idx E)
      (J.tensor (panel Q tate n : Canvas _ Unit _) h) := {
    toPeep := ((dent P E).peep h (panel Q tate n)).carry b
    e := Q.retain ((ell E).primary (n+1)) (n+1)
    ee := Q.retain_le _ le_rfl
    ok := flagged Q E (n+1) default }
  have hL : L.e.over (C.R.palette.live Q.supp) := (Pool.shows_retain C _ _).over Q
  obtain ⟨w⟩ := splice P Q h E (n+1)
  obtain ⟨e⟩ := descend (y := D) (dent P E) h L hL w
  exact ⟨_, L.canvas D hL, L.key, e.key⟩

end BSD.P6.SampleFrames.Cut

end OAI.NumberTheory.BirchSwinnertonDyer
