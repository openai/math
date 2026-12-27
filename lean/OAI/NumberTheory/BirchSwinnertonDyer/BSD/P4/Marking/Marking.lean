module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Decorate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marking
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ledger


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

open Coeff Coeff.Register

section manufacture

variable {A Y : Primary} {π : A ⟶ Primary.unit} {x : book.sec A.obj}

namespace Marking

variable (M : Marking Y)

lemma stamp : Stamp M.ι.hom M.π.hom :=
  M.designated.stamp (kTrivial_triv _)

/-- Local choices of the marking. -/
def record : book.sec M.E.obj :=
  (⟨M.lift, fun _ => M.conj_lift⟩, fun p => (M.input p).leaf)

lemma sendable : Sendable M.E M.record := fun p => (M.input p).ready

lemma record_proj : book.map M.π.hom M.record = first := by
  refine Prod.ext (Subtype.ext ?_) (funext fun p => (M.input p).leaf_proj)
  rw [show (book.map M.π.hom M.record).1 = arch.map _ _ from rfl, arch_val]
  exact congrArg (Matrix.col · ()) M.splitting.ps

open _root_.Matrix Matrix

def adjust {i : Y.obj ⟶ A.obj}
    (e : Splitting i.matrix π.hom.matrix)
    (s : Matrix A.obj.ι Primary.unit.obj.ι ℤ) (hs : π.hom.matrix * s = 1) :
    Splitting i.matrix π.hom.matrix where
  s := s
  r := e.r - e.r * s * π.hom.matrix
  zero := e.zero
  ri := by rw [Matrix.sub_mul, e.ri, Matrix.mul_assoc, e.zero, Matrix.mul_zero, sub_zero]
  ps := hs
  id := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← sub_eq_of_eq_add e.id.symm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hs,
      Matrix.mul_one, Matrix.sub_mul]
    abel

variable {i : Y.obj ⟶ A.obj}

/-- Marking constructor from a record. -/
@[instance_reducible] def ofRecord (h : Stamp i π.hom)
    (r : Sendable A x) (e : book.map π.hom x = first) : Marking Y where
  E := A
  ι := ⟨i⟩
  π := π
  designated := h.designated
  splitting := adjust h.split.some (Matrix.of fun j _ => x.1.val j) (by
    have ee : (arch.map π.hom x.1).val = first.1.val := congrArg (·.1.val) e
    rw [arch_val] at ee
    exact Matrix.ext (fun _ _ => congrFun ee ()))
  invariant := Matrix.ext (fun j _ => congrFun (x.1.property ()) j)
  input p := (r p).input (congrArg (·.2 p) e)

lemma record_ofRecord (h : Stamp i π.hom)
    (r : Sendable A x) (e : book.map π.hom x = first) :
    (ofRecord h r e).record = x :=
  Prod.ext rfl (funext fun p => (r p).input_leaf (π:=π) (congrArg (·.2 p) e))

/-- Change the conjugation-fixed archimedean integral lift at will. -/
@[instance_reducible] def revise (w : arch.sec M.E.obj)
    (hw : arch.map M.π.hom w = first.1) : Marking Y :=
  ofRecord M.stamp (M.sendable.revise w) (Prod.ext hw (by
    have h := congrArg Prod.snd M.record_proj
    exact h))

lemma record_revise (w : arch.sec M.E.obj) (hw : arch.map M.π.hom w = first.1) :
    (M.revise w hw).record = (w,M.record.2) := record_ofRecord ..

end Marking
end manufacture

namespace Marking

variable {Y Z : Primary} (M : Marking Y) (N : Marking Z)

/-- The arrow induces a map of sequences (identity on the
right) and carries all the local choices to their counterparts. -/
structure Carries (a : Y.obj ⟶ Z.obj) (b : M.E.obj ⟶ N.E.obj) : Prop where
  left : M.ι.hom ≫ b = a ≫ N.ι.hom
  right : b ≫ N.π.hom = M.π.hom
  map : book.map b M.record = N.record

section via

variable {A : Coeff} {i : Z.obj ⟶ A} {p : A ⟶ unit}
    (h : Stamp i p) (b : M.E.obj ⟶ A) (hp : b ≫ p = M.π.hom)


/-- Constructor: mark any stamped sequence via an arrow from
an existing marking respecting projections. -/
@[instance_reducible] def via : Marking Z :=
  let π : (⟨A,h.isPrimary Z.property⟩ : Primary) ⟶ Primary.unit := ⟨p⟩
  let e : book.map π.hom (book.map b M.record) = first := by
    change book.map p _ = _
    rw [← book.comp, hp]
    exact M.record_proj
  ofRecord (π:=π) h (M.sendable.post (B:=⟨_,h.isPrimary Z.property⟩) b) e

lemma record_via : (M.via h b hp).record = book.map b M.record :=
  by unfold via; exact record_ofRecord ..

lemma carries_via (a : Y.obj ⟶ Z.obj) (e : M.ι.hom ≫ b = a ≫ i) :
    M.Carries (M.via h b hp) a b :=
  ⟨e,hp,(M.record_via ..).symm⟩

end via

/-- Pushout marking under an arbitrary map of primaries. -/
lemma exists_push (a : Y.obj ⟶ Z.obj) :
    ∃ (P : Marking Z) (b : M.E.obj ⟶ P.E.obj), M.Carries P a b := by
  obtain ⟨A,i,p,b,e,hi,hp⟩ := exists_push_ses M.stamp.split a
  exact ⟨_, _, M.carries_via (M.stamp.push e a b hi hp Y.property Z.property) b hp a hi⟩

section product

/-- Marking on the fiber product, with its stamped kernel
presentation and both projections respecting all local choices. -/
lemma exists_product :
    ∃ (P : Marking (Y.sum Z)) (b : P.E.obj ⟶ M.E.obj.sum N.E.obj),
      Stamp b (fst _ _ ≫ M.π.hom - snd _ _ ≫ N.π.hom) ∧
      P.Carries M (fst _ _) (b ≫ fst _ _) ∧
      P.Carries N (snd _ _) (b ≫ snd _ _) := by
  let i := M.ι.hom.sum N.ι.hom
  let p := M.π.hom.sum N.π.hom
  let U := Primary.unit.obj
  let u : U ⟶ U.sum U := inl _ _ + inr _ _
  let v : U.sum U ⟶ U := fst _ _ - snd _ _
  have s : Matrix.Splitting u.matrix v.matrix := sumDiagSplit _
  have h : Stamp i p := M.stamp.sum N.stamp Y.property Z.property
  have a := (Y.sum Z).property
  obtain ⟨A,j,q,b,k,hb,hi,hp⟩ := h.flag a s (kTrivial_triv _) (kTrivial_triv _)
  let z := book.map (inl M.E.obj N.E.obj) M.record + book.map (inr M.E.obj N.E.obj) N.record
  have hz : book.map p z = book.map u first := by
    unfold z p u
    rw [map_add, ←book.comp, ←book.comp, inl_sum, inr_sum, book.comp, book.comp, book.plus,
      M.record_proj, N.record_proj]
  obtain ⟨x,hx⟩ := book.reach hb.split.some z (by
    rw [book.comp, hz, ← book.comp, show u ≫ v = 0 from hom_ext s.zero, book.zero])
  have e : book.map q x = first := book.inj s (by rw [← book.comp, ←hp, book.comp, hx, hz])
  have hf : book.map (b ≫ fst _ _) x = M.record := by
    rw [book.comp, hx]
    simp [z, ←book.comp, book.zero, book.id]
  have hg : book.map (b ≫ snd _ _) x = N.record := by
    rw [book.comp, hx]
    simp [z, ←book.comp, book.zero, book.id]
  let π : (⟨A,k.isPrimary a⟩ : Primary) ⟶ Primary.unit := ⟨q⟩
  have r : Sendable ⟨A,k.isPrimary a⟩ x :=
    Sendable.collect M.sendable N.sendable _ _ hf hg (M.E.sum N.E) Primary.unit
      (inl ..) (inr ..) (p ≫ v) (by
        rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, fst_inl_add_snd_inr, Category.comp_id]
        exact hb.designated)
  let P : Marking (Y.sum Z) := ofRecord (π:=π) k r e
  have ex : P.record = x := record_ofRecord (π:=π) k r e
  refine ⟨P, b, ?_, ⟨?_, ?_, (congrArg _ ex).trans hf⟩, ⟨?_, ?_, (congrArg _ ex).trans hg⟩⟩
  · unfold p v at hb
    rw [Preadditive.comp_sub, sum_fst, sum_snd] at hb
    exact hb
  · exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) hi).trans (sum_fst ..))
  · change (b ≫ _) ≫ _ = q
    rw [Category.assoc, ←sum_fst _ N.π.hom, ←Category.assoc, hp, Category.assoc]
    simp [u, U, Preadditive.add_comp]
  · exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) hi).trans (sum_snd ..))
  · change (b ≫ _) ≫ _ = q
    rw [Category.assoc, ←sum_snd M.π.hom, ←Category.assoc, hp, Category.assoc]
    simp [u, U, Preadditive.add_comp]

end product

open Coeff.Induction

/-- Induced marking extension and record. -/
lemma induced_stamp : Stamp (map M.ι.hom) (map M.π.hom) :=
  Induction.stamp M.stamp Y.property

def inducedRecord : book.sec (induced M.E.obj) :=
  book.map (diag _) M.record

lemma induced_sendable : Sendable M.E.induced M.inducedRecord :=
  M.sendable.post (B:=M.E.induced) (diag _)

lemma induced_proj :
    book.map (map M.π.hom) M.inducedRecord = book.map (diag Primary.unit.obj) first := by
  rw [inducedRecord, ← book.comp, diag_nat, book.comp, M.record_proj]

/-- Pull the induced marking back along the diagonal to a new scalar
marking. Its record carries to the induced record. -/
lemma exists_induced :
    ∃ (P : Marking Y.induced) (b : P.E.obj ⟶ induced M.E.obj) (d : M.E.obj ⟶ P.E.obj),
      Stamp b (map M.π.hom ≫ diff _) ∧
      P.ι.hom ≫ b = map M.ι.hom ∧ b ≫ map M.π.hom = P.π.hom ≫ diag _ ∧
      book.map b P.record = M.inducedRecord ∧
      d ≫ b = diag _ ∧ M.Carries P (diag _) d := by
  obtain ⟨A,i,q,b,d,h,hb,hi,hp,e,l,r⟩ := diag_flag M.stamp Y.property
  have k := M.carries_via (Z:=Y.induced) h d r _ l
  exact ⟨_, _, _, hb, hi, hp,
    by rw [← k.map, ← book.comp, e, inducedRecord],
    e, k⟩

section low

variable {X : GS ℚ} [X.IsSplitSemiAV] (F : OneMotive X .one)
  (hf : (Complex.conjAe.restrictScalars ℚ) • F.log () = F.log ())
  (hb : ∀ p, F.point () ∈ X.boundedAt p)

def lowRecord : book.sec F.cof :=
  (⟨Pi.single (F.right ()) 1, fun _ => F.conj_single hf⟩,
    fun p => (Fax.Input.low F p (hb p)).leaf)

lemma low_sendable : Sendable F.primary (lowRecord F hf hb) :=
  fun p => (Fax.Input.low F p (hb p)).ready

lemma low_proj : book.map F.π (lowRecord F hf hb) = first := by
  refine Prod.ext (Subtype.ext ?_) (funext fun p => (Fax.Input.low F p (hb p)).leaf_proj)
  rw [show (book.map F.π _).1 = arch.map _ _ from rfl, arch_val]
  change F.π.matrix *ᵥ Pi.single _ 1 = _
  rw [OneMotive.π_matrix, F.mulVec_projMat]
  funext
  change (Pi.single (F.right ()) 1 : F.cof.ι → ℤ) (F.right ()) = 1
  simp

/-- Low mark with real log, bounded point.
Compare Bloch marks in Stroke, which use directly the distinguished
matrix splitting (record the same kind). -/
@[instance_reducible] def ofMotive : Marking X.primary :=
  ofRecord (π:=F.primaryπ) (Stamp.of_oneMotive F) (low_sendable F hf hb) (low_proj F hf hb)

lemma record_ofMotive : (ofMotive F hf hb).record = lowRecord F hf hb :=
  by unfold ofMotive; exact record_ofRecord ..

end low

/-- The unit lift itself can always be delivered. -/
lemma sendable_first : Sendable Primary.unit first := by
  let F : OneMotive (GS.trivial ℚ) .one := ⟨fun _ => 0, fun _ => 0, by simp⟩
  let M := ofMotive F (smul_zero _) (fun _ => AddSubgroup.zero_mem _)
  rw [← M.record_proj]
  exact M.sendable.post M.π.hom

variable (Y)

lemma stamp_split : Stamp (inl Y.obj unit) (snd ..) :=
  Stamp.of_split (fst ..) (inr ..) (inl_snd ..) (inl_fst ..) (inr_snd ..)
    (fst_inl_add_snd_inr ..) Y.property.sound (kTrivial_triv _)

/-- Split marking on **any** kernel. -/
@[instance_reducible] def trivialMark : Marking Y :=
  let π : Y.sum Primary.unit ⟶ Primary.unit := ⟨snd _ _⟩
  let e : book.map π.hom (book.map (inr _ _) first) = first := by
    change book.map (snd _ _) _ = _
    rw [←book.comp, inr_snd, book.id]
  ofRecord (π:=π) (stamp_split Y) (sendable_first.post (B:=Y.sum Primary.unit) (inr _ _)) e

lemma record_trivialMark : (trivialMark Y).record = book.map (inr _ _) first :=
  by unfold trivialMark; exact record_ofRecord ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking
