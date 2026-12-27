module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Assembly.Drip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sheet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank

/-!
# Correction and splicing

Keep the indicated prefix exactly, then the remaining tail of the
transferred column. This lies in the sheet up to the error of the
prefix claim (by the pullback law).

Also recall the splicing formula for consecutive extensions:
extend the earlier input, then extend the discrepancy on the second
input to correct that part of the prefix too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Odd.Assembly
open P2 P4 P5 P5.Trial Log BSD.Bound
open Trip SharedCat

namespace Tape

open Set Preadditive
variable {C : Type*} [Category* C] [Preadditive C]
    (X : CropSystem C) {s p q r z : ℝ}

local notation "c" => X.crop

abbrev fixup (f : X.piece p q ⟶ X.piece s z) :
    X.piece p q ⟶ X.piece p z :=
  c p q p z + f ≫ c s z q z ≫ c q z p z

lemma fixed (hpq : p ≤ q) (hqz : q ≤ z) (f : X.piece p q ⟶ X.piece s z) :
    fixup X f ≫ c p z p q = 𝟙 _ := by
  rw [fixup, add_comp, X.crop_comp_id (Ico_subset_Ico le_rfl hqz),
    Category.assoc, Category.assoc]
  rw [X.crop_comp (inter_subset_left.trans (Ico_subset_Ico hpq le_rfl))]
  rw [X.crop_zero (show Disjoint (Ico q z) (Ico p q) from
    disjoint_left.mpr fun _ h k => not_lt_of_ge h.1 k.2)]
  simp

lemma record_fix (hsp : s ≤ p) (hpq : p ≤ q) (hqz : q ≤ z)
    (f : X.piece p q ⟶ X.piece s z) :
    fixup X f ≫ c p z s z =
      f - (f ≫ c s z s q - c p q s q) ≫ c s q s z := by
  have e :=
    congrArg (f ≫ ·) (X.cut (hsp.trans hpq) hqz)
  rw [comp_add, Category.comp_id] at e
  rw [fixup, add_comp, sub_comp, Category.assoc, Category.assoc]
  rw [X.crop_comp (inter_subset_left.trans (Ico_subset_Ico le_rfl hqz)),
    X.crop_comp (inter_subset_left.trans (Ico_subset_Ico hpq le_rfl)),
    X.crop_comp (inter_subset_left.trans (Ico_subset_Ico hsp le_rfl)),
    Category.assoc]
  rw [sub_sub_eq_add_sub, add_comm f, add_sub_assoc, ← sub_eq_iff_eq_add'.mpr e.symm]

abbrev splice (f : X.piece p q ⟶ X.piece p z) (g : X.piece q r ⟶ X.piece q z) :
    X.piece p r ⟶ X.piece p z :=
  c p r p q ≫ f + (c p r q r - c p r p q ≫ f ≫ c p z q r) ≫ g ≫ c q z p z

lemma spliced (hpq : p ≤ q) (hqr : q ≤ r)
    {f : X.piece p q ⟶ X.piece p z} {g : X.piece q r ⟶ X.piece q z}
    (hf : f ≫ c p z p q = 𝟙 _) (hg : g ≫ c q z q r = 𝟙 _) :
    splice X f g ≫ c p z p r = 𝟙 _ := by
  have first : splice X f g ≫ c p z p q = c p r p q := by
    rw [splice, add_comp, Category.assoc, hf, Category.assoc, Category.assoc,
      X.crop_comp (inter_subset_left.trans (Ico_subset_Ico hpq le_rfl)),
      X.crop_zero (show Disjoint (Ico q z) (Ico p q) from
        disjoint_left.mpr fun _ h k => not_lt_of_ge h.1 k.2)]
    simp
  have second : splice X f g ≫ c p z q r = c p r q r := by
    rw [splice, add_comp, Category.assoc, Category.assoc, Category.assoc,
      X.crop_comp (inter_subset_left.trans (Ico_subset_Ico hpq le_rfl)),
      hg, Category.comp_id, add_sub_cancel]
  have hsplit := X.crop_comp_cut (a := p) (b := z) (e := p) (f := r) hpq hqr
  rw [X.crop_id, Category.comp_id] at hsplit
  rw [← hsplit, comp_add, ← Category.assoc, first, ← Category.assoc (splice X f g),
    second, X.cut hpq hqr]

lemma trimmed (hqr : q ≤ r)
    {f : X.piece p r ⟶ X.piece p z} (hf : f ≫ c p z p r = 𝟙 _) :
    (c p q p r ≫ f) ≫ c p z p q = 𝟙 _ := by
  have eqn : c p z p q = c p z p r ≫ c p r p q :=
    (X.crop_comp (inter_subset_right.trans (Ico_subset_Ico le_rfl hqr))).symm
  rw [eqn, Category.assoc, ← Category.assoc f, hf, Category.id_comp]
  exact X.crop_comp_id (Ico_subset_Ico le_rfl hqr)

end Tape

private lemma repair_error {C : Type*} [Category* C] [Preadditive C]
    {E : Obs C} {X Y Z W : C}
    {N : E.Test} {A : E.Subobjects Y} {B : E.Subobjects Z}
    {f : X ⟶ Y} {t : Y ⟶ Z} {g : X ⟶ Z} {r : X ⟶ W} {s : W ⟶ Z}
    (record : f ≫ t = g - r ≫ s)
    (tail : ∀ i, (B i).pull ((E.see i).map t) = A i)
    (lands : ∀ i ∈ E.tests N, Subobject.push ((E.see i).map g) ⊤ ≤ B i)
    {ε : ℝ} (nn : 0 ≤ ε)
    (loss : ∀ i, erk ((E.see i).map r) ≤ ENNReal.ofReal (E.unit i * ε)) :
    E.Error N f ⊤ A ε := by
  refine Obs.Error.of_post ?_ tail
  refine ⟨nn, fun i hi => ?_⟩
  rw [record, Functor.map_sub, Functor.map_comp, Preadditive.sub_comp,
    Preadditive.comp_sub, Pi.top_apply, Subobject.push_le_iff.mp (lands i hi),
    zero_sub, erk_neg, Category.assoc]
  exact (erk_comp_le_right ..).trans ((erk_comp_le_left ..).trans (loss i))

variable (R : Realization) [R.World] (T : Primary)

/-- Specification of an extension. -/
structure Weld (x y : ℝ) (b : Backdrop) (a v ε p q z : ℝ)
    (f : R.archL x T.obj.ι p q ⟶ R.archL x T.obj.ι p z) : Prop where
  over : f.over (R.live {x,y})
  short : f ≫ R.cropL x T.obj.ι p z p q = 𝟙 _
  error : R.trialObs.Error v f ⊤ ((R.kit T).V x b a p z) ε

private lemma crop_here (x y p q r s : ℝ) :
    (R.cropL x T.obj.ι p q r s).over (R.live {x,y}) :=
  R.cropL_over (Set.mem_insert ..)

variable {R T}

namespace Weld

variable {x y : ℝ} {b : Backdrop} {a v ε ε' p q r z : ℝ}

lemma widen {f} (hf : Weld R T x y b a v ε p q z f) (h : ε ≤ ε') :
    Weld R T x y b a v ε' p q z f :=
  ⟨hf.over, hf.short, hf.error.mono h⟩

lemma trim {f} (hf : Weld R T x y b a v ε p r z f) (h : q ≤ r) :
    Weld R T x y b a v ε p q z (R.cropL x T.obj.ι p q p r ≫ f) :=
  ⟨(crop_here R T x y p q p r).comp hf.over,
    Tape.trimmed (R.archBands x T.obj.ι) h hf.short,
    hf.error.pre_top _⟩

lemma splice {f g}
    (hf : Weld R T x y b a v ε p q z f)
    (hg : Weld R T x y b a v ε' q r z g)
    (ha : 0 < a) (hpq : p ≤ q) (hqr : q ≤ r) (hq : q ≤ b.mass) :
    Weld R T x y b a v (ε + ε') p r z (Tape.splice (R.archBands x T.obj.ι) f g) where
  short := Tape.spliced _ hpq hqr hf.short hg.short
  over :=
    have c := crop_here R T x y
    have head := c p r p q
    have foot := c q z p z
    (head.comp hf.over).add (((c p r q r).sub (head.comp (hf.over.comp
      (c p z q r)))).comp (hg.over.comp foot))
  error := by
    have tail : R.trialObs.Sends (R.cropL x T.obj.ι q z p z)
        ((R.kit T).V x b a q z) ((R.kit T).V x b a p z) :=
      fun i => Subobject.push_le_iff_le_pull.mpr (R.sheet_tail x T i.1 i.2 ha hpq hq).ge
    exact (hf.error.pre_top _).add ((hg.error.post tail).pre_top _)

end Weld

namespace Fountain

variable {q : Pulse} {v ε : ℝ} (k : Fountain R T q v ε)

abbrev weld := Tape.fixup (R.archBands q.x T.obj.ι) k.drip

lemma weld_spec : Weld R T q.x q.y q.b q.a v ε q.p (q.p+q.t) q.z k.weld := by
  have h := le_add_of_nonneg_right (a := q.p) k.pos.le
  have b := sub_le_self q.p k.pos.le
  refine ⟨?_, Tape.fixed (R.archBands q.x T.obj.ι) h k.long k.drip, ?_⟩
  · have c := crop_here R T q.x q.y
    exact (c q.p _ q.p q.z).add (k.drip_over.comp
      ((c _ _ (q.p+q.t) q.z).comp (c _ _ q.p q.z)))
  · have tail (i : R.trialObs.Sensor) :
        ((R.kit T).V q.x q.b q.a (q.p-q.t) q.z i).pull
          ((R.trialObs.see i).map (R.cropL q.x T.obj.ι q.p q.z (q.p-q.t) q.z)) =
        (R.kit T).V q.x q.b q.a q.p q.z i :=
      R.sheet_tail _ _ _ _ k.proper.a_pos b k.width
    exact repair_error (E := R.trialObs) (r := k.err)
      (Tape.record_fix (R.archBands q.x T.obj.ι) b h k.long k.drip)
      tail (fun i => k.drip_lands i.1 i.2) k.nonneg (fun i => k.drip_error i.1 i.2)

end Fountain

/-! ## Families -/

variable (R T)
variable {I : Type}

/-- Family of pulses with prices, joint in all requests. -/
def Batch (u x y : I → ℝ) (b : I → Backdrop) (a v ε p q z : I → ℝ) : Prop :=
  ∃ f, (∀ i, Weld R T (x i) (y i) (b i) (a i) (v i) (ε i) (p i) (q i) (z i) (f i)) ∧
    Cheap R.plot (.quick u) f

variable {R T} {u x y : I → ℝ} {b : I → Backdrop} {a v ε ε' p q r z : I → ℝ}

private lemma crop_cheap (R : Realization) [R.World] (T : Primary) (x : I → ℝ)
    (P : ExpLin u p) (Q : ExpLin u q) (D : ExpLin u r) (Z : ExpLin u z) :
    Cheap R.plot (.quick u)
      (fun i => R.cropL (x i) T.obj.ι (p i) (q i) (r i) (z i)) :=
  R.good_cropL x (Budget.room _ _)
    (Budget.quick_sm.mpr ((Q.sub P).max (.const u 0)))
    (Budget.quick_sm.mpr ((Z.sub D).max (.const u 0)))

private lemma plus {A : Type*} [Ring A] {L : Plot A} {X Y : I → Raw A}
    {f g : ∀ i, X i ⟶ Y i} {d : Budget I}
    (hf : Cheap L d f) (hg : Cheap L d g) : Cheap L d (fun i => f i + g i) :=
  hf.add hg

namespace Batch

lemma widen (H : Batch R T u x y b a v ε p q z) (h : ∀ i, ε i ≤ ε' i) :
    Batch R T u x y b a v ε' p q z :=
  let ⟨f,w,c⟩ := H
  ⟨f, fun i => (w i).widen (h i), c⟩

lemma trim (H : Batch R T u x y b a v ε p r z)
    (P : ExpLin u p) (Q : ExpLin u q) (D : ExpLin u r) (h : ∀ i, q i ≤ r i) :
    Batch R T u x y b a v ε p q z :=
  let ⟨_,w,c⟩ := H
  ⟨_, fun i => (w i).trim (h i), (crop_cheap R T x P Q P D).chain c⟩

lemma splice
    (H : Batch R T u x y b a v ε p q z)
    (K : Batch R T u x y b a v ε' q r z)
    (ha : ∀ i, 0 < a i) (hpq : ∀ i, p i ≤ q i)
    (hqr : ∀ i, q i ≤ r i) (hq : ∀ i, q i ≤ (b i).mass)
    (P : ExpLin u p) (Q : ExpLin u q) (D : ExpLin u r) (Z : ExpLin u z) :
    Batch R T u x y b a v (fun i => ε i + ε' i) p r z := by
  obtain ⟨f,wf,cf⟩ := H
  obtain ⟨g,wg,cg⟩ := K
  refine ⟨_, fun i => (wf i).splice (wg i) (ha i) (hpq i) (hqr i) (hq i), ?_⟩
  have s := crop_cheap R T x P D P Q
  have t := crop_cheap R T x Q Z P Z
  exact plus (s.chain cf)
    (((crop_cheap R T x P D Q D).minus (s.chain (cf.chain (crop_cheap R T x P Z Q D)))).chain
      (cg.chain t))

end Batch

lemma Fountain.Flows.batch {d : I → Pulse} {k : ∀ i, Fountain R T (d i) (v i) (ε i)}
    (flow : Fountain.Flows R T u k) :
    Batch R T u (fun i => (d i).x) (fun i => (d i).y)
      (fun i => (d i).b) (fun i => (d i).a) v ε
      (fun i => (d i).p) (fun i => (d i).p + (d i).t) (fun i => (d i).z) := by
  let xx i := (d i).x
  have P : ExpLin u (fun i => (d i).p) := flow.moves.p
  have D : ExpLin u (fun i => (d i).t) := flow.moves.t
  have Z : ExpLin u (fun i => (d i).z) := flow.moves.z
  refine ⟨fun i => (k i).weld, fun i => (k i).weld_spec, ?_⟩
  exact plus (crop_cheap R T xx P (P.add D) P Z) (flow.drip.chain
    ((crop_cheap R T xx (P.sub D) Z (P.add D) Z).chain
      (crop_cheap R T xx (P.add D) Z P Z)))

end BSD.P3.Odd.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
