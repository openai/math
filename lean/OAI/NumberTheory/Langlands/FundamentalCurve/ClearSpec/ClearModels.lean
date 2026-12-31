module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointClearAPI
public import OAI.NumberTheory.Langlands.AF.TensorCarries
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.AF.Carries.CarriesDesc
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ExactA.CokIsoSquare
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Model comparison for clear specialization. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ClearSpec

open ArithmeticIntersections Arith
open scoped Ac Tensor

variable {R : Arith} {H : Ac.{0}} [Abel H] [Tensor H] [Measured H]
  (i : TFun H R.B) (x : Point R)
  {X Y Z T : R.C}

abbrev Rep := {P : PointFunctor R // P.point = x}
def anchor : Rep x := ⟨x.rep, x.rep_point⟩
abbrev j := i.seq R.objT
abbrev leg {x : Point R} (r : Rep x) := (j i).seq r.1.F

/-- Model in the target H of an object of R.C, simultaneously for all representatives.
The comparison is a cospan to ease tensoring. -/
structure Model (X : R.C) where
  obj : H
  mid (r : Rep x) : r.1.D
  left (r) : IsoA (leg i r obj) (mid r)
  right (r) : IsoA (r.1.F X) (mid r)

abbrev std (A : H) : Model i x (j i A) :=
  ⟨A, fun r => leg i r A, fun _ => .refl _, fun _ => .refl _⟩

abbrev unit : Model i x (tUnit _) :=
  ⟨tUnit _, fun _ => tUnit _, fun r => (leg i r).unit.symm, fun r => r.1.F.unit.symm⟩

variable {i x}

theorem exact_leg (h : ClearTarget i) (r : Rep x) : (leg i r).toAF.Exact := by
  intro A B C f g hf
  have inst (A : H) : IsBundle (j i A) := (i.bundle A).isBundle
  exact r.1.short (h.exact hf)

theorem len_leg (h : ClearTarget i) (r : Rep x) (A) : len _ (leg i r A) = len _ A :=
  (r.1.rank_bundle (i.bundle A).obj).trans ((R.rank_iso (i.bundle A).iso).trans (h.rank A))

theorem faithful (h : ClearTarget i) (r : Rep x) : (leg i r).toAF.Faithful := by
  refine (AF.Exact.faithful_iff (exact_leg h r)).mpr fun A hz => (len_faithful H).eq_zero.mp ?_
  rw [← len_leg h r]
  exact (len _).isZero hz

abbrev Model.pair (C : Model i x X) (D : Model i x Y) : Model i x (X ⊗ₒ Y) where
  obj := C.obj ⊗ₒ D.obj
  mid r := C.mid r ⊗ₒ D.mid r
  left r := (leg i r).monoidal.cmul (C.left r) (D.left r)
  right r := r.1.F.monoidal.cmul (C.right r) (D.right r)

def Model.cmp (C : Model i x X) (r : Rep x) : IsoA (leg i r C.obj) (r.1.F X) :=
  (C.left r).trans (C.right r).symm

def Match (C : Model i x X) (D : Model i x Y) (f : Mor X Y) (g : Mor C.obj D.obj) : Prop :=
  ∀ r, (leg i r).toAF.Carries (C.cmp r) (D.cmp r) g (r.1.F.map f)

def Here (C : Model i x X) (D : Model i x Y) (f : Mor X Y) := ∃ g, Match C D f g

variable {C : Model i x X} {D : Model i x Y} {E : Model i x Z} {K : Model i x T}
  {f : Mor X Y} {g : Mor Y Z} {f' : Mor C.obj D.obj} {g' : Mor D.obj E.obj}

section
omit [Abel H] [Measured H]

theorem Match.id (C : Model i x X) : Match C C (aid _) (aid _) := by
  intro r
  rw [AF.map_aid]
  exact AF.carries_aid ..

theorem Match.seq (hf : Match C D f f') (hg : Match D E g g') :
    Match C E (f ≫ₐ g) (f' ≫ₐ g') := by
  intro r
  rw [AF.map_seq]
  exact (hf r).seq (hg r)

theorem Match.add (hf : Match C D f f') {g g'} (hg : Match C D g g') :
    Match C D (f + g) (f' + g') := by
  intro r
  rw [AF.map_add]
  exact (hf r).add (hg r)

theorem Here.seq (hf : Here C D f) (hg : Here D E g) : Here C E (f ≫ₐ g) :=
  ⟨_, hf.choose_spec.seq hg.choose_spec⟩

theorem std_map (i : TFun H R.B) (x : Point R) {A B} (g : Mor A B) :
    Match (std i x A) (std i x B) ((j i).map g) g := by
  intro r
  simp only [AF.Carries, Model.cmp, std]
  simp

theorem match_iff : Match C D f f' ↔
    ∀ r, ∃ h, (leg i r).toAF.Carries (C.left r) (D.left r) f' h ∧
      r.1.F.toAF.Carries (C.right r) (D.right r) f h := by
  unfold Match AF.Carries
  refine forall_congr' fun r => ⟨fun h => ?_, ?_⟩
  · refine ⟨_, ?_, AF.carries _ _ _ _⟩
    simp only [← Mor.seq_assoc]
    simpa [Model.cmp] using congrArg (· ≫ₐ (D.right r).hom) h
  · rintro ⟨j, a, b⟩
    simp only [Model.cmp, IsoA.trans, IsoA.symm]
    rw [raₐ% a, AF.Carries.inv_comm b, Mor.seq_assoc]

theorem Match.pair (hf : Match C D f f') {g g'} (hg : Match E K g g') :
    Match (C.pair E) (D.pair K) (f ⊗ₐ g) (f' ⊗ₐ g') := by
  refine match_iff.mpr fun r => ?_
  obtain ⟨_, a, b⟩ := match_iff.mp hf r
  obtain ⟨_, c, d⟩ := match_iff.mp hg r
  exact ⟨_, a.tensor _ c, b.tensor _ d⟩

variable (C D E) in
theorem assoc : Match ((C.pair D).pair E) (C.pair (D.pair E)) (tAssoc ..).hom (tAssoc ..).hom := by
  refine match_iff.mpr fun r => ?_
  exact ⟨_, (leg i r).monoidal.carries_assoc (C.left r) (D.left r) (E.left r),
    r.1.F.monoidal.carries_assoc (C.right r) (D.right r) (E.right r)⟩

variable (C D E) in
theorem braid : Match (C.pair D) (D.pair C) (tBraid ..).hom (tBraid ..).hom := by
  refine match_iff.mpr fun r => ?_
  exact ⟨_, (leg i r).monoidal.carries_braid (C.left r) (D.left r),
    r.1.F.monoidal.carries_braid (C.right r) (D.right r)⟩

variable (C D E) in
theorem lunit : Match ((unit i x).pair C) C (tLUnit ..).hom (tLUnit ..).hom := by
  refine match_iff.mpr fun r => ?_
  exact ⟨_, (leg i r).monoidal.carries_lunit (C.left r),
    r.1.F.monoidal.carries_lunit (C.right r)⟩

variable (C D E) in
theorem runit : Match (C.pair (unit i x)) C (tRUnit ..).hom (tRUnit ..).hom := by
  refine match_iff.mpr fun r => ?_
  exact ⟨_, (leg i r).monoidal.carries_runit (C.left r),
    r.1.F.monoidal.carries_runit (C.right r)⟩

theorem Here.pair (hf : Here C D f) {g} (hg : Here E K g) :
    Here (C.pair E) (D.pair K) (f ⊗ₐ g) :=
  ⟨_, hf.choose_spec.pair hg.choose_spec⟩

theorem cmp_pair (C : Model i x X) (D : Model i x Y) (r) :
    ((leg i r).mul C.obj D.obj).hom ≫ₐ ((C.pair D).cmp r).hom =
      (C.cmp r).hom ⊗ₐ (D.cmp r).hom ≫ₐ (r.1.F.mul X Y).hom := by
  simp only [Model.cmp, Model.pair, AF.SemMonoidal.cmul, IsoA.trans, IsoA.symm, IsoA.tensor,
    Mor.seq_assoc, TFun.monoidal]
  rw [IsoA.hom_inv_seq, raₐ% tMap_seq_tMap]

theorem cmp_unit (i : TFun H R.B) (x : Point R) (r) :
    (leg i r).unit.hom ≫ₐ ((unit i x).cmp r).hom = r.1.F.unit.hom :=
  IsoA.hom_inv_seq ..

theorem cmp_std (i : TFun H R.B) (x : Point R) (A : H) (r) :
    ((std i x A).cmp r).hom = aid _ := Mor.aid_seq _

theorem std_mul (i : TFun H R.B) (x : Point R) (A B : H) :
    Match ((std i x A).pair (std i x B)) (std i x (A ⊗ₒ B)) ((j i).mul A B).hom (aid _) := by
  intro r
  unfold AF.Carries
  apply ((leg i r).mul A B).hom_epic.cancel.mp
  rw [cmp_std, Mor.seq_aid, AF.map_aid, Mor.seq_aid, raₐ% cmp_pair (std i x A) (std i x B), cmp_std, cmp_std]
  simp [leg]

theorem std_unit (i : TFun H R.B) (x : Point R) :
    Match (unit i x) (std i x _) (j i).unit.hom (aid _) := by
  intro r
  unfold AF.Carries
  apply (leg i r).unit.hom_epic.cancel.mp
  rw [cmp_std, Mor.seq_aid, AF.map_aid, Mor.seq_aid, raₐ% cmp_unit]
  rfl

end

theorem agree (h : ClearTarget i) {b b'} (hf : Match C D f f') (hb : Match C D b b')
    (e : f = b) : f' = b' := by
  subst b
  exact ((hf _).eq_iff (hb _) (faithful h (anchor x))).mp rfl

theorem cancel_pre (h : ClearTarget i) (hf : Here C D f) (hg : Here C E (f ≫ₐ g))
    (he : f.Epic) : Here D E g := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  let r := anchor x
  have ep (s : Rep x) := s.1.rightExact.map_epic he
  have ep' (s : Rep x) : ((leg i s).map a).Epic := by
    rw [IsoA.seq_hom_eq_iff _ |>.mp (ha s).comm]
    exact (((C.cmp _).hom_epic.seq (ep s)).seq (D.cmp _).inv_epic)
  obtain ⟨c, hc⟩ := ((ha r).desc_exists_iff (hb r) (exact_leg h r) (faithful h r)
    ((faithful h r).of_map_epic (ep' r)) (ep r)).mpr ⟨_, (AF.map_seq ..).symm⟩
  exact ⟨c, fun s => (ha s).desc (hb s) (ep' s) hc (AF.map_seq ..).symm⟩

def SeenMono (x : Point R) (g : Mor Y Z) := ∀ r : Rep x, (r.1.F.map g).Monic

theorem cancel_post (h : ClearTarget i) (hg : Here D E g) (hf : Here C E (f ≫ₐ g))
    (hm : SeenMono x g) : Here C D f := by
  obtain ⟨b, hb⟩ := hg
  obtain ⟨a, ha⟩ := hf
  let r := anchor x
  have mn : b.Monic := by
    apply (faithful h r).of_map_monic
    rw [IsoA.seq_hom_eq_iff _ |>.mp (hb r).comm]
    exact (((D.cmp _).hom_monic.seq (hm r)).seq (E.cmp _).inv_monic)
  have hz : a ≫ₐ b.range.proj = 0 := by
    apply faithful h r
    rw [AF.map_zero, AF.map_seq, IsoA.seq_hom_eq_iff _ |>.mp (ha r).comm]
    simp only [AF.map_seq, Mor.seq_assoc]
    rw [raₐ% (hb r).inv_comm, ← AF.map_seq, b.seq_range_proj]
    simp
  refine ⟨b.exact_range.lift mn a hz, fun s => (hm s).cancel.mp ?_⟩
  rw [Mor.seq_assoc, ← (hb s).comm, ← Mor.seq_assoc, ← AF.map_seq,
    b.exact_range.lift_seq mn a hz, (ha s).comm, AF.map_seq, Mor.seq_assoc]

abbrev fromIso (A : H) (e : ∀ r : Rep x, IsoA (leg i r A) (r.1.F X)) : Model i x X :=
  ⟨A, _, e, fun _ => .refl _⟩

omit [Abel H] [Measured H] in
theorem cmp_from (A : H) (e : ∀ r : Rep x, IsoA (leg i r A) (r.1.F X)) (r : Rep x) :
    ((fromIso A e).cmp r).hom = (e r).hom := Mor.seq_aid _

theorem present (h : ClearTarget i) (hf : Here C D f) (ex : ExactA f g) (ep : g.Epic) :
    ∃ E, Here D E g := by
  obtain ⟨a, ha⟩ := hf
  suffices ∀ r : Rep x, ∃ e : IsoA (leg i r a.range.quot) (r.1.F Z),
      (leg i r).map a.range.proj ≫ₐ e.hom = (D.cmp r).hom ≫ₐ r.1.F.map g by
    choose e he using this
    refine ⟨fromIso _ e, a.range.proj, fun r => ?_⟩
    rw [AF.Carries, cmp_from]
    exact he r
  intro r
  obtain ⟨l, el⟩ := (exact_leg h r).rightExact a.exact_range a.range.proj_epic
  obtain ⟨k, ek⟩ := r.1.rightExact ex ep
  exact ⟨_, l.cokIso_hom k el ek _ _ (ha r).comm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.ClearSpec
