module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.UnitRadical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta

/-!
# Chern class and divisibility

Work assuming the basic rules of topological purity in codimension one.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common BSD.Plate BSD.Plate.Sing
open scoped Analytic

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace BSD.Weight.Scalar


open QP hiding B

abbrev Hm (X : QP K) (m : ℕ) := B X (ZMod m)
abbrev un (X : QP K) (m : ℕ) : Hm X m := bOne _ _

structure Pur (m : ℕ) where
  gy {Y X : QP K} {i : Y ⟶ X} (d : ClosedCodim i 1) :
    (Hm Y m).Hom (Hm X m) 2
  res {Y X U : QP K} {i : Y ⟶ X} (d : ClosedCodim i 1)
    {j : U ⟶ X} (c : Complement i j) : (Hm U m).Hom (Hm Y m) (-1)
  pb_gy {Y X Z W : QP K} {i : Y ⟶ X} {k : Z ⟶ W}
    (d : ClosedCodim i 1) (d' : ClosedCodim k 1)
    {f : W ⟶ X} {g : Z ⟶ Y} (sq : PB g k i f) (a : Hm Y m) :
    pb f (gy d a) = gy d' (pb g a)
  pb_res {Y X U Z W V : QP K} {i : Y ⟶ X} {k : Z ⟶ W}
    (d : ClosedCodim i 1) {j : U ⟶ X} (c : Complement i j)
    (d' : ClosedCodim k 1) {l : V ⟶ W} (c' : Complement k l)
    {f : W ⟶ X} {g : Z ⟶ Y} (sq : PB g k i f) {h : V ⟶ U} (e : h ≫ j = l ≫ f)
    (a : Hm U m) : pb g (res d c a) = res d' c' (pb h a)
  gy_pb_exact {Y X U : QP K} {i : Y ⟶ X} (d : ClosedCodim i 1)
    {j : U ⟶ X} (c : Complement i j) : Function.Exact (gy d) (pb j)
  pb_res_exact {Y X U : QP K} {i : Y ⟶ X} (d : ClosedCodim i 1)
    {j : U ⟶ X} (c : Complement i j) : Function.Exact (pb j) (res d c)
  res_gy_exact {Y X U : QP K} {i : Y ⟶ X} (d : ClosedCodim i 1)
    {j : U ⟶ X} (c : Complement i j) : Function.Exact (res d c) (gy d)

attribute [local instance] PathConnectedSpace.of_locallyPathConnectedSpace prod_conn

variable {m : ℕ} {Y X U Z W : QP K} {i : Y ⟶ X} {j : U ⟶ X}
variable {L M : LineBundle X.space}

lemma pb_un (u : X ⟶ Y) (m : ℕ) : pb u (un Y m) = un X m :=
  bPull_bOne ..

lemma deg_un (X : QP K) (m : ℕ) : (Hm X m).Deg 0 (un X m) :=
  deg_bOne ..

lemma degree_zero [ConnectedSpace (pts X)] {a : Hm X m} (d : (Hm X m).Deg 0 a) :
    ∃ c : ZMod m, a = c • un X m := by
  obtain ⟨x⟩ : Nonempty (pts X) := inferInstance
  exact ⟨_,d.eq.symm.trans ((bAtPt_const x a).trans (bCnst_eq_smul ..))⟩

namespace Pur

variable (p : Pur m)

def cycle (d : ClosedCodim i 1) : Hm X m := p.gy d (un Y m)

lemma deg_cycle (d : ClosedCodim i 1) : (Hm X m).Deg 2 (p.cycle d) :=
  (p.gy d).deg (deg_un ..)

lemma pb_cycle {k : Z ⟶ W} (d : ClosedCodim i 1) (d' : ClosedCodim k 1)
    {f : W ⟶ X} {g : Z ⟶ Y} (sq : PB g k i f) :
    pb f (p.cycle d) = p.cycle d' := by
  rw [cycle,p.pb_gy d d' sq,pb_un]; rfl

def ch (X : QP K) (L : LineBundle X.space) : Hm X m :=
  pb (X.vectorZero L) (p.cycle (X.vectorZero_codim L))

lemma deg_ch (X : QP K) (L : LineBundle X.space) :
    (Hm X m).Deg 2 (p.ch X L) :=
  (pb _).deg₀ (p.deg_cycle _)

lemma pb_ch (L : LineBundle X.space) (u : Y ⟶ X) :
    pb u (p.ch X L) = p.ch Y (L.pull u.hom) := by
  rw [ch, ← pb_comp, (X.vectorZero_pb L u).comm, pb_comp,
    p.pb_cycle _ (Y.vectorZero_codim _) (X.vectorZero_pb L u)]
  rfl

lemma proj_ch (L : LineBundle X.space) :
    pb (X.vectorProj L) (p.ch X L) = p.cycle (X.vectorZero_codim L) := by
  have h := B_cyl cx (ZMod m) (X.vectorScale L)
  rw [X.vectorScale_zero,X.vectorScale_one] at h
  rw [ch,← pb_comp]
  change pb (X.vectorProj L ≫ X.vectorZero L) (M := ZMod m) = pb (𝟙 _) at h
  rw [h,pb_id]

lemma sect_ch (s : L.Section) :
    pb (X.vectorSect L s) (p.cycle (X.vectorZero_codim L)) = p.ch X L := by
  rw [← proj_ch, ← pb_comp]; exact pb_id _

omit p in
lemma cut_sq (c : Cut X.space) (h : Cut.CutBy c.single i.hom) :
    PB i i (X.vectorZero c.L) (X.vectorSect c.L c.s) := by
  refine (X.vector_cutBy c.L).pb h ?_
  refine Sch.hom_ext fun _ y => ?_
  have hz := (h.range _).mp ⟨y,rfl⟩ ()
  exact congrArg (LineBundle.VecRaw.mk _) (Eq.symm hz)

lemma cut_ch (c : Cut X.space) (h : Cut.CutBy c.single i.hom)
    (d : ClosedCodim i 1) :
    p.ch X c.L = p.cycle d := by
  rw [← p.sect_ch c.s]
  exact p.pb_cycle _ _ (cut_sq c h)

lemma iso_ch (e : L.Iso M) : p.ch X L = p.ch X M := by
  have sq : PB (𝟙 X) (X.vectorZero L) (X.vectorZero M) (X.vectorIso L e).hom := by
    refine Sch.PtPullback.of (.of_horiz_isIso ⟨Sch.hom_ext fun _ x => ?_⟩)
    exact congrArg (LineBundle.VecRaw.mk _) (map_zero (e.app x)).symm
  rw [ch,ch, ← p.pb_cycle (X.vectorZero_codim M) _ sq, ← pb_comp, ← sq.comm, Category.id_comp]

lemma one_ch (X : QP K) : p.ch X 1 = 0 := by
  let x : PtsK (trivial K) := ()
  exact (p.pb_ch 1 (X.const x)).symm.trans (pb_const X x (p.deg_ch ..) (by decide))

lemma span_ch [ConnectedSpace (pts X)] (L : LineBundle X.space)
    {a : Hm X m} (da : (Hm X m).Deg 2 a)
    (h : pb (X.framesProj L) a = 0) :
    ∃ r : ZMod m, a = r • p.ch X L := by
  let d := X.vectorZero_codim L
  obtain ⟨b,db,hb⟩ := (p.gy d).lift_deg ((pb (X.vectorProj L)).deg₀ da)
    ((p.gy_pb_exact d (X.frames_complement L) _).mp (by rw [← pb_comp]; exact h))
  obtain ⟨r,rfl⟩ := degree_zero db
  refine ⟨r, ?_⟩
  rw [ch, cycle, ← pb_smul, ← ZMod.map_smul, hb, ← pb_comp]
  exact (pb_id a).symm

omit p in
lemma taut_iso (X : QP K) (L : LineBundle X.space) :
    Nonempty ((L.pull (X.framesProj L).hom).Iso 1) :=
  (LineBundle.Iso.nonempty_one_iff).mpr
    ⟨L.taut.pull (X.framesIncl L).hom,
      (LineBundle.Section.isFrame_iff _).mpr fun x => x.frame.generates⟩

omit p in
lemma const_iso (Y : QP K) (L : LineBundle X.space) (x : PtsK X) :
    Nonempty ((L.pull (Y.const x).hom).Iso 1) := by
  let e : PtsK (X.frames L) := ⟨x,Classical.ofNonempty⟩
  exact (taut_iso X L).map (fun i => i.pull (Y.const e).hom)

lemma defect [ConnectedSpace (pts X)] (L M : LineBundle X.space) :
    ∃ r : ZMod m, p.ch X (L*M) - (p.ch X L + p.ch X M) = r • p.ch X L := by
  refine p.span_ch L ((p.deg_ch ..).sub ((p.deg_ch ..).add (p.deg_ch ..))) ?_
  rw [map_sub, map_add, p.pb_ch,p.pb_ch,p.pb_ch]
  obtain ⟨e⟩ := taut_iso X L
  let N := M.pull (X.framesProj L).hom
  have h : ((L*M).pull (X.framesProj L).hom).Iso N :=
    (e.tensor (.refl N)).trans (.lid _)
  rw [p.iso_ch h, p.iso_ch e,p.one_ch,zero_add,sub_self]

lemma mul_ch [ConnectedSpace (pts X)] (L M : LineBundle X.space) :
    p.ch X (L*M) = p.ch X L + p.ch X M := by
  obtain ⟨x⟩ := pts_nonempty (X := X)
  obtain ⟨r,hr⟩ := p.defect (L.pull (prodFst X X).hom) (M.pull (prodSnd X X).hom)
  have k (u : X ⟶ X) : p.ch X (L*M.pull u.hom) - (p.ch X L + p.ch X (M.pull u.hom))
      = r • p.ch X L := by
    have h := congrArg (pb (prodLift (𝟙 X) u)) hr
    rw [map_sub,map_add,pb_smul,p.pb_ch,p.pb_ch,p.pb_ch] at h
    exact h
  obtain ⟨e⟩ := const_iso X M x
  have h := k (X.const x)
  rw [p.iso_ch (((LineBundle.Iso.refl L).tensor e).trans (.rid _)),
      p.iso_ch e,p.one_ch,add_zero,sub_self] at h
  exact sub_eq_zero.mp ((k (𝟙 X)).trans h.symm)

lemma pow_ch [ConnectedSpace (pts X)] (L : LineBundle X.space) (n : ℕ) :
    p.ch X (L^n) = n • p.ch X L := by
  induction n with
  | zero => rw [zero_smul]; exact p.one_ch _
  | succ n ih =>
    change p.ch X (L^n * L) = _
    rw [p.mul_ch,ih,succ_nsmul]

end Pur

lemma origin_codim : ClosedCodim (gaZero K) 1 :=
  .of_dim (trivial_dim K) (ga_dim K) rfl

lemma origin_range {S : Type} [CommRing S] (s : K →+* S) (z : S) :
    z ∈ Set.range ((gaZero K).hom.app s) ↔ z = 0 :=
  ⟨fun ⟨_,e⟩ => e.symm, fun e => ⟨(),e.symm⟩⟩

lemma origin_pair : Complement (gaZero K) (gmIncl K) where
  closed := inferInstance
  opened := inferInstance
  field z := by rw [range_gmIncl,origin_range,isUnit_iff_ne_zero]

def ray (e : PtsK (X.frames L)) : ga K ⟶ X.vectors L :=
  prodLift ((ga K).const e ≫ X.framesIncl L) (𝟙 _) ≫ X.vectorScale L

lemma ray_vert (e : PtsK (X.frames L)) :
    vert e ≫ X.framesIncl L = gmIncl K ≫ ray e := rfl

lemma ray_zero (e : PtsK (X.frames L)) :
    PB ((trivial K).const (Y := X) e.point) (gaZero K) (X.vectorZero L) (ray e) := by
  refine (X.vector_cutBy L).pb ⟨(Sch.mono_scheme_iff _).mp inferInstance,?_⟩ (Sch.hom_ext ?_)
  · intro S _ s z
    let a : S := z
    let v := ((ga K).const e).hom.app s z
    rw [origin_range]
    change a = 0 ↔ ∀ _ : Unit, a • v.frame.val = 0
    refine ⟨fun h _ => by rw [h, zero_smul], fun h => ?_⟩
    simpa using congrArg v.frame.coord (h ())
  · intro S _ s _
    let v := ((ga K).const e).hom.app s (0 : S)
    exact congrArg (LineBundle.VecRaw.mk _) (zero_smul S v.frame.val).symm

namespace Pur

variable (p : Pur m)

lemma res_un (d : ClosedCodim i 1) (c : Complement i j) (h : p.cycle d = 0) :
    ∃ a, (Hm U m).Deg 1 a ∧ p.res d c a = un Y m :=
  (p.res d c).lift_deg (deg_un _ _) ((p.res_gy_exact d c _).mp h)

/-- Winding character normalized to residue one. -/
def Winding (w : Hm Torus m) : Prop :=
  (Hm Torus m).Deg 1 w ∧ p.res origin_codim origin_pair w = un (trivial K) m

variable {p} in
lemma Winding.full {w : Hm Torus m} (h : p.Winding w) : FullChar w := by
  refine ⟨h.1,fun n e => ?_⟩
  have k := congrArg (bAtPt (X := pts (trivial K)) (M := ZMod m) ()) (congrArg (p.res origin_codim origin_pair) e)
  rw [map_nsmul, h.2, map_nsmul, un, bAtPt_bOne, nsmul_one, map_zero, map_zero] at k
  exact (ZMod.natCast_eq_zero_iff ..).mp k

/-- A degree-one class on frames with residue one. -/
structure Tone (a : Hm (X.frames L) m) : Prop where
  deg : (Hm _ _).Deg 1 a
  res : p.res (X.vectorZero_codim L) (X.frames_complement L) a = un X m

lemma has_tone (h : p.ch X L = 0) : ∃ a : Hm (X.frames L) m, p.Tone a := by
  obtain ⟨a,d,r⟩ := p.res_un (X.vectorZero_codim L) (X.frames_complement L) (by
    rw [← proj_ch,h,map_zero])
  exact ⟨a,d,r⟩

variable {p} in
lemma Tone.full [ConnectedSpace (pts X)] {a : Hm (X.frames L) m}
    (h : p.Tone a) : ∃ e, FullChar (pb (vert e) a) := by
  have := frames_conn L
  obtain ⟨e⟩ := pts_nonempty (X := X.frames L)
  refine ⟨e,Winding.full (p := p) ⟨(pb _).deg₀ h.deg, ?_⟩⟩
  rw [← p.pb_res (X.vectorZero_codim L) (X.frames_complement L) _ _ (ray_zero e) (ray_vert e),
      h.res,pb_un]

/-- Vanishing of the Chern class gives a root over K. -/
theorem radical [NeZero m] [ConnectedSpace (pts X)] (h : p.ch X L = 0) :
    Nonempty (Radical m L) := by
  obtain ⟨a,t⟩ := p.has_tone h
  obtain ⟨e,k⟩ := t.full
  obtain ⟨N,_⟩ := unit_radical t.deg e k
  exact ⟨N⟩

end Pur

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
