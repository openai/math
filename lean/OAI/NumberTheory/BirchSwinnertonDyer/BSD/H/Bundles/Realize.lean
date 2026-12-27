module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Election.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Election.Retain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.DenseTest.Dense
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl.Retains.Tensorize

/-!
# Decorated extension theorem: tensorization and conclusion
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

namespace Setup

variable (P : Setup) {X Y Z : P.R}

variable (T : P.cyl.Tensorization)

abbrev K (X : P.R) := Subobject (T.E.obj X)

abbrev finalDegree (x : P.Mark X) : Degree (P.K T X) :=
  (T.restrict P.system).degree x

theorem final_apply (x : P.Mark X) (a) :
    P.finalDegree T x a = P.δ x (T.cut a) := rfl

theorem final_val (x : P.Mark X) (a) :
    (P.finalDegree T x).val a = (P.δ x).val (T.cut a) := rfl

theorem final_size (X : P.R) : size (⊤ : P.K T X) = P.m X := by
  rw [SharedCat.size_top, T.len_obj, P.len_J]

theorem cut_score (p : Tilt (P.K T X)) (a : P.K T X) :
    (p.via T.cut).score (T.cut a) = p.score a := by
  induction p with
  | nil => rfl
  | cons i p ih => rw [Tilt.via_cons, Tilt.score_cons, Tilt.score_cons, ← T.cut_inf,
      T.size_cut, ih]

theorem cut_tilt (x : P.Mark X) (p : Tilt (P.K T X)) (a : P.K T X) :
    (P.δ x).tilt (p.via T.cut) (T.cut a) = (P.finalDegree T x).tilt p a := by
  rw [Degree.tilt_apply, Degree.tilt_apply, P.cut_score, P.final_apply]

theorem cut_call (x : P.Mark X) (p : Tilt (P.K T X)) (s : ℝ) :
    ((P.finalDegree T x).tilt p).call s ≤ ((P.δ x).tilt (p.via T.cut)).call s := by
  refine Degree.call_le fun a ha ↦ ?_
  obtain ⟨hr,hv⟩ := Degree.coe_le_iff.mp (ha.coe.le.trans (P.cut_tilt T x p a).ge)
  rw [← T.size_cut a]
  exact (sub_le_sub hv le_rfl).trans (Degree.le_call hr s)

variable (eq : T.cuts = P.keep)
include eq

theorem keep_iff (a : P.LC X) :
    a ∈ P.keep X ↔ ∃ b : P.K T X, T.cut b = a := by rw [← eq]; rfl

/-- Generating cuts in final category. -/
def gen (i : Req P X) := ((P.keep_iff T eq _).mp (P.keep_cut i)).choose

theorem cut_gen (i : Req P X) : T.cut (P.gen T eq i) = i.cut :=
  ((P.keep_iff T eq _).mp (P.keep_cut i)).choose_spec

theorem gen_dense (X : P.R) : DenseRange (P.gen T eq (X := X)) := by
  intro a
  have ha := (P.keep_iff T eq _).mpr ⟨a,rfl⟩
  rw [keep, Metric.mem_closure_iff] at ha
  refine Metric.mem_closure_iff.mpr fun ε he ↦ ?_
  obtain ⟨-,⟨i,rfl⟩,h⟩ := ha ε he
  exact ⟨_, ⟨i,rfl⟩, by rwa [← T.isometry_cut.dist_eq, P.cut_gen]⟩

abbrev restricted (x : P.Mark X) (p : Tilt (Req P X)) :=
  (P.finalDegree T x).tilt (p.via (P.gen T eq))

/-- Tilted calls with generator references aren't lost:
a generator witnesses the maximum. -/
theorem call_eq (x : P.Mark X) (p : Tilt (Req P X)) :
    (P.restricted T eq x p).call = (P.tilt x p).call := by
  have e : (p.via (P.gen T eq)).via T.cut = p.via Req.cut := by
    simp only [Tilt.via_via, Function.comp_def, P.cut_gen]
  funext s
  apply le_antisymm
  · rw [tilt, ← e]
    exact P.cut_call T ..
  have win := P.ask_win x p s
  let i := P.ask x p s
  let a := P.gen T eq i
  have de : P.tilt x p i.cut = P.restricted T eq x p a := by
    rw [tilt, ← e, ← P.cut_gen T eq i]
    exact P.cut_tilt T ..
  obtain ⟨hr,hv⟩ := Degree.coe_le_iff.mp (win.rat.coe.le.trans de.le)
  have sz := T.size_cut (P.gen T eq i)
  rw [P.cut_gen] at sz
  rw [← win.2, sz]
  exact (sub_le_sub hv le_rfl).trans (Degree.le_call hr s)

theorem law_eq (x : P.Mark X) (p : Tilt (Req P X)) :
    (P.restricted T eq x p).law = (P.tilt x p).law := by
  refine Degree.law_eq _ (P.tilt x p).integrable fun s ↦ ?_
  rw [Degree.integral_call, P.call_eq]

theorem conv_eq (x : P.Mark X) (y : P.Mark Y) (p) (q) (s) :
    (P.restricted T eq x p).conv (P.restricted T eq y q) s =
      (P.tilt x p).conv (P.tilt y q) s := by
  rw [Degree.conv, Degree.conv, P.call_eq, P.law_eq]

theorem upper_gen (x : P.Mark X) (y : P.Mark Y)
    (p : Tilt (Req P X)) (q : Tilt (Req P Y)) (s : ℝ) :
    ((P.finalDegree T (P.mul x y)).tilt
      ((p.via (P.gen T eq)).via (leftCut T.E Y) ++
        (q.via (P.gen T eq)).via (rightCut T.E X))).call s ≤
    (P.restricted T eq x p).conv (P.restricted T eq y q) s := by
  rw [P.conv_eq]
  apply (P.cut_call T ..).trans
  simpa only [Tilt.via_append, Tilt.via_via, Function.comp_def, T.cut_leftCut,
    T.cut_rightCut, P.cut_gen] using P.upper x y p q s

theorem ops (X Y : P.R) : FrameOps (leftCut T.E Y) (rightCut T.E X) where
  l_inf a b := T.cut_injective (by simp only [T.cut_inf, T.cut_leftCut, Cyl.left_inf])
  l_sup a b := T.cut_injective (by simp only [T.cut_sup, T.cut_leftCut, Cyl.left_sup])
  l_top := T.cut_injective (by simp [T.cut_leftCut])
  r_inf a b := T.cut_injective (by simp only [T.cut_inf, T.cut_rightCut, Cyl.right_inf])
  r_sup a b := T.cut_injective (by simp only [T.cut_sup, T.cut_rightCut, Cyl.right_sup])
  r_top := T.cut_injective (by simp [T.cut_rightCut])
  rect a b := by
    rw [← T.size_cut, T.cut_inf, T.cut_leftCut, T.cut_rightCut, ← T.size_cut a, ← T.size_cut b]
    exact P.retains.size_rect ((P.keep_iff T eq _).mpr ⟨_,rfl⟩) ((P.keep_iff T eq _).mpr ⟨_,rfl⟩)

theorem framed (x : P.Mark X) (y : P.Mark Y) :
    Frame (P.finalDegree T x) (P.finalDegree T y) (P.finalDegree T (P.mul x y))
      (leftCut T.E Y) (rightCut T.E X) where
  toFrameOps := P.ops T eq ..
  upper := DenseTest.upper _ _ _ (P.ops T eq X Y)
    (P.gen_dense T eq X) (P.gen_dense T eq Y) (P.upper_gen T eq x y)
  lower_l a ha := by
    rw [P.final_apply, T.cut_leftCut, P.final_size, P.final_val, P.final_val,
      T.cut_top, ← T.size_cut a]
    exact P.δ_left x y ha
  lower_r b hb := by
    rw [P.final_apply, T.cut_rightCut, P.final_size, P.final_val, P.final_val,
      T.cut_top, ← T.size_cut b, mul_comm, mul_comm (P.m X), add_comm]
    exact P.δ_right x y hb

omit eq

/-- Common ambient. -/
def span : Span P.F where
  B := T.G
  P := T.E
  I := P.I
  old := P.lift
  fresh := T.π
  len_old := P.len_lift
  len_fresh := T.len_π
  iso := T.e.symm

theorem match_iff (a : P.Cut X) (b : P.K T X) :
    (P.span T).Match a b ↔ T.cut b = P.old a := by
  change (P.old a).push (T.iso X).inv = b.fmap T.π ↔
    (b.fmap T.π).push (T.iso X).hom = P.old a
  constructor
  · intro h
    rw [← h, ← Subobject.push_comp, Iso.inv_hom_id, Subobject.push_id]
  · intro h
    rw [← h, ← Subobject.push_comp, Iso.hom_inv_id, Subobject.push_id]

def extension (eq : T.cuts = P.keep) : Extension P.ready where
  toSpan := P.span T
  scheme := T.restrict P.system
  framed := P.framed T eq
  exists_match x a ha := by
    obtain ⟨b,h⟩ := (P.keep_iff T eq _).mp (P.keep_old ha)
    exact ⟨b, (P.match_iff T a b).mpr h⟩
  match_left {X a b} h Y := by
    refine (P.match_iff T (leftCut P.F Y a) (leftCut T.E Y b)).mpr ?_
    rw [T.cut_leftCut, (P.match_iff T a b).mp h, P.left_old, Cyl.ofBraided_left]
  match_right {Y a b} h X := by
    refine (P.match_iff T (rightCut P.F X a) (rightCut T.E X b)).mpr ?_
    rw [T.cut_rightCut, (P.match_iff T a b).mp h, P.right_old, Cyl.ofBraided_right]
  top x := by
    change P.finalDegree T x ⊤ = P.d x ⊤
    rw [P.final_apply, T.cut_top, ← (P.δ x).rat_top.coe, P.δ_top, (P.d x).rat_top.coe]
  base_nonpos X b := P.neutral X (T.cut b)
  lower {X} x {a b} h := by
    change P.d x a ≤ P.δ x (T.cut b)
    rw [(P.match_iff T a b).mp h]
    exact P.δ_old x a
  difference {X} x y {a b} h ha := by
    change (P.δ x).val (T.cut b) - (P.δ y).val (T.cut b) = _
    rw [(P.match_iff T a b).mp h]
    exact P.δ_difference x y ha

theorem exists_extension : Nonempty (Extension P.ready) := by
  obtain ⟨T,h⟩ := P.retains.tensorize
  exact ⟨P.extension T h⟩

end Setup
end Election

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    (s : Scheme D F)
variable [MonoidalCategory G] [SymmetricCategory G] [Linear ℚ G] [TensorExact G]
    [Length.Complete G] [Length.Multiplicative G] [F.Braided]

theorem extension_impl {s : Scheme D F} (r : Ready s) :
    Nonempty (Extension r) :=
  Election.Setup.exists_extension {
    R := R
    D := D
    G := G
    F := F
    scheme := s
    ready := r }

end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
