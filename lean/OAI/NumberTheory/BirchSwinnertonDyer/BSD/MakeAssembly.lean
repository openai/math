module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoatTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PullSheet


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

/-! ## Gluing from slices -/

namespace BSD

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

namespace SharedCat.Sat.IsInvertible

variable {I T C : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C]
variable {X Y : Sh I T C} {d : T} {f : Sat X Y d}

def sheet (hf : f.IsInvertible) : PullSheet (.translate d) X Y :=
  let i := asIso f.asNat
  ⟨i⟩

theorem pt_sheet [Abelian C] [HasVectors C]
    (hf : f.IsInvertible) (x : Pt X) : hf.sheet.pt x = f.pt x := rfl

end SharedCat.Sat.IsInvertible

namespace P4.LegTwist.PDiagram

variable {I P S L : Type*} [Finite I]
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
variable [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
variable {C : Type*} [Category* C]

variable (F : PDiagram (I → L) (Sh I (Twist I P S) C))

def join (l : I → L) : PullSheet (slice l) (F.obj l) (assemble F) where
  iso := NatIso.ofComponents (fun _ => Iso.refl _) fun {d e} f => by
    change (F.obj l).map f ≫ 𝟙 _ = 𝟙 _ ≫ ((F.map (le_refl l)).app _ ≫ (F.obj l).map f)
    simp [F.map_id]

variable [Abelian C] [HasVectors C] {l m : I → L}

lemma pt_join_map (h : l ≤ m) (x : Pt (F.obj l)) :
    (F.join l).pt x ≤ (F.join m).pt (x.ap (F.map h)) := by
  refine ⟨⟨le_rfl, h⟩, ?_⟩
  let G := sections I C
  let a := ((F.map h).app x.deg)
  change ((x.val.ap (G.map (𝟙 ((F.obj l).obj x.deg)))).ap
      (G.map (a ≫ (F.obj m).map (𝟙 x.deg)))) =
    (x.val.ap (G.map a)).ap (G.map (𝟙 _))
  simp

variable {U D : Type*} [Category* D] [Abelian D]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable [LinearOrder I] [HasVectors D] [VectorSpan C] [VectorSpan D]
variable {A B : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable {r : RayData I A (LegTwist I P S L)} {s : RayData I B U}
variable {Y : Sh I U D}

/-- Assemble compatible tests out of the slices. -/
lemma glue (G : C ⥤ D) [Vec.Push G] [Vec.SpanPush G]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : TMap (LegTwist I P S L) U) (rays : τ.Rays r s)
    (hX : r.IsWeak (assemble F)) (hY : s.IsWeak Y)
    (hx : r.ConcentratedHigh (RΓ (assemble F))) (sp : r.SpannedHigh (assemble F))
    (φ : TMap (Twist I P S) U)
    {Z : (I → L) → Sh I U D} {σ : (I → L) → TMap U U}
    (T : ∀ l, Txn G φ (F.obj l) (Z l))
    (W : ∀ l, PullSheet (σ l) (Z l) Y)
    (deg : ∀ l d, τ (slice l d) = σ l (φ d))
    (le : ∀ l m (h : l ≤ m) x, (W l).pt ((T l).pt x) ≤ (W m).pt ((T m).pt (x.ap (F.map h)))) :
    ∃ t : Txn G τ (assemble F) Y,
      ∀ l x, t.pt ((F.join l).pt x) = (W l).pt ((T l).pt x) := by
  let R (x : Pt (assemble F)) (y : Pt Y) :=
    ∃ l v, x = (F.join l).pt v ∧ y = (W l).pt ((T l).pt v)
  have hr : Pt.Consistent R := by
    rintro _ _ _ _ ⟨l, v, rfl, rfl⟩ ⟨m, w, rfl, rfl⟩ h -
    have hl : l ≤ m := (Pt.deg_mono h).2
    have hd : v.deg ≤ w.deg := (Pt.deg_mono h).1
    apply (le l m hl v).trans
    apply (W m).pt_mono
    apply (T m).pt_mono
    exact (F.join m).le_of_pt_le
      (Pt.le_of_common (F.pt_join_map hl v) h ⟨hd, le_rfl⟩) hd
  obtain ⟨t, ht⟩ := Txn.lift_pt G τ rays hX hY hx sp R hr (by
    rintro ⟨d, l⟩
    change Txn.Realizes G R (slice l d) (τ (slice l d))
    rw [deg]
    exact (F.join l).realizes_txn (W l) (T l) (fun v => ⟨l, v, rfl, rfl⟩) d)
  refine ⟨t, fun l x => ?_⟩
  have e : (t.pt ((F.join l).pt x)).deg = ((W l).pt ((T l).pt x)).deg := deg ..
  exact Pt.eq_of_le (hr (ht _) ⟨l, x, rfl, rfl⟩ le_rfl e.le) e

end P4.LegTwist.PDiagram
end BSD

/-! ## What to prove on every cover -/

namespace BSD.P4.Model

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {R : Realization} [R.World]
variable {α I : Type} [LinearOrder I]
variable {b : Budget α} {B : α → AxBlock ℝ I}
variable {x y z w : α → Wrd I}

variable [Finite I] {X : Room R B (.leg b I)}

abbrev LegScan (X : Room R B (.leg b I)) (x : α → Wrd I) :=
  Scan (.leg b I) X (fun q => q.sense.X (x q.i))

variable (M : Model R) (F : LegScan X x)

/-- Sensor test for a cover sheet: intertwine tests via stripping. -/
def ShowsCover (s : Cover b x y) (hy : M.Valid b B y)
    (S : PullSheet (LegTwist.slice s.legs) (M.X b B y) X) : Prop :=
  ∀ q v, (F.test q).pt (S.pt v) = (s.change q.i q.sense).pt (((M.scan hy).test q).pt v)

/-- Each ordinary slice of the leg expansion agrees with a covered model. -/
def Layered : Prop :=
  ∀ ⦃y⦄ (s : Cover b x y) (hy : M.Valid b B y), ∃ S, M.ShowsCover F s hy S

variable {M F}
namespace Layered

def sheet (h : M.Layered F) (s : Cover b x y) (hy : M.Valid b B y) :
    PullSheet (LegTwist.slice s.legs) (M.X b B y) X :=
  (h s hy).choose

theorem shows (h : M.Layered F) (s : Cover b x y) (hy : M.Valid b B y) :
    M.ShowsCover F s hy (h.sheet s hy) :=
  (h s hy).choose_spec

end Layered
end BSD.P4.Model

namespace BSD.P4.Sonde

open P2 Log

variable {α I : Type} {R : Realization} {b : Budget α} {B : α → AxBlock ℝ I}

lemma tw_coat (q : Sonde R b B) (s : Leg.Coat b I) (d) :
    q.tw (.leg b I) (LegTwist.slice s.legs d) =
      q.tw (.ord b I) d + STw.ofTT q.p (s.fee.eval q.i) := by
  rw [tw_apply, tw_apply, ← map_add, Dial.leg_eval, Dial.ord_eval]
  congr 1
  apply LegTwist.ext <;> simp [Leg.Coat.fee]
  rfl

end BSD.P4.Sonde

/-! ## Construction by canonical coats -/

namespace BSD.P4.Model.LegAssembly

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {R : Realization} [R.World]
variable {α I : Type} [LinearOrder I]
variable {b : Budget α} {B : α → AxBlock ℝ I}
variable {x y z w : α → Wrd I}

variable [Fintype I] (M : Model R) [M.Full]

abbrev outer (x : α → Wrd I) (l : I → ClosedLeg b) (i) :=
  (Coat.ofLegs l).onWord x i

/-- Canonical cover for slice l. -/
def canonical (x : α → Wrd I) (l : I → ClosedLeg b) : Cover b x (outer x l) :=
  .basic (Coat.ofLegs l) x

variable (hx : M.Valid b B x)
include hx

omit [LinearOrder I] in
lemma ok (l : I → ClosedLeg b) : M.Valid b B (outer x l) :=
  (Coat.ofLegs l).valid hx

def diagram : LegTwist.PDiagram (I → ClosedLeg b) (Room R B (.ord b I)) where
  obj l := M.X b B (outer x l)
  map {l m} _ := M.promote B (canonical x l) (canonical x m)
  map_id _ := M.promote_id _ (ok M hx _)
  map_comp h k := M.promote_trans _ _ hx (ok M hx _) (ok M hx _) _ (ok M hx _) h k

/-- The assembly on valid words. -/
def core : Room R B (.leg b I) :=
  LegTwist.assemble (diagram M hx)

lemma pm : IsPMat (Dial.leg b I).rays (core M hx) := by
  apply (LegTwist.isPMat_iff (Dial.ord b I).rays _).mpr
  intro l
  unfold LegTwist.onLeg core
  rw [LegTwist.assemble_slice]
  exact (M.scan (ok M hx l)).pm

lemma exists_scan :
    ∃ F : LegScan (core M hx) x, ∀ l, M.ShowsCover F (canonical x l) (ok M hx l)
      ((diagram M hx).join l) := by
  have hp := pm M hx
  have sense := (M.scan hx).pmSense
  have tests (q : Sonde R b B) := (diagram M hx).glue (Obj.change q.change)
    _ (q.rays_tw (.leg b I)) hp.toIsWeak (sense q).toIsWeak hp.conc_high hp.spannedHigh
    _ (fun l => (M.scan (ok M hx l)).test q)
    (fun l => ((canonical x l).inv_change q.i q.sense).sheet)
    (fun l => q.tw_coat (canonical x l).toCoat)
    (fun l m h => M.promote_test (canonical x l) (canonical x m) hx (ok M hx l) (ok M hx m) h q)
  choose t ht using tests
  exact ⟨⟨hp, sense, t⟩, fun l q => ht q l⟩

lemma layered : ∃ F : LegScan (core M hx) x, M.Layered F := by
  obtain ⟨F, hF⟩ := exists_scan M hx
  refine ⟨F, fun {y} s hy => ?_⟩
  let l := s.legs
  let i := M.promotion s (canonical x l) hx hy (ok M hx l) rfl
  refine ⟨((diagram M hx).join l).pre i, fun q v => ?_⟩
  refine Eq.symm (Pt.eq_of_le ?_ ?_)
  · erw [((diagram M hx).join l).pt_pre i v, hF l q]
    exact M.promote_test s (canonical x l) hx hy (ok M hx l) le_rfl q v
  simp only [Sat.deg_pt, Txn.deg_pt, PullSheet.deg_pt]
  exact (q.tw_coat s.toCoat _).symm

omit hx

lemma exists_layered :
    ∃ X : Room R B (.leg b I), M.Valid b B x → ∃ F : LegScan X x, M.Layered F := by
  by_cases h : M.Valid b B x
  · exact ⟨_, fun _ => layered M h⟩
  · exact ⟨(Functor.const _).obj ((M.X b B x).obj 0), fun hw => (h hw).elim⟩

end BSD.P4.Model.LegAssembly

end
end

public section
noncomputable section

/-! ## Choice -/

namespace BSD.P4.Model

open P2 Log

variable {R : Realization} [R.World] {α I : Type} [Fintype I] [LinearOrder I]
variable (M : Model R) [M.Full]
variable (b : Budget α) (B : α → AxBlock ℝ I) (x : α → Wrd I)

noncomputable opaque legPack :
    {X : Room R B (.leg b I) // M.Valid b B x → ∃ F : LegScan X x, M.Layered F} :=
  ⟨_, (LegAssembly.exists_layered (b := b) (B := B) (x := x) M).choose_spec⟩

theorem pm_legPack (hx : M.Valid b B x) :
    IsPMat (TTb.rays b I) (M.legPack b B x).val :=
  ((M.legPack b B x).property hx).choose.pm

end BSD.P4.Model

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
