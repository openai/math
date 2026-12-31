module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ClearSpec.ClearModels
import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.WeakPullback
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Models from embeddings and covers

A joint-pair embedding property implies that all objects have "issued" models,
stable under tensor product and transporting morphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ClearSpec

open ArithmeticIntersections Arith
open scoped Ac Tensor

variable {R : Arith} {H : Ac.{0}} [Abel H] [Tensor H] [Measured H]
  (i : TFun H R.B) (x : Point R)
  {X Y Z T : R.C}
  {W : Ac.{0}} [Tensor W] (w : TFun W H)

variable {i x}

/-- Model with simultaneous embedding into standard model of a wire. -/
def Embedded (C : Model i x X) :=
  ∃ (A : W) (f : Mor X (j i (w A))), Here C (std i x (w A)) f ∧ SeenMono x f

/-- Model covered by embedded one. -/
def Issued (C : Model i x X) :=
  ∃ (Y : R.C) (D : Model i x Y), Embedded w D ∧ ∃ f : Mor Y X, Here D C f ∧ f.Epic

variable (i x) in
structure Joint : Prop extends ClearTarget i where
  dense : w.toAF.SubquotDense
  lift {X : R.C} {A B} (f : Mor X (j i (w A))) (g : Mor X (j i (w B))) :
    ∃ (Y : R.C) (D : Model i x Y), Embedded w D ∧ ∃ p : Mor Y X, p.Epic ∧
      Here D (std i x (w A)) (p ≫ₐ f) ∧ Here D (std i x (w B)) (p ≫ₐ g)

variable {w}
variable {C : Model i x X} {D : Model i x Y} {E : Model i x Z} {K : Model i x T}
  {f : Mor X Y} {g : Mor Y Z} {f' : Mor C.obj D.obj} {g' : Mor D.obj E.obj}

namespace Joint

variable (h : Joint i x w)
include h

theorem cover (X) : ∃ (Y : R.C) (D : Model i x Y), Embedded w D ∧ ∃ f : Mor Y X, f.Epic := by
  obtain ⟨_, D, hD, f, hf, -⟩ := h.lift (X := X) (A := tUnit W) (B := tUnit W) 0 0
  exact ⟨_, D, hD, f, hf⟩

theorem embedded (hC : Embedded w C) (hD : Embedded w D) (f : Mor X Y) : Here C D f := by
  obtain ⟨_, a, ha, ma⟩ := hC
  obtain ⟨_, b, hb, mb⟩ := hD
  obtain ⟨_, _, _, p, ep, hpa, hpb⟩ := h.lift a (f ≫ₐ b)
  apply cancel_pre h.toClearTarget (cancel_post h.toClearTarget ha hpa ma) _ ep
  apply cancel_post h.toClearTarget hb _ mb
  rwa [Mor.seq_assoc]

theorem here (hC : Issued w C) (hD : Issued w D) (f : Mor X Y) : Here C D f := by
  obtain ⟨_, _, ca, a, ha, ea⟩ := hC
  obtain ⟨_, _, cb, b, hb, eb⟩ := hD
  obtain ⟨Z, u, v, eu, hv⟩ :=
    AF.Exact.exists_lift_epi (AF.Exact.id _) (a ≫ₐ f) (g := b) eb
  obtain ⟨_, _, d, p, ep⟩ := h.cover Z
  apply cancel_pre h.toClearTarget ((h.embedded d ca (p ≫ₐ u)).seq ha) _ ((ep.seq eu).seq ea)
  rw [Mor.seq_assoc, Mor.seq_assoc, hv, ← Mor.seq_assoc]
  exact (h.embedded d cb _).seq hb

theorem exists_issued (X : R.C) : ∃ C : Model i x X, Issued w C := by
  obtain ⟨_, _, d, f, ef⟩ := h.cover X
  obtain ⟨_, _, e, p, ep⟩ := h.cover f.ker.obj
  obtain ⟨C, hc⟩ := present h.toClearTarget (h.embedded e d (p ≫ₐ f.ker.incl))
    ((ExactA.epi_seq ep).mpr f.exact_ker) ef
  exact ⟨C, _, _, d, f, hc, ef⟩

theorem std_issued (A : H) : Issued w (std i x A) := by
  obtain ⟨B, C, f, p, mf, ep⟩ := h.dense A
  exact ⟨_, std i x C, ⟨B, _, ⟨_, std_map i x f⟩,
    fun r => (exact_leg h.toClearTarget r).map_monic mf⟩, _,
    ⟨_, std_map i x p⟩, h.exact.map_epic ep⟩

end Joint

section
omit [Abel H] [Measured H]

theorem Embedded.issued (hC : Embedded w C) : Issued w C :=
  ⟨_, C, hC, aid _, ⟨_, Match.id C⟩, (IsoA.refl X).hom_epic⟩

theorem seen_iso (e : IsoA X Y) : SeenMono x e.hom :=
  fun r => (r.1.F.iso e).hom_monic

theorem SeenMono.seq (hf : SeenMono x f) (hg : SeenMono x g) : SeenMono x (f ≫ₐ g) := by
  intro r
  rw [AF.map_seq]
  exact (hf r).seq (hg r)

theorem SeenMono.pair (hf : SeenMono x f) {g : Mor Z T} (hg : SeenMono x g) :
    SeenMono x (f ⊗ₐ g) := by
  intro r
  rw [IsoA.hom_seq_eq_iff _ |>.mp (r.1.F.mul_nat f g).symm]
  exact (r.1.F.mul ..).inv_monic.seq (((hf r).tensor (hg r)).seq (r.1.F.mul ..).hom_monic)

variable (i x w) in
theorem unit_issued : Issued w (unit i x) := by
  apply Embedded.issued
  exact ⟨tUnit _, _,
    ⟨_, (std_unit i x).seq (std_map i x w.unit.hom)⟩,
    (seen_iso _).seq (seen_iso ((j i).iso _))⟩

theorem Embedded.pair (hC : Embedded w C) (hD : Embedded w D) : Embedded w (C.pair D) := by
  obtain ⟨A, _, ha, ma⟩ := hC
  obtain ⟨B, _, hb, mb⟩ := hD
  exact ⟨A ⊗ₒ B, _, (ha.pair hb).seq
    ⟨_, (std_mul i x _ _).seq (std_map i x (w.mul A B).hom)⟩,
    (ma.pair mb).seq ((seen_iso _).seq (seen_iso ((j i).iso _)))⟩

theorem Issued.pair (hC : Issued w C) (hD : Issued w D) : Issued w (C.pair D) := by
  obtain ⟨_, _, ca, _, ha, ea⟩ := hC
  obtain ⟨_, _, cb, _, hb, eb⟩ := hD
  exact ⟨_, _, ca.pair cb, _, ha.pair hb, ea.tensor eb⟩

end

namespace Joint

variable (h : Joint i x w)
include h

def M (X) := (h.exists_issued X).choose
theorem issued (X) : Issued w (h.M X) := (h.exists_issued X).choose_spec

def map (f : Mor X Y) := (h.here (h.issued _) (h.issued _) f).choose

theorem natural (f : Mor X Y) : Match (h.M _) (h.M _) f (h.map f) :=
  (h.here (h.issued _) (h.issued _) f).choose_spec

def changeModel {D : Model i x X} (c : Issued w C) (d : Issued w D) : IsoA C.obj D.obj where
  hom := (h.here c d (aid X)).choose
  inv := (h.here d c (aid X)).choose
  hom_inv := agree h.toClearTarget
    ((h.here c d _).choose_spec.seq (h.here d c _).choose_spec) (.id _) (Mor.aid_seq _)
  inv_hom := agree h.toClearTarget
    ((h.here d c _).choose_spec.seq (h.here c d _).choose_spec) (.id _) (Mor.aid_seq _)

abbrev mul (X Y) := h.changeModel ((h.issued X).pair (h.issued Y)) (h.issued _)
abbrev zero := h.changeModel (unit_issued ..) (h.issued _)

theorem prod (X Y) : Match ((h.M X).pair (h.M Y)) (h.M _) (aid _) (h.mul X Y).hom :=
  (h.here ((h.issued X).pair (h.issued Y)) (h.issued _) _).choose_spec

theorem start : Match (unit i x) (h.M _) (aid _) h.zero.hom :=
  (h.here (unit_issued ..) (h.issued _) _).choose_spec

abbrev F : TFun R.C H where
  obj X := (h.M X).obj
  map f := h.map f
  map_aid X := agree h.toClearTarget (h.natural _) (.id _) rfl
  map_seq f g := agree h.toClearTarget (h.natural _) ((h.natural f).seq (h.natural g)) rfl
  map_add f g := agree h.toClearTarget (h.natural _) ((h.natural f).add (h.natural g)) rfl
  mul := h.mul
  unit := h.zero
  mul_nat f g := agree h.toClearTarget
    (((h.natural f).pair (h.natural g)).seq (h.prod _ _))
    ((h.prod _ _).seq (h.natural _)) (by simp)
  assoc X Y Z := agree h.toClearTarget
    (((h.prod X Y).pair (.id (h.M Z))).seq ((h.prod _ _).seq (h.natural _)))
    ((ClearSpec.assoc (h.M X) (h.M Y) (h.M Z)).seq
      (((Match.id _).pair (h.prod _ _)).seq (h.prod _ _))) (by simp)
  braid X Y := agree h.toClearTarget
    ((h.prod X Y).seq (h.natural _))
    ((ClearSpec.braid (h.M X) (h.M Y)).seq (h.prod _ _)) (by simp)
  lunit X := agree h.toClearTarget
    ((h.start.pair (.id (h.M X))).seq ((h.prod _ _).seq (h.natural _)))
    (ClearSpec.lunit (h.M X)) (by simp)
  runit X := agree h.toClearTarget
    (((Match.id (h.M X)).pair h.start).seq ((h.prod _ _).seq (h.natural _)))
    (ClearSpec.runit (h.M X)) (by simp)

abbrev fix (X : H) := h.changeModel (h.issued _) (h.std_issued X)

theorem fix_match (X : H) : Match (h.M _) (std i x X) (aid _) (h.fix X).hom :=
  (h.here (h.issued _) (h.std_issued X) _).choose_spec

def id : TI ((j i).seq h.F) (TFun.id H) where
  app := h.fix
  natural f := agree h.toClearTarget
    ((h.natural ((j i).map f)).seq (h.fix_match _))
    ((h.fix_match _).seq (std_map i x f)) (by simp)
  mul X Y := agree h.toClearTarget
    (((h.prod _ _).seq (h.natural ((j i).mul X Y).hom)).seq (h.fix_match _))
    (((h.fix_match X).pair (h.fix_match Y)).seq (std_mul i x X Y)) (by simp)
  unit := agree h.toClearTarget
    ((h.start.seq (h.natural (j i).unit.hom)).seq (h.fix_match _))
    (std_unit i x) (by simp)

def comparison (r : Rep x) : TI (h.F.seq (leg i r)) r.1.F where
  app X := (h.M X).cmp r
  natural f := (h.natural f r).comm
  mul X Y := by
    change (((leg i r).mul _ _).hom ≫ₐ (leg i r).map (h.mul X Y).hom) ≫ₐ _ = _
    rw [Mor.seq_assoc, (h.prod X Y r).comm, AF.map_aid, Mor.seq_aid, cmp_pair]
  unit := by
    change ((leg i r).unit.hom ≫ₐ (leg i r).map h.zero.hom) ≫ₐ _ = _
    rw [Mor.seq_assoc, (h.start r).comm, AF.map_aid, Mor.seq_aid, cmp_unit]

theorem rightExact (r : Rep x) : (h.F.seq (leg i r)).toAF.RightExact :=
  r.1.rightExact.of_iso (h.comparison r).toAI.symm

theorem unique (r : Rep x) (a b : TI (h.F.seq (leg i r)) r.1.F)
    (e : ∀ X, (a.app (j i X)).hom = (b.app (j i X)).hom) : a = b := by
  refine TI.ext fun X => ?_
  obtain ⟨Y, _, ⟨_, f, -, m⟩, p, hp⟩ := h.cover X
  have step : (a.app Y).hom = (b.app Y).hom := by
    apply (m r).cancel.mp
    rw [← a.natural, ← b.natural, e]
  apply ((h.rightExact r).map_epic hp).cancel.mp
  rw [a.natural, b.natural, step]

theorem universal : Nonempty (UniversalSpec (j i) x) := by
  refine ⟨⟨h.F, ?_, ?_, h.id, ?_⟩⟩
  · exact AF.RightExact.of_seq (h.rightExact (anchor x)) (faithful h.toClearTarget _)
  · intro X
    rw [← len_leg h.toClearTarget (anchor x)]
    exact ((len _).iso ((h.M X).cmp (anchor x))).trans (x.len_rep X)
  · intro P hp
    let r : Rep x := ⟨P, hp⟩
    have e (X) : ((h.comparison r).app (j i X)).hom =
        P.F.map ((j i).map (h.id.app X).hom) := by
      have hX := (h.fix_match X r).comm
      rw [cmp_std, Mor.seq_aid, AF.map_aid, Mor.seq_aid] at hX
      exact hX.symm
    exact ⟨h.comparison r, e, fun _ h' => h.unique r _ _ (fun X => (h' X).trans (e X).symm)⟩

end Joint

end OAI.NumberTheory.Langlands.FundamentalCurve.ClearSpec
