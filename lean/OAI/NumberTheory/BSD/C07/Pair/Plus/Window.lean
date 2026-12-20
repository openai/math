module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.DiagGrid
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Shows
public import OAI.NumberTheory.BSD.C06.LexCut.FiniteJoin
public import OAI.NumberTheory.BSD.C06.LexCut.Length
public import OAI.NumberTheory.BSD.C06.LexCut.RedLinear
public import OAI.NumberTheory.BSD.C06.LexCut.GridSite
public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisInduction
import OAI.NumberTheory.BSD.Cat.Mat.Scalars
import OAI.NumberTheory.BSD.C06.Lex.WidthLinear

/-!
# Cut evaluation window

Reusable diagonal length and lattice criteria for displaying coupled cuts.
-/

@[expose] public section
noncomputable section

open OrderDual
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)
open OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C07

variable {E : Geo} {J : Scope} {A : AC} [A.Tensor]

/-- Comparison on an upward set of diagonals parametrized by `α`. -/
structure Window (F : BLex (widthChart E J) A) (α : Type) where
  fit : α → Prop
  coord : α → J → ℚ
  wt : α → Width
  obj : α → A.Bundle
  map (x : α) : F.eval (wt x) ⟶ᵦ obj x
  Q : A.Point → Prop
  gen : Q A.genPoint
  div : AllDiv J
  inj {x y} : fit x → fit y → coord x = coord y → x = y
  up {x d} : fit x → coord x ≤ d → ∃ y, fit y ∧ coord y = d
  diag (x : α) : wt x = diagW (coord x)
  good {x} : fit x → F.Good (wt x)
  bij {x} : fit x → Function.Bijective (map x).obj

namespace Window

variable {F : BLex (widthChart E J) A} {α : Type} (w : Window F α)
variable {a x : α}

abbrev Family := ∀ x, (w.obj x).DCut

def Reads (X : F.gen.Cut) (U : w.Family) : Prop :=
  ∀ x, w.fit x → (w.map x).fiber.dmap (U x) = toDual (X.eval (w.wt x))

def iso (hx : w.fit x) : F.eval (w.wt x) ≅ᵦ w.obj x :=
  (w.map x).toIso (w.bij hx)

section
variable [LexRedAPI]

def pt (P : A.Point) (hx : w.fit x) :
    (F.red P).eval (w.wt x) ≅ₒ P.obj (w.obj x) :=
  F.compareTo P (w.good hx) (w.iso hx)

def Lifts (P : A.Point) (V : ∀ x, (P.obj (w.obj x)).DCut) : Prop :=
  ∃ Y : (F.red P).Cut, ∀ x (hx : w.fit x),
    (w.pt P hx).hom.dmap (V x) = toDual (Y.eval (w.wt x))

def Liftable (U : w.Family) : Prop :=
  ∀ P, w.Q P → w.Lifts P (fun x => P.dspec (w.obj x) (U x))

end

structure Above (a x : α) : Prop where
  fit : w.fit x
  le : w.coord a ≤ w.coord x

theorem here (ha : w.fit a) : w.Above a a := ⟨ha, le_rfl⟩

def Affine (a : α) (R : α → ℝ) : Prop :=
  ∀ x, w.Above a x → ∀ i : J, ∃ u v : ℝ,
    ∀ y, w.Above a y → AxisStep i (w.coord x) (w.coord y) →
    R y = (w.coord y i : ℝ) * u + v

abbrev Rate (a : α) (U : w.Family) :=
  w.Affine a (fun x => len (U x))

def Shows (a : α) (X : F.gen.Cut) (U : w.Family) : Prop :=
  ∀ x, w.Above a x → F.Shows w.Q (w.map x) X (U x)

variable {w}

theorem Above.add_diag (hx : w.Above a x) {D} (hD : DiagonalWidthIn J D) :
    ∃ y, w.Above a y ∧ w.wt y = w.wt x + D := by
  obtain ⟨d,hd,rfl⟩ := hD.1.exists_diagW hD.2
  have le : w.coord x ≤ w.coord x + d := le_add_of_nonneg_right hd
  obtain ⟨y,hy,ey⟩ := w.up hx.fit le
  refine ⟨y, ⟨hy, ey.symm ▸ hx.le.trans le⟩, ?_⟩
  rw [w.diag, w.diag, ey, diagW_add]

theorem Above.step (hx : w.Above a x) (i : J) :
    ∃ y, w.Above a y ∧ AxisStep i (w.coord x) (w.coord y) ∧
      w.coord y i = w.coord x i + 2 ∧ w.wt y = w.wt x + 2 • i.val.sq := by
  let d := Function.update (w.coord x) i (w.coord x i + 2)
  have s : AxisStep i (w.coord x) d := .update
  have e : d i = w.coord x i + 2 := Function.update_self ..
  have le := s.le_of_le (by rw [e]; simp)
  obtain ⟨y,hy,ey⟩ := w.up hx.fit le
  refine ⟨y, ⟨hy, ey.symm ▸ hx.le.trans le⟩, ey.symm ▸ s, ey.symm ▸ e, ?_⟩
  rw [w.diag, w.diag, ey]
  exact s.diagW_step e

variable {R T : α → ℝ}

theorem Affine.congr (h : w.Affine a R) (e : ∀ x, w.Above a x → R x = T x) :
    w.Affine a T := by
  intro x hx i
  obtain ⟨u,v,hu⟩ := h x hx i
  exact ⟨u,v,fun y hy s => (e y hy).symm.trans (hu y hy s)⟩

theorem Affine.diag {f : Width → ℝ}
    (h : w.Affine a (fun x => f (w.wt x))) (hx : w.Above a x) :
    DiagAffine J (w.wt x) f := by
  intro D hD i' hi'
  let i := (⟨i',hi'⟩ : J)
  obtain ⟨t,ht,et⟩ := hx.add_diag hD
  obtain ⟨y,hy,sy,dy,ey⟩ := ht.step i
  obtain ⟨z,hz,sz,dz,ez⟩ := hy.step i
  obtain ⟨u,v,l⟩ := h t ht i
  dsimp only at l
  rw [← et, ← ey, ← ez, l t ht .refl, l y hy sy, l z hz (sy.trans sz), dz, dy]
  push_cast
  ring

section

variable [LexLength] {C : Stage} {G : LexMod (widthChart E J) C}

theorem Affine.len_diag {Z : ∀ W, (G.eval W).Cut}
    (h : w.Affine a (fun x => len (toDual (Z (w.wt x)))))
    (hx : w.Above a x) (hg : G.Good (w.wt x)) :
    DiagAffine J (w.wt x) (fun W => len (Z W)) := by
  refine (hg.diagAffine.sub (h.diag (f := fun W => len (toDual (Z W))) hx)).congr (fun {_} _ => ?_)
  rw [len_toDual, qlen]
  simp

theorem Affine.good [C.Strict] {X : G.Cut}
    (h : w.Affine a (fun x => len (toDual (X.eval (w.wt x)))))
    (hx : w.Above a x) (hg : G.Good (w.wt x)) :
    X.Good (w.wt x) :=
  X.good_of_diagAffine hg.valid (h.len_diag hx hg)

variable [LexJoin] [C.Full]

theorem Affine.join {ι : Type} [Finite ι] {X : ι → G.Cut}
    (h : w.Affine a (fun x => len (toDual (⨆ i, (X i).eval (w.wt x)))))
    (hx : w.Above a x) (hg : G.Good (w.wt x))
    (hX : ∀ i, (X i).Good (w.wt x)) :
    (⨆ i, X i).Good (w.wt x) ∧
    (⨆ i, X i).eval (w.wt x) = ⨆ i, (X i).eval (w.wt x) :=
  LexJoin.iSup_diagAffine X hg.valid hX (h.len_diag hx hg)

theorem Affine.sup {X Y : G.Cut}
    (h : w.Affine a (fun x => len (toDual (X.eval (w.wt x) ⊔ Y.eval (w.wt x)))))
    (hx : w.Above a x) (hg : G.Good (w.wt x))
    (hX : X.Good (w.wt x)) (hY : Y.Good (w.wt x)) :
    (X ⊔ Y).Good (w.wt x) ∧
    (X ⊔ Y).eval (w.wt x) = X.eval (w.wt x) ⊔ Y.eval (w.wt x) := by
  simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false] using
    (Affine.join (X := fun b => bif b then X else Y)
      (by simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false] using h) hx hg (by rintro (_|_); exact hY; exact hX))

end

private theorem cut_iff {C : Stage} {B D : C.Obj} (e : B ≅ₒ D)
    (X : B.Cut) (U : D.DCut) :
    e.cut X = ofDual U ↔ e.hom.dmap U = toDual X := by
  change e.cut X = ofDual U ↔ e.hom.comap (ofDual U) = X
  constructor
  · intro h
    rw [← h]
    exact Hom.comap_map_of_injective e.injective _
  · intro h
    rw [← h]
    exact Hom.map_comap_of_surjective e.surjective _

variable {U V : w.Family} {X Y : F.gen.Cut}

theorem reads_iff :
    w.Reads X U ↔
    ∀ x, w.fit x → (w.map x).fiber.map (X.eval (w.wt x)) = ofDual (U x) :=
  forall₂_congr (fun _ hx => (cut_iff (w.iso hx).fiber _ _).symm)

theorem Shows.here (h : w.Shows a X U) (ha : w.fit a) :
    F.Shows w.Q (w.map a) X (U a) :=
  h a (w.here ha)

variable [LexRedAPI]

theorem Liftable.reads (h : w.Liftable U) : ∃ X, w.Reads X U := by
  obtain ⟨Y,hY⟩ := h _ w.gen
  refine ⟨F.genRedIso.hom.comap Y, fun x hx => ?_⟩
  let e := F.compareIso A.genPoint (w.good hx)
  have he : (w.pt A.genPoint hx).hom ∘ₒ e.hom = (w.map x).fiber := by
    rw [pt, BLex.compareTo, Iso.trans_hom, Hom.assoc, Iso.symm_hom_comp, Hom.comp_id]
    rfl
  change (w.map x).fiber.dmap (A.genPoint.dspec (w.obj x) (U x)) =
    e.hom.dmap (toDual (Y.eval (w.wt x)))
  rw [← he, Hom.comp_dmap, hY x hx]

variable [LexLength]

omit [LexRedAPI] [LexLength] in
private theorem dlen {C : Stage} {B D : C.Obj} {e : B ≅ₒ D} {W : B.Cut} {Z : D.DCut}
    (h : e.cut W = ofDual Z) : len Z = len (toDual W) := by
  rw [← (cut_iff ..).mp h, Iso.len_dmap]

private theorem shows_of
    (ha : w.Rate a U)
    (h : ∀ x (hx : w.Above a x),
      (w.iso hx.fit).fiber.cut (X.eval (w.wt x)) = ofDual (U x))
    (k : ∀ P, w.Q P → ∃ Y : (F.red P).Cut, ∀ x (hx : w.Above a x),
      (w.pt P hx.fit).cut (Y.eval (w.wt x)) = ofDual (P.dspec (w.obj x) (U x))) :
    w.Shows a X U := by
  intro x hx
  have hg := w.good hx.fit
  have cl (P : A.Point) (hp : w.Q P) : F.Clean P X (w.wt x) := by
    obtain ⟨Y,kY⟩ := k P hp
    have hr : w.Affine a (fun y => len (toDual (Y.eval (w.wt y)))) :=
      ha.congr fun y hy => (P.len_dspec _ _).symm.trans (dlen (kY y hy))
    refine (F.specializes_of_red P hg (hr.good hx (F.good_red P hg)) ?_).clean
    intro D hD
    obtain ⟨y,hy,e⟩ := hx.add_diag hD
    rw [← e]
    apply (w.pt P hy.fit).cut.injective
    rw [kY y hy, pt, BLex.compareTo, Iso.trans_cut,
      ← F.compareIso_cut P (w.good hy.fit), Iso.symm_cut_cut]
    exact (P.mapIso_map_spec (w.iso hy.fit) _).trans (congrArg (P.spec _) (h y hy))
  exact ⟨hg, w.bij hx.fit, h x hx, (cl _ w.gen).good_gen, fun hp => cl _ hp⟩

theorem Liftable.shows (h : w.Liftable U) (hX : w.Reads X U) (ha : w.Rate a U) :
    w.Shows a X U :=
  shows_of ha (fun x hx => (cut_iff ..).mpr (hX x hx.fit)) fun P hp =>
    (h P hp).imp (fun _ k x hx => (cut_iff ..).mpr (k x hx.fit))

variable {ι : Type}

theorem Shows.iInf
    {Z : ι → F.gen.Cut} {T : ι → w.Family}
    (h : ∀ i, w.Shows a (Z i) (T i))
    (ha : w.Rate a (fun x => ⨆ i, T i x))
    (k : ∀ x, w.Above a x → ∀ P, w.Q P →
      P.dspec (w.obj x) (⨆ i, T i x) = ⨆ i, P.dspec (w.obj x) (T i x)) :
    w.Shows a (⨅ i, Z i) (fun x => ⨆ i, T i x) := by
  refine shows_of ha (fun x hx => ?_) (fun P hp =>
    ⟨⨅ i, F.specCut P (Z i), fun x hx => ?_⟩)
  · rw [LexMod.Cut.iInf_eval, map_iInf, ofDual_iSup]
    exact iInf_congr fun i => (h i x hx).cut
  · rw [LexMod.Cut.iInf_eval, map_iInf, k x hx P hp, ofDual_iSup]
    exact iInf_congr fun i => (h i x hx).redCut hp

variable [LexJoin]

theorem Shows.iSup [Finite ι]
    {Z : ι → F.gen.Cut} {T : ι → w.Family}
    (h : ∀ i, w.Shows a (Z i) (T i))
    (ha : w.Rate a (fun x => ⨅ i, T i x))
    (k : ∀ x, w.Above a x → ∀ P, w.Q P →
      P.dspec (w.obj x) (⨅ i, T i x) = ⨅ i, P.dspec (w.obj x) (T i x)) :
    w.Shows a (⨆ i, Z i) (fun x => ⨅ i, T i x) := by
  refine shows_of ha (fun x hx => ?_) (fun P hp =>
    ⟨⨆ i, F.specCut P (Z i), fun x hx => ?_⟩)
  · have c y (hy : w.Above a y) :
        (w.iso hy.fit).fiber.cut (⨆ i, (Z i).eval (w.wt y)) =
        ofDual (⨅ i, T i y) := by
      rw [map_iSup, ofDual_iInf]
      exact iSup_congr fun i => (h i y hy).cut
    rw [(Affine.join (ha.congr fun y hy => dlen (c y hy)) hx
      (BLex.Good.gen (w.good hx.fit)) (fun i => (h i x hx).good)).2]
    exact c x hx
  · have c y (hy : w.Above a y) :
        (w.pt P hy.fit).cut (⨆ i, (F.specCut P (Z i)).eval (w.wt y)) =
        ofDual (P.dspec (w.obj y) (⨅ i, T i y)) := by
      rw [map_iSup, k y hy P hp, ofDual_iInf]
      exact iSup_congr fun i => (h i y hy).redCut hp
    rw [(Affine.join (ha.congr fun y hy =>
      (P.len_dspec _ _).symm.trans (dlen (c y hy))) hx
      (F.good_red P (w.good hx.fit)) (fun i => (h i x hx).redGood hp)).2]
    exact c x hx

theorem Shows.sup
    (hX : w.Shows a X U) (hY : w.Shows a Y V)
    (ha : w.Rate a (fun x => U x ⊓ V x))
    (k : ∀ x, w.Above a x → ∀ P, w.Q P →
      P.dspec (w.obj x) (U x ⊓ V x) = P.dspec (w.obj x) (U x) ⊓ P.dspec (w.obj x) (V x)) :
    w.Shows a (X ⊔ Y) (fun x => U x ⊓ V x) := by
  have h (b : Bool) : w.Shows a (bif b then X else Y) (bif b then U else V) := by
    cases b
    · exact hY
    · exact hX
  simpa only [iSup_bool_eq, iInf_bool_eq, Bool.cond_true, Bool.cond_false] using Shows.iSup h
    (by simpa only [iInf_bool_eq, Bool.cond_true, Bool.cond_false] using ha)
    (by simpa only [iInf_bool_eq, Bool.cond_true, Bool.cond_false] using k)

end Window

/-! ## Lifting by axial reflection -/

section
variable {C : Stage} {X Y Z T : C.Obj}

structure Reflection (E : Geo) (i : Axis) (d : ℚ)
    (f : MarkVal → X ⟶ₒ Y) (U : X.DCut) (V : Y.DCut) : Prop where
  step (s : MarkVal) (hs : s ∈ marks E (i.w d)) :
    (f s).dmap V ≤ U
  basic (hd : d = 2) :
    U ≤ (f (markZ E i ^ 2)).dmap V ⊔ (f (markX E i)).dmap V

theorem Reflection.dmap [MarkAPI] {i : Axis} {d : ℚ}
    {f : MarkVal → X ⟶ₒ Y} {U : X.DCut} {V : Y.DCut}
    (h : Reflection E i d f U V)
    (a : Z ⟶ₒ X) (b : T ⟶ₒ Y) {g : MarkVal → Z ⟶ₒ T}
    (e : ∀ s ∈ marks E (i.w d), b ∘ₒ g s = f s ∘ₒ a) :
    Reflection E i d g (a.dmap U) (b.dmap V) where
  step s hs := by
    rw [← Hom.comp_dmap, e s hs, Hom.comp_dmap]
    exact a.dmap_mono (h.step s hs)
  basic hd := by
    refine (a.dmap_mono (h.basic hd)).trans (le_of_eq ?_)
    rw [Hom.dmap_sup]
    simp only [← Hom.comp_dmap]
    rw [e, e]
    · rw [hd, Axis.w_two]
      exact markX_mem ..
    · rw [hd, Axis.w_two]
      exact pow_mem_sections (markZ_mem ..) _

end

namespace Window

open AG

variable [MarkAPI] [MarkRR] [EncodeAPI] [stage.GradeAPI]
variable {F : BLex (widthChart E J) A} {α : Type} (w : Window F α)

private theorem preserve
    {C : Stage} {K : C.Scalars Kalg} {G : LexMod (widthChart E J) C}
    (h : G.IsLinear K)
    (X : ∀ x, w.fit x → (G.eval (w.wt x)).Cut)
    (ax : ∀ x y (hx : w.fit x) (hy : w.fit y), w.coord x ≤ w.coord y →
      ∀ i, AxisStep i (w.coord x) (w.coord y) →
      ∀ s ∈ marks E (i.val.w (w.coord y i - w.coord x i)),
        (G.act _ _ s).map (X x hx) ≤ X y hy)
    (x y) (hx : w.fit x) (hy : w.fit y)
    (s) (hs : s ∈ marks E (w.wt y - w.wt x)) :
    (G.act _ _ s).map (X x hx) ≤ X y hy := by
  let p := {a | ∃ x, w.fit x ∧ w.coord x = a}
  have up : IsUpperSet p := by
    rintro a b le ⟨x,hx,rfl⟩
    exact w.up hx le
  let P := fun a b s => ∀ x y (hx : w.fit x) (hy : w.fit y),
    w.coord x = a → w.coord y = b → (G.act _ _ s).map (X x hx) ≤ X y hy
  have valid {x} (hx : w.fit x) : GoodWidthIn J (w.wt x) :=
    (w.good hx).valid
  have k : AxisClosed E p P := by
    constructor
    · rintro _ a _ r x y hx hy rfl ey
      cases w.inj hy hx ey
      rw [Algebra.algebraMap_eq_smul_one, h.act_scalar]
      exact K.stable _ _
    · rintro a b _ _ le i step t ht x y hx hy rfl rfl
      exact ax x y hx hy le i step t ht
    · intro a b _ _ _ t u _ _ kt ku x y hx hy ex ey
      rw [G.act_add]
      exact Hom.add_map_le (kt x y hx hy ex ey) (ku x y hx hy ex ey)
    · rintro a b c _ ⟨y,hy,rfl⟩ _ _ _ t u ht hu kt ku x z hx hz rfl rfl
      rw [← w.diag, ← w.diag] at ht hu
      rw [G.act_mul (valid hx) (valid hy) (valid hz) ht hu, Hom.comp_map]
      exact ((G.act _ _ t).map_mono (ku x y hx hy rfl rfl)).trans (kt y z hy hz rfl rfl)
  rw [w.diag, w.diag] at hs
  refine k.step w.div up ⟨x,hx,rfl⟩ ?_ hs x y hx hy rfl rfl
  intro t u _ _ _ _
  rw [G.act_zero]
  simp

variable [Curve.CoordAPI] [Curve.ThetaAPI] [stage.SetupAPI]
variable [LexCogenAPI] [LexSiteAPI] [LexRedAPI]

theorem lifts {k : A.KLin Kalg} (hk : F.IsLinear k)
    (P : A.Point) (U : ∀ x, (P.obj (w.obj x)).DCut)
    (h : ∀ x y (hx : w.fit x) (hy : w.fit y), w.coord x ≤ w.coord y →
      ∀ i, AxisStep i (w.coord x) (w.coord y) →
      Reflection E i.val (w.coord y i - w.coord x i)
        ((F.red P).act (w.wt x) (w.wt y))
        ((w.pt P hx).hom.dmap (U x)) ((w.pt P hy).hom.dmap (U y))) :
    w.Lifts P U := by
  by_cases hn : Nonempty {x // w.fit x}
  swap
  · exact ⟨⊤, fun x hx => (hn ⟨⟨x,hx⟩⟩).elim⟩
  let X := fun x (hx : w.fit x) => ofDual ((w.pt P hx).hom.dmap (U x))
  refine Exists.imp ?_ (LexMod.Cut.exists_of_steps
    (fun x : {x // w.fit x} => w.wt x.val) hn (fun x => (w.good x.property).valid)
    (fun x => X _ x.property)
    (fun x y => w.preserve (hk.red P) X ?_ _ _ x.property y.property) ?_)
  · exact fun _ hY x hx => congrArg toDual (hY ⟨x,hx⟩).symm
  · intro x y hx hy le i step s hs
    exact (Obj.Hom.gc _ _ _).mpr ((h x y hx hy le i step).step s hs)
  · rintro ⟨x,hx⟩ i hi
    obtain ⟨y,hy,s,d,e⟩ := (w.here hx).step ⟨i,hi⟩
    exact ⟨⟨y,hy.fit⟩, e, (h x y hx hy.fit hy.le _ s).basic (by rw [d]; simp)⟩

end Window
end OAI.NumberTheory.BSD.C07
