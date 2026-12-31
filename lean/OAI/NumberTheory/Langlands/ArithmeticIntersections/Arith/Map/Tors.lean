module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalTau
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Formal
public import OAI.NumberTheory.Langlands.AF.LocalExact
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Extension on local categories

Any arithmetic map induces length preserving local passage at matched central places.
No compatibility of central structures is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
open scoped Ac
variable {R S : Arith} (m : Map R S)
variable {v : Place R} {w : Place S} (h : m.place v = w)

theorem carries_shiftUnit (X : R.C) :
    m.c.Carries (m.shiftIso h 0 X) (.refl _)
      (v.shiftUnit X).hom (w.shiftUnit (m.c X)).hom :=
  (m.reshape h).carries_shiftUnit (.refl _)

theorem carries_lower (a : ℝ) (X : R.C) :
    m.c.Carries (m.shiftIso h a X) (.refl _) (v.lower a X) (w.lower a (m.c X)) :=
  (m.carries_trans h a 0 X).seq (m.carries_shiftUnit h X)

theorem carries_cutTail (d : ℝ) (X : R.C) :
    m.c.Carries (.refl _) (m.reduceIso h (-d) 0 X) (v.cutTail d X) (w.cutTail d (m.c X)) :=
  (m.carries_shiftUnit h X).inv.seq (m.carries_proj h (-d) 0 X)

include h in
theorem c_cutTail (d : ℝ) (X : R.C) :
    m.c.map (v.cutTail d X) ≫ₐ m.reduceHom v w (-d) 0 X = w.cutTail d (m.c X) :=
  (m.carries_cutTail h d X).comm.trans (Mor.aid_seq _)

@[instance_reducible] def onTors (h : m.place v = w) : STFun v.Tors w.Tors :=
  w.torsSub.liftST (v.torsSub.inclST.seq m.cT.toSTFun)
    (fun X ↦ (m.isLocal_iff h _).mpr (v.forget_local X))

theorem onTors_exact : (m.onTors h).Exact := by
  intro _ _ _ _ _ s
  have r := m.exactC (v.torsSub.incl_exact s)
  exact ⟨r.monic,r.exact,r.epic⟩

theorem onTors_scales : (m.onTors h).Scales 1 :=
  AF.scales_one_iff.mpr ⟨m.onTors_exact h,fun X ↦ m.len_map h (v.forget X)⟩

theorem onTors_mul (X Y : v.Tors) :
    w.forget.map ((m.onTors h).mul X Y).hom =
      (m.cT.mul (v.forget X) (v.forget Y)).hom := by
  change (m.cT.mul _ _).hom ≫ₐ m.cT.map (aid _) = _
  rw [AF.map_aid,Mor.seq_aid]; rfl

variable [v.Central] [w.Central]

variable {X Y : R.C}

def centerTwist (a : ℝ) (hx : v.IsLocal X) : IsoA (m.c X) (m.c X) :=
  ((m.c.iso (v.triv a hx)).symm.trans (m.shiftIso h a X)).trans
    (w.triv a ((m.isLocal_iff h X).mpr hx))

theorem centerTwist_comm (a : ℝ) (hx : v.IsLocal X) :
    m.c.map (v.triv a hx).hom ≫ₐ (m.centerTwist h a hx).hom =
      m.shiftHom v w a X ≫ₐ (w.triv a ((m.isLocal_iff h X).mpr hx)).hom := by
  change (m.c.iso _).hom ≫ₐ (((m.c.iso _).inv ≫ₐ _) ≫ₐ _) = _
  rw [Mor.seq_assoc,IsoA.hom_inv_seq]; rfl

theorem centerTwist_nat (a : ℝ) (hx : v.IsLocal X) (hy : v.IsLocal Y) (f : Mor X Y) :
    m.c.map f ≫ₐ (m.centerTwist h a hy).hom = (m.centerTwist h a hx).hom ≫ₐ m.c.map f := by
  apply (m.c.map_isIso (v.triv a hx).hom_isIso).epic.cancel.mp
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, ← AF.map_seq, ← v.triv_nat _ hx hy, AF.map_seq,
    centerTwist_comm,Mor.seq_assoc,centerTwist_comm, ← Mor.seq_assoc,m.shiftHom_nat h]
  simp only [Mor.seq_assoc]
  rw [w.triv_nat _ ((m.isLocal_iff h X).mpr hx)]

theorem c_param {a : ℝ} (ha : 0 ≤ a) (hx : v.IsLocal X) :
    m.c.map (v.param a hx) = (m.centerTwist h (-a) hx).hom ≫ₐ
      w.param a ((m.isLocal_iff h X).mpr hx) := by
  apply (m.c.map_isIso (v.triv (-a) hx).hom_isIso).epic.cancel.mp
  rw [← AF.map_seq,v.triv_param_lower ha, ← Mor.seq_assoc,centerTwist_comm,
    Mor.seq_assoc,w.triv_param_lower ha]
  exact (Mor.seq_aid _).symm.trans (m.carries_lower h _ X).comm

def centerTwistT (a : ℝ) : AI (m.onTors h).toAF (m.onTors h).toAF where
  app X := w.torsSub.liftIso (m.centerTwist h a (v.forget_local X))
  natural {X Y} f := m.centerTwist_nat h a (v.forget_local X) (v.forget_local Y) (v.forget.map f)

theorem localExact : (m.onTors h).LocalExact :=
  ⟨m.onTors_exact h, fun t ↦ ⟨m.centerTwistT h (-max t 0),
    fun X ↦ m.c_param h (le_max_right t 0) (v.forget_local X)⟩⟩

omit [v.Central] [w.Central] in
include h in
theorem reduceHom_tailDrop {d e : ℝ} (k : d ≤ e) (X : R.C) :
    m.c.map (v.tailDrop k X) ≫ₐ m.reduceHom v w (-d) 0 X =
      m.reduceHom v w (-e) 0 X ≫ₐ w.tailDrop k (m.c X) := by
  apply (m.exactC.map_epic (v.cutTail_epic e X)).cancel.mp
  rw [← Mor.seq_assoc, ← AF.map_seq,v.cut_tailDrop, ← Mor.seq_assoc,
    m.c_cutTail h,m.c_cutTail h,w.cut_tailDrop]

def formalObjIso (X : R.C) [IsBundle X] :
    IsoA ((m.localExact h).fb (v.formalObj X)) (w.formalObj (m.c X)) :=
  FB.mkIso (fun d ↦ w.torsSub.liftIso (m.reduceIso h (-d) 0 X))
    (fun k ↦ m.reduceHom_tailDrop h k X)

theorem formalObjIso_nat [IsBundle X] [IsBundle Y] (f : Mor X Y) :
    (m.localExact h).fb.map (v.formalMap f) ≫ₐ (m.formalObjIso h Y).hom =
      (m.formalObjIso h X).hom ≫ₐ w.formalMap (m.c.map f) :=
  FB.ext fun d ↦ m.reduceHom_nat h (-d) 0 f

def formalIso (A : R.Bundle) :
    IsoA ((m.localExact h).fb (v.formal A)) (w.formal (m.bundle A)) :=
  m.formalObjIso h A.obj

theorem formalIso_win (A : R.Bundle) (d : ℝ) :
    w.forget.map ((win d).map (m.formalIso h A).hom) =
      m.reduceHom v w (-d) 0 A.obj := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
