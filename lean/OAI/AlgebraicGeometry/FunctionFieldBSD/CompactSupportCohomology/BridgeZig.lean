module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Bridge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.BridgeShapiro
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.WitnessAPI

/-!
# Two sides of the comparison zigzag

The middle term uses the constant sheaf over the cover of the open curve.
The left arrow applies witness Shapiro on both global and boundary terms.
The right arrow restricts from the model to this open part.
Naturality (including semilinear) holds strictly, as maps of banks.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Sel
namespace CompactBridge
open Coast Shore Cx

variable {k : Type} [Field k] {U V : Scheme.{0}} {C : Coast k U} {g : V ⟶ U}
variable {R S : Type} [AddCommGroup R] [AddCommGroup S]

attribute [local irreducible] CxSh.Arrow.rg Et.post Et.pull

variable (C g)

abbrev VE (v : Bool) := pullback g (C.tip v)
abbrev ve (v : Bool) : VE C g v ⟶ V := pullback.fst ..
abbrev rimCover (v : Bool) : VE C g v ⟶ E k := pullback.snd ..

abbrev middle (R : Type) [AddCommGroup R] := etBank (ve C g) R
abbrev post (ψ : R →+ S) : (middle C g R).Hom (middle C g S) :=
  etBank.post _ ψ

variable {C g} {M : C.Model g} {σ : k →+* k} {m : C.Motion σ} (s : Sail M m)

def move (v : Bool) : VE C g v ⟶ VE C g v :=
  pullback.map _ _ _ _ s.main (spin σ) m.main s.main_comm (m.tip v)

@[reassoc] lemma move_fst (v) :
    move s v ≫ ve C g v = ve C g v ≫ s.main := by
  rw [move, ve, pullback.map, pullback.lift_fst]

@[reassoc] lemma move_snd (v) :
    move s v ≫ rimCover C g v = rimCover C g v ≫ spin σ := by
  rw [move, rimCover, pullback.map, pullback.lift_snd]

abbrev sailing (ψ : R →+ S) : (middle C g R).Hom (middle C g S) :=
  (post C g ψ).comp (etBank.pull _ _ R s.main (move s) (move_fst s))

section Right
variable (M)

def inc (v : Bool) : VE C g v ⟶ M.XD v :=
  pullback.map _ _ _ _ M.i (puncture k) C.j M.pb.w.symm (C.sq v)

@[reassoc] lemma inc_fst (v) :
    inc M v ≫ pullback.fst _ _ = ve C g v ≫ M.i := by
  rw [inc, ve, pullback.map, pullback.lift_fst]

@[reassoc] lemma inc_snd (v) :
    inc M v ≫ pullback.snd _ _ = rimCover C g v ≫ puncture k := by
  rw [inc, rimCover, pullback.map, pullback.lift_snd]

abbrev right (R : Type) [AddCommGroup R] : (M.bank R).Hom (middle C g R) :=
  etBank.pull _ _ R M.i (inc M) (inc_fst M)

lemma right_post (ψ : R →+ S) :
    (right M S).comp (M.post ψ) = (post C g ψ).comp (right M R) :=
  (etBank.post_pull ..).symm

variable {M}

lemma move_comm (v : Bool) :
    inc M v ≫ s.XD v = move s v ≫ inc M v := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, s.XD_fst, inc_fst, inc_fst_assoc,
      move_fst_assoc, s.sq]
  · rw [Category.assoc, Category.assoc, s.XD_snd, inc_snd, inc_snd_assoc,
      move_snd_assoc, spin_in]

lemma right_sailing (ψ : R →+ S) :
    (right M S).comp (s.post ψ) = (sailing s ψ).comp (right M R) := by
  rw [sailing, Bank.Hom.comp_assoc, Sail.post, ← Bank.Hom.comp_assoc, right_post,
    Bank.Hom.comp_assoc]
  exact congrArg _ (etBank.pull_comm _ _ _ s.sq (move_comm s))

end Right

/-! ## Left -/

variable (C) {A B : AbSh.{1,0} (EtSite U)}
variable (w : Witness g A R) (w' : Witness g B S)

theorem exists_rim (v : Bool) :
    ∃ r : Witness (rimCover C g v) ((C.pack A).L v) R,
      w.Align r ((C.pack A).res v) (ve C g v) (.id _) :=
  w.exists_pull (IsPullback.of_hasPullback ..) _ rfl ((pack_pulling C.rim A).bijective v)

def rimWitness (v : Bool) : Witness (rimCover C g v) ((C.pack A).L v) R :=
  (exists_rim C w v).choose

lemma align_rim (v : Bool) :
    w.Align (rimWitness C w v) ((C.pack A).res v) (ve C g v) (.id _) :=
  (exists_rim C w v).choose_spec

def left : (C.pack A).bank.Hom (middle C g R) where
  U := w.shapiroMap
  L v := (rimWitness C w v).shapiroMap
  res v := by
    have h := (align_rim C w v).shapiroMap
    rw [Et.post_id, Hom.id_comp] at h
    exact h.symm

lemma left_qiso [EtIntegralBC.{0}] [IsFinite g] : (left C w).C.Qiso := by
  refine fiber.qiso_map _ w.shapiroMap_qiso ?_
  exact pi.qiso_map (fun v => (rimWitness C w v).shapiroMap_qiso)

variable {C w w'} {ψ : R →+ S}

private lemma rim_natural (a : (C.pack A).Arrow (C.pack B))
    (r : V ⟶ V) (h : w.Align w' a.U r ψ)
    (v : Bool) (l : VE C g v ⟶ VE C g v)
    (hr : l ≫ ve C g v = ve C g v ≫ r)
    (hb : (a.L v).base.comp (EtSite.map (rimCover C g v)) =
      (EtSite.map (rimCover C g v)).comp (EtSite.map l)) :
    (rimWitness C w v).Align (rimWitness C w' v) (a.L v) l ψ := by
  refine (align_rim C w v).of_comp ((pack_pulling C.rim A).bijective v) ?_ hb
  rw [← a.res, hr]
  exact (align_rim C w' v).comp h

lemma left_post (a : (C.pack A).Hom (C.pack B))
    (h : w.Align w' a.U.arrow (𝟙 _) ψ) :
    (left C w').comp a.bank = (post C g ψ).comp (left C w) := by
  refine Bank.Hom.ext ?_ fun v => ?_
  · have e := h.shapiroMap
    rw [Et.pull_id, Hom.comp_id] at e
    exact e
  · have e := (rim_natural a.arrow _ h v (𝟙 _) (by simp) (by
      rw [EtSite.map_id, Geom.comp_id]
      exact Geom.id_comp _)).shapiroMap
    rw [Et.pull_id, Hom.comp_id] at e
    exact e

lemma left_sailing (a : (C.pack A).Arrow (C.pack B))
    (hl : ∀ v, (a.L v).base = EtSite.map (spin σ))
    (h : w.Align w' a.U s.main ψ) :
    (left C w').comp a.bank = (sailing s ψ).comp (left C w) := by
  refine Bank.Hom.ext h.shapiroMap fun v =>
    (rim_natural a _ h v _ (move_fst s v) ?_).shapiroMap
  rw [hl, ← EtSite.map_comp, ← EtSite.map_comp, move_snd]

end CompactBridge
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
