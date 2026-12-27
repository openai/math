module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.HeaderEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.WardMist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardNegative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Shift

/-!
# Unary coordinates in VP, including the split flag pieces

The jet comparison on a bead gives columns in projective coordinates
by taking sections through its gauge. On a simple bead the flag
identification is by the annihilator criterion, on sections: we do not
assume the section-level summand is visibly the subspace defined by
the columns. Rather, for columns lying in the filtration the pairing
against the quotient vanishes. This and the dual annihilation
follow by the jet comparison of columns and rows against cutoff ascent.
Hence we can coordinatize both flag pieces in the joint VP category,
still concretely supported with all bounds; this avoids tracking
individual noncanonical lifts in the projectives.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX.Header
open _root_.CategoryTheory CategoryTheory SharedCat P2 Bead Log

open Common Hodge
open scoped ObjLinear
variable {C : Context} {W : WX C}
variable (H : W.Header) (V : Primary)

abbrev G (_ : W.Header) (p : Nat.Primes) := Glass.towerPlus C.R p

variable (p : Nat.Primes) (τ : ℕ)

abbrev vpF := H.vp (H.G p)
abbrev slotF := H.slot (H.G p)

abbrev pos : Columns ℚ_[p] (V.dR p) (H.slotF p (H.S τ)) (H.slotF p (H.D V τ)) :=
  (H.ward τ).jet V p
abbrev neg : Columns ℚ_[p] (Module.Dual ℚ_[p] (V.dR p))
    (H.slotF p (H.S τ)) (H.slotF p (H.N V τ)) :=
  (H.ward τ).jetNeg V p

abbrev mist (z : GJet p τ) : H.slotF p (H.S τ) ⟶ H.slotF p (H.S τ) :=
  ((H.chamber τ).mist p z).coeHom
abbrev seed (i : V.obj.ι) : H.slotF p (H.S τ) ⟶ H.slotF p (H.L V τ) :=
  (H.ward τ).toHolster.beta H.x H.s.lo V p i

def dVP : Columns ℚ_[p] (V.dR p) (H.vpF p (H.S τ)) (H.vpF p (H.D V τ)) :=
  H.recordCol (H.G p) (H.S τ) (H.D V τ) (H.pos V p τ)

def nVP : Columns ℚ_[p] (Module.Dual ℚ_[p] (V.dR p))
    (H.vpF p (H.S τ)) (H.vpF p (H.N V τ)) :=
  H.recordCol (H.G p) (H.S τ) (H.N V τ) (H.neg V p τ)

def jetVP : GJet p τ →ₐ[ℚ_[p]] End (H.vpF p (H.S τ)) :=
  (H.recordAlg (H.G p) (H.S τ) ℚ_[p]).comp ((H.chamber τ).mist p)
def betaVP (i : V.obj.ι) : H.vpF p (H.S τ) ⟶ H.vpF p (H.L V τ) :=
  H.record (H.G p) (H.S τ) (H.L V τ) (H.seed V p τ i)

lemma jetVP_apply (z) : (H.jetVP p τ z).coeHom =
    H.record (H.G p) (H.S τ) (H.S τ) (H.mist p τ z) := by rfl

lemma dVP_col (v) : (H.dVP V p τ).col v =
    H.record (H.G p) (H.S τ) (H.D V τ) ((H.pos V p τ).col v) :=
  H.recordCol_col ..
lemma dVP_row (l) : (H.dVP V p τ).row l =
    H.record (H.G p) (H.D V τ) (H.S τ) ((H.pos V p τ).row l) :=
  H.recordCol_row ..

lemma nVP_col (v) : (H.nVP V p τ).col v =
    H.record (H.G p) (H.S τ) (H.N V τ) ((H.neg V p τ).col v) :=
  H.recordCol_col ..
lemma nVP_row (l) : (H.nVP V p τ).row l =
    H.record (H.G p) (H.N V τ) (H.S τ) ((H.neg V p τ).row l) :=
  H.recordCol_row ..

lemma betaVP_jet (i : V.obj.ι) (l : Module.Dual ℚ_[p] (V.dR p)) :
    H.betaVP V p τ i ≫ H.asc (H.G p) τ V ≫ (H.dVP V p τ).row l =
      (H.jetVP p τ (V.betaCoeff p τ l i)).coeHom := by
  rw [jetVP_apply, betaVP, dVP_row, ← record_rise, ← record_comp, ← record_comp]
  exact congrArg (H.record (H.G p) _ _) ((H.chamber τ).beta_jet V p i l)

lemma asc_row (l : Module.Dual ℚ_[p] (V.dR p)) (hl : ∀ v : V.fil p, l v = 0) :
    H.asc (H.G p) 1 V ≫ (H.dVP V p 1).row l = 0 := by
  have r : W.station.Restr [H.band] (H.cuts 1) := by
    rw [← H.cut_one]
    exact W.station.restr (fun _ => id)
  rw [dVP_row, ← record_rise, ← record_comp, ← H.record_zero (H.G p) (H.L V 1) (H.S 1)]
  exact congrArg (H.record (H.G p) _ _)
    ((H.ward 1).cutoff_row_zero V p H.s.lt.le r l (fun v h => hl ⟨v,h⟩))

lemma col_factors (v : V.fil p) :
    ∃ f, f ≫ H.asc (H.G p) τ V = (H.dVP V p τ).col v := by
  obtain ⟨g, e⟩ := (H.ward τ).cutoff_column V p H.s.lt.le τ
    (H.chamber τ).restricts 0 v v.prop (le_refl H.d) (by simp)
  rw [show homOfLE (le_refl H.d) = 𝟙 _ by rfl, CategoryTheory.Functor.map_id, Category.id_comp] at e
  rw [← record_rise, dVP_col, record, record]
  exact ⟨(H.rep (H.G p) (H.S τ)).send (H.rep (H.G p) (H.L V τ)) g,
    by rw [← RepBy.send_comp]; exact congrArg _ e.symm⟩

/-! ## Flag -/

lemma concrete_load (g : Glass C.R) (x : Hub C) (hx : x.IsConcrete) :
    ((H.load g).obj x).IsConcrete :=
  let y := (g.pushVP (hub C)).obj x
  y.license_pull (g.map.isConcrete _ hx) _ H.step.linLe.le

abbrev F := (H.load (H.G p)).obj (H.fam.F V)
abbrev J := (H.load (H.G p)).obj (H.fam.J V)
abbrev incF : H.F V p ⟶ H.vpF p (H.D V 1) := (H.load (H.G p)).map (H.fam.incF V)
abbrev projJ : H.vpF p (H.D V 1) ⟶ H.J V p := (H.load (H.G p)).map (H.fam.projJ V)

lemma concrete_F : (H.F V p).IsConcrete :=
  H.concrete_load (H.G p) _ (H.fam.F_concrete V)
lemma concrete_J : (H.J V p).IsConcrete :=
  H.concrete_load (H.G p) _ (H.fam.J_concrete V)

lemma lift_asc :
    (H.load (H.G p)).map (H.fam.liftF V) ≫ H.asc (H.G p) 1 V = H.incF V p := by
  rw [asc, ← Functor.map_comp, ← H.fam.lower_inc, ← Category.assoc, H.fam.lift_lower,
    Category.id_comp]

lemma asc_projJ : H.asc (H.G p) 1 V ≫ H.projJ V p = 0 := by
  rw [asc, projJ, ← Functor.map_comp, ← H.fam.lower_inc, Category.assoc, (H.fam.bipro V).ip,
    Limits.comp_zero, Functor.map_zero]

private lemma splitter :
    (H.dVP V p 1).Split (V.fil p)
      (H.incF V p) ((H.load (H.G p)).map (H.fam.incJ V))
      ((H.load (H.G p)).map (H.fam.projF V)) (H.projJ V p) where
  toBipro := (H.fam.bipro V).map (H.load (H.G p))
  col v := by
    obtain ⟨f,h⟩ := H.col_factors V p 1 v
    rw [← h, Category.assoc, asc_projJ, Limits.comp_zero]
  row l hl := by
    rw [← lift_asc, Category.assoc, asc_row _ _ _ _ hl, Limits.comp_zero]

lemma exists_F :
    ∃ c : Columns ℚ_[p] (V.fil p) (H.vpF p (H.S 1)) (H.F V p),
      ∀ v : V.fil p, c.col v ≫ H.incF V p = (H.dVP V p 1).col v :=
  (H.splitter V p).exists_left

lemma exists_J :
    ∃ c : Columns ℚ_[p] (V.tangent p) (H.vpF p (H.S 1)) (H.J V p),
      ∀ v, (H.dVP V p 1).col v ≫ H.projJ V p = c.col (V.tan p v) :=
  (H.splitter V p).exists_right _ (V.tan_surjective p) (V.ker_tan p)

def fVP := (H.exists_F V p).choose

lemma fVP_incF (v : V.fil p) :
    (H.fVP V p).col v ≫ H.incF V p = (H.dVP V p 1).col v :=
  (H.exists_F V p).choose_spec v

def jVP := (H.exists_J V p).choose

lemma dVP_projJ (v : V.dR p) :
    (H.dVP V p 1).col v ≫ H.projJ V p = (H.jVP V p).col (V.tan p v) :=
  (H.exists_J V p).choose_spec v

/-! ## Evaluation -/

abbrev eval (i : W.α) : W.vpG (H.G p) ⥤ Raw (C.R.F p) := VP.eval i

variable (i : W.α)

/-- Bundle of raw comparison arrows tied to the VP ones. -/
structure Record (H : W.Header) (i : W.α) (p : Nat.Primes) where
  pos (V : Primary) (τ : ℕ) : Columns ℚ_[p] (V.dR p)
    ((H.eval p i).obj (H.vpF p (H.S τ))) ((H.eval p i).obj (H.vpF p (H.D V τ)))
  neg (V : Primary) (τ : ℕ) : Columns ℚ_[p] (Module.Dual ℚ_[p] (V.dR p))
    ((H.eval p i).obj (H.vpF p (H.S τ))) ((H.eval p i).obj (H.vpF p (H.N V τ)))
  sub (V : Primary) : Columns ℚ_[p] (V.fil p)
    ((H.eval p i).obj (H.vpF p (H.S 1))) ((H.eval p i).obj (H.F V p))
  quo (V : Primary) : Columns ℚ_[p] (V.tangent p)
    ((H.eval p i).obj (H.vpF p (H.S 1))) ((H.eval p i).obj (H.J V p))
  jet (τ : ℕ) : GJet p τ →ₐ[ℚ_[p]] End ((H.eval p i).obj (H.vpF p (H.S τ)))
  beta (V : Primary) (τ : ℕ) (a : V.obj.ι) :
    (H.eval p i).obj (H.vpF p (H.S τ)) ⟶ (H.eval p i).obj (H.vpF p (H.L V τ))
  pos_eq (V : Primary) (τ : ℕ) : pos V τ = (H.dVP V p τ).push (H.eval p i)
  neg_eq (V : Primary) (τ : ℕ) : neg V τ = (H.nVP V p τ).push (H.eval p i)
  sub_eq (V : Primary) : sub V = (H.fVP V p).push (H.eval p i)
  quo_eq (V : Primary) : quo V = (H.jVP V p).push (H.eval p i)
  jet_eq (τ : ℕ) : jet τ = ((H.eval p i).mapEndAlgHom ℚ_[p] _).comp (H.jetVP p τ)
  beta_eq (V : Primary) (τ : ℕ) (a : V.obj.ι) : beta V τ a = (H.eval p i).map (H.betaVP V p τ a)

/-- Keep the contents opaque until the equality to the VP formula
is used, to avoid expensive kernel unfolding. -/
opaque issue (H : W.Header) (i : W.α) (p : Nat.Primes) : Record H i p := {
  pos V τ := (H.dVP V p τ).push (H.eval p i)
  neg V τ := (H.nVP V p τ).push (H.eval p i)
  sub V := (H.fVP V p).push (H.eval p i)
  quo V := (H.jVP V p).push (H.eval p i)
  jet τ := ((H.eval p i).mapEndAlgHom ℚ_[p] _).comp (H.jetVP p τ)
  beta V τ a := (H.eval p i).map (H.betaVP V p τ a)
  pos_eq _ _ := rfl
  neg_eq _ _ := rfl
  sub_eq _ := rfl
  quo_eq _ := rfl
  jet_eq _ := rfl
  beta_eq _ _ _ := rfl }

end BSD.P4.WX.Header

namespace BSD.P4.Bead

variable {C : Context} (B : Bead C)
abbrev header := WX.Header.main C B.toSpec
abbrev record := B.header.issue B.x
abbrev indexEval (p) := B.header.eval p B.x

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
