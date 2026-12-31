module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageFiber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.BoardSub

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

/-- A quotient of a chart. Its invariant is its kernel ideal; we keep the concrete
ring for computation (e.g., the same chart ring for a zero ideal). -/
structure Cut (c : Context G.Z) where
  R : CommAlgCat.{0} k
  val : g.Chart c →ₐ[k] R
  onto : Function.Surjective val

variable {c d : Context G.Z}

/-- Diagonal ideal for a pair on the chart. -/
def seam (i j : Label c) : Ideal (g.Chart c) :=
  (g.curve false).contactIdeal (g.grid false c) i j

namespace Cut
variable {g} (Q : g.Cut c)
local notation "F" => g.curve false

def ker : Ideal (g.Chart c) := RingHom.ker Q.val

/-- The quotient cut out by an ideal. -/
def quotient (g : Game G k) (I : Ideal (g.Chart c)) : g.Cut c where
  R := .of k (_ ⧸ I)
  val := Ideal.Quotient.mkₐ k I
  onto := Ideal.Quotient.mkₐ_surjective k I

@[simp] theorem ker_quotient (I : Ideal (g.Chart c)) : (quotient g I).ker = I :=
  Ideal.mk_ker

/-- Point of the stack corresponding to the quotient map. -/
abbrev fiber : (g.stack c).Test :=
  Record.Chart.test (S := Opposite.op Q.R) (CommAlgCat.ofHom Q.val).op

def fiberIncl : Q.fiber ⟶ g.origin c :=
  Record.Chart.toChart _

theorem coeff_fiberIncl : coeff (baseMap Q.fiberIncl) = Q.val :=
  congrArg coeff (Record.Chart.base_toChart _)

/-- Cut as a test. -/
abbrev node : (F).site.Test :=
  (F).test Q.fiber trivial

@[simp] theorem idx_node : (F).idx Q.node = c := rfl

def incl : Q.node ⟶ g.grid false c :=
  (F).fiberMap Q.fiberIncl

@[simp] theorem subst_incl : (F).subst Q.incl = 𝟙 c := rfl

theorem coeff_incl : coeff (baseMap Q.incl) = Q.val :=
  (congrArg coeff ((F).baseMap_fiberMap trivial trivial Q.fiberIncl)).trans Q.coeff_fiberIncl

theorem cartesian_incl : Cartesian Q.incl :=
  (F).cartesian_fiberMap trivial trivial (IsPrest.cartesian Q.fiberIncl)

theorem contact_iff (i j : Label c) :
    (F).Contact Q.node i j ↔ g.seam i j ≤ Q.ker := by
  have h := (F).contactIdeal_pull Q.incl i j
  simp only [Q.subst_incl, id_pull, Q.coeff_incl] at h
  rw [Frame.Contact, h, Ideal.map_eq_bot_iff_le_ker]
  rfl

def Meld (u v : c ⟶ d) : Prop := (F).Agree true Q.node u v

theorem meld_of_le {u v : c ⟶ d} (h : ∀ i, g.seam (u.label i) (v.label i) ≤ Q.ker) :
    Q.Meld u v :=
  fun i => (F).rel_of_contact ((Q.contact_iff ..).mpr (h i))

theorem refl (u : c ⟶ d) : Q.Meld u u := (F).agree_refl _ _

/-- Cut test with a chosen label. -/
abbrev point (u : c ⟶ d) : ((F).stage true d).Test :=
  (F).point true Q.node u

variable {u v : c ⟶ d}

/-- Arrow induced by an alternative label and plan. -/
def arrow (p : g.Plan v) (h : Q.Meld u v) : Q.point u ⟶ g.board false true d :=
  (F).stageArr (Q.incl ≫ g.gridSub p) (by
    rw [label_board, Category.comp_id, Frame.subst_comp, subst_incl, subst_gridSub,
      Category.id_comp]
    exact h)

@[simp] theorem forget_arrow (p : g.Plan v) (h : Q.Meld u v) :
    (F).forget (Q.arrow p h) = Q.incl ≫ g.gridSub p := rfl

@[simp] theorem stepOf_arrow (p : g.Plan v) (h : Q.Meld u v) :
    (F).stepOf (Q.arrow p h) = v :=
  show 𝟙 _ ≫ v = v from Category.id_comp _

theorem coeff_arrow (p : g.Plan v) (h : Q.Meld u v) :
    coeff (baseMap (Q.arrow p h)) = Q.val.comp (g.map p) := by
  rw [← Frame.baseMap_forget, forget_arrow, baseMap_comp]
  rw [← Q.coeff_incl, ← g.coeff_gridSub (res := false)]
  rfl

end Cut

variable {res : Bool} {X : (g.curve res).site.Test}

theorem seam_le_ker_iff (f : X ⟶ g.grid res c) (i j : Label c) :
    g.seam i j ≤ RingHom.ker (coeff (baseMap f)) ↔
      (g.curve res).Contact X (((g.curve res).subst f).pull i)
        (((g.curve res).subst f).pull j) := by
  rw [Frame.Contact, Frame.contactIdeal_pull, Ideal.map_eq_bot_iff_le_ker]
  rfl

namespace Cut
variable {g} (Q : g.Cut c)
local notation "F" => g.curve false

/-- Universal factorization. -/
theorem exists_lift {X : (F).site.Test} (f : X ⟶ g.grid false c)
    (h : Q.ker ≤ RingHom.ker (coeff (baseMap f))) :
    ∃ a : X ⟶ Q.node, (F).subst a = (F).subst f ∧ a ≫ Q.incl = f := by
  let r := Q.val.liftOfSurjective Q.onto (coeff (baseMap f)) h
  let p : X.base ⟶ Q.node.base := (CommAlgCat.ofHom r).op
  have hp : baseMap f = p ≫ baseMap Q.incl := by
    have e : r.comp Q.val = coeff (baseMap f) := AlgHom.liftOfSurjective_comp ..
    apply Quiver.Hom.unop_inj
    ext x
    change coeff (baseMap f) x = r (coeff (baseMap Q.incl) x)
    rw [Q.coeff_incl, ← e]
    rfl
  obtain ⟨a, ha, -⟩ := Q.cartesian_incl.exists_lift f p hp
  refine ⟨a, ?_, ha⟩
  rw [← ha, Frame.subst_comp, subst_incl, Category.comp_id]

theorem exists_into
    {X : ((F).stage true d).Test} (r : (F).idx ((F).under X) ⟶ c)
    (h : ∀ a : (F).under X ⟶ g.grid false c, (F).subst a = r →
      Q.ker ≤ RingHom.ker (coeff (baseMap a)))
    {u : c ⟶ d} (hr : (F).Agree true ((F).under X) ((F).label X) (r ≫ u)) :
    ∃ f : X ⟶ Q.point u, (F).stepOf f = r := by
  let Y := (F).point true ((F).under X) r
  obtain ⟨a, ha, -⟩ := Q.exists_lift ((F).forget (g.hit Y)) (h _ (g.subst_hit Y))
  have ha' : (F).subst a = r := ha.trans (g.subst_hit Y)
  exact ⟨(F).stageArr a (by rw [ha']; exact hr), ha'⟩

end Cut
end OAI.NumberTheory.Langlands.FundamentalCurve.Game
