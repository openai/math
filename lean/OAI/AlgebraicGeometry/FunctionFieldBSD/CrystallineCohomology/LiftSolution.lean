module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LiftProblem
/-!
# Solving the pointwise problem and characterizing the special case
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]

namespace Lifting

variable (X : Lifting p) {Y : Base p} (H : Shell Y)
  {s : X.R →+* T} {t : Y.R →+* T}
  {s' : X.R →+* S} {t' : Y.R →+* S}

open UVBase

abbrev Sol (f : Arrow X.base Y s t) := X.U.toUVBase.Solution (X.problem H f)

def solve (g : WTest p T) (f : Arrow X.base Y s t) : X.Sol H f :=
  (X.univ g s).solve _

def solE (g : WTest p T) (f : Arrow X.base Y s t) : X.U.E.atPt s →+ H.H t :=
  (X.solve H g f).val g (.id T)

lemma solE_unique (g : WTest p T) (f : Arrow X.base Y s t) (q : X.Sol H f) :
    X.solE H g f = q.val g (.id T) := by
  rw [solE,(X.univ g s).solution_unique (X.solve H g f) q]

def bcSol {f : Arrow X.base Y s t} (q : X.Sol H f) (φ : T →+* S) :
    X.Sol H (f.bc φ rfl rfl) where
  val g i := q.val g (i.comp φ)
  ok g i := q.ok g (i.comp φ)
  naturality g h ψ e := q.naturality g h ψ (over φ e)
  linear g i := q.linear g (i.comp φ)

lemma map_solE (g : WTest p T) (h : WTest p S) (f : Arrow X.base Y s t)
    (φ : T →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (x : X.U.E.atPt s) :
    H.map g h φ ht (X.solE H g f x) =
      X.solE H h (f.bc φ hs ht) (X.U.E.mapPt φ hs x) := by
  subst s' t'
  rw [X.solE_unique H h _ (X.bcSol H (X.solve H g f) φ)]
  exact ((X.solve H g f).naturality g h φ (RingHom.comp_id φ) x).symm

lemma solE_i (g : WTest p T) (f : Arrow X.base Y s t) :
    ∃ l : (Fin X.U.n → T) →ₗ[T] Y.M T, ∀ v, X.solE H g f (X.U.i _ v) = H.vec g t (l v) :=
  ⟨_,(X.solve H g f).val_i g (.id T)⟩

def specialSol (z : (p : T) = 0) (f : Arrow X.base Y s t) : X.Sol H f where
  val _ i := X.special H (zero_map z i) (f.bc i rfl rfl)
  ok _ i := X.ok_special H (zero_map z i) (f.bc i rfl rfl)
  naturality := by
    intro _ _ _ _ i j g h φ e x
    subst j
    exact (X.map_special H (zero_map z i) (f.bc i rfl rfl) φ rfl rfl x).symm
  linear := by
    intro S _ g i r v m e
    obtain ⟨l,hl⟩ := X.special_i H (zero_map z i) (f.bc i rfl rfl)
    have d : l v = m := H.vec_inj g _ ((hl v).symm.trans e)
    exact (hl _).trans (congrArg _ (by rw [map_smul,d]))

lemma solE_special (z : (p : T) = 0) (f : Arrow X.base Y s t) :
    X.solE H (.of_char z) f = X.special H z f :=
  X.solE_unique H _ _ (X.specialSol H z f)

lemma solE_faint (g : WTest p T) (f : Arrow X.base Y s t) {x : X.U.E.atPt s}
    (h : Faint (p : T) x) :
    ∃ v, X.solE H g f x = H.vec g t v := by
  obtain ⟨S,_,ρ,r⟩ := exists_reduction p T
  apply H.red_ker g r rfl
  rw [X.map_solE H g r.test f ρ rfl rfl,h _ _ (by rw [map_natCast,r.kill]),map_zero]

variable {f : Arrow X.base Y s t}

/-- Restrict a response to the source UVE. -/
def pre (r : Response X.shell H f) (g : WTest p S) (i : T →+* S) :
    X.U.E.atPt (i.comp s) →+ H.H (i.comp t) :=
  (r.val g i).comp (X.fromE (i.comp s))

lemma pre_i (r : Response X.shell H f) (g : WTest p S) (i : T →+* S)
    (v : Fin X.U.n → S) :
    X.pre H r g i (X.U.i _ v) =
      H.vec g (i.comp t) (r.lin g i (rightV v)) := by
  unfold pre
  erw [AddMonoidHom.comp_apply,X.fromE_i]
  exact r.val_vec _ _ _

lemma pre_special (r : Response X.shell H f) (z : (p : S) = 0) (i : T →+* S)
    (x : X.U.E.atPt (i.comp s)) :
    X.pre H r (.of_char z) i x = X.special H z (f.bc i rfl rfl) x :=
  r.val_sp i z (a := i.comp s) rfl (Y.factors (i.comp t) z) x

lemma pre_nat (r : Response X.shell H f) {i : T →+* S} {j : T →+* D}
    (g : WTest p S) (h : WTest p D) (φ : S →+* D) (e : φ.comp i = j)
    (x : X.U.E.atPt (i.comp s)) :
    H.map g h φ (over t e) (X.pre H r g i x) =
      X.pre H r h j (X.U.E.mapPt φ (over s e) x) :=
  (r.nat g h φ e (X.fromE _ x)).trans
    (congrArg (r.val h j) (X.map_fromE φ (over s e) x))

def preSol (r : Response X.shell H f) : X.Sol H f where
  val := X.pre H r
  ok := by
    intro S _ g i x
    change X.Ok H g (f.bc i rfl rfl) (X.U.p.pt _ x) (X.pre H r g i x)
    refine ⟨x,rfl,?_⟩
    intro D _ s' t' φ z hs ht
    subst s' t'
    refine ⟨0,?_⟩
    erw [map_zero,add_zero,X.pre_nat H r g (.of_char z) φ rfl,X.pre_special H r z]
    rfl
  naturality g h φ e x := (X.pre_nat H r g h φ e x).symm
  linear := by
    intro S _ g i c v m e
    have d : r.lin g i (rightV v) = m := H.vec_inj g _ ((X.pre_i H r g i v).symm.trans e)
    exact (X.pre_i H r g i _).trans (congrArg _ (by rw [map_smul,map_smul,d]))

lemma unique_response (g : WTest p T) (r q : Response X.shell H f) : r = q := by
  have eq {S : Type} [CommRing S] (h : WTest p S) (i : T →+* S)
      (x : X.U.E.atPt (i.comp s)) :
      r.val h i (X.fromE _ x) = q.val h i (X.fromE _ x) :=
    congrArg (fun v => v.val h i x)
      ((X.univ g s).solution_unique (X.preSol H r) (X.preSol H q))
  apply Response.ext
  intro S _ h i y
  obtain ⟨x,v,e⟩ := X.decomp y
  let a : X.shell.H (i.comp s) := X.fromE _ x
  have e' : y = a + X.shell.vec h (i.comp s) v := e
  have eqa : r.val h i a = q.val h i a := eq h i x
  have d : r.lin h i v = q.lin h i v := by
    apply H.jet_inj h (i.comp t)
    rw [← Response.val_jet,← Response.val_jet]
    exact eq h.dualNumber (thickOver i) (X.coord.eBasis.jet (i.comp s) v)
  rw [e',map_add,map_add,eqa,Response.val_vec,Response.val_vec,d]

end Lifting
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
