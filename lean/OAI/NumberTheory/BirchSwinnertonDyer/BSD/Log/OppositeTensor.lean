module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Opposite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor

/-!
# Transposition of external products

The comparing iso uses no braid; on raw objects there is even
equality on the nose. This results from the commutation property
of the supports.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
open CategoryTheory

variable {R S A : Type*} [Ring R] [Ring S]

namespace RawOver

variable {U : Subring R} {X Y : RawOver U}

/-- Like eqToIso but via Raw (thus strict compatibility
with support enlargement). -/
def viaRaw (h : X.raw = Y.raw) : X ≅ Y :=
  liftIso (eqToIso h) (Raw.over_eqToHom h X.raw_over) (Raw.over_eqToHom h.symm Y.raw_over)

lemma viaRaw_hom (h : X.raw = Y.raw) :
    (viaRaw (X := X) (Y := Y) h).hom.raw = eqToHom h := rfl

lemma viaRaw_inv (h : X.raw = Y.raw) :
    (viaRaw (X := X) (Y := Y) h).inv.raw = eqToHom h.symm := rfl

lemma viaRaw_eqToIso (e : X = Y) :
    viaRaw (X := X) (Y := Y) (congrArg Proj.raw e) = eqToIso e := by subst Y; rfl


lemma viaRaw_comm {X' Y' : RawOver U} (e : X.raw = X'.raw) (e' : Y.raw = Y'.raw)
    (f : X ⟶ Y) (g : X' ⟶ Y') (h : HEq f.raw.matrix g.raw.matrix) :
    f ≫ (viaRaw (Y := Y') e').hom = (viaRaw (X := X) e).hom ≫ g := by
  obtain rfl := eq_of_raw _ _ e
  obtain rfl := eq_of_raw _ _ e'
  have : f = g := Proj.Hom.raw_ext (Proj.Hom.ext_matrix (eq_of_heq h))
  subst g
  exact (Category.comp_id f).trans (Category.id_comp f).symm

end RawOver

namespace LogPair

variable {L : Plot R} {M : Support A R} {K : Plot S} {N : Support A S}
variable (d : LogPair L M K N)
variable {s t u : Set A}

lemma tr_mkron {m n m' n'} (h : Cross (M s) (M t) (M u))
    {x : Matrix (m : Shape) (n : Shape) R} {y : Matrix (m' : Shape) (n' : Shape) R}
    (hx : ∀ i j, x i j ∈ M s) (hy : ∀ i j, y i j ∈ M t) :
    d.anti.tr (mkron x y) = mkron (d.anti.tr x) (d.anti.tr y) := by
  ext i j
  rw [Anti.tr_apply, mkron_apply, mkron_apply, Anti.tr_apply, Anti.tr_apply,
    ← d.anti.mul]
  exact congrArg _ (h.commute _ (hx _ _) _ (hy _ _)).eq

section
variable (h : Cross (M s) (M t) (M u)) (k : Cross (N s) (N t) (N u))


lemma tensorRaw_eq (X : RawOver (M s)) (Y : RawOver (M t)) :
    k.kron.obj ((d.rawOver s).obj (Opposite.op X)) ((d.rawOver t).obj (Opposite.op Y)) =
      (d.rawOver u).obj (Opposite.op (h.kron.obj X Y)) :=
  RawOver.eq_of_raw _ _ (Raw.mk_proj
    ((d.rawOver u).obj (Opposite.op (h.kron.obj X Y))).raw
    (d.tr_mkron h X.raw_over Y.raw_over).symm
    (k.kron.obj ((d.rawOver s).obj (Opposite.op X)) ((d.rawOver t).obj (Opposite.op Y))).raw.proj_idem)

def tensorRawIso (X : RawOver (M s)) (Y : RawOver (M t)) :
    k.kron.obj ((d.rawOver s).obj (Opposite.op X)) ((d.rawOver t).obj (Opposite.op Y)) ≅
      (d.rawOver u).obj (Opposite.op (h.kron.obj X Y)) :=
  RawOver.viaRaw (congrArg Proj.raw (d.tensorRaw_eq h k X Y))

lemma tensorRawIso_eq (X : RawOver (M s)) (Y : RawOver (M t)) :
    d.tensorRawIso h k X Y = eqToIso (d.tensorRaw_eq h k X Y) :=
  RawOver.viaRaw_eqToIso _

@[reassoc]
lemma tensorRawIso_naturality {X X' : RawOver (M s)} {Y Y' : RawOver (M t)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    k.kron.map ((d.rawOver s).map f.op) ((d.rawOver t).map g.op) ≫
        (d.tensorRawIso h k X Y).hom =
      (d.tensorRawIso h k X' Y').hom ≫ (d.rawOver u).map (h.kron.map f g).op :=
  RawOver.viaRaw_comm _ _ _ _ (heq_of_eq (d.tr_mkron h f.raw_over g.raw_over).symm)


lemma tensor_pres {X : RawOver (M s)} {Y : RawOver (M t)}
    (p : Presentation X.raw) (q : Presentation Y.raw) (hp hq hp' hq') :
    HEq (Presentation.tensor k (X := (d.rawOver s).obj (Opposite.op X))
      (Y := (d.rawOver t).obj (Opposite.op Y)) (d.anti.pres p) (d.anti.pres q) hp' hq')
      (d.anti.pres (Presentation.tensor h (X := X) (Y := Y) p q hp hq)) := by
  apply Presentation.heq (congrArg Proj.raw (d.tensorRaw_eq h k X Y)) _ _ rfl
  · exact heq_of_eq (d.tr_mkron h hp.2 hq.2).symm
  · exact heq_of_eq (d.tr_mkron h hp.1 hq.1).symm

end

variable {I : Type} {b : Budget I} {Ω Φ Ψ : I → Set A}
variable (h : ∀ i, Cross (M (Ω i)) (M (Φ i)) (M (Ψ i)))
variable (k : ∀ i, Cross (N (Ω i)) (N (Φ i)) (N (Ψ i)))

variable (X : VP L b (fun i => M (Ω i))) (Y : VP L b (fun i => M (Φ i)))

lemma tensor_twins :
    ((VP.tensor k).obj (d.vpObj X) (d.vpObj Y)).Twins (d.vpObj ((VP.tensor h).obj X Y)) where
  raw i := congrArg Proj.raw (d.tensorRaw_eq (h i) (k i) (X.overObj i) (Y.overObj i))
  chart := by
    obtain ⟨p,hp⟩ := X.has
    obtain ⟨q,hq⟩ := Y.has
    refine ⟨_, _, VP.tensor_licensed k (d.licensed hp) (d.licensed hq),
      d.licensed (VP.tensor_licensed h hp hq), fun i => ?_⟩

    exact d.tensor_pres (h i) (k i) (X := X.overObj i) (Y := Y.overObj i)
      (p i) (q i) (X.supported hp i) (Y.supported hq i)
      ((d.vpObj X).supported (d.licensed hp) i)
      ((d.vpObj Y).supported (d.licensed hq) i)

/-- Product compatibility of duality. -/
def tensorIso :
    (VP.tensor k).obj ((d.vp b Ω).obj (Opposite.op X)) ((d.vp b Φ).obj (Opposite.op Y)) ≅
      (d.vp b Ψ).obj (Opposite.op ((VP.tensor h).obj X Y)) :=
  (d.tensor_twins h k X Y).iso

lemma tensorIso_eval (i) :
    (VP.evalOver i).mapIso (d.tensorIso h k X Y) =
      d.tensorRawIso (h i) (k i) (X.overObj i) (Y.overObj i) := rfl

lemma tensorIso_eval_hom (i) :
    (VP.evalOver i).map (d.tensorIso h k X Y).hom =
      (d.tensorRawIso (h i) (k i) (X.overObj i) (Y.overObj i)).hom := rfl

lemma tensorIso_eval_inv (i) :
    (VP.evalOver i).map (d.tensorIso h k X Y).inv =
      (d.tensorRawIso (h i) (k i) (X.overObj i) (Y.overObj i)).inv := rfl

lemma evalOver_obj (i) :
    (VP.evalOver i).obj ((d.vp b Ω).obj (Opposite.op X)) =
      (d.rawOver (Ω i)).obj (Opposite.op (X.overObj i)) := rfl


variable {X Y} {X' : VP L b (fun i => M (Ω i))} {Y' : VP L b (fun i => M (Φ i))}

lemma evalOver_map (f : X ⟶ X') (i) :
    (VP.evalOver i).map ((d.vp b Ω).map f.op) =
      (d.rawOver (Ω i)).map ((VP.evalOver i).map f).op := rfl

@[reassoc]
lemma tensorIso_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    (VP.tensor k).map ((d.vp b Ω).map f.op) ((d.vp b Φ).map g.op) ≫
        (d.tensorIso h k X Y).hom =
      (d.tensorIso h k X' Y').hom ≫ (d.vp b Ψ).map ((VP.tensor h).map f g).op := by
  suffices ∀ i : I, (VP.evalOver i).map ((VP.tensor k).map ((d.vp b Ω).map f.op)
      ((d.vp b Φ).map g.op) ≫ (d.tensorIso h k X Y).hom) =
      (VP.evalOver i).map ((d.tensorIso h k X' Y').hom ≫
        (d.vp b Ψ).map ((VP.tensor h).map f g).op) from
    VP.Hom.ext fun i => congrArg Proj.Hom.raw (this i)
  intro i
  simp only [Functor.map_comp, VP.evalOver_tensor_map, evalOver_map, tensorIso_eval_hom]
  exact d.tensorRawIso_naturality (h i) (k i) ((VP.evalOver i).map f) ((VP.evalOver i).map g)


variable (X Y)

lemma pull_tensorIso {J : Type} (r : J → I) {c} (le : (b.comp r).Le c)
    {Ω' Φ' Ψ' : J → Set A}
    (h' : ∀ j, Cross (M (Ω' j)) (M (Φ' j)) (M (Ψ' j)))
    (k' : ∀ j, Cross (N (Ω' j)) (N (Φ' j)) (N (Ψ' j)))
    (hs : ∀ j, Ω (r j) ⊆ Ω' j) (ht : ∀ j, Φ (r j) ⊆ Φ' j) (hu : ∀ j, Ψ (r j) ⊆ Ψ' j) :
    (VP.pull r le (fun j => N.mono (hu j))).mapIso (d.tensorIso h k X Y) =
      d.tensorIso h' k'
        ((VP.pull r le (fun j => M.mono (hs j))).obj X)
        ((VP.pull r le (fun j => M.mono (ht j))).obj Y) := rfl

include d in
lemma cross (h : Cross (M s) (M t) (M u)) : Cross (N s) (N t) (N u) where
  left _ hx := (d.symm.maps u _).mp (h.left ((d.symm.maps s _).mpr hx))
  right _ hx := (d.symm.maps u _).mp (h.right ((d.symm.maps t _).mpr hx))
  commute x hx y hy := by
    apply d.symm.anti.e.injective
    rw [Anti.mul, Anti.mul]
    exact (h.commute _ ((d.symm.maps s _).mpr hx) _ ((d.symm.maps t _).mpr hy)).symm.eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.LogPair
