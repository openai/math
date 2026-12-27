module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Calibrate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.OppositeTensor

/-!
# Transposing supported arrows

Arrow calculus to dualize product isomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

variable {A R S : Type*} [Ring R] [Ring S]
variable {L : Plot R} {K : Plot S} {M : Support A R} {N : Support A S}
variable {s t z : Set A}
variable {X Y Z : RawOver (N s)} {x y w : RawOver (M s)}

theorem Same.of_raw {T : Subring R} {a b a' b' : RawOver T} {f : a ⟶ b} {g : a' ⟶ b'}
    (h : Same f.raw g.raw) : Same f g := by
  obtain rfl := RawOver.eq_of_raw _ _ h.src
  obtain rfl := RawOver.eq_of_raw _ _ h.tgt
  exact .of_eq (Proj.Hom.raw_ext h.eq)

theorem Same.kron {x' y' : RawOver (M s)} {u v u' v' : RawOver (M t)}
    {f : x ⟶ y} {f' : x' ⟶ y'} {g : u ⟶ v} {g' : u' ⟶ v'}
    (q : Forked s t z) (i : Same f f') (j : Same g g') :
    Same ((M.kron q).map f g) ((M.kron q).map f' g') := by cases i; cases j; rfl

variable (d : LogPair L M K N)

/-- The second arrow becomes the first under transposition. -/
def Faces (F : X ⟶ Y) (f : y ⟶ x) : Prop :=
  Same F ((d.rawOver s).map f.op)

/-- Tracking arrows in the covariant direction (transposing inverses). -/
structure Tracks (F : X ⟶ Y) (f : x ⟶ y) : Prop where
  iso : IsIso f
  faces : Faces d F (@inv _ _ _ _ f iso)

theorem one_dual (s) :
    N.one s = (d.rawOver s).obj (Opposite.op (M.one s)) :=
  RawOver.eq_of_raw _ _ (d.anti.raw_standard 1).symm

namespace Faces

theorem of_map (f : y ⟶ x) : Faces d ((d.rawOver s).map f.op) f := Same.refl

theorem id (X : RawOver (M s)) :
    Faces d (𝟙 ((d.rawOver s).obj (Opposite.op X))) (𝟙 X) := by
  exact Same.of_eq ((d.rawOver s).map_id _).symm

variable {d} {F : X ⟶ Y} {f : y ⟶ x}

theorem same (h : Faces d F f) : Same F ((d.rawOver s).map f.op) := h

theorem replace {x' y' : RawOver (M s)} {f' : y' ⟶ x'}
    (h : Faces d F f) (i : Same f f') : Faces d F f' := by cases i; exact h

theorem eq {G : X ⟶ Y} {g : y ⟶ x} (h : Faces d F f) (i : Faces d G g)
    (e : f = g) : F = G := by
  subst e; exact (h.same.trans i.same.symm).eq

theorem of_raw (h : Same F.raw (d.raw.map f.raw.op)) : Faces d F f := Same.of_raw h

theorem comp {G : Y ⟶ Z} {g : w ⟶ y}
    (h : Faces d F f) (i : Faces d G g) : Faces d (F ≫ G) (g ≫ f) := by
  rw [Faces,op_comp,Functor.map_comp]
  exact h.same.comp i.same

theorem kron {U V : RawOver (N t)} {u v : RawOver (M t)}
    {G : U ⟶ V} {g : v ⟶ u}
    (q : Forked s t z) (h : Faces d F f) (i : Faces d G g) :
    Faces d ((N.kron q).map F G) ((M.kron q).map f g) := by
  apply (h.same.kron q i.same).trans
  have e := d.tensorRawIso_naturality (M.cross q) (N.cross q) f g
  rw [d.tensorRawIso_eq, d.tensorRawIso_eq] at e
  exact .mk (d.tensorRaw_eq (M.cross q) (N.cross q) _ _)
    (d.tensorRaw_eq (M.cross q) (N.cross q) _ _) e

theorem turn {U V : RawOver (N s)} {u v : RawOver (M s)}
    {G : U ⟶ V} {g : v ⟶ u}
    {P : X ⟶ U} {Q : Y ⟶ V} {p : x ⟶ u} {q : y ⟶ v}
    (h : Faces d F f) (i : Faces d G g) (l : Tracks d P p) (r : Tracks d Q q)
    (w : f ≫ p = q ≫ g) : F ≫ Q = P ≫ G := by
  have := l.iso; have := r.iso
  apply (h.comp r.faces).eq (l.faces.comp i)
  rw [← cancel_epi q,IsIso.hom_inv_id_assoc,← Category.assoc,← w]; simp

end Faces

namespace Tracks

theorem id (X : RawOver (M s)) :
    Tracks d (𝟙 ((d.rawOver s).obj (Opposite.op X))) (𝟙 X) := by
  refine ⟨inferInstance,?_⟩
  rw [IsIso.inv_id]
  exact Faces.id d X

variable {d} {F : X ⟶ Y} {f : x ⟶ y}

theorem replace {x' y' : RawOver (M s)} {f' : x' ⟶ y'}
    (h : Tracks d F f) (i : Same f f') : Tracks d F f' := by cases i; exact h

theorem eq {G : X ⟶ Y} {g : x ⟶ y} (h : Tracks d F f) (i : Tracks d G g)
    (e : f = g) : F = G := by
  subst e; exact h.faces.eq i.faces rfl

theorem comp {G : Y ⟶ Z} {g : y ⟶ w}
    (h : Tracks d F f) (i : Tracks d G g) : Tracks d (F ≫ G) (f ≫ g) := by
  have := h.iso; have := i.iso
  refine ⟨inferInstance,?_⟩
  rw [IsIso.inv_comp]
  exact h.faces.comp i.faces

theorem kron {U V : RawOver (N t)} {u v : RawOver (M t)}
    {G : U ⟶ V} {g : u ⟶ v}
    (q : Forked s t z) (h : Tracks d F f) (i : Tracks d G g) :
    Tracks d ((N.kron q).map F G) ((M.kron q).map f g) := by
  have := h.iso; have := i.iso
  let a := (M.kron q).map (inv f) (inv g)
  have e : (M.kron q).map f g ≫ a = 𝟙 _ := by
    unfold a; rw [← Kronecker.map_comp]; simp [Kronecker.map_id]
  have : IsIso ((M.kron q).map f g) := by
    refine ⟨⟨a,e,?_⟩⟩
    unfold a; rw [← Kronecker.map_comp]; simp [Kronecker.map_id]
  refine ⟨this,?_⟩
  rw [IsIso.inv_eq_of_hom_inv_id e]
  exact h.faces.kron q i.faces

end Tracks

/-- Transposition respects the coherence arrows (relabelings). -/
theorem Tracks.relabel (F : Proj.Relabel X Y) (f : Proj.Relabel x y)
    (a : X = (d.rawOver s).obj (Opposite.op x))
    (b : Y = (d.rawOver s).obj (Opposite.op y))
    (h : HEq (F.e ()) (f.e ())) : Tracks d F.hom f.hom := by
  subst a; subst b
  have e : F.e () = f.e () := eq_of_heq h
  refine ⟨inferInstance,?_⟩
  rw [show inv f.hom = f.symm.hom from IsIso.inv_eq_of_hom_inv_id f.iso.hom_inv_id]
  apply Same.of_eq
  apply Proj.Hom.ext
  ext ⟨⟩ j i
  change d.anti.e (y.e () (F.e () i) j) = d.anti.e (x.e () i ((f.e ()).symm j))
  rw [← f.natural, Equiv.apply_symm_apply, e]
  rfl

abbrev barred (x : RawOver (M s)) := (d.rawOver s).obj (Opposite.op x)

theorem kron_bar (q : Forked s t z) {u : RawOver (M t)} {U : RawOver (N t)}
    (e : X = barred d x) (f : U = barred d u) :
    (N.kron q).obj X U = barred d ((M.kron q).obj x u) := by
  subst e; subst f; exact d.tensorRaw_eq (M.cross q) (N.cross q) ..

namespace Tracks

theorem braid (q : Forked s t z) (x : RawOver (M s)) (y : RawOver (M t)) :
    Tracks d ((N.kron q).braid (N.kron q.symm) (barred d x) (barred d y)).hom
      ((M.kron q).braid (M.kron q.symm) x y).hom :=
  relabel d _ _ (kron_bar d q rfl rfl) (kron_bar d q.symm rfl rfl) HEq.rfl

theorem lunit (q : Forked s t z) (y : RawOver (M t)) :
    Tracks d ((N.kron q).lunit (N.enlarge q.right) (barred d y)).hom
      ((M.kron q).lunit (M.enlarge q.right) y).hom :=
  relabel d _ _ (kron_bar d q (one_dual d _) rfl) rfl HEq.rfl

theorem runit (q : Forked s t z) (x : RawOver (M s)) :
    Tracks d ((N.kron q).runit (N.enlarge q.left) (barred d x)).hom
      ((M.kron q).runit (M.enlarge q.left) x).hom :=
  relabel d _ _ (kron_bar d q rfl (one_dual d _)) rfl HEq.rfl

theorem assoc {u st tu : Set A}
    (p : Forked s t st) (q : Forked st u z) (p' : Forked t u tu) (q' : Forked s tu z)
    (x : RawOver (M s)) (y : RawOver (M t)) (w : RawOver (M u)) :
    Tracks d
      ((N.kron p).assoc (N.kron q) (N.kron p') (N.kron q') (barred d x) (barred d y) (barred d w)).hom
      ((M.kron p).assoc (M.kron q) (M.kron p') (M.kron q') x y w).hom :=
  relabel d _ _ (kron_bar d q (kron_bar d p rfl rfl) rfl)
    (kron_bar d q' rfl (kron_bar d p' rfl rfl)) HEq.rfl

theorem op_symm {P Q : RawOver (M.op s)} {F : P ⟶ Q} {f : x ⟶ y}
    (h : Tracks (LogPair.op L M) F f) : Tracks (LogPair.op L M).symm f F := by
  obtain ⟨i,k⟩ := h
  cases k.same.symm
  refine ⟨inferInstance,?_⟩
  rw [← Functor.map_inv, ← op_inv, IsIso.inv_inv]
  exact Same.refl

end Tracks
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
