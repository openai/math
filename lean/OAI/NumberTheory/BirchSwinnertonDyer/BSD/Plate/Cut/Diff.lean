module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineDual

/-!
# Derivative of a cut
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {I J : Type} {k : Type} [Field k]
variable {X Y Z : Sch R} {a : R →+* S} {b : R →+* T} {e : R →+* k}
variable {c d : Cut X} {C : I → Cut X}


namespace Cut

open SplitSq

abbrev D (S : Type) [CommRing S] := TrivSqZeroExt S S

def eps (S : Type) [CommRing S] : D S := ⟨0,1⟩

namespace Eps

variable {M : LineMod (D S)} {N : LineMod S} (t : LineMod.Trans (proj S S) M N)


lemma fst_pair {z : M} (h : t z = 0) (d) : (M.pair d z).fst = 0 := by
  change proj S S _ = _
  rw [← t.pair_dual, h, map_zero]

lemma exists_pair {z : M} (h : t z = 0) :
    ∃ w, ∀ d, N.pair (t.dual d) w = (M.pair d z).snd := by
  refine t.exists_pair' { toFun := fun d => (M.pair d z).snd, map_add' := ?_, map_smul' := ?_ }
  · intro; simp
  · intro r d
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, TrivSqZeroExt.snd_mul, fst_pair t h d]
    rw [MulOpposite.op_zero, zero_smul, add_zero]
    rfl

/-- Derivative value of a vector reducing to zero. -/
def value {z : M} (h : t z = 0) : N := (exists_pair t h).choose

lemma pair_value {z : M} (h : t z = 0) (d) :
    N.pair (t.dual d) (value t h) = (M.pair d z).snd :=
  (exists_pair t h).choose_spec d

lemma value_eq {z : M} (h : t z = 0) (w : M) :
    value t h = t w ↔ z = eps S • w := by
  constructor
  · intro e
    apply M.ext_pair
    intro d
    rw [map_smul, smul_eq_mul]
    ext
    · simp [eps, fst_pair t h d]
    · rw [← pair_value t h d, e, t.pair_dual]
      simp [eps, proj]
  · rintro rfl
    refine t.ext_pair' fun d => ?_
    rw [pair_value, t.pair_dual, map_smul]
    simp [eps, proj]


lemma surjective : Function.Surjective t := by
  intro y
  refine t.ind (P := fun y => ∃ x, t x = y) y (fun x => ⟨x,rfl⟩) ⟨0,map_zero _⟩ ?_ ?_
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,map_add t x y⟩
  · rintro s _ ⟨x,rfl⟩
    exact ⟨_,t.map_smul (incl S S s) x⟩

end Eps

namespace Zero

open Sch

variable {x : X.pt a}
variable {A : Type} [AddCommGroup A] [Module S A] [Module Sᵐᵒᵖ A] [IsCentralScalar S A]

/-- Projection from fiber at a deformation. -/
@[instance_reducible]
def project (L : LineBundle X) (v : X.Split x A) :
    LineMod.Trans (proj S A) (L.fiber v.val) (L.fiber x) := L.map _ _ v.reduce

def deriv (h : c.Zero x) (v : X.Tangent x) : c.L.fiber x :=
  Eps.value (project c.L v) ((c.s.naturality _ _ v.reduce).trans h)

variable (h : c.Zero x)

lemma pair_post (w : X.Split x A) (l : A →ₗ[S] S) (d) :
    c.L.pair x ((project c.L⁻¹ w) d) (h.deriv (w.post l)) =
      l (c.L.pair w.val d (c.s.app w.val)).snd := by
  let i : TrivSqZeroExt S A →+* D S := SplitSq.map l
  let v := w.post l
  have hi : i.comp ((incl S A).comp a) = (incl S S).comp a :=
    SplitSq.map_comp rfl l
  have e : X.map i hi w.val = v.val := rfl
  let d' := c.L⁻¹.map i hi e d
  have ed : project c.L⁻¹ w d = project c.L⁻¹ v d' :=
    (c.L⁻¹.map_map i hi e _ _ v.reduce d).symm
  have q : c.L.pair x (project c.L⁻¹ v d') (h.deriv v) =
      (c.L.pair v.val d' (c.s.app v.val)).snd :=
    Eps.pair_value (project c.L v) _ d'
  have q' := c.L.pair_map i hi e d (c.s.app w.val)
  rw [c.s.naturality] at q'
  exact (by rw [ed]; exact q.trans (congrArg TrivSqZeroExt.snd q'))

lemma post_ext (w : X.Split x A) (y z : c.L.fiber x)
    (h : ∀ d, c.L.pair x (project c.L⁻¹ w d) y = c.L.pair x (project c.L⁻¹ w d) z) :
    y = z := (project c.L w).ext_pair' h

lemma deriv_add (v v' : X.Tangent x) : h.deriv (v + v') = h.deriv v + h.deriv v' := by
  obtain ⟨w,rfl,rfl⟩ := v.exists_pair v'
  rw [← w.post_sum]
  refine post_ext (c := c) w _ _ fun d => ?_
  rw [map_add, pair_post, pair_post, pair_post]
  rfl


lemma deriv_smul (r : S) (v : X.Tangent x) : h.deriv (r • v) = r • h.deriv v := by
  rw [Split.smul_eq_post]
  refine post_ext (c := c) v _ _ fun d => ?_
  have := h.pair_post v LinearMap.id d
  rw [v.post_id] at this
  rw [map_smul, pair_post, this]
  rfl

/-- Differential of a cut at a zero. -/
def diff : X.Tangent x →ₗ[S] c.L.fiber x where
  toFun := h.deriv
  map_add' := h.deriv_add
  map_smul' := h.deriv_smul

variable (v : X.Tangent x)

lemma diff_eq (w) :
    h.diff v = project c.L v w ↔ c.s.app v.val = eps S • w :=
  Eps.value_eq _ ((c.s.naturality _ _ v.reduce).trans h) w

lemma diff_zero : h.diff v = 0 ↔ c.Zero v.val := by
  simpa [Cut.Zero] using h.diff_eq v 0

lemma exists_lift : ∃ w, h.diff v = project c.L v w ∧ c.s.app v.val = eps S • w := by
  obtain ⟨w,e⟩ := Eps.surjective (project c.L v) (h.diff v)
  exact ⟨w,e.symm,(h.diff_eq v w).mp e.symm⟩

lemma diff_coord (f : (c.L.fiber v.val).Frame) :
    ((project c.L v).frame f).coord (h.diff v) = (f.coord (c.s.app v.val)).snd := by
  obtain ⟨w,e,e'⟩ := h.exists_lift v
  rw [e,e', ← LineMod.Trans.coord, map_smul]
  simp [eps, proj]


lemma diff_map {y : X.pt b} (i : S →+* T) (w : i.comp a = b) (e : X.map i w x = y)
    (h' : c.Zero y) :
    h'.diff (X.tangentMap i w e v) = c.L.map i w e (h.diff v) := by
  obtain ⟨z,r,s⟩ := h.exists_lift v
  rw [r]
  let v' := X.tangentMap i w e v
  have m := (tangentMap_val i w e v).symm
  let l := c.L.map _ _ m
  have ml : c.L.map i w e (project c.L v z) = project c.L v' (l z) :=
    (c.L.map_map _ _ v.reduce i w e z).trans (c.L.map_map _ _ m _ _ v'.reduce z).symm
  rw [ml]
  apply (h'.diff_eq v' _).mpr
  have eps' : DualNum.map i (eps S) = eps T := by ext <;> simp [DualNum.map, eps]
  change c.s.app (X.tangentMap i w e v).val = _
  rw [← c.s.naturality _ _ m, s, LineMod.Trans.map_smul, eps']

lemma diff_bc {g : S →+* T} (y : (X.bc a).pt g) (hy : (c.bc a).Zero y) :
    hy.diff = (show c.Zero (a := g.comp a) y from hy).diff := rfl

lemma diff_pull (u : Y ⟶ X) {y : Y.pt a} (hy : (c.pull u).Zero y) :
    hy.diff = (show c.Zero (u.app _ y) from hy).diff.comp (u.tangent y) := rfl


include h
lemma mul_right (d : Cut X) : (c * d).Zero x := by
  change c.s.app x = 0 at h
  change LineMod.tmul (c.s.app x) (d.s.app x) = 0
  rw [h]; exact TensorProduct.zero_tmul _ _

lemma mul_left (d : Cut X) : (d * c).Zero x := by
  change c.s.app x = 0 at h
  change LineMod.tmul (d.s.app x) (c.s.app x) = 0
  rw [h]; exact TensorProduct.tmul_zero _ _

lemma diff_iso (i : c.Iso d) (hd : d.Zero x) :
    hd.diff v = i.e.app x (h.diff v) := by
  obtain ⟨z,e,e'⟩ := h.exists_lift v
  rw [e, project, ← i.e.naturality]
  apply (hd.diff_eq v _).mpr
  rw [← i.app, e', map_smul]


open LineMod

omit h in
lemma project_s : project c.L v (c.s.app v.val) = c.s.app x :=
  c.s.naturality _ _ v.reduce

lemma diff_mul_right (d : Cut X) :
    (h.mul_right d).diff v = tmul (h.diff v) (d.s.app x) := by
  obtain ⟨z,e,e'⟩ := h.exists_lift v
  rw [e, ← project_s (c := d) v, ← Trans.tensor_tmul]
  apply ((h.mul_right d).diff_eq v (tmul z (d.s.app v.val))).mpr
  change tmul (c.s.app v.val) (d.s.app v.val) = _
  rw [e']
  exact (TensorProduct.smul_tmul' _ _ _).symm


lemma diff_mul_left (d : Cut X) :
    (h.mul_left d).diff v = tmul (d.s.app x) (h.diff v) := by
  obtain ⟨z,e,e'⟩ := h.exists_lift v
  rw [e, ← project_s (c := d) v, ← Trans.tensor_tmul]
  apply ((h.mul_left d).diff_eq v (tmul (d.s.app v.val) z)).mpr
  change tmul (d.s.app v.val) (c.s.app v.val) = _
  rw [e']
  exact TensorProduct.tmul_smul _ _ _

end Zero

lemma diff_scalar (u : X ⟶ (GS.Ga R).space) (x : X.pt a)
    (h : (scalar u).Zero x) (v : X.Tangent x) :
    h.diff v = TrivSqZeroExt.snd (u.app ((incl S S).comp a) v.val) := by
  obtain ⟨z,e,e'⟩ := h.exists_lift v
  change D S at z
  change u.app ((incl S S).comp a) v.val = eps S * z at e'
  rw [e, e']
  change z.fst = _
  simp [eps]

end Cut
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
