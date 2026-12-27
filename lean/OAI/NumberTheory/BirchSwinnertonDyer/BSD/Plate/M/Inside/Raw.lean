module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.CordMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CordBQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Combine

/-!
# Raw arrows: pull and edge

Equip diagram arrows of degree zero with
the realization operations used in the effective category.
Includes the cone splitting argument ("kernel trick").
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

open Function Cord

abbrev H (X : Obj) : CR := X.cordQ

def proj (X : Obj) (i : ℤ) : H X ⇒ᶜ H X :=
  ⟨_,X.partQ i⟩

lemma proj_apply (X i x) : proj X i x = X.BQ.part i x := rfl

namespace Raw

open Dia

variable {X Y Z A K : Obj} {i j : ℤ}

def b (f : X.Hom Y i) : H Y ⇒ᶜ H X :=
  ⟨_, f.cordBQL⟩

lemma b_apply (f : X.Hom Y i) (x) : b f x = f.BQ x := rfl

lemma b_zero_iff (f : X.Hom Y i) : b f = 0 ↔ f.BQ = 0 :=
  ⟨fun h => DG.Hom.ext (by have k := DFunLike.congr_fun h; exact k),
    fun h => CM.ext (by have k := DFunLike.congr_fun h; exact k)⟩

@[simp] lemma b_id (X : Obj) : b X.id = CM.id _ := by
  ext; simp [b_apply,Hom.BQ_id]

@[simp] lemma b_seq (f : X.Hom Y i) (g : Y.Hom Z j) :
    b (f.seq g) = b f ⊚ b g := by
  ext; simp [b_apply,Hom.BQ_seq]

@[simp] lemma b_rez (f : X.Hom Y i) (j) (h : i = j) : b (f.rez j h) = b f := rfl

@[simp] lemma b_post (f : X.Hom Y i) (g : Y ⟶ᵈ Z) :
    b (f ≫ᵈ g) = b f ⊚ b g :=
  by rw [Dia.Hom.post,b_rez,b_seq]

lemma b_pre (f : X ⟶ᵈ Y) (g : Y.Hom Z i) :
    b (g.pre f) = b f ⊚ b g :=
  by rw [Dia.Hom.pre,b_rez,b_seq]

@[simp] lemma b_zero : b (0 : X.Hom Y i) = 0 := (b_zero_iff _).mpr Hom.BQ_zero

@[simp] lemma b_add (f g : X.Hom Y i) : b (f+g) = b f + b g := by
  ext; simp [b_apply,Hom.BQ_add]

@[simp] lemma b_neg (f : X.Hom Y i) : b (-f) = - b f :=
  _root_.map_neg (AddMonoidHom.mk' b b_add) f

@[simp] lemma b_sub (f g : X.Hom Y i) : b (f-g) = b f - b g :=
  _root_.map_sub (AddMonoidHom.mk' b b_add) f g

lemma degree (f : X.Hom Y i) (j) :
    proj X j ⊚ b f = b f ⊚ proj Y (j-i) :=
  CM.ext (f.BQ.part_apply j)

lemma degree₀ (f : X ⟶ᵈ Y) (j) : proj X j ⊚ b f = b f ⊚ proj Y j := by
  simpa using degree f j

lemma seq {f : X ⟶ᵈ Y} (hf : b f = 0) :
    CM.Sequence (b f.π) (b f.ι) :=
  f.coneSeq ((b_zero_iff _).mp hf)

open Classical in
@[no_expose] def edge (f : X ⟶ᵈ Y) : (H Y).Ext (H X) :=
  if h : b f = 0 then (seq h).cls else 0

lemma edge_eq {f : X ⟶ᵈ Y} (hf : b f = 0) : edge f = (seq hf).cls := _root_.dite_eq_left hf
lemma edge_non {f : X ⟶ᵈ Y} (hf : b f ≠ 0) : edge f = 0 := _root_.dite_eq_right hf

lemma edge_degree {f : X ⟶ᵈ Y} (hf : b f = 0) (i) :
    (proj X (i-1)).push (edge f) = (proj Y i).pull (edge f) := by
  rw [edge_eq hf]
  exact (seq hf).square _ _ _ _ (degree f.π i) (degree₀ f.ι i)

section
variable {f : Dia.Hom X Y 0} {g : Dia.Hom A K 0}
  (x : Dia.Hom X A 0) (y : Dia.Hom Y K 0)
  (sq : f.post y = x.post g)

lemma cone_π :
    b (coneMap x y sq) ⊚ b g.π = b f.π ⊚ b x := by
  rw [← b_pre,coneMap_π,b_post]

lemma cone_ι :
    b y ⊚ b g.ι = b f.ι ⊚ b (coneMap x y sq) := by
  rw [← b_post f.ι, ι_coneMap,b_post]

include sq in
lemma edge_nat (hf : b f = 0) (hg : b g = 0) :
    (b x).push (edge g) = (b y).pull (edge f) := by
  rw [edge_eq hf,edge_eq hg]
  exact (seq hg).square _ _ _ _ (cone_π x y sq) (cone_ι x y sq)

end

lemma edge_left {f : X ⟶ᵈ Y} (hf : b f = 0) (g : Y ⟶ᵈ Z) :
    edge (f ≫ᵈ g) = (b g).pull (edge f) := by
  have h : b (f ≫ᵈ g) = 0 := by simp [hf]
  simpa using edge_nat X.id g (by simp) hf h

lemma edge_right (f : X ⟶ᵈ Y) {g : Y ⟶ᵈ Z} (hg : b g = 0) :
    edge (f ≫ᵈ g) = (b f).push (edge g) := by
  have h : b (f ≫ᵈ g) = 0 := by simp [hg]
  simpa using (edge_nat f Z.id (by simp) h hg).symm

@[simp] lemma edge_zero : edge (0 : X ⟶ᵈ Y) = 0 := by
  simpa using edge_left b_zero (f := (0 : X ⟶ᵈ Y)) (0 : Y ⟶ᵈ Y)

lemma edge_neg {f : X ⟶ᵈ Y} (hf : b f = 0) : edge (-f) = -edge f := by
  simpa using edge_left hf (-Y.id)

lemma edge_add {f g : X ⟶ᵈ Y} (hf : b f = 0) (hg : b g = 0) :
    edge (f+g) = edge f + edge g := by
  have h : b (plusLift f g) = 0 := by simp [plusLift,hf,hg]
  have k := edge_left h (Y.plusFst Y + Y.plusSnd Y)
  rw [b_add,CM.add_pull,← edge_left h,← edge_left h] at k
  simpa using k

lemma edge_sub {f g : X ⟶ᵈ Y} (hf : b f = 0) (hg : b g = 0) :
    edge (f-g) = edge f - edge g := by
  rw [sub_eq_add_neg,edge_add hf (by simp [hg]),edge_neg hg,sub_eq_add_neg]

/-- Splitting step in the kernel trick.

If `k` presents the kernel-part of `h` on Betti
and `k;h` has no edge,
we can lift through cohomology of the cone of `h`.
-/
lemma cone_lift {h : A ⟶ᵈ X} {k : K ⟶ᵈ A}
    (bk : b (k ≫ᵈ h) = 0) (ek : edge (k ≫ᵈ h) = 0)
    (ex : Exact (b h) (b k)) (surj : Surjective (b k))
    {P : CR} (p : P ⇒ᶜ H X) (hp : b h ⊚ p = 0) :
    ∃ r, b h.ι ⊚ r = p := by
  rw [edge_eq bk] at ek
  obtain ⟨r,hr⟩ := (seq bk).cls_zero ek
  have sq : (k ≫ᵈ h) ≫ᵈ X.id = k ≫ᵈ h := by simp
  let w := r ⊚ b (coneMap k X.id sq)
  have hw : w ⊚ b h.π = b k := by
    unfold w
    rw [CM.assoc,cone_π,← CM.assoc,hr,CM.id_comp]
  have ex₁ : Exact (b h.π) (b h.ι) := h.lesBQ.right
  have ex₂ : Exact (b h.ι) (b h) := h.lesBQ.left
  have ex₃ : Exact (b h) (b h.π) := h.lesBQ.middle
  refine CM.lift_triad ex₁ ex₂ w (by rwa [hw]) (fun a ha => ?_) p hp
  exact (ex₃ _).mpr ((ex _).mp (by rw [← hw]; exact ha))

/-- If `p` lifts as above and `a;h` is ghost,
its edge pulls back to zero along `p`. -/
lemma pull_zero {h : A ⟶ᵈ X} {P : CR} {p : P ⇒ᶜ H X}
    (lift : ∃ r, b h.ι ⊚ r = p)
    {a : Z ⟶ᵈ A} (ha : b (a ≫ᵈ h) = 0) :
    p.pull (edge (a ≫ᵈ h)) = 0 := by
  obtain ⟨r,rfl⟩ := lift
  have sq : (a ≫ᵈ h) ≫ᵈ X.id = a ≫ᵈ h := by simp
  have e := cone_ι a X.id sq
  rw [b_id,CM.id_comp] at e
  rw [edge_eq ha,e,CM.assoc,← CM.pull_pull,(seq ha).pull_cls_zero,map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Raw
