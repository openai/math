module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HCohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Const
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bottom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism

/-!
# Testing the upper bound

Suppose a triangle

    S → U → D

with U the tensor unit, i : Z → X a closed part. Assume S
is the coreflection supported there and has the codimension-one
purity description.

On an irreducible space with Z nonempty, if A lisse primary
ordinary, then Hom(D ⊙ A, U) vanishes in nonpositive degrees.
This will give the upper bound to build our exact functor.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
open CategoryTheory Limits Box Wlt

variable {p : Nat.Primes} {X Y Z : Land} {A B S : Box X}

/-- Codimension-one purity. -/
structure Spot (v : Z.Inv p) (i : Z ⟶ X) (f : S ⟶ U p X) : Prop
    extends Shadow (Set.range i) f where
  cover : ∃ (Y : Land) (j : Y ⟶ X), Set.range i = (Set.range j)ᶜ
  atZ : StepBy (pull i S) (Tate v (-1)) (-2)
  primary : Primary p S

namespace Spot
variable {i : Z ⟶ X} {f : S ⟶ U p X} {v : Z.Inv p}
  (h : Spot v i f)
include h

theorem on_tensor (A : Box X) : Supported (S ⊙[p] A) (Set.range i) := by
  obtain ⟨_,j,e⟩ := h.cover
  have t := h.loc
  rw [e,supported_compl_range] at t ⊢
  exact isZero_tensor_of_left p t (pull j A)

theorem atZ_tensor (A : Box X) :
    StepBy (pull i (S ⊙[p] A)) (twist v (-1) (pull i A)) (-2) := by
  obtain ⟨u,d,_⟩ := h.atZ
  exact step (d.whiskerRight p (pull i A))

private theorem spread {B : Box Z} (s : Supported A (Set.range i))
    (b : StepBy (pull i A) B (-2)) (c : B.Single 0) :
    A.Single 2 := by
  obtain ⟨u,d,_⟩ := b
  have g := (d.single_iff 2).mpr c
  obtain ⟨_,j,e⟩ := h.cover
  rw [e,supported_compl_range] at s
  have g' := single_iff.mpr ⟨ge_zero_obj s 2, le_zero_obj s 2⟩
  intro x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y,rfl⟩ := hx; exact g' y
  · have : x ∈ Set.range i := by rwa [e]
    obtain ⟨y,rfl⟩ := this; exact g y

theorem single : S.Single 2 :=
  h.spread h.loc h.atZ (rawSingle_Tate v (-1)).derived

variable {k : ℤ} (a : Primary p A) (s : A.Single 0)
include a s

theorem single_tensor : (S ⊙[p] A).Single 2 :=
  h.spread (h.on_tensor A) (h.atZ_tensor A)
    ((single_twist v (-1) (a.pull i)).mpr (s.pull i))

theorem negative {t : S ⊙[p] A ⟶ U p X} (d : Deg k t) (b : k < 0) : t = 0 := by
  obtain ⟨u, rfl⟩ := (h.bij _ (h.on_tensor A)).surjective t
  rw [← d.eq, h.deg.comp_part₀,
    (deg_part k u).zero_of_bounds (h.single_tensor a s).le h.single.ge (by omega),
    zero_comp]

omit s in
theorem detect_spot {t : A ⟶ U p X} (d : Deg k t)
    (g : f ▷[p] A ≫ leftUnitor p A ≫ t = 0) :
    pb i t = 0 := by
  have e : S ◁[p] t ≫ rightUnitor p S = 0 :=
    (h.bij _ (h.on_tensor A)).injective (by
      rw [zero_comp, Category.assoc, ← rightUnitor_natural, ← exchange_left_assoc h.deg,
        ← leftUnitor_U, leftUnitor_natural, g])
  have := isIso_rightUnitor h.primary
  replace e := (cancel_mono _).mp (e.trans zero_comp.symm)
  have z := congrArg (pb i) e
  rw [pb_whiskerLeft, map_zero] at z

  obtain ⟨u,du,_⟩ := h.atZ
  apply twist_injective v (-1) (a.pull i)
  rw [map_zero, ← cancel_epi (u ▷[p] pull i A), comp_zero, exchange du (d.pb i),
    z, zero_comp, Plate.tw_zero]

variable [IrreducibleSpace X.scm] [Nonempty Z.scm]

omit a s h in
private theorem lisse_zero (al : A.Lisse) (bl : B.Lisse)
    {t : A ⟶ B} (z : pb i t = 0) : Hmap t = 0 := by
  obtain ⟨g, r⟩ := X.top_surjective (genericPoint X.scm)
  have j (x) : Nonempty (Jet x g) := Jet.exists (by rw [r]; exact genericPoint_specializes _)
  obtain ⟨w, -⟩ := Z.top_surjective Classical.ofNonempty
  have w0 (x) : Hmap t (i w) x = 0 := by
    change rp i (Hmap t) w x = 0
    rw [← Hmap_pb, z, map_zero]
    rfl
  have g0 (x) : Hmap t g x = 0 := by
    obtain ⟨u⟩ := j (i w)
    obtain ⟨y,rfl⟩ := (al.lives_H u).2 x
    rw [← RawMap.fly, w0, map_zero]
  refine raw.ext' fun x y => ?_
  obtain ⟨u⟩ := j x
  exact (bl.lives_H u).1 (by rw [RawMap.fly, g0, ← map_zero (B.H.fly u)]; rfl)

variable (al : A.Lisse)
include al

theorem detect {t : A ⟶ U p X} (d : Deg k t) (l : k ≤ 0)
    (g : f ▷[p] A ≫ leftUnitor p A ≫ t = 0) :
    t = 0 :=
  d.ext_Hmap deg_zero s.le (rawSingle_U p X).derived.ge (by omega) (by
    rw [map_zero]
    exact lisse_zero al (lives_constant _ _).lisse (h.detect_spot a d g))

/-- Test vanishing. -/
theorem glare {D : Box X} {g : U p X ⟶ D} {e : D ⟶ S}
    (q : Triangle f g e) {t : D ⊙[p] A ⟶ U p X}
    (d : Deg k t) (l : k ≤ 0) : t = 0 := by
  have r := q.whiskerRight p A
  have := isIso_leftUnitor a
  have z : g ▷[p] A ≫ t = 0 := by
    rw [← cancel_epi (inv (leftUnitor p A)), comp_zero]
    apply h.detect a s al ((deg_leftUnitor ..).inv.compL (r.dg.compL d)) l
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, r.middle.zero, zero_comp]
  obtain ⟨u,du,rfl⟩ := r.right.desc_deg r.dh d z
  rw [h.negative a s du (by omega), comp_zero]

end Spot

variable {v : Z.Inv p} {i : Z ⟶ X} {f : S ⟶ U p X} {j : Y ⟶ X}

theorem Spot.bc {X' Y' Z' : Land} {i' : Z' ⟶ X'} {j' : Y' ⟶ X'}
    {x : X' ⟶ X} {y : Y' ⟶ Y} {z : Z' ⟶ Z} (h : Spot v i f)
    (e : Set.range i = (Set.range j)ᶜ)
    {E : Box Y} {g : U p X ⟶ R j E} {r : R j E ⟶ S} (q : Triangle f g r)
    (a : PB z i' i x) (b : PB y j' j x)
    (bc : BC b.w E) :
    Spot (v.pull z) i' (pb x f) := by
  have d : Set.range i' = (Set.range j')ᶜ := Set.ext fun t => by
    rw [Set.mem_compl_iff, a.mem_range, b.mem_range, e]; rfl
  exact {
    deg := h.deg.pb x
    loc := fun t n => h.loc (x t) (mt (a.mem_range t).mpr n)
    cover := ⟨_,j',d⟩
    atZ := (step (deg_reindex a.w.symm S)).thenStep (h.atZ.toPull z)
    primary := h.primary.pull x
    bij := fun T t =>
      have := bc.isIso
      ((q.pb x).les.add_post T).bijective_iff.mpr fun u => by
        rw [d,supported_compl_range] at t
        exact (cancel_mono (bcMap b.w E)).mp ((adj j').symm.injective (t.eq_of_src _ _)) }

theorem spot_of_triangle {T : Land} {a : X ⟶ T} {w : T.Inv p}
    (i_closed : Cl i) (j_open : Op j)
    (e : Set.range i = (Set.range j)ᶜ)
    (eye : DualEye w i a)
    {r} (q : Triangle f (runit j (U p X)) r)
    (pushed : Primary p (R j (U p Y))) :
    Spot (w.pull (i ≫ a)) i f := by
  have hp := q.primary_left (primary_U p X) pushed
  have h := e.symm ▸ shadow_triangle j_open q
  have d := h.purity eye i_closed hp (primary_U p T)
  have := isIso_rightUnitor (primary_Tate w (-1))
  have t := step (u := rightUnitor p (Tate w (-1))) deg_rightUnitor
  exact ⟨h, ⟨_,j,e⟩, d.thenStep (t.toPull (i ≫ a)), hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
