module

public import OAI.NumberTheory.Langlands.AG.KoszE
public import OAI.NumberTheory.Langlands.AG.GD.Stable

/-! # Clopen masks -/

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.WK
open CategoryTheory Space Mesh PrimeSpectrum

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {U : Set X.Pt}

structure Mask (G : GD X) (U : Set X.Pt) where
  val {A} : X A → A
  idem {A} (x : X A) : IsIdempotentElem (val x)
  op {A} (x : X A) : point x ⁻¹' U = basicOpen (val x)
  map {A B} {φ : A ⟶ B} {x y} (a : G.Step φ x y) : φ (val x) = val y

namespace Mask

lemma exists_mask (h : G.Stable U) (c : IsClopen U) : Nonempty (Mask G U) := by
  choose e i o using fun {A} (x : X A) =>
    exists_idempotent_basicOpen_eq_of_isClopen (c.preimage (continuous_point x))
  refine ⟨⟨e,i,o,?_⟩⟩
  intro A B φ x y a
  apply basicOpen_injOn_isIdempotentElem ((i x).map φ.hom) (i y)
  refine SetLike.ext' (Set.ext fun p => ?_)
  change primeMap φ p ∈ (basicOpen (e x) : Set (PrimeSpectrum A)) ↔ _
  have z := h (point a.val p)
  simp [a.edge.src,a.edge.tgt,point_map] at z
  rwa [← o, ← o]


variable (F : Mask G U) {A : CommAlgCat.{0} k}

def m (x : X A) : Submodule A A where
  carrier := {a | a * F.val x = a}
  add_mem' a b := by simpa only [Set.mem_ofPred_eq,add_mul] using congrArg₂ (·+·) a b
  zero_mem' := zero_mul _
  smul_mem' r y a := by simpa only [Set.mem_ofPred_eq,smul_eq_mul,_root_.mul_assoc] using congrArg (r * ·) a

def gen (x : X A) : F.m x := ⟨_,F.idem x⟩

lemma mul_gen {x} (v : F.m (A:=A) x) : v.val • F.gen x = v := Subtype.ext v.property

def md : MD G.steps.mesh where
  obj x := ModuleCat.of _ (F.m x)
  map {A B φ x y} a := {
    toFun := fun v => ⟨φ v.val,by
      change _ * _ = _
      have t : v.val * _ = _ := v.property
      rw [← F.map a,← map_mul,t]⟩
    map_add' := fun _ _ => Subtype.ext (map_add φ.hom _ _)
    map_smul' := fun _ _ => Subtype.ext (map_mul φ.hom _ _)
  }
  comp _ _ _ := rfl



lemma bun : F.md.Bun where
  fp _ x := FiniteProjective.retract ⟨by infer_instance, by infer_instance⟩
    (F.m x).subtype (LinearMap.id.smulRight (F.gen x)) (LinearMap.ext F.mul_gen)
  cart := by
    intro A B φ x y a P _ _ g
    change ∃! k : F.m y →ₗ[B] P, ∀ v, k (F.md.map a v) = g v
    let k := (F.m y).subtype.smulRight (g (F.gen x))
    have t v : k (F.md.map a v) = g v :=
      (g.map_smulₛₗ _ _).symm.trans (congrArg g (F.mul_gen v))
    refine ⟨k,t,fun l h => LinearMap.ext fun w => ?_⟩
    have z : F.gen y = F.md.map a (F.gen x) := Subtype.ext (F.map a).symm
    erw [← F.mul_gen w,map_smul,map_smul,z,t,h]

def wp := WPerf.moduleObj F.bun



lemma supp : F.wp.Supp U := by
  intro A h x p hx
  let := h.toField
  have z : F.val x = 0 := by
    apply basicOpen_injOn_isIdempotentElem (F.idem x) IsIdempotentElem.zero
    refine SetLike.ext' ?_
    rw [← F.op,basicOpen_zero]
    exact Set.eq_empty_iff_forall_notMem.mpr fun q => Subsingleton.elim p q ▸ hx
  refine BComplex.rel_ext fun v => ?_
  change (v : F.m x) = 0
  apply Subtype.ext
  exact v.property.symm.trans (by rw [z,mul_zero];rfl)

lemma iso_pull {Y : Space k} {H : GD Y} {f : Y ⟶ X} (a : GD.Map H G f)
    (h : ∀ p, ptMap f p ∈ U) :
    (F.wp.pullF a.steps).Iso (WPerf.unit _ _) := by
  let d := (ELine.one H).sheaf.md
  rw [WPerf.iso_iff_cd]
  let c : MD H.steps.mesh :=
    { obj := fun x => F.md.obj (f.app x)
      map := fun t => F.md.map (t.push a)
      comp := fun _ _ _ => rfl }
  let u : c ⟶ d := ⟨fun _ => (F.m _).subtype,fun _ _ => rfl⟩
  change ∃ v : c.single 0 ⟶ d.single 0, _
  refine ⟨u.single 0,MD.Bij.single ?_ _⟩
  intro A x
  have z : F.val (f.app x) = 1 := by
    apply basicOpen_injOn_isIdempotentElem (F.idem _) IsIdempotentElem.one
    refine SetLike.ext' ?_
    rw [← F.op,basicOpen_one]
    exact Set.eq_univ_of_forall fun p => h (point x p)
  exact ⟨Subtype.val_injective,fun y => ⟨⟨y,by change _ * _ = _; erw [z, _root_.mul_one]⟩,rfl⟩⟩

end Mask

/-- The unit carried by a clopen part. -/
public lemma exists_mask (h : G.Stable U) (c : IsClopen U) :
    ∃ x : WK U G.steps,
      ∀ {Y : Space k} {H : GD Y} {f : Y ⟶ X} (a : GD.Map H G f),
        (∀ p, ptMap f p ∈ U) → pullG a (Set.subset_univ _) x = 1 := by
  obtain ⟨F⟩ := Mask.exists_mask h c
  exact ⟨of _ F.supp,fun a e => (pullG_of ..).trans (of_iso (F.iso_pull a e) _ _)⟩

end OAI.NumberTheory.Langlands.AG.WK
