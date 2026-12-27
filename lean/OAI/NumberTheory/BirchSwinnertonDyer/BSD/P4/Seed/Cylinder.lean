module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.OnePrime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Pan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Alto
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sheet
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# One raw error equation for a projective seed

This is the spindle argument in an application-ready form. We use
a wire W, an error test, and readers r to the arch band, s back.
Check at exponent n only.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Category Preadditive Limits P2 P3 Log BSD.Bound SharedCat

section

variable {C : Type*} [Category* C] [Abelian C] {X Y A : C}

lemma sync {B : C} {u : A ⟶ X} {v : B ⟶ X}
    (e : imageSubobject u = imageSubobject v) {g : X ⟶ Y}
    (h : u ≫ g = 0) : v ≫ g = 0 := by
  rwa [← Subobject.image_le_kernel_iff, ← e, Subobject.image_le_kernel_iff]

lemma sync_sub {B : C} {u : A ⟶ X} {v : B ⟶ X}
    (e : imageSubobject u = imageSubobject v) {f : X ⟶ X}
    (h : u ≫ f = u) : v ≫ f = v := by
  have a : u ≫ (f - 𝟙 X) = 0 := by rw [comp_sub,h,comp_id,sub_self]
  simpa only [comp_sub,comp_id,sub_eq_zero] using sync e a


lemma proj_zero {V : Subobject X} {f : A ⟶ X}
    (e : imageSubobject f = V) : f ≫ V.proj = 0 := by
  rw [← Subobject.image_le_kernel_iff, e, Subobject.kernel_proj]

lemma Projects.push {V : Subobject X} {f : X ⟶ X} (h : Projects V f)
    {q : X ⟶ Y} [Epi q] {g : Y ⟶ Y}
    (sq : f ≫ q = q ≫ g) : Projects (V.push q) g := by
  have e : imageSubobject (f ≫ q) = V.push q := by rw [Subobject.image_comp,h.image]
  constructor
  · rw [← cancel_epi q, ← assoc, ← sq, proj_zero e, comp_zero]
  · apply sync_sub (e.trans (Subobject.image_arrow _).symm)
    rw [assoc, ← sq, ← assoc, h.idem]

end

variable {R : Realization}
open Spindle Adic

abbrev down (p) {m n} (h : m ≤ n) (X) :
    (R.eye p n).obj X ⟶ (R.eye p m).obj X :=
  (R.eval.map (CoeffMod.cast (pow_dvd_pow p.val h))).app X

@[reassoc] lemma down_map (p) {m n} (h : m ≤ n)
    {X Y : Raw R.A} (f : X ⟶ Y) :
    down p h X ≫ (R.eye p m).map f = (R.eye p n).map f ≫ down p h Y :=
  ((R.eval.map _).naturality f).symm


variable [R.World] {β B : ℝ} (u : Request β B)
    (P : Primary) (p : Nat.Primes) {n : ℕ}

lemma sheetDown (pos : 0 ≤ β) {m} (h : m ≤ n) :
    (u.V R P p n).push (down p h _) = u.V R P p m :=
  R.sheet_red _ _ _ _ u.pos (u.le_mass pos) h

lemma project_down (pos : 0 ≤ β) {m} (h : m ≤ n)
    {z : u.arch R P.obj.ι ⟶ u.arch R P.obj.ι}
    (hz : Projects (u.V R P p n) ((R.eye p n).map z)) :
    Projects (u.V R P p m) ((R.eye p m).map z) := by
  have : Epi (down p h (u.arch R P.obj.ι)) := (eyeRed R p h _).epi
  rw [← sheetDown u P p pos h]
  exact hz.push (down_map p h z).symm


/-- Checking the spindle setup with one raw test. -/
lemma cylinder
    {W Y : Raw R.A} (test : W ⟶ Y)
    (t : W ⟶ W) (r : W ⟶ u.arch R P.obj.ι) (s : u.arch R P.obj.ι ⟶ W)
    {A : R.sat.RAb} (i : A ⟶ (R.eye p n).obj W)
    (ki : Voice.KernelOf i ((R.eye p n).map test))
    (vi : imageSubobject (i ≫ (R.eye p n).map r) = u.V R P p n)
    (fix : i ≫ (R.eye p n).map t = i)
    (hit : (R.eye p n).map (t ≫ test) = 0)
    (short : Van p.val ((R.eye p n).map t ≫ (𝟙 _ - (R.eye p n).map (r ≫ s)))) :
    Projects (u.V R P p n) ((R.eye p n).map (roll n t r s)) := by
  rw [map_roll]
  suffices Setup p.val n ((R.eye p n).map t) ((R.eye p n).map r) ((R.eye p n).map s) i from
    ⟨this.roll_lands _ (proj_zero vi),
      sync_sub (vi.trans (Subobject.image_arrow _).symm) this.roll_fixes⟩
  rw [Functor.map_comp] at hit short
  obtain ⟨f,e⟩ := ki.right _ hit
  exact ⟨eyeKill ..,fix,⟨f,e.symm⟩,short⟩


def repair {m : BSD.Shape} (z : u.arch R m ⟶ u.arch R m) :=
  z + ((u.head R m - z ≫ u.head R m) ≫ u.inHead R m)

lemma repair_eq {m : BSD.Shape} (z : u.arch R m ⟶ u.arch R m)
    (pre : (R.eye p n).map (z ≫ u.head R m) = (R.eye p n).map (u.head R m)) :
    (R.eye p n).map (repair u z) = (R.eye p n).map z := by
  rw [repair,Functor.map_add,Functor.map_comp,Functor.map_sub,pre,sub_self,zero_comp,add_zero]

abbrev Batch (β B : ℝ) := Request β B × ℕ

namespace Batch

abbrev level (i : Batch β B) := max i.2 1

abbrev size : Batch β B → ℝ := rampFn Request.key
abbrev bd : Budget (Batch β B) := .basic size
abbrev pool (i : Batch β B) : Set ℝ := {i.1.x,i.1.y}

lemma poly : Poly size (fun i : Batch β B => (level i : ℝ)) := by
  unfold level
  push_cast
  exact Poly.max NP.idx (.const ..)

lemma small : Poly size (fun i : Batch β B => i.1.key) :=
  (Poly.refl _).of_le' (fun i => by unfold size rampFn ramp; linarith [Nat.cast_nonneg (α := ℝ) i.2])

abbrev Safe {X Y : Batch β B → Raw R.A} := @Tight _ R bd pool X Y

omit [R.World] in
lemma safe {X Y : Request β B → Raw R.A} {f : ∀ i, X i ⟶ Y i}
    (h : Request.Nice R f) : Safe (fun i => f i.1) :=
  (h.pull Prod.fst).basic small


abbrev recv (i : Batch β B) := i.1.arch R P.obj.ι

lemma finish (pos : 0 ≤ β)
    {W : Batch β B → Raw R.A}
    (t : ∀ i, W i ⟶ W i)
    (r : ∀ i, W i ⟶ recv (R := R) P i)
    (s : ∀ i, recv (R := R) P i ⟶ W i)
    (ht : Safe t) (hr : Safe r) (hs : Safe s)
    (tail : ∀ i : Batch β B, i.1.tail R _ ≫ s i = 0)
    (align : ∀ i, t i ≫ r i ≫ i.1.head R _ = r i ≫ i.1.head R _)
    (echo : ∀ i, (R.eye p (level i)).map (s i ≫ r i ≫ i.1.head R _) =
      (R.eye p (level i)).map (i.1.head R _))
    (proj : ∀ i : Batch β B, Projects (i.1.V R P p (level i))
      ((R.eye p (level i)).map (roll (level i) (t i) (r i) (s i)))) :
    Nonempty (Patch R P p β B) := by
  let z (i) := roll (level i) (t i) (r i) (s i)
  refine ⟨⟨fun u n => repair u (z (u,n)), ?_, ?_, ?_, ?_⟩⟩
  · have hi : Safe (fun i => 𝟙 (recv (R := R) (β := β) (B := B) P i)) :=
      safe (Request.nice_id ..)
    have hz : Safe z :=
      hi.sub (Tight.pow hi poly (hi.sub (hs.comp (ht.comp hr))))
    have head := safe (Request.nice_head (β := β) (B := B) R P.obj.ι)
    exact hz.add ((head.sub (hz.comp head)).comp (safe (Request.nice_inHead ..)))
  · intro u n
    rw [repair,add_comp,assoc,u.in_head R _ pos,comp_id,add_sub_cancel]
  · intro u n
    have a : u.tail R _ ≫ z (u,n) = 0 := Spindle.tail _ _ _ _ (tail (u,n))
    rw [repair,comp_add,a,← assoc,comp_sub,← assoc,a,u.tail_head R _ pos,
      zero_comp,sub_self,zero_comp,add_zero]
  · intro u n m le
    let i := (u,n)
    apply project_down u P p pos (n := level i) (le.trans (le_max_left ..))
    rw [repair_eq]
    · exact proj i
    · unfold z
      rw [Functor.map_comp,map_roll]
      apply Spindle.prefix_eq _ _ _ _ (le_max_right n 1)
      · rw [← Functor.map_comp,← Functor.map_comp,align]
      · rw [← Functor.map_comp,← Functor.map_comp]
        exact echo i

end Batch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
