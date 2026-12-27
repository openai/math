module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Focus

/-!
# Making pond maps by focusing

Locality for slices on short tests, provided target has no
wall torsion. Consequently to give e.g. an iso of epic ponds
when source has no wall torsion it suffices to give it on test
objects and check arrivals and removals; sector compatibilities
**follow**.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P3.Stars CategoryTheory Time

variable {ι : Type} {p : Aster ι Unit → Prop}
variable {B : Base ι Unit} {ℓ : ℝ} {C : Type*} [Category* C] [Preadditive C]

namespace Slice

lemma Test.times_sub (a : Test p) : a.times ⊆ a.val.times :=
  fun _ ht i hi => ⟨(), ht i hi⟩

namespace Laws

lemma tight {X : Slice p C} (l : X.Laws) (a : Test p) : (l.proj a).Tight :=
  SectorProj.tight_star (fun _ hs hd => l.support hs (hd.mono_right a.times_sub))
    (fun _ _ => Set.finite_range _)

variable {X Y : Slice (B.Short ℓ) C} (lx : X.Laws) (ly : Y.Laws)

/-- Equality of arrows into a test is detected by shrinking
into small balls about a detecting set of points (e.g. away
from given walls). -/
lemma shrink_ext {a : Test (B.Short ℓ)} {Z : C} {u : Set (ι → ℝ)}
    (detect : (ly.proj a).Detects Z u)
    {f g : Z ⟶ Y.obj a}
    (eq : ∀ x ∈ u, ∃ ε > 0, ∀ b (k : a.Shrink b), b.times ⊆ ball a.face x ε →
      f ≫ Y.arr k.le = g ≫ Y.arr k.le) :
    f = g := by
  refine sub_eq_zero.mp (detect _ (fun x hx => ?_))
  obtain ⟨ε,pos,h⟩ := eq x hx
  let b : Test (B.Short ℓ) := ⟨_, a.property.focus a.face x ε⟩
  have k : a.Clip b (ball a.face x (ε/4)) :=
    ⟨⟨⟨le_rfl, rfl, fun i _ => a.val.wind_focus_le _ x ε i ()⟩, rfl⟩, .ball,
      fun _ ht _ hi => a.val.wind_focus_eq _ x ht hi.1 ()⟩
  have w : b.times ⊆ ball a.face x ε :=
    b.times_sub.trans (a.val.times_focus x Finset.Subset.rfl pos)
  refine ⟨ε/4,by positivity,?_⟩
  change _ ≫ Y.cut a (ball _ _ _) = 0
  rw [← ly.arr_inv k,← Category.assoc,Preadditive.sub_comp,h b k.toShrink w,
    sub_self,Limits.zero_comp]

include lx in
lemma cut_natural {a : Test (B.Short ℓ)} (free : (ly.proj a).Free)
    (f : X.obj a ⟶ Y.obj a)
    (h : ∀ b (k : a.Shrink b), ∃ g, f ≫ Y.arr k.le = X.arr k.le ≫ g)
    {s} (hs : IsSector a.face s) :
    X.cut a s ≫ f = f ≫ Y.cut a s := by
  apply ly.shrink_ext ((ly.tight a).decided (@free _) (le_refl _) hs)
  rintro x ⟨ε,pos,p⟩
  refine ⟨ε,pos,fun b k w => ?_⟩
  obtain ⟨g,e⟩ := h b k
  rw [Category.assoc,Category.assoc,ly.cut_arr _ hs,e,
    ← Category.assoc f, e,Category.assoc,lx.cut_arr_assoc _ hs]
  have hb := hs.mono k.sub
  by_cases hx : x ∈ s
  · have sub : b.times ⊆ s := fun _ ht => (p _ (w ht)).mpr hx
    rw [lx.cut_eq_id hb sub, ly.cut_eq_id hb sub,Category.id_comp,Category.comp_id]
  · have disj : Disjoint s b.times := Set.disjoint_left.mpr
      fun _ hs ht => hx ((p _ (w ht)).mp hs)
    simp only [lx.support hb disj, ly.support hb disj,Limits.zero_comp,Limits.comp_zero]

end Laws
end Slice

namespace Pond
open Slice

variable [DecidableEq ι] {M : Type} {W : M → Window}
  {X Y : Pond (B.Short ℓ) W C}

/-- Data to give, besides the actual maps. -/
structure Keeps (f : ∀ a, X.obj a ⟶ Y.obj a) : Prop where
  arr {a b : Test (B.Short ℓ)} (h : a ≤ b) :
    X.arr h ≫ f b = f a ≫ Y.arr h
  remove (m : M) {a b : Test (B.Short ℓ)} {j r} (h : a.Cover b j r (W m)) :
    X.remove m h ≫ f a = f b ≫ Y.remove m h

lemma step_square (lx : X.Laws) (ly : Y.Laws)
    (epi : X.Epic) (free : ∀ a, (ly.toLaws.proj a).Free)
    (f : ∀ a, X.obj a ⟶ Y.obj a) (k : Keeps (X := X) (Y := Y) f)
    {a b} (e : Step (B.Short ℓ) W a b) :
    X.step e ≫ f b = f a ≫ Y.step e := by
  have cut (a : Test (B.Short ℓ)) {s} (h : IsSector a.face s) :
      X.cut a s ≫ f a = f a ≫ Y.cut a s :=
    lx.toLaws.cut_natural ly.toLaws (free a) (f a) (fun _ _ => ⟨_, (k.arr _).symm⟩) h
  cases e with
  | arr h => exact k.arr h
  | remove m _ _ h => exact k.remove m h
  | cut _ h => exact cut _ h
  | inv _ h => exact lx.toLaws.inv_square epi ly.toLaws h (k.arr _) (cut _ h.sector)

lemma inv_steps (lx : X.Laws) (ly : Y.Laws)
    (epi : X.Epic) (free : ∀ a, (lx.toLaws.proj a).Free)
    (f : ∀ a, X.obj a ≅ Y.obj a) (k : X.Keeps (Y := Y) (fun a => (f a).hom))
    {a b} (e : Step (B.Short ℓ) W a b) :
    Y.step e ≫ (f b).inv = (f a).inv ≫ X.step e := by
  refine step_square ly lx ?_ free (fun i => (f i).inv) ?_ e
  · intro a b h
    have := epi h
    rw [← epi_comp_iff_of_epi (f a).hom, ← k.arr]
    infer_instance
  · exact
      { arr h := (CommSq.vert_inv ⟨k.arr h⟩).w
        remove m _ _ _ _ h := (CommSq.vert_inv ⟨k.remove m h⟩).w }

def focusedIso (lx : X.Laws) (ly : Y.Laws)
    (epi : X.Epic) (free : ∀ a, (lx.toLaws.proj a).Free)
    (f : ∀ a, X.obj a ≅ Y.obj a) (k : X.Keeps (Y := Y) (fun a => (f a).hom)) :
    X ≅ Y where
  hom := ⟨fun a => (f a).hom, fun {a b} e =>
    (CommSq.vert_inv (g := (f a).symm) (h := (f b).symm)
      ⟨inv_steps lx ly epi free f k e⟩).w⟩
  inv := ⟨fun a => (f a).inv, inv_steps lx ly epi free f k⟩
  hom_inv_id := hom_ext (fun a => (f a).hom_inv_id)
  inv_hom_id := hom_ext (fun a => (f a).inv_hom_id)

end Pond
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
