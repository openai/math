module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BasinNominal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.SpinRemoval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Core

/-!
# Fixed-place nominal bands
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open Wide

variable {C : Context} {v : Place ℚ} {X Y Z W : Ribbon}

/-- Strict (no fee) on the band at v. -/
abbrev Clear (f : X.wide C ⟶ Y.wide C) (v : Place ℚ) : Prop :=
  (f.localMap v).Fits 1

namespace Clear

variable {f : X.wide C ⟶ Y.wide C} {g : Y.wide C ⟶ Z.wide C}

lemma comp (h : Clear f v) (k : Clear g v) : Clear (f ≫ g) v :=
  h.trans k

lemma id (C : Context) (X : Ribbon) (v : Place ℚ) :
    Clear (𝟙 (X.wide C)) v :=
  Band.Hom.Fits.id _

abbrev run (z : Zone) (h : Clear f z.v) : X.bandObj C z ⟶ Y.bandObj C z :=
  (f.localMap z.v).app (h.refl z.k) (h.refl z.l)

lemma run_comp (z : Zone) (h : Clear f z.v) (k : Clear g z.v) :
    h.run z ≫ k.run z = (h.comp k).run z :=
  Band.Hom.app_app ..

lemma run_id (C : Context) (X : Ribbon) (z : Zone) :
    (id C X z.v).run z = 𝟙 _ :=
  Band.Hom.app_id_self ..

lemma run_congr (z : Zone) {f' : X.wide C ⟶ Y.wide C}
    (h : Clear f z.v) (k : Clear f' z.v) (e : f = f') :
    h.run z = k.run z := by cases e; rfl

@[reassoc] lemma square (z : Zone)
    {f' : X.wide C ⟶ W.wide C} {g' : W.wide C ⟶ Z.wide C}
    (h : Clear f z.v) (k : Clear g z.v)
    (h' : Clear f' z.v) (k' : Clear g' z.v)
    (e : f ≫ g = f' ≫ g') :
    h.run z ≫ k.run z = h'.run z ≫ k'.run z := by
  rw [run_comp,run_comp]; exact run_congr _ _ _ e

lemma remove {b : Branch} (r : b.Run C X Y) (hv : v ≠ b.place) :
    Clear (remove C X Y b) v := by
  have h := r.toFits.remove r.src r.tgt v
  rw [b.fee_of_ne _ _ hv] at h
  exact h

end Clear

abbrev StrictLink.clear (h : StrictLink C X Y v) :
    Clear (res C X Y) v := h.strict

lemma StrictLink.run (z : Zone) (h : StrictLink C X Y z.v) :
    h.clear.run z = bandRes C X Y z :=
  (h.bandRes_eq z).symm

end BSD.P4.Ribbon

namespace BSD.P5.Rack

open P4 P3.Stars Ribbon

/-- Setup to evaluate a fixed-center rack at the good place band. -/
structure Dock (C : Context) (r : Rack) (p : Nat.Primes)
    {M : Type} (d : M → Paddle C.R.b) : Prop where
  axes : r.axes ⊆ C.model.axes
  short : r.span ≤ Real.log (p.val : ℝ)
  away : ∀ m, (d m).place ≠ .finite p

abbrev pier (C : Context) (x : Wrd Unit) {r : Rack} (a : Test r) : Ribbon :=
  (C.nominal a.val).tag x

abbrev port (p : Nat.Primes) (k l : ℝ) : Zone :=
  ⟨.finite p, k, l⟩

variable {r : Rack} {a b : Test r}

section
variable (C : Context) (x : Wrd Unit)

lemma pier_restrict (h : a ≤ b) : Restrict (pier C x a) (pier C x b) :=
  ⟨(Aster.uniform_le ..).mpr h,a.root.trans b.root.symm,rfl,le_rfl⟩

lemma pier_leaf (a : Test r) {i} : i ∈ (pier C x a).leaves ↔ a.Leaf i :=
  (pier C x a).mem_leaves

lemma pier_shrink (h : a.Shrink b) : Shrink (pier C x a) (pier C x b) :=
  ⟨h.face,h.center,rfl,rfl,rfl,fun _ hi _ => h.wind ((pier_leaf ..).mp hi)⟩

lemma pier_short (a : Test r) : (pier C x a).Short r.span := by
  intro i hi
  obtain ⟨l,u,lt,e⟩ := Test.short ((pier_leaf ..).mp hi)
  exact ⟨l,u,lt,fun _ => e ()⟩

end

namespace Dock

variable {C : Context} {p : Nat.Primes} {M : Type} {d : M → Paddle C.R.b}
variable (g : Dock C r p d) (x : Wrd Unit)
include g

lemma nominal (a : Test r) : (C.nominal a.val).Valid C :=
  C.valid_nominal ⟨a.axes.trans g.axes,a.2.1.1.2⟩

lemma valid (a : Test r) : (pier C x a).Valid C :=
  (g.nominal a).tag x

lemma shortAt (a : Test r) : (pier C x a).ShortAt p :=
  (pier_short C x a).mono g.short

lemma strict (h : a ≤ b) : StrictLink C (pier C x a) (pier C x b) (.finite p) :=
  (pier_restrict C x h).tight (g.valid ..) (g.valid ..) _

lemma clear (h : a ≤ b) : Clear (res C (pier C x a) (pier C x b)) (.finite p) :=
  (g.strict x h).clear

variable (m : M) {j i : ℝ}

lemma run (h : a.Cover b j i (d m).w) :
    ((d m).branch j i).Run C (pier C x b) (pier C x a) :=
  (h.applies x).run (g.valid ..) (g.valid ..)

lemma ride {a' b' : Test r} (h : a.Cover b j i (d m).w) (h' : a'.Cover b' j i (d m).w) :
    ((d m).branch j i).Ride C (pier C x b) (pier C x a) (pier C x b') (pier C x a') :=
  ⟨g.run _ _ h,g.run _ _ h',rfl,rfl⟩

lemma clear_remove (h : a.Cover b j i (d m).w) :
    Clear (remove C (pier C x b) (pier C x a) ((d m).branch j i)) (.finite p) :=
  .remove (g.run x m h) (g.away m).symm

end Dock
end BSD.P5.Rack

end OAI.NumberTheory.BirchSwinnertonDyer
