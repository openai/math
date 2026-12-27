module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Release
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sys.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair

/-!
# Reflection along a faithful functor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory P3.Stars

variable {C D : Type*} [Category* C] [Category* D]

namespace Slice

variable {ι : Type} {p : Aster ι Unit → Prop} {X : Slice p C}

theorem Laws.of_map [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Faithful]
    (h : (X.map F).Laws) : X.Laws where
  arr_refl a := F.map_injective (by rw [F.map_id]; exact h.arr_refl a)
  arr_trans a b := F.map_injective (by rw [F.map_comp]; exact h.arr_trans a b)
  cut_empty a := F.map_injective (by rw [F.map_zero]; exact h.cut_empty a)
  cut_univ a := F.map_injective (by rw [F.map_id]; exact h.cut_univ a)
  cut_inter a b := F.map_injective (by rw [F.map_comp]; exact h.cut_inter a b)
  cut_compl a := F.map_injective (by rw [F.map_sub,F.map_id]; exact h.cut_compl a)
  support a b := F.map_injective (by rw [F.map_zero]; exact h.support a b)
  arr_cut e _ a := F.map_injective (by rw [F.map_comp,F.map_comp]; exact h.arr_cut e a)
  arr_inv a := F.map_injective (by rw [F.map_comp]; exact h.arr_inv a)
  inv_arr a := F.map_injective (by rw [F.map_comp]; exact h.inv_arr a)

end Slice

namespace Rope

variable {P : Config} {X Y : Sys P C}

namespace Sys

theorem Laws.of_map [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Faithful]
    (h : (X.map F).Laws) : X.Laws where
  toLaws := Slice.Laws.of_map F h.toLaws
  section_direct a := F.map_injective (by rw [F.map_comp,F.map_id]; exact h.section_direct a)
  direct_arr a b f g e := F.map_injective (by
    rw [F.map_comp,F.map_comp]; exact h.direct_arr a b f g e)
  direct_cut a _ b := F.map_injective (by rw [F.map_comp,F.map_comp]; exact h.direct_cut a b)
  direct_comm a b f g := F.map_injective (by
    rw [F.map_comp,F.map_comp]; exact h.direct_comm a b f g)
  branch_cut a _ b := F.map_injective (by rw [F.map_comp,F.map_comp]; exact h.branch_cut a b)
  arr_branch a f g gr face center b sh hw := F.map_injective (by
    rw [F.map_comp,F.map_comp,F.map_comp]; exact h.arr_branch a f g gr face center b sh hw)

abbrev Hom.lift (F : C ⥤ D) [F.Faithful] (f : X.map F ⟶ Y.map F)
    (g : ∀ a, X.obj a ⟶ Y.obj a) (h : ∀ a, F.map (g a) = f.app a) :
    X ⟶ Y where
  app := g
  naturality e := F.map_injective (by
    rw [F.map_comp,F.map_comp,h,h,X.map_step,Y.map_step]
    exact f.naturality e)

end Sys

open P3.Paired

variable {R S : ℤ → C} {L : Lines X R}

theorem Lines.Inter.of_map {M : Lines Y S} {f : X ⟶ Y} {g : ∀ n, R n ⟶ S n}
    (F : C ⥤ D) [F.Faithful]
    (h : (L.map F).Inter (M.map F) (f.map F) (fun n => F.map (g n))) :
    L.Inter M f g where
  give n i := F.map_injective (by rw [F.map_comp,F.map_comp]; exact h.give n i)
  take n i := F.map_injective (by rw [F.map_comp,F.map_comp]; exact h.take n i)

variable [Preadditive C] [Preadditive D]

theorem Script.Realizes.of_map {s : Script P} {W : Pair C ℤ} {L : Lines X W.R}
    (F : C ⥤ D) [F.Additive] [F.Faithful] (h : s.Realizes (W.map F) (L.map F)) :
    s.Realizes W L where
  fits := .of_map F h.fits
  blocks := Blocks.get_ext fun t n => F.map_injective (by
    rw [← Blocks.map_get, ← Blocks.map_get, map_blocks]
    exact congrArg (fun b => b.get t n) h.blocks)

theorem Lines.Full.of_map (F : C ⥤ D) [F.Additive] [F.Faithful] (h : (L.map F).Full) :
    L.Full where
  total n := F.map_injective (by simp only [F.map_sum,F.map_comp,F.map_id]; exact h.total n)
  off ne := F.map_injective (by rw [F.map_comp,F.map_zero]; exact h.off ne)
  diag n i := F.map_injective (by rw [F.map_comp,F.map_comp,X.map_residual]; exact h.diag n i)

end Rope

namespace Invariant
open P3.Paired

theorem functor_ext {A : Type*} [Category* A] (F : C ⥤ D) [F.Faithful] {G H : A ⥤ C}
    (obj : ∀ a, G.obj a = H.obj a) (h : G ⋙ F = H ⋙ F) :
    G = H :=
  CategoryTheory.Functor.ext obj (fun _ _ f => F.map_injective (by
    rw [F.map_comp,F.map_comp,eqToHom_map,eqToHom_map]; exact Functor.congr_hom h f))

variable [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Faithful]

theorem pair_ext {X Y : Pair C ℤ} (r : X.R = Y.R) (h : X.map F = Y.map F) :
    X = Y := by
  obtain ⟨r₁,b₁,_⟩ := X
  obtain ⟨r₂,b₂,_⟩ := Y
  obtain rfl : r₁ = r₂ := r
  have hb : b₁.map F = b₂.map F :=
    eq_of_heq (Pair.mk.inj h).2
  obtain rfl : b₁ = b₂ := Blocks.get_ext fun t n => F.map_injective (by
    rw [← Blocks.map_get, ← Blocks.map_get,hb])
  rfl

theorem archive_ext {A : Type*} [Category* A] {G H : A ⥤ Pair C ℤ}
    (r : ∀ a, (G.obj a).R = (H.obj a).R)
    (h : G ⋙ Pair.mapFunctor ℤ F = H ⋙ Pair.mapFunctor ℤ F) :
    G = H :=
  functor_ext _ (fun a => pair_ext F (r a) (Functor.congr_obj h a)) h

theorem splits_of_lift {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (e : Wide.Splitting (F.map f) (F.map g)) (r : Y ⟶ X) (s : Z ⟶ Y)
    (hr : F.map r = e.r) (hs : F.map s = e.s) :
    Wide.Splits f g := by
  refine ⟨⟨r,s,?_,?_,?_,?_⟩⟩ <;> apply F.map_injective
  · rw [F.map_comp,F.map_zero,e.zero]
  · rw [F.map_comp,F.map_id,hr,e.i_r]
  · rw [F.map_comp,F.map_id,hs,e.s_p]
  · rw [F.map_add,F.map_comp,F.map_comp,F.map_id,hr,hs,e.total]

end Invariant
end BSD.P4

/-!
## Bundled reflection

Lifting a recurrence archive through a faithful functor: the actual
data (`Panel`) forget to data already given, so all equations
(`Valid`) lift uniquely. There is no assertion here about split
shrinking or designated splitting; these require lifting witnesses
and are handled separately.
-/

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Rope P3.Paired

variable {P : Config}
variable {A C D : Type*} [Category* A] [Category* C] [Category* D]

structure Panel (P : Config) (A C : Type*) [Category* A] [Category* C] where
  sys : A → Sys P C
  coeff {x y} (f : x ⟶ y) : sys x ⟶ sys y
  lane : A → ℤ → C
  lines (x) : Lines (sys x) (lane x)
  blocks (x) : Blocks (lane x)
  op {x y} (f : x ⟶ y) (n) : lane x n ⟶ lane y n

namespace Panel
variable (p : Panel P A C)

@[instance_reducible]
def map (F : C ⥤ D) : Panel P A D where
  sys x := (p.sys x).map F
  coeff f := (p.coeff f).map F
  lane x n := F.obj (p.lane x n)
  lines x := (p.lines x).map F
  blocks x := (p.blocks x).map F
  op f n := F.map (p.op f n)

variable [Preadditive A] [Preadditive C] [Preadditive D]

structure Valid (s : Script P) : Prop where
  full (x) : (p.lines x).Full
  isDiff (x) : IsDiff (p.blocks x)
  realizes (x) : s.Realizes ⟨_,_,isDiff x⟩ (p.lines x)
  comm {x y} (f : x ⟶ y) : P3.Paired.Inter (p.blocks x) (p.blocks y) (p.op f)
  id (x n) : p.op (𝟙 x) n = 𝟙 _
  comp {x y z} (f : x ⟶ y) (g : y ⟶ z) (n) : p.op (f ≫ g) n = p.op f n ≫ p.op g n
  add {x y} (f g : x ⟶ y) (n) : p.op (f + g) n = p.op f n + p.op g n
  inter {x y} (f : x ⟶ y) :
    (p.lines x).Inter (p.lines y) (p.coeff f) (p.op f)

namespace Valid
variable {p} {s : Script P} (h : p.Valid s)

@[instance_reducible]
def archive : A ⥤ Pair C ℤ where
  obj x := ⟨_,_,h.isDiff x⟩
  map f := ⟨_,h.comm f⟩
  map_id _ := Pair.hom_ext (h.id _)
  map_comp _ _ := Pair.hom_ext (h.comp _ _)

instance : h.archive.Additive where
  map_add := Pair.hom_ext (h.add _ _)

variable (F : C ⥤ D) [F.Additive]

theorem of_map [F.Faithful] (h : (p.map F).Valid s) :
    p.Valid s where
  full x := .of_map F (h.full x)
  isDiff x := (isDiff_map_iff F).mp (h.isDiff x)
  realizes x := .of_map F (h.realizes x)
  comm f := (inter_map_iff F).mp (h.comm f)
  id x n := F.map_injective (by rw [F.map_id]; exact h.id x n)
  comp f g n := F.map_injective (by rw [F.map_comp]; exact h.comp f g n)
  add f g n := F.map_injective (by rw [F.map_add]; exact h.add f g n)
  inter f := .of_map F (h.inter f)

theorem archive_map {q : Panel P A D} (k : q.Valid s) (e : p.map F = q) :
    h.archive ⋙ Pair.mapFunctor ℤ F = k.archive := by
  subst q; rfl

end Valid
end Panel
end BSD.P4.Invariant

end OAI.NumberTheory.BirchSwinnertonDyer
