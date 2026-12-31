module

public import OAI.NumberTheory.Langlands.AG.KD
public import OAI.NumberTheory.Langlands.AG.GD.Token
public import OAI.NumberTheory.Langlands.AG.WPerfBundle

/-!
# Complex diagrams of a mesh, and weak perfect complexes
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Fluid.Cover Mesh BComplex

namespace Net
open K

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {A B C : CommAlgCat.{0} k}

abbrev full (G : GD X) : Mark G.token where
  obj A := X A
  app x := x

abbrev mesh (m : Mark G.token) : Mesh k where
  pt := m.obj
  arr φ x y := G.Step φ (m.app x) (m.app y)
  comp := GD.Step.trans

variable (m : Mark G.token) {P Q R : CD (mesh m)}

def kd (P : CD (mesh m)) : KD m.shape where
  obj {_ x} _ := P.obj x
  arr f _ _ := hit f.1 (P.map f.2)
  base _ _ _ := rfl
  comp f g _ _ _ :=
    ((hit_comp ..).trans ((hit_eq _).mpr (P.comp f.2 g.2))).symm

lemma kd_surjective (D : KD m.shape) : ∃ P, kd m P = D := by
  let P : CD (mesh m) := {
    obj x := D.val x
    map a := raw _ (D.base_map ⟨_, a⟩)
    comp := by
      intro A B C φ ψ x y z a b
      apply (hit_eq (φ ≫ ψ)).mp
      erw [← hit_comp φ ψ, hit_raw, hit_raw, hit_raw, ← D.map_comp]
      rfl }
  refine ⟨P, ?_⟩
  change Diagram.mk D.obj _ _ _ = Diagram.mk D.obj D.arr D.base D.comp
  congr 1
  funext A B x y a h i
  exact hit_raw _ (D.base_map a)

lemma kd_strong : (kd m P).Strong ↔ P.Cart :=
  ⟨fun h _ _ _ _ _ f => (hit_cart ..).mp (h ⟨_, f⟩ trivial trivial),
   fun h _ _ _ _ f _ _ => (hit_cart ..).mpr (h f.2)⟩

lemma kd_good : (kd m P).Good (pool k) ↔ P.Perf :=
  ⟨fun h _ x => ok_iff.mp (h (x := x) trivial), fun h _ x _ => ok_iff.mpr (h x)⟩

lemma kd_whole : Whole (kd m P) ↔ P.Perf ∧ P.Cart := by
  rw [← kd_strong, ← kd_good]
  exact ⟨fun h => ⟨h.good, h.strong⟩, fun h => whole h.1 h.2⟩

def kh (f : P ⟶ Q) : (kd m P).Nat (kd m Q) where
  app {_ x} _ := vhit (f.app x)
  base _ := rfl
  nat a _ _ := ((hit_square a.1).mpr (f.nat a.2)).symm

lemma kh_iso (f : P ⟶ Q) : (kh m f).Iso ↔ CD.Eqv f :=
  ⟨fun h _ x => (vhit_cart _).mp (h.cart x), fun h _ x _ => (vhit_cart _).mpr (h x)⟩

lemma kh_eq {f g : P ⟶ Q} :
    kh m f = kh m g ↔ ∀ ⦃A⦄ (x : (mesh m).pt A), f.app x ≈ₕ g.app x :=
  ⟨fun h _ x => vhit_eq.mp (congrArg (fun a => a.eval x) h),
    fun h => Diagram.Nat.ext (fun _ x _ => vhit_eq.mpr (h x))⟩

lemma kh_surjective (a : (kd m P).Nat (kd m Q)) : ∃ f, kh m f = a := by
  choose b e using fun {A} (x : m.obj A) => exists_vhit (a.eval x) (a.base_eval x)
  refine ⟨⟨b, ?_⟩, Diagram.Nat.ext (fun _ x _ => (e x).symm)⟩
  intro A B φ x y v
  apply (hit_square φ).mp
  erw [← e, ← e]
  exact (a.naturality ⟨φ, v⟩).symm

lemma kd_like :
    Like (kd m P) (kd m Q) ↔ ∃ f : P ⟶ Q, CD.Eqv f := by
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨f, rfl⟩ := kh_surjective m a
    exact ⟨_, (kh_iso ..).mp h⟩
  · rintro ⟨f, h⟩
    exact ⟨_, (kh_iso ..).mpr h⟩

def khUp (f : R ⟶ P.shift) : (kd m R).Nat (up (kd m P)) where
  app {_ x} _ := vhit (f.app x)
  base _ := rfl
  nat a _ _ := by
    change _ = _ ≫ₐ sh (hit _ (P.map a.2))
    rw [sh_hit]
    exact ((hit_square a.1).mpr (f.nat a.2)).symm

lemma khUp_surjective (a : (kd m R).Nat (up (kd m P))) : ∃ f, khUp m f = a := by
  choose b e using fun {A} (x : m.obj A) => exists_vhit (a.eval x) (a.base_eval x)
  refine ⟨⟨b, ?_⟩, Diagram.Nat.ext (fun _ x _ => (e x).symm)⟩
  intro A B φ x y v
  apply (hit_square φ).mp
  erw [← e, ← e, ← sh_hit φ (P.map v)]
  exact (a.naturality ⟨φ, v⟩).symm

lemma kd_round (p : P.Perf) (q : Q.Perf) :
    Round (kd m P) (kd m Q) (kd m R) ↔ CD.Triangle P Q R := by
  constructor
  · rintro ⟨a, b, c, t⟩
    obtain ⟨f, rfl⟩ := kh_surjective m a
    obtain ⟨g, rfl⟩ := kh_surjective m b
    obtain ⟨h, rfl⟩ := khUp_surjective m c
    exact ⟨f, g, h, fun _ x => Tri.witness (t x) rfl rfl rfl⟩
  · rintro ⟨f, g, h, t⟩
    exact ⟨kh m f, kh m g, khUp m h, fun x => tri_hit (p x) (q x) (t x)⟩

end Net

open Net Net.K

namespace WPerf
variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {P Q R : WPerf X G.steps}

abbrev kd (P : WPerf X G.steps) : KD G.token :=
  Net.kd (Net.full G) P.cd

lemma whole (P : WPerf X G.steps) : Whole P.kd :=
  (kd_whole _).mpr ⟨P.perf_cd, P.cart_cd⟩

lemma realize {D : KD G.token} (h : Whole D) : ∃ P : WPerf X G.steps, P.kd = D := by
  obtain ⟨P, rfl⟩ := kd_surjective (Net.full G) D
  have t := (kd_whole _).mp h
  exact ⟨P.wp t.1 t.2, rfl⟩

lemma like_iff : Like P.kd Q.kd ↔ P.Iso Q :=
  (kd_like _).trans iso_iff_cd.symm

lemma round_iff : Round P.kd Q.kd R.kd ↔ P.Triangle Q R :=
  (kd_round _ P.perf_cd Q.perf_cd).trans triangle_iff_cd.symm

end WPerf
end OAI.NumberTheory.Langlands.AG
