module

public import OAI.NumberTheory.Langlands.AG.Stack
import OAI.NumberTheory.Langlands.AG.WBridge

/-!
# Invariance under full fpqc cover restriction
-/


open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Fluid.Cover BComplex Space

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {X Y Z : Space k} {G : GD X} {H : GD Y}

namespace Net.Stack
open K

variable (G : GD X) (f : Y ⟶ X)

abbrev mark : Mark G.token where
  obj A := Y A
  app := f.app

lemma density (h : FpqcSurj f) : (mark G f).Dense (fun _ => True) := by
  apply Mark.dense_reachable
  · intro A B x φ
    exact ⟨_, G.jump φ (f.naturality _ _).symm, rfl⟩
  · intro A x
    refine (h x).mono ?_
    rintro B φ ⟨y, e⟩
    exact ⟨y, G.jump φ e.symm, rfl⟩

variable {G f} {x : Y A} {y : Y B} {z : Y C}

def build (a : (mark G f).shape.hom x y) : (G.restrict f).token.hom x y :=
  ⟨a.1, ⟨⟨Y.map a.1 x, y, a.2.val, by rw [f.naturality]; exact a.2.edge⟩, rfl, rfl⟩⟩

def forget (a : (G.restrict f).token.hom x y) : (mark G f).shape.hom x y :=
  (G.restrictMap f).token.map a

lemma build_forget (a : (G.restrict f).token.hom x y) : build (forget a) = a :=
  GD.token_ext rfl (GD.Restrict.Arrow.ext a.2.edge.src.symm a.2.edge.tgt.symm rfl)

lemma build_comp (a : (mark G f).shape.hom x y) (b : (mark G f).shape.hom y z) :
    build (a ≫ₐ b) = build a ≫ₐ build b :=
  GD.token_ext rfl (GD.Restrict.Arrow.ext (Y.map_comp ..) rfl rfl)

abbrev erase (D : KD (G.restrict f).token) : KD (mark G f).shape where
  obj {_ x} _ := D.val x
  arr a _ _ := D.map (build a)
  base _ _ _ := D.base_map _
  comp _ _ _ _ _ := by erw [build_comp, D.map_comp]

variable {D E L : KD (G.restrict f).token}

def eraseNat (a : D.Nat E) : (erase D).Nat (erase E) where
  app {_ x} _ := a.eval x
  base _ := a.base_eval _
  nat f _ _ := a.naturality (build f)

def restoreNat (a : (erase D).Nat (erase E)) : D.Nat E where
  app {_ x} _ := a.eval x
  base _ := a.base_eval _
  nat f _ _ := by
    have h := a.naturality (forget f)
    change D.map (build (forget f)) ≫ₐ _ = _ ≫ₐ E.map (build (forget f)) at h
    erw [build_forget] at h
    exact h

lemma eraseLike : Like (erase D) (erase E) ↔ Like D E :=
  ⟨fun ⟨a, h⟩ => ⟨restoreNat a, fun _ x _ => h.cart x⟩,
   fun ⟨a, h⟩ => ⟨eraseNat a, fun _ x _ => h.cart x⟩⟩

lemma eraseRound : Round D E L → Round (erase D) (erase E) (erase L) :=
  fun ⟨a, b, c, h⟩ => ⟨eraseNat a, eraseNat b, eraseNat c, fun x => h x⟩

lemma eraseWhole (d : Whole D) : Whole (erase D) :=
  ⟨fun x => d.perf x, fun f => d.cart (build f)⟩

variable {P Q R : WPerf X G.steps} {s : Set X.Pt}

abbrev res (f : Y ⟶ X) (P : WPerf X G.steps) := P.pullF (G.restrictMap f).steps

lemma reflect_iso (hf : FpqcSurj f) (h : (res f P).Iso (res f Q)) : P.Iso Q :=
  WPerf.like_iff.mp (dense_like (density G f hf) P.whole Q.whole
    (eraseLike.mpr (WPerf.like_iff.mpr h)))

lemma reflect_triangle (hf : FpqcSurj f)
    (h : (res f P).Triangle (res f Q) (res f R)) : P.Triangle Q R :=
  WPerf.round_iff.mp (dense_round (density G f hf) P.whole Q.whole R.whole
    (eraseRound (WPerf.round_iff.mpr h)))

lemma extend (hf : FpqcSurj f) (M : WPerf Y (G.restrict f).steps) :
    ∃ P : WPerf X G.steps, (res f P).Iso M := by
  obtain ⟨D, d, l⟩ := dense_extend (density G f hf) (eraseWhole M.whole)
  obtain ⟨P, rfl⟩ := WPerf.realize d
  exact ⟨P, WPerf.like_iff.mp (eraseLike.mp l)⟩

lemma support (hf : FpqcSurj f) (h : (res f P).Supp (ptMap f ⁻¹' s)) :
    P.Supp s := WPerf.supp_fpqc hf (fun _ k x p n => h k x p n)

open WPerf WK

lemma bijective (G : GD X) (hf : FpqcSurj f) (s : Set X.Pt) :
    Function.Bijective (pullG (G.restrictMap f) (t := s) Set.Subset.rfl) := by
  let L := pullG (G.restrictMap f) (t := s) Set.Subset.rfl
  let t := ptMap f ⁻¹' s
  choose i iso using extend (G := G) hf
  let val (M : WPerf Y (G.restrict f).steps) (h : M.Supp t) :=
    of (i M) (support hf (net_supp (net_symm (iso M)) h))
  let K := WK.lift val (fun _ _ _ _ _ _ d =>
    of_triangle _ _ _ (reflect_triangle hf
      (net_triangle d (net_symm (iso _)) (net_symm (iso _)) (net_symm (iso _)))))
  have e : ∀ (M : WPerf Y (G.restrict f).steps) (h : M.Supp t), K (of M h) = val M h :=
    fun _ _ => lift_of ..
  have l : K.comp L = LinearMap.id := by
    apply WK.ext
    intro P h
    unfold L
    rw [LinearMap.comp_apply, pullG_of, e]
    exact of_iso (reflect_iso hf (iso (res f P))) _ _
  have r : L.comp K = LinearMap.id := by
    apply WK.ext
    intro M h
    rw [LinearMap.comp_apply, e]
    unfold L val
    rw [pullG_of]
    exact of_iso (iso M) _ _
  exact (LinearEquiv.ofLinearMap L K r l : _ ≃ₗ[ℚ] _).bijective

end Net.Stack

public lemma Net.stackAPI (k : Type) [CommRing k] : WK.StackAPI k where
  restrict := by
    rintro X Y G f hf _ t rfl
    exact Net.Stack.bijective G hf t

end OAI.NumberTheory.Langlands.AG
