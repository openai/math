module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Aperture

/-!
# Natural comparison via the seat
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat Log Refinement
open scoped RootOrder

attribute [local irreducible] QSlot
attribute [local instance 2000] Preorder.smallCategory

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
    (M : Refinement R z c p) (n : ℕ)
    {I : Type} [Finite I] [LinearOrder I]
    (B : AxBlock (Axis z) I)
    {D : Fine p I} {U : Plain I}

local notation "X" => (R.framem (c.val ^ n))
local notation "F" => Obj.change (M.agreeOver n B)
local notation "P" => peer M n B
local notation "Q" => poolTest R c n B.booth
local notation "V" => film R c p n B.booth

theorem chain_three {C : Type*} [Category* C]
    {a b c d a' b' c' d' : C}
    {u : a ⟶ b} {v : b ⟶ c} {w : c ⟶ d}
    {u' : a' ⟶ b'} {v' : b' ⟶ c'} {w' : c' ⟶ d'}
    {i : a ⟶ a'} {j : b ⟶ b'} {k : c ⟶ c'} {l : d ⟶ d'}
    (p : i ≫ u' = u ≫ j) (q : j ≫ v' = v ≫ k) (r : k ≫ w' = w ≫ l) :
    i ≫ u' ≫ v' ≫ w' = (u ≫ v ≫ w) ≫ l := by
  rw [← Category.assoc, p, Category.assoc, ← Category.assoc j, q, Category.assoc v, r]
  simp

theorem curtain_naturality {T : Plain I} (i : U ≤ T) :
    (P).map ((F).map ((Γ ((X).mat B.ord)).map (homOfLE i))) ≫ curtain M n B T =
     curtain M n B U ≫ (V).map (homOfLE ((hang_le ..).mpr i)) := by
  have eq := chain_three
    ((hop M n B).hom.naturality ((Γ ((X).mat B.ord)).map (homOfLE i)))
    ((reach R c n B).naturality i)
    ((filmπ R c p n B.booth).naturality (homOfLE ((hang_le ..).mpr i)))
  exact eq

private theorem pass {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (G : C ⥤ D) (H : D ⥤ E) [G.PreservesMonomorphisms] [H.PreservesMonomorphisms]
    {x y} {a b} {f : x ⟶ y} {g : H.obj (G.obj y) ⟶ b} {j : a ⟶ b} {k : H.obj (G.obj x) ⟶ a}
    (h : IsIso g) (m : Mono f) (e : H.map (G.map f) ≫ g = k ≫ j) : Mono k :=
  mono_of_mono_fac e.symm

instance curtain_mono (U : Plain I) : Mono (curtain M n B U) := by
  obtain ⟨T,i,t,w⟩ := U.exists_null_ge_wideWith 0
  exact pass F P (curtain_iso M n B (U := T) ⟨t,w.le_width⟩)
    (((X).frame_min B.ord).mono_Γ ((X).isSheaf B.ord) (homOfLE i)) (curtain_naturality M n B i)

variable {σ : SeatMode p} {Xf : M.Chain} [(Xf n).GoodFrame]
  (h : Xf = (clothAt M σ).level)

instance pinhole_mono (l : D ≤ zoom p U) : Mono (pinhole M n B h l) := by
  have := float_mono (signal M n B h)
    (((Xf n).frame_min B).mono_Γ ((Xf n).isSheaf B)) l
  unfold pinhole
  infer_instance

theorem pinhole_pre {E} (i : D ≤ E) (l : E ≤ zoom p U) :
    (P).map ((Γ ((Xf n).mat B)).map (homOfLE i)) ≫ pinhole M n B h l =
      pinhole M n B h (i.trans l) := by
  unfold pinhole
  erw [← Functor.map_comp_assoc,float_pre]

theorem pinhole_post {T} (l : D ≤ zoom p U) (i : U ≤ T) :
    pinhole M n B h l ≫ (V).map (homOfLE ((hang_le ..).mpr i)) =
      pinhole M n B h (l.trans (map_rel _ i)) := by
  unfold pinhole
  rw [Category.assoc, ← curtain_naturality M n B i, ← Functor.map_comp_assoc]
  erw [float_post]

open Subobject

attribute [-instance] hasImage_comp_iso

def footprint (l : D ≤ zoom p U) :
    Subobject ((Q).obj ((V).obj (hang R.ref U))) :=
  imageSubobject ((Q).map (pinhole M n B h l))

lemma footprint_up {T} (l : D ≤ zoom p U) (i : U ≤ T) :
    (footprint M n B h l).push ((Q).map ((V).map (homOfLE ((hang_le ..).mpr i)))) =
      footprint M n B h (l.trans (map_rel _ i)) := by
  rw [footprint,footprint,← image_comp,← Functor.map_comp,pinhole_post M n B h l i]

private lemma trace_square {C : Type*} [Category* C] [Abelian C]
    {a b c d v : C} {x : d ⟶ b} {y : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a}
    (h : IsPullback x y r s) {m : a ⟶ v} [Mono m]
    {f : b ⟶ v} {g : c ⟶ v} {k : d ⟶ v}
    (hr : r ≫ m = f) (hs : s ≫ m = g) (hx : x ≫ f = k) :
    imageSubobject k = imageSubobject f ⊓ imageSubobject g := by
  rw [← hx, ← hr, ← hs, image_comp r, image_comp s,
      ← Category.assoc,image_comp (x ≫ r),← push_inf]
  congr 1
  rw [← push_top, ← push_top, ← push_top, ← push_inf_pull,
    ← push_pull_of_isPullback h.flip,pull_top,top_inf_eq,push_comp]

lemma footprint_square {L N H}
    (x : D ≤ L) (y : D ≤ N) (r : L ≤ H) (s : N ≤ H) (l : H ≤ zoom p U)
    (cart : IsPullback
      ((Γ ((Xf n).mat B)).map (homOfLE x)) ((Γ ((Xf n).mat B)).map (homOfLE y))
      ((Γ ((Xf n).mat B)).map (homOfLE r)) ((Γ ((Xf n).mat B)).map (homOfLE s))) :
    footprint M n B h (x.trans (r.trans l)) =
      footprint M n B h (r.trans l) ⊓ footprint M n B h (s.trans l) := by
  refine trace_square (m := (Q).map (pinhole M n B h l)) ((cart.map P).map Q) ?_ ?_ ?_
  all_goals rw [← Functor.map_comp,pinhole_pre]

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
