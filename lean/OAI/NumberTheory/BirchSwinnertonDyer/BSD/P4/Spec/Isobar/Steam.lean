module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Blush.Blush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Isobar.Isobar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.History.History
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Stove

/-!
# Blush on a heated chart
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Spec.Isobar
open BSDSpec Laurent Ports P3.Raw P3.Spec History Common

variable {C : Context} {I : Finset ℝ} {S : Finset Nat.Primes}
    {live : (I : Set ℝ) ⊆ C.model.axes} {d : Page I} {D : Sheet C}
    (e : sheet C live d = D)
    (a : Laurent.Shape I)

lemma after (live : (I : Set ℝ) ⊆ C.model.axes)
    (v : (world S).V) {d d' : Page I} (g : Relation.ReflTransGen (Boost a v) d d') (k l)
    (h : Fever (spokes a) (sheet C live d') (sheet C live d') v.val k l) :
    d ≤ d' ∧ Fever (spokes a) (sheet C live d) (sheet C live d') v.val k l := by
  induction g using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨le_rfl,h⟩
  | head step _ ih =>
    obtain ⟨le,i,hi,u,ne,t,ht,hs⟩ := step
    exact ⟨le.trans ih.1, Fever.away (valid live a) hi (beam live (a.sub hi) ht hs)
      (fun e => ne (Subtype.ext e)) (sheet_mono C live ih.1) ih.2⟩

lemma heated (live : (I : Set ℝ) ⊆ C.model.axes)
    (v : (world S).V) (k l) (hk : k ≤ 0) :
    ∃ r, ∀ {d d' : Page I}, Heated a v k r d d' →
      Fever (spokes a) (sheet C live d) (sheet C live d') v.val k l := by
  obtain ⟨r,h⟩ := Fever.at_source (valid live a) v.val (l + -k)
  refine ⟨r, ?_⟩
  rintro d d' ⟨⟨f,-,hs,g⟩,w⟩
  have hot := h (sheet C live d') (fun i m =>
    (w ⟨i,a.sub m⟩ m).trans_eq (sheet_width C live d' ⟨i,a.sub m⟩).symm)
  obtain ⟨le,u⟩ := after a live v g _ _ hot
  have b := beam live (a.sub a.root_mem) (neg_nonneg.mpr hk) hs
  rw [zone_top] at b
  exact Fever.here (valid live a) b (sheet_mono C live le) (by simpa using u)

open Pin Blush

abbrev star (S : Finset Nat.Primes) (live : (I : Set ℝ) ⊆ C.model.axes) (a : Laurent.Shape I) :
    Wheel C (.laur arch) :=
  wheel C live (m := .laur (W := world S) (SPlace.arch S)) ⟨a,trivial⟩

abbrev Snow (p n) := Fab (flake p n)

abbrev rosy (A : Primary) (p n) (i : A.obj.ι) (x : P3.Raw.Paint) :
    (Snow p n).obj ⟶ (frost A p n).obj :=
  (pink A p n i (x a.root • P2.PlaceOver.origin arch)).hom

lemma rosy_label (live : (I : Set ℝ) ⊆ C.model.axes) (A p n i) :
    (Mode.laur (W := world S) (SPlace.arch S)).Label a.face (rosy a A p n i) :=
  label_iff.mpr (((star S live a).label_tinge (pink_lc A p n i)).map (·.hom))

local notation "HA" => chronicle S live
local notation "v" => SPlace.arch S
local notation "ρ" => star S live a

lemma steam (A : Primary) (c k l) (d' : Page I) (le : d ≤ d')
    (f : (sheet C live d').lamp ⟶ (source D ρ).B k l)
    (H : Feed (ρ).val D (sheet C live d') arch k l f)
    (p n) :
    ∃ u : (sheet C live d').W.obj (Snow p n).obj ⟶ (HA).L v d a (Snow p n),
      u ≫ (HA).rise (.laur v) le a (Snow p n) = (HA).tap (.laur v) d' a (Snow p n) ∧
      ∀ i, ∃ j : (sheet C live d').W.obj (Snow p n).obj ⟶ (haven D ρ A c p n).J k,
        u ≫ (HA).act (.laur v) d ⟨a,trivial⟩ (Snow p n) (frost A p n) (rosy a A p n i) ≫
          wet (S := S) e A c a v p n =
          j ≫ (haven D ρ A c p n).jetι k ∧
        ((sheet C live d').litAt _).hom ≫ (eval C p n).map (start D _ ρ A c k l f i) =
          j ≫ (haven D ρ A c p n).jetπ k l := by
  subst D
  obtain ⟨x,hx,w⟩ := blush _ _ ρ A c k l f H p n
  refine ⟨x,?_,fun i => ?_⟩
  · rw [Chronicle.rise,move_panel]
    exact hx
  rw [wet_refl]
  exact w i

end BSD.P4.Spec.Isobar

end OAI.NumberTheory.BirchSwinnertonDyer
