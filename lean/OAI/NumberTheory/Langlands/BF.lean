module

public import OAI.NumberTheory.Langlands.LocalBounded
public import OAI.NumberTheory.Langlands.TauIso
public import OAI.NumberTheory.Langlands.Serre.AbelDefs

/-!
# Bounded arrows

`BF C` is the localization of `FB C` inverting central parameters.
Arrows are represented by bounded functions on tubes.
`bd C` the canonical functor. This works without completeness
or generic fibers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tau C]
variable {A B : FB C}

namespace Tube

theorem map_sum_apply (u v : Mor A B) (x : Tube A) :
    map (u + v) x = map u x + map v x := by
  ext t
  simp only [eval_map, map_add]
  obtain ⟨d, y, hy⟩ := Pole.exists_incl (eval t x)
  rw [← hy]
  simp

theorem map_mor_zero (x : Tube A) : map (0 : Mor A B) x = 0 :=
  add_left_cancel (a := map (0 : Mor A B) x) (by rw [← map_sum_apply, add_zero, add_zero])

theorem map_mor_neg (u : Mor A B) (x : Tube A) :
    map (-u) x = - map u x :=
  add_left_cancel (a := map u x) (by rw [← map_sum_apply, add_neg_cancel, map_mor_zero, add_neg_cancel])

theorem Bounded.add_arg {f : Tube A → Tube B} (hf : Bounded f) (x y : Tube A) :
    f (x+y) = f x + f y := by
  obtain ⟨_, _, h⟩ := hf
  simp [h]

theorem move_map_enlarge (u : Mor A B) {s t : ℝ} (h : s ≤ t) (x : Tube A) :
    move s (map u x) = move t (map (u ≫ₐ tau (t-s) B) x) := by
  rw [map_seq, map_tau (sub_nonneg.mpr h), move_move, ← sub_eq_add_neg, sub_sub_cancel]

def boundedGroup (A B : FB C) : AddSubgroup (Tube A → Tube B) where
  carrier := Bounded
  zero_mem' := ⟨0, 0, fun x => by rw [map_mor_zero, move_zero, Pi.zero_apply]⟩
  add_mem' := by
    rintro f g ⟨s, u, h⟩ ⟨t, v, k⟩
    exact ⟨max s t, (u ≫ₐ tau (max s t - s) B) + (v ≫ₐ tau (max s t - t) B), fun x => by
      rw [map_sum_apply, map_add, Pi.add_apply, h, k, move_map_enlarge u (le_max_left s t),
        move_map_enlarge v (le_max_right s t)]⟩
  neg_mem' := by
    rintro f ⟨s, u, h⟩
    exact ⟨s, -u, fun x => by rw [Pi.neg_apply, h, map_mor_neg, map_neg]⟩

end Tube

open Tube in
@[instance_reducible] def BF.data (C : Ac) [Abel C] [Tau C] : Serre.Data (FB C) where
  Hom A B := boundedGroup A B
  seq f g := ⟨g.val ∘ f.val, Bounded.comp g.property f.property⟩
  map u := ⟨map u, bounded_map u⟩
  map_seq u v := Subtype.ext (funext (map_seq u v))
  map_add u v := Subtype.ext (funext (map_sum_apply u v))
  id_seq f := Subtype.ext (funext fun x => congrArg f.val (map_aid x))
  seq_id f := Subtype.ext (funext fun x => map_aid (f.val x))
  seq_assoc _ _ _ := rfl
  add_seq f g h :=
    Subtype.ext (funext fun x => Bounded.add_arg h.property (f.val x) (g.val x))
  seq_add _ _ _ := rfl

/-- Category of formal bundles and bounded arrows. -/
@[instance_reducible] def BF (C : Ac) [Abel C] [Tau C] : Ac := (BF.data C).cat

/-- Passage to bounded arrows. -/
@[instance_reducible] def bd (C : Ac) [Abel C] [Tau C] : AF (FB C) (BF C) := (BF.data C).F

namespace BF

@[instance_reducible] def rep (X : BF C) : FB C := X

@[simp] theorem rep_bd (A : FB C) : rep (bd C A) = A := rfl
@[simp] theorem bd_rep (X : BF C) : bd C (rep X) = X := rfl

def run (f : Mor (bd C A) (bd C B)) : Tube A → Tube B :=
  (show Tube.boundedGroup A B from f).val

theorem ext {f g : Mor (bd C A) (bd C B)} (h : ∀ x, run f x = run g x) : f = g :=
  Subtype.ext (funext h)

theorem bounded (f : Mor (bd C A) (bd C B)) : Tube.Bounded (run f) :=
  (show Tube.boundedGroup A B from f).property

def mkMor (f : Tube A → Tube B) (hf : Tube.Bounded f) : Mor (bd C A) (bd C B) :=
  ⟨f, hf⟩

@[simp] theorem run_mkMor (f : Tube A → Tube B) (hf : Tube.Bounded f) : run (mkMor f hf) = f := rfl

@[simp] theorem run_seq {D : FB C} (f : Mor (bd C A) (bd C B)) (g : Mor (bd C B) (bd C D)) (x) :
    run (f ≫ₐ g) x = run g (run f x) := rfl

@[simp] theorem run_add (f g : Mor (bd C A) (bd C B)) (x) :
    run (f + g) x = run f x + run g x := rfl

@[simp] theorem run_neg (f : Mor (bd C A) (bd C B)) (x) : run (-f) x = - run f x := rfl

@[simp] theorem run_zero (x) : run (0 : Mor (bd C A) (bd C B)) x = 0 := rfl

@[simp] theorem run_bd (f : Mor A B) : run ((bd C).map f) = Tube.map f := rfl

@[simp] theorem run_aid (x) : run (aid (bd C A)) x = x := Tube.map_aid x

theorem bd_tau_nat (t : ℝ) (f : Mor (bd C A) (bd C B)) :
    (bd C).map (tau t A) ≫ₐ f = f ≫ₐ (bd C).map (tau t B) := by
  rcases le_total t 0 with h|h
  · simp [tau_nonpos h]
  · refine ext fun x => ?_
    simp [Tube.map_tau h, (bounded f).move]

instance : Tau (BF C) where
  tau t X := (bd C).map (tau t (rep X))
  tau_nonpos ht X := congrArg (bd C).map (tau_nonpos ht (rep X))
  tau_add hs ht X :=
    (congrArg (bd C).map (tau_add hs ht (rep X))).trans ((bd C).map_seq ..)
  tau_nat t {X Y} f := bd_tau_nat (A := rep X) (B := rep Y) t f

@[simp] theorem bd_tau (t : ℝ) (A : FB C) :
    (bd C).map (tau t A) = tau t (bd C A) := rfl

theorem run_tau {t : ℝ} (ht : 0 ≤ t) (x) :
    run (tau t (bd C A)) x = Tube.move (-t) x :=
  Tube.map_tau ht x

theorem tau_isIso' (t : ℝ) (A : FB C) : (tau t (bd C A)).IsIso := by
  rcases le_total t 0 with ht|ht
  · rw [tau_nonpos ht]; exact Mor.IsIso.aid _
  · refine ⟨mkMor _ (Tube.bounded_move A t), ext fun _ => ?_, ext fun _ => ?_⟩ <;>
      simp [run_tau ht]

instance : TauInvertible (BF C) where
  tau_isIso t X := tau_isIso' t (rep X)

@[simp] theorem run_tauIso_hom (t : ℝ) (x) :
    run (tauIso t (bd C A)).hom x = Tube.move (-t) x := by
  rcases le_total 0 t with h|h
  · rw [tauIso_hom h, run_tau h]
  · have k := run_seq (tauIso t (bd C A)).hom (tauIso t (bd C A)).inv x
    rw [IsoA.hom_inv, run_aid, tauIso_inv h, run_tau (neg_nonneg.mpr h)] at k
    apply Tube.move_injective (- -t)
    rw [← k, Tube.move_move, neg_neg, add_neg_cancel, Tube.move_zero]

@[simp] theorem run_tauIso_inv (t : ℝ) (x) :
    run (tauIso t (bd C A)).inv x = Tube.move t x := by
  simpa only [tauIso_neg, IsoA.symm_hom, neg_neg] using run_tauIso_hom (A := A) (-t) x

end BF

theorem bd_faithful : Function.Injective ((bd C).map (X := A) (Y := B)) := by
  intro f g h
  exact Tube.map_injective (DFunLike.coe_injective (congrArg BF.run h))

end OAI.NumberTheory.Langlands
