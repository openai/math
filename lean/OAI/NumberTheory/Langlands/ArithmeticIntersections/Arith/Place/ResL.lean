module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.L
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResF
import OAI.NumberTheory.Langlands.BF.BFComplete
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LComplete
import Mathlib.Data.Set.Finite.Lattice

/-!
# Divisibility of formal arrows and sector restriction

We cannot assume that the independent trivializations at a sector and
at the original place are compatible. But the parameter restricts to
an associate of the parameter: each divides the other, because
vanishing on the corresponding tail detects parameter divisibility,
and both restriction and extension-by-zero operate on each tail.
Thus it is also inverted in the bounded category and has the same
effect on bounds. This allows passing to fractions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith}

section

variable (u : R.Place) [u.Central] {X Y Z : R.B}

/-- A formal arrow as bounded arrow. -/
def toL (f : Mor (u.formalF X) (u.formalF Y)) :
    Mor (u.atL X) (u.atL Y) :=
  (bd _).map f

theorem toL_add (f g : Mor (u.formalF X) (u.formalF Y)) :
    u.toL (f + g) = u.toL f + u.toL g :=
  (bd _).map_add ..

theorem toL_seq (f : Mor (u.formalF X) (u.formalF Y))
    (g : Mor (u.formalF Y) (u.formalF Z)) :
    u.toL (f ≫ₐ g) = u.toL f ≫ₐ u.toL g :=
  (bd _).map_seq ..

theorem toL_aid (X : R.B) : u.toL (aid (u.formalF X)) = aid _ :=
  (bd _).map_aid _

theorem toL_tau (t) (X : R.B) :
    u.toL (tau t (u.formalF X)) = tau t (u.atL X) :=
  BF.bd_tau ..

theorem toL_map (f : Mor X Y) :
    u.toL (u.formalF.map f) = u.atL.map f := rfl

theorem toL_injective : Function.Injective (u.toL (X := X) (Y := Y)) :=
  bd_faithful

theorem hasBound_toL (f : Mor (u.formalF X) (u.formalF Y)) :
    u.HasBound (u.toL f) 0 :=
  BF.bound_bd f

theorem hasBound_toL_iff (f : Mor (u.formalF X) (u.formalF Y)) (d) :
    u.HasBound (u.toL f) (-d) ↔ u.onTail d f = 0 :=
  BF.bound_win f d

theorem hasBound_zero_iff (f : Mor (u.atL X) (u.atL Y)) :
    u.HasBound f 0 ↔ ∃ a, u.toL a = f :=
  ⟨BF.bound_integral, by rintro ⟨a,rfl⟩; exact u.hasBound_toL a⟩

theorem hasBound_iff_repr (f : Mor (u.atL X) (u.atL Y)) (s : ℝ) :
    u.HasBound f s ↔ ∃ a, u.toL a = f ≫ₐ (tauIso s _).hom := by
  have h := u.bounded.map_tauIso (X := u.atL Y) (fun _ _ => rfl) s
  show (∃ a : Mor (u.formalF X) (u.formalF Y),
    u.bounded.map (u.toL a) = u.bounded.map f ≫ₐ (tauIso s _).hom) ↔ _
  rw [← h, ← AF.map_seq]
  rfl

theorem hasBound_iff_tauIso (f : Mor (u.atL X) (u.atL Y)) (s t : ℝ) :
    u.HasBound f s ↔ u.HasBound (f ≫ₐ (tauIso t _).hom) (s-t) := by
  rw [hasBound_iff_repr, hasBound_iff_repr, Mor.seq_assoc,
    ← IsoA.trans_hom, ← tauIso_add, add_sub_cancel]

theorem hasBound_iff_tau (f : Mor (u.atL X) (u.atL Y)) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    u.HasBound f s ↔ u.HasBound (f ≫ₐ tau t _) (s-t) := by
  rw [← tauIso_hom ht, ← hasBound_iff_tauIso]

theorem hasBound_iff_num (f : Mor (u.atL X) (u.atL Y)) {s : ℝ} (hs : 0 ≤ s) :
    u.HasBound f s ↔ ∃ a, u.toL a = f ≫ₐ tau s _ := by
  rw [hasBound_iff_repr, tauIso_hom hs]

theorem exists_num (f : Mor (u.atL X) (u.atL Y)) :
    ∃ t ≥ 0, ∃ a, u.toL a = f ≫ₐ tau t _ :=
  let ⟨s, h⟩ := u.exists_hasBound f
  ⟨max 0 s, le_max_left ..,
    (u.hasBound_iff_num f (le_max_left ..)).mp (h.mono (le_max_right ..))⟩

theorem onTail_tau (t) (X : R.B) :
    u.onTail t (tau t (u.formalF X)) = 0 := by
  exact tau_win (u.formalF X) (a := t)

theorem div_tau (f : Mor (u.formalF X) (u.formalF Y)) {t : ℝ} (ht : 0 ≤ t)
    (h : u.onTail t f = 0) : ∃ g, f = g ≫ₐ tau t _ := by
  have hb := (u.hasBound_toL_iff f t).mpr h
  rw [hasBound_iff_repr, tauIso_neg, IsoA.symm_hom] at hb
  obtain ⟨g,hg⟩ := hb
  refine ⟨g, u.toL_injective ?_⟩
  rw [toL_seq, hg, toL_tau, ← tauIso_hom ht, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

end

namespace SectorOf

variable [Grouping R] {u v : R.Place} [u.Central] [v.Central] (h : v.SectorOf u)
include h

theorem resF_tau_div (X : R.B) {t} (ht : 0 ≤ t) :
    ∃ g, u.resF v (tau t (u.formalF X)) = tau t _ ≫ₐ g := by
  obtain ⟨g,hg⟩ := v.div_tau _ ht (h.onTail_zero_resF (u.onTail_tau _ _))
  exact ⟨g, hg.trans (tau_nat _ _).symm⟩

theorem tau_resF_div (X : R.B) {t} (ht : 0 ≤ t) :
    ∃ g,
      tau t _ = u.resF v (tau t (u.formalF X)) ≫ₐ g ∧
      tau t _ = g ≫ₐ u.resF v (tau t (u.formalF X)) := by
  obtain ⟨g,hg⟩ := u.div_tau _ ht (h.onTail_zero_extendF (v.onTail_tau t X))
  refine ⟨u.resF v g, ?_, ?_⟩
  · rw [← h.resF_seq, tau_nat, ← hg, h.resF_extendF]
  · rw [← h.resF_seq, ← hg, h.resF_extendF]

theorem isIso_resF_tau (X : R.B) {t} (ht : 0 ≤ t) :
    (v.toL (u.resF v (tau t (u.formalF X)))).IsIso := by
  obtain ⟨g,hg,kg⟩ := h.tau_resF_div X ht
  refine ⟨v.toL g ≫ₐ (tauIso t _).inv, ?_, ?_⟩
  · rw [← Mor.seq_assoc, ← toL_seq, ← hg, toL_tau, ← tauIso_hom ht, IsoA.hom_inv]
  · rw [Mor.seq_assoc, tauIso_inv_nat, ← Mor.seq_assoc, ← toL_seq, ← kg,
      toL_tau, ← tauIso_hom ht, IsoA.hom_inv]

theorem hasBound_iff_resF_tau {X Y : R.B} (f : Mor (v.atL X) (v.atL Y))
    (s : ℝ) {t} (ht : 0 ≤ t) :
    v.HasBound f s ↔
      v.HasBound (f ≫ₐ v.toL (u.resF v (tau t (u.formalF Y)))) (s-t) := by
  rw [hasBound_iff_tau _ _ _ ht, ← toL_tau]
  constructor
  · intro hf
    obtain ⟨g,hg⟩ := h.resF_tau_div Y ht
    rw [hg, toL_seq, ← Mor.seq_assoc]
    exact add_zero (s-t) ▸ hf.seq (v.hasBound_toL g)
  · intro hf
    obtain ⟨g,hg,_⟩ := h.tau_resF_div Y ht
    rw [hg, toL_seq, ← Mor.seq_assoc]
    exact add_zero (s-t) ▸ hf.seq (v.hasBound_toL g)

end SectorOf
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

end
end

/-!
# Restriction of bounded local arrows to a sector

Pass integral restriction through central denominator fractions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {X Y Z : R.B}

/-- Restrict a bounded local arrow to a sector. -/
def resL (u v : R.Place) [u.Central] [v.Central] (f : Mor (u.atL X) (u.atL Y)) :
    Mor (v.atL X) (v.atL Y) :=
  Classical.epsilon fun g =>
    ∀ t, 0 ≤ t → ∀ a, u.toL a = f ≫ₐ tau t _ →
      v.toL (u.resF v a) = g ≫ₐ v.toL (u.resF v (tau t _))

variable [Grouping R]

namespace SectorOf

variable {u v : R.Place} [u.Central] [v.Central] (h : v.SectorOf u)
include h

theorem resL_repr {f : Mor (u.atL X) (u.atL Y)} {t} (ht : 0 ≤ t)
    {a} (ha : u.toL a = f ≫ₐ tau t _) :
    v.toL (u.resF v a) = u.resL v f ≫ₐ v.toL (u.resF v (tau t _)) := by
  have hex : ∃ g : Mor (v.atL X) (v.atL Y),
      ∀ s, 0 ≤ s → ∀ b, u.toL b = f ≫ₐ tau s _ →
        v.toL (u.resF v b) = g ≫ₐ v.toL (u.resF v (tau s _)) := by
    obtain ⟨p,_,kp⟩ := h.isIso_resF_tau Y ht
    refine ⟨v.toL (u.resF v a) ≫ₐ p, fun s _ b hb => ?_⟩
    have k : b ≫ₐ tau t _ = a ≫ₐ tau s _ := by
      apply u.toL_injective
      rw [toL_seq, toL_seq, toL_tau, toL_tau, ha, hb,
        Mor.seq_assoc, tau_nat, Mor.seq_assoc]
    have c : v.toL (u.resF v (tau s (u.formalF Y))) ≫ₐ
            v.toL (u.resF v (tau t _)) =
        v.toL (u.resF v (tau t _)) ≫ₐ v.toL (u.resF v (tau s _)) := by
      rw [← toL_seq, ← toL_seq, ← h.resF_seq, ← h.resF_seq, tau_nat]
    apply (h.isIso_resF_tau Y ht).cancel_right.mp
    rw [Mor.seq_assoc, c, Mor.seq_assoc, ← Mor.seq_assoc p, kp, Mor.aid_seq,
      ← toL_seq, ← toL_seq, ← h.resF_seq, ← h.resF_seq, k]
  exact Classical.epsilon_spec hex t ht a ha

theorem resL_toL (a : Mor (u.formalF X) (u.formalF Y)) :
    u.resL v (u.toL a) = v.toL (u.resF v a) := by
  have ha : u.toL a = u.toL a ≫ₐ tau 0 _ := by rw [tau_zero, Mor.seq_aid]
  rw [h.resL_repr le_rfl ha, tau_zero, h.resF_aid, toL_aid, Mor.seq_aid]

theorem resL_map (f : Mor X Y) :
    u.resL v (u.atL.map f) = v.atL.map f := by
  rw [← u.toL_map, h.resL_toL, h.resF_map, toL_map]

theorem resL_aid (X : R.B) :
    u.resL v (aid (u.atL X)) = aid _ := by
  rw [← u.atL.map_aid, h.resL_map, AF.map_aid]

theorem resL_zero (X Y : R.B) :
    u.resL v (0 : Mor (u.atL X) (u.atL Y)) = 0 := by
  rw [← u.atL.map_zero, h.resL_map, AF.map_zero]

theorem resL_add (f g : Mor (u.atL X) (u.atL Y)) :
    u.resL v (f+g) = u.resL v f + u.resL v g := by
  obtain ⟨r,hf⟩ := u.exists_hasBound f
  obtain ⟨s,hg⟩ := u.exists_hasBound g
  let t := max 0 (max r s)
  have ht : 0 ≤ t := le_max_left ..
  obtain ⟨a,ha⟩ := (u.hasBound_iff_num f ht).mp
    (hf.mono ((le_max_left ..).trans (le_max_right ..)))
  obtain ⟨b,hb⟩ := (u.hasBound_iff_num g ht).mp
    (hg.mono ((le_max_right ..).trans (le_max_right ..)))
  have hc : u.toL (a+b) = (f+g) ≫ₐ tau t _ := by
    rw [toL_add, ha, hb, Mor.add_seq]
  apply (h.isIso_resF_tau Y ht).cancel_right.mp
  rw [← h.resL_repr ht hc, h.resF_add, toL_add,
    h.resL_repr ht ha, h.resL_repr ht hb, Mor.add_seq]

theorem resL_seq (f : Mor (u.atL X) (u.atL Y)) (g : Mor (u.atL Y) (u.atL Z)) :
    u.resL v (f ≫ₐ g) = u.resL v f ≫ₐ u.resL v g := by
  obtain ⟨s,hs,a,ha⟩ := u.exists_num f
  obtain ⟨t,ht,b,hb⟩ := u.exists_num g
  have hts := add_nonneg ht hs
  have hc : u.toL (a ≫ₐ b) = (f ≫ₐ g) ≫ₐ tau (t+s) _ := by
    rw [toL_seq, ha, hb, Mor.seq_assoc, tau_nat, tau_add ht hs,
      Mor.seq_assoc, Mor.seq_assoc]
  have c : v.toL (u.resF v (tau s _)) ≫ₐ v.toL (u.resF v b) =
      v.toL (u.resF v b) ≫ₐ v.toL (u.resF v (tau s _)) := by
    rw [← toL_seq, ← toL_seq, ← h.resF_seq, ← h.resF_seq, tau_nat]
  apply (h.isIso_resF_tau Z hts).cancel_right.mp
  rw [← h.resL_repr hts hc, h.resF_seq, toL_seq, h.resL_repr hs ha,
    Mor.seq_assoc, c, h.resL_repr ht hb, tau_add ht hs, h.resF_seq, toL_seq,
    Mor.seq_assoc, Mor.seq_assoc]

theorem resL_trans {w : R.Place} [w.Central] (k : w.SectorOf v) (l : w.SectorOf u)
    (f : Mor (u.atL X) (u.atL Y)) :
    v.resL w (u.resL v f) = u.resL w f := by
  obtain ⟨t,ht,a,ha⟩ := u.exists_num f
  have e := congrArg (v.resL w) (h.resL_repr ht ha)
  rw [k.resL_seq, k.resL_toL, k.resL_toL, h.resF_trans k l,
    h.resF_trans k l, l.resL_repr ht ha] at e
  exact (l.isIso_resF_tau Y ht).cancel_right.mp e.symm

theorem hasBound_resL {f : Mor (u.atL X) (u.atL Y)} {s}
    (hf : u.HasBound f s) : v.HasBound (u.resL v f) s := by
  obtain ⟨t,ht,a,ha⟩ := u.exists_num f
  rw [u.hasBound_iff_tau f s ht, ← ha, ← neg_sub t, hasBound_toL_iff] at hf
  rw [h.hasBound_iff_resF_tau _ _ ht, ← h.resL_repr ht ha,
    ← neg_sub t, hasBound_toL_iff]
  exact h.onTail_zero_resF hf

/-- Restriction bundled as additive functor. -/
@[instance_reducible] def resLFun (h : v.SectorOf u) : AF u.L v.L where
  obj x := v.atL (u.ofL x)
  map f := u.resL v f
  map_add _ _ := h.resL_add ..
  map_seq _ _ := h.resL_seq ..
  map_aid _ := h.resL_aid _

end SectorOf

theorem resL_self (u : R.Place) [u.Central] (f : Mor (u.atL X) (u.atL Y)) :
    u.resL u f = f := by
  obtain ⟨t,ht,a,ha⟩ := u.exists_num f
  have k := u.sector_self.resL_repr ht ha
  rw [resF_self, resF_self, ha, toL_tau] at k
  exact (tau_isIso t (u.atL Y)).cancel_right.mp k.symm

namespace Groups

variable {ι : Type} {u : R.Place} [u.Central] {v : ι → R.Place} [∀ i, (v i).Central]
variable (H : u.Groups v)
include H

theorem hasBound_iff (f : Mor (u.atL X) (u.atL Y)) (s) :
    u.HasBound f s ↔ ∀ i, (v i).HasBound (u.resL (v i) f) s := by
  refine ⟨fun hf i => (H.sector i).hasBound_resL hf, fun hs => ?_⟩
  obtain ⟨t,ht,a,ha⟩ := u.exists_num f
  rw [u.hasBound_iff_tau f s ht, ← ha, ← neg_sub t, hasBound_toL_iff,
    ← u.onTail_zero _ X Y]
  refine H.onTail_resF_ext fun i => ?_
  have h := H.sector i
  specialize hs i
  rw [h.hasBound_iff_resF_tau _ _ ht, ← h.resL_repr ht ha,
    ← neg_sub t, hasBound_toL_iff] at hs
  rw [h.resF_zero, onTail_zero]
  exact hs

theorem resL_ext {f g : Mor (u.atL X) (u.atL Y)}
    (p : ∀ i, u.resL (v i) f = u.resL (v i) g) : f = g := by
  refine sub_eq_zero.mp (eq_zero_of_hasBound fun t => (H.hasBound_iff ..).mpr fun i => ?_)
  have h := H.sector i
  rw [sub_eq_add_neg, h.resL_add, p, ← h.resL_add, add_neg_cancel, h.resL_zero]
  exact hasBound_zero ..

theorem exists_resL (g : ∀ i, Mor ((v i).atL X) ((v i).atL Y)) :
    ∃ f : Mor (u.atL X) (u.atL Y), ∀ i, u.resL (v i) f = g i := by
  have hb : ∃ t ≥ 0, ∀ i, (v i).HasBound (g i) t := by
    choose b hb using fun i => (v i).exists_hasBound (g i)
    have := H.finite
    obtain ⟨z,hz⟩ := (Set.finite_range b).bddAbove
    exact ⟨max 0 z, le_max_left .., fun i =>
      (hb i).mono ((hz (Set.mem_range_self _)).trans (le_max_right ..))⟩
  obtain ⟨t,ht,hb⟩ := hb
  have he (i) : ∃ a,
      (v i).toL a = g i ≫ₐ (v i).toL (u.resF (v i) (tau t _)) := by
    specialize hb i
    rwa [(H.sector i).hasBound_iff_resF_tau _ _ ht, sub_self,
      hasBound_zero_iff] at hb
  choose a ha using he
  obtain ⟨b,kb⟩ := H.exists_resF a
  refine ⟨u.toL b ≫ₐ (tauIso t _).inv, fun i => ?_⟩
  have hf : u.toL b = (u.toL b ≫ₐ (tauIso t _).inv) ≫ₐ tau t _ := by
    rw [Mor.seq_assoc, ← tauIso_hom ht, IsoA.inv_hom, Mor.seq_aid]
  apply ((H.sector i).isIso_resF_tau Y ht).cancel_right.mp
  rw [← (H.sector i).resL_repr ht hf, kb, ha]

end Groups
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
