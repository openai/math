module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.BoundPair
public import OAI.NumberTheory.Langlands.LMS.Hom
import OAI.NumberTheory.Langlands.BT.LimitIntegral

/-!
Glass: compare complete metric spaces obtained from evaluating
the local lattices at bridged places. We allow the evaluation
to use a different index set (e.g. packages of samples).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

open Filter
open scoped Ac Topology
noncomputable section

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place}

universe u
variable {J : Type u}
variable {br : PlaceBridge p v w} {l : Filter J} {f : J → I}
  {P : ∀ j, LMS (R (f j)).B} {Q : LMS S.B}
  {A C : ∀ i, Row (R i).B} {B D : Row S.B}
  {q : Bridge p (fun i => (A i).bdl) B.bdl} {r : Bridge p (fun i => (C i).bdl) D.bdl}
  {x x' : ∀ j, P j (A (f j))} {y y' : Q B}
  {z : ∀ j, P j (C (f j))} {t : Q D}

/-- Starting hypothesis for the metric comparison. -/
structure Glass (br : PlaceBridge p v w) (l : Filter J) (f : J → I)
    (P : ∀ j, LMS (R (f j)).B) (Q : LMS S.B) where
  src (j) : (v (f j)).raw.Hom (P j)
  tgt : w.raw.Hom Q
  rank {A : ∀ i, Row (R i).B} {B : Row S.B}
    (q : Bridge p (fun i => (A i).bdl) B.bdl) {a b} (h : br.BoundPair q a b) :
    Tendsto (fun j => Ranked.rk (src j (a (f j)).inRaw)) l (𝓝 (Ranked.rk (tgt b.inRaw)))

namespace Glass

variable (g : Glass br l f P Q)

/-- Points from bounded lattices. -/
def Core (A : ∀ i, Row (R i).B) (B : Row S.B)
    (q : Bridge p (fun i => (A i).bdl) B.bdl)
    (x : ∀ j, P j (A (f j))) (y : Q B) : Prop :=
  ∃ a b, br.BoundPair q a b ∧
    (fun j => g.src j (a (f j)).inRaw) = x ∧ g.tgt b.inRaw = y

variable {g}
namespace Core

theorem tendsto_rk (h : g.Core A B q x y) :
    Tendsto (fun j => Ranked.rk (x j)) l (𝓝 (Ranked.rk y)) := by
  obtain ⟨a,b,h,rfl,rfl⟩ := h
  exact g.rank q h

theorem zero : g.Core A B q (fun _ => 0) 0 :=
  ⟨_, _, .zero, funext fun j => (g.src j).map_zero _, g.tgt.map_zero _⟩

theorem shift (h : g.Core A B q x y) (u) :
    g.Core A B q (fun j => shift (x j) u) (shift y u) := by
  obtain ⟨a,b,h,rfl,rfl⟩ := h
  exact ⟨_, _, h.shift u, funext fun j => (g.src j).map_shift _ _, g.tgt.map_shift _ _⟩

theorem act (h : g.Core A B q x y) (e : ∀ i, (A i).Iso (C i)) (d : B.Iso D)
    (hd : q.mor r (fun i => (e i).hom) = d.hom) :
    g.Core C D r (fun j => (P j).act (e (f j)) (x j)) (Q.act d y) := by
  obtain ⟨a,b,h,rfl,rfl⟩ := h
  exact ⟨_, _, h.act (fun i => (e i).toIsoA) d.toIsoA hd,
    funext fun j => (g.src j).map_act _ _, g.tgt.map_act _ _⟩

theorem mul (h : g.Core A B q x y) (k : g.Core C D r z t) :
    g.Core (fun i => A i * C i) (B * D) (q.tensor r)
      (fun j => (P j).mul (x j) (z j)) (Q.mul y t) := by
  obtain ⟨a,b,h,rfl,rfl⟩ := h
  obtain ⟨c,d',k,rfl,rfl⟩ := k
  exact ⟨_, _, h.tensor k,
    funext fun j => (g.src j).map_mul _ _, g.tgt.map_mul _ _⟩

theorem sum (h : g.Core A B q x y) (k : g.Core C D r z t)
    (e : ∀ i, (A i).Same (C i)) (d : B.Same D) :
    g.Core (fun i => (e i).sum) d.sum (q.bip r)
      (fun j => (P j).sum (e (f j)) (x j) (z j)) (Q.sum d y t) := by
  obtain ⟨a,b,h,rfl,rfl⟩ := h
  obtain ⟨c,d',k,rfl,rfl⟩ := k
  exact ⟨_, _, h.bip k,
    funext fun j => (g.src j).map_sum _ _ _, g.tgt.map_sum _ _ _⟩

variable [GoodModelAPI]

theorem sup (h : g.Core A B q x y) (k : g.Core A B q x' y') :
    g.Core A B q (fun j => x j ⊔ x' j) (y ⊔ y') := by
  obtain ⟨a,b,h,rfl,rfl⟩ := h
  obtain ⟨c,d',k,rfl,rfl⟩ := k
  exact ⟨_, _, h.sup k,
    funext fun j => (g.src j).map_sup _ _, g.tgt.map_sup _ _⟩

theorem inf (h : g.Core A B q x y) (k : g.Core A B q x' y') :
    g.Core A B q (fun j => x j ⊓ x' j) (y ⊓ y') := by
  obtain ⟨a,b,h,rfl,rfl⟩ := h
  obtain ⟨c,d',k,rfl,rfl⟩ := k
  exact ⟨_, _, h.inf k,
    funext fun j => (g.src j).map_inf _ _, g.tgt.map_inf _ _⟩

theorem tendsto_gap (h : g.Core A B q x y) (k : g.Core A B q x' y') :
    Tendsto (fun j => gap (x j) (x' j)) l (𝓝 (gap y y')) :=
  h.tendsto_rk.sub (h.inf k).tendsto_rk

omit [GoodModelAPI] in
theorem bounded (h : g.Core A B q x y) (k : g.Core A B q x' y') :
    ∃ u, (∀ j, x j ≤ BT.shift (x' j) u) ∧ y ≤ BT.shift y' u := by
  obtain ⟨a,b,h,rfl,rfl⟩ := h
  obtain ⟨c,d,k,rfl,rfl⟩ := k
  obtain ⟨L,H,hb,kb⟩ := h.both k
  have hh (i) : a i ≤ BT.shift (c i) (H-L) := calc
    _ ≤ (v i).scalarLat _ H := (hb i).2
    _ = BT.shift ((v i).scalarLat _ L) (H-L) := by
      rw [Place.Lat.scalarLat_eq, Place.Lat.scalarLat_eq, shift_shift, add_sub_cancel]
    _ ≤ _ := shift_mono (kb i).1 le_rfl
  have hd : b ≤ BT.shift d (H-L) :=
    h.latPair.mono (k.latPair.move _) (.of_forall hh)
  refine ⟨H-L, fun j => ?_, ?_⟩ <;> rw [← LMS.Hom.map_shift]
  · exact (g.src j).monotone _ (show (a (f j)).inRaw ≤ BT.shift (c (f j)).inRaw (H-L) from hh _)
  · exact g.tgt.monotone _ (show b.inRaw ≤ BT.shift d.inRaw (H-L) from hd)

theorem tendsto_sqGap [l.NeBot] (h : g.Core A B q x y) (k : g.Core A B q x' y') :
    Tendsto (fun j => sqGap (x j) (x' j)) l (𝓝 (sqGap y y')) := by
  obtain ⟨u, hx, hy⟩ := h.bounded k
  have hm : Tendsto (fun j => BT.mass (P j (A (f j)))) l (𝓝 1) := by
    simpa only [LMS.mass] using (show Tendsto (fun _ => (1 : ℝ)) l (𝓝 1) from tendsto_const_nhds)
  simpa only [← sqGap_sub_shift, sqGap_of_le (hx _), sqGap_of_le hy, sub_zero] using
    (BT.tendsto_integral_gap (f := fun t => gap y (BT.shift y' t)) hm
      (fun t => h.tendsto_gap (k.shift t)) 0 u).const_mul 2

theorem tendsto_dist [l.NeBot] (h : g.Core A B q x y) (k : g.Core A B q x' y') :
    Tendsto (fun j => dist (x j) (x' j)) l (𝓝 (dist y y')) := by
  simp only [dist_eq_d₂]
  simpa only [← d₂_sq, Real.sqrt_sq (d₂_nonneg ..)] using ((h.tendsto_sqGap k).add (k.tendsto_sqGap h)).sqrt

end Core
end Glass
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
