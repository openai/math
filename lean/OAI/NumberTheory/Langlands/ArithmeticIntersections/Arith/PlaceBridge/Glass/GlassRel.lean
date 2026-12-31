module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Glass.GlassCore
import OAI.NumberTheory.Langlands.LMS.Basic

/-! Extend core comparison to the metric closure. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

open Filter
open scoped Ac Topology
noncomputable section

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place}

namespace Glass

section
variable {J : Type*} {l : Filter J}
  {A C E : J → Type} {B D F : Type}
  [∀ j, MetricSpace (A j)] [MetricSpace B]
  [∀ j, MetricSpace (C j)] [MetricSpace D]
  [∀ j, MetricSpace (E j)] [MetricSpace F]
  {P : (∀ j, A j) → B → Prop} {Q : (∀ j, C j) → D → Prop}
  {W : (∀ j, E j) → F → Prop}
  {x : ∀ j, A j} {y : B} {z : ∀ j, C j} {t : D}

def Hull (l : Filter J) (P : (∀ j, A j) → B → Prop) (x : ∀ j, A j) (y : B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x' y', P x' y' ∧ dist y y' < ε ∧ ∀ᶠ j in l, dist (x j) (x' j) < ε

theorem Hull.of (h : P x y) : Hull l P x y := fun _ hε => ⟨_, _, h, by simpa, by simp [hε]⟩

theorem Hull.map (h : Hull l P x y) (f : ∀ j, A j → C j) (g : B → D)
    (hf : ∀ j a b, dist (f j a) (f j b) ≤ dist a b)
    (hg : ∀ a b, dist (g a) (g b) ≤ dist a b)
    (w : ∀ {x y}, P x y → Q (fun j => f j (x j)) (g y)) :
    Hull l Q (fun j => f j (x j)) (g y) := by
  intro ε hε
  obtain ⟨_,_,h,hy,hx⟩ := h ε hε
  exact ⟨_,_,w h,(hg ..).trans_lt hy, hx.mono fun j hj => (hf ..).trans_lt hj⟩

theorem Hull.map₂ (h : Hull l P x y) (k : Hull l Q z t)
    (f : ∀ j, A j → C j → E j) (g : B → D → F)
    (hf : ∀ j a b c d, dist (f j a c) (f j b d) ≤ dist a b + dist c d)
    (hg : ∀ a b c d, dist (g a c) (g b d) ≤ dist a b + dist c d)
    (w : ∀ {x y z t}, P x y → Q z t → W (fun j => f j (x j) (z j)) (g y t)) :
    Hull l W (fun j => f j (x j) (z j)) (g y t) := by
  intro ε hε
  obtain ⟨_,_,h,hy,hx⟩ := h _ (half_pos hε)
  obtain ⟨_,_,k,ht,hz⟩ := k _ (half_pos hε)
  exact ⟨_,_,w h k,(hg ..).trans_lt (add_halves ε ▸ add_lt_add hy ht),
    (hx.and hz).mono fun j hj => (hf ..).trans_lt (add_halves ε ▸ add_lt_add hj.1 hj.2)⟩

theorem Hull.tendsto {z : J → B} (h : Hull (A := fun _ => B) l
    (fun x y => Tendsto x l (𝓝 y)) z y) : Tendsto z l (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨z',y',h,hy,hx⟩ := h (ε / 3) (by positivity)
  filter_upwards [hx, Metric.tendsto_nhds.mp h (ε / 3) (by positivity)] with j hx hz
  rw [dist_comm] at hy
  linarith [dist_triangle4 (z j) (z' j) y' y]

end
universe u
variable {J : Type u}
variable {br : PlaceBridge p v w} {l : Filter J} {f : J → I}
  {P : ∀ j, LMS (R (f j)).B} {Q : LMS S.B}
  {A C : ∀ i, Row (R i).B} {B D : Row S.B}
  {q : Bridge p (fun i => (A i).bdl) B.bdl} {r : Bridge p (fun i => (C i).bdl) D.bdl}
  {x x' : ∀ j, P j (A (f j))} {y y' : Q B}
  {z : ∀ j, P j (C (f j))} {t : Q D}
variable (g : Glass br l f P Q)

/-- Compared metric points. -/
def Rel (A : ∀ i, Row (R i).B) (B : Row S.B)
    (q : Bridge p (fun i => (A i).bdl) B.bdl) :=
  Hull l (g.Core A B q)

theorem rel_iff :
    g.Rel A B q x y ↔
      ∀ ε : ℝ, 0 < ε → ∃ a b, br.BoundPair q a b ∧ dist y (g.tgt b.inRaw) < ε ∧
        ∀ᶠ j in l, dist (x j) (g.src j (a (f j)).inRaw) < ε := by
  constructor
  · intro h ε he
    obtain ⟨_,_,⟨a,b,h,rfl,rfl⟩,k⟩ := h ε he
    exact ⟨a,b,h,k⟩
  · intro h ε he
    obtain ⟨a,b,h,k⟩ := h ε he
    exact ⟨_,_,⟨a,b,h,rfl,rfl⟩,k⟩

theorem rel_iff_grow [GoodModelAPI] :
    g.Rel A B q x y ↔
      ∀ ε : ℝ, 0 < ε → ∃ a b X,
        dist y (g.tgt (w.grow a b B.bdl (br.win q a b X)).inRaw) < ε ∧
        ∀ᶠ j in l, dist (x j)
          (g.src j ((v _).grow a b (A _).bdl (X (f j))).inRaw) < ε := by
  rw [g.rel_iff]
  constructor
  · intro h ε he
    obtain ⟨_,_,h,k⟩ := h ε he
    obtain ⟨a,b,X,rfl,rfl⟩ := h.exists_grow
    exact ⟨a,b,X,k⟩
  · intro h ε he
    obtain ⟨a,b,X,k⟩ := h ε he
    exact ⟨_,_,.grow ..,k⟩

variable {g}

theorem Core.rel (h : g.Core A B q x y) : g.Rel A B q x y := Hull.of h

namespace Rel

theorem zero : g.Rel A B q (fun _ => 0) 0 := Core.zero.rel

theorem shift (h : g.Rel A B q x y) (u) :
    g.Rel A B q (fun j => shift (x j) u) (shift y u) :=
  Hull.map h (fun _ x => BT.shift x u) _
    (fun _ _ _ => (BTMetric.dist_shift_shift ..).le)
    (fun _ _ => (BTMetric.dist_shift_shift ..).le)
    (fun h => h.shift u)


theorem act (h : g.Rel A B q x y) (e : ∀ i, (A i).Iso (C i)) (d : B.Iso D)
    (hd : q.mor r (fun i => (e i).hom) = d.hom) :
    g.Rel C D r (fun j => (P j).act (e (f j)) (x j)) (Q.act d y) :=
  Hull.map h (fun j => (P j).act (e (f j))) (Q.act d)
    (fun _ _ _ => (LMS.dist_act ..).le) (fun _ _ => (LMS.dist_act ..).le)
    (fun h => h.act e d hd)

theorem mul (h : g.Rel A B q x y) (k : g.Rel C D r z t) :
    g.Rel (fun i => A i * C i) (B * D) (q.tensor r)
      (fun j => (P j).mul (x j) (z j)) (Q.mul y t) :=
  Hull.map₂ h k (fun j => (P j).mul) Q.mul
    (fun j => (P j).dist_mul_le) Q.dist_mul_le Core.mul

theorem sum (h : g.Rel A B q x y) (k : g.Rel C D r z t)
    (e : ∀ i, (A i).Same (C i)) (d : B.Same D) :
    g.Rel (fun i => (e i).sum) d.sum (q.bip r)
      (fun j => (P j).sum (e (f j)) (x j) (z j)) (Q.sum d y t) :=
  Hull.map₂ h k (fun j => (P j).sum (e (f j))) (Q.sum d)
    (fun _ _ _ _ _ => (LMS.dist_sum_le ..).trans (max_le
      (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)))
    (fun _ _ _ _ => (LMS.dist_sum_le ..).trans (max_le
      (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)))
    (fun h k => h.sum k e d)

theorem tendsto_rk (h : g.Rel A B q x y) :
    Tendsto (fun j => Ranked.rk (x j)) l (𝓝 (Ranked.rk y)) := by
  apply Hull.tendsto
  exact Hull.map h (fun _ => Ranked.rk) Ranked.rk
    (fun _ x y => by simpa [Real.dist_eq] using BTMetric.abs_rk_sub_le_dist x y)
    (fun x y => by simpa [Real.dist_eq] using BTMetric.abs_rk_sub_le_dist x y)
    Core.tendsto_rk

private theorem dist_sup {L : Type} [MetricSpace L] [Lattice L] [Ranked L] [BT L] [BTMetric L]
    (a b c d : L) : dist (a ⊔ c) (b ⊔ d) ≤ dist a b + dist c d :=
  (dist_triangle _ (b ⊔ c) _).trans <| add_le_add (BTMetric.dist_sup_right_le ..)
    (by rw [sup_comm b c, sup_comm b d]; exact BTMetric.dist_sup_right_le ..)

private theorem dist_inf {L : Type} [MetricSpace L] [Lattice L] [Ranked L] [BT L] [BTMetric L]
    (a b c d : L) : dist (a ⊓ c) (b ⊓ d) ≤ dist a b + dist c d :=
  (dist_triangle _ (b ⊓ c) _).trans <| add_le_add (BTMetric.dist_inf_right_le ..)
    (by rw [inf_comm b c, inf_comm b d]; exact BTMetric.dist_inf_right_le ..)

variable [GoodModelAPI]

theorem sup (h : g.Rel A B q x y) (k : g.Rel A B q x' y') :
    g.Rel A B q (fun j => x j ⊔ x' j) (y ⊔ y') :=
  Hull.map₂ h k (fun _ => (· ⊔ ·)) (· ⊔ ·) (fun _ => dist_sup) dist_sup Core.sup

theorem inf (h : g.Rel A B q x y) (k : g.Rel A B q x' y') :
    g.Rel A B q (fun j => x j ⊓ x' j) (y ⊓ y') :=
  Hull.map₂ h k (fun _ => (· ⊓ ·)) (· ⊓ ·) (fun _ => dist_inf) dist_inf Core.inf

theorem tendsto_gap (h : g.Rel A B q x y) (k : g.Rel A B q x' y') :
    Tendsto (fun j => gap (x j) (x' j)) l (𝓝 (gap y y')) :=
  h.tendsto_rk.sub (h.inf k).tendsto_rk

theorem tendsto_dist [l.NeBot] (h : g.Rel A B q x y) (k : g.Rel A B q x' y') :
    Tendsto (fun j => dist (x j) (x' j)) l (𝓝 (dist y y')) :=
  Hull.tendsto <| Hull.map₂ h k (fun _ => dist) dist
    (fun _ _ _ _ _ => dist_dist_dist_le ..) (fun _ _ _ _ => dist_dist_dist_le ..)
    Core.tendsto_dist

end Rel
end Glass
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
