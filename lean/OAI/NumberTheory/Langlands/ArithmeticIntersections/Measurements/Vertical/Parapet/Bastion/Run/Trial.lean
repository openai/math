module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bastion.Run

/-!
The W:split transaction achieves its advertised effects within budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Bastion

namespace Run

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {t b : ℝ}
variable {G : Plot M w a t} {x y : M.A v t} {τ : ℝ}
variable {k : ℕ} (R : Run G b k)

def fruit (v : World D) := (M.cuts v t a).proj G.C (R.total v)

lemma support : (M.cuts v t a).On G.C (R.fruit v) :=
  CellCuts.on_proj ..

variable [Engine] [Nontrivial N] [Good M]

lemma fruit_grade (P : R.T.Active 0 v) : Grade (R.fruit v) 0 :=
  grade_proj _ _ (R.total_grade P)

lemma error (P : R.T.Active 0 v) :
    Grade (G.value (R.total v) - G.value (R.fruit v)) (b+1) := by
  refine G.error P.le (R.total_grade P) (R.fruit_grade P) ?_
  rw [fruit,total,map_sum,← Finset.sum_sub_distrib]
  exact grade_sum fun j _ => by simpa only [add_zero] using R.part_off P j

lemma test (P : R.T.Done R.head 0 v) : G.Test (R.fruit v) b := by
  have h : Grade (G.value (R.total v)) b := by simpa using R.from_head P
  refine ⟨R.fruit_grade P.toActive,R.support,?_⟩
  simpa using (((R.error P.toActive).mono (by linarith)).symm.add h)

open Topology

lemma afford_head (g : G.Healthy) (P : R.T.Active 0 v) :
    v.Afford (R.head 0) (G.charge b) := by
  refine bid_afford ((R.legal _).extend P.over) (fun r hr => ?_)
  rw [G.charge_eq] at hr
  have t := (show ContinuousAt (fun x => x * (Λ Plane).real (G.C.dilate G.n)) b by fun_prop).eventually (gt_mem_nhds hr)
  obtain ⟨d,hd,hd',cost⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (lt_add_one b)).and t).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi b)))).exists
  change b < d at hd
  have nc : ¬(G.C.dilate G.n).IsCentral := by simpa using G.nc
  obtain ⟨u,h,e⟩ := Good.upgrade _ nc (g P.le R.support) (G.integral P.le (R.fruit_grade P)) d
    (k := r) (by rw [sub_zero,max_eq_left (R.pos.trans hd).le]; exact cost)
  change v.Cost u r at h
  have total : Grade (M.map h.le (G.value (R.total v))) d := by
    have z := grade_map h.le ((R.error P).mono hd'.le)
    rw [map_sub] at z
    simpa using z.add e
  obtain ⟨l,y⟩ := R.data P.over
  rw [← y,G.map P.le,Good.map_val h.le l] at total
  have z := (G.val_raw_iff (P.le.trans h.le) (l.extend h.le) d).mpr total
  refine ⟨_,h,z.full _ ?_⟩
  simpa using hd

theorem bounds (g : G.Healthy) : R.T.Bounds R.head (G.lo b k) (G.hi b k) :=
  Rig.bounds R.lower (R.ready.upper M (fun _ => R.afford_head g))


theorem attempts (g : G.Healthy) : G.Attempts := by
  intro b hb r hr
  obtain ⟨k,hk⟩ := G.small_gap hb hr
  obtain ⟨T,h⟩ := Rig.exists_ready w a (G.rack b k)
  let R : Run G b k := ⟨T,h,hb⟩
  exact ⟨_,((R.bounds g).cost R.addon).mono hk.le,_,R.test (R.addon.done le_rfl)⟩

end Run

end Bastion

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
