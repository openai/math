module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Pad
import OAI.NumberTheory.Langlands.CutMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact

/-!
# Recovery descends to the cap
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
open scoped ENNReal

namespace Duet
variable {K : WordKit} {u v : Word} {h : K.Height}
variable {T : K.Stabilization} {i : u.Placement} {j : v.Placement}

variable {S : Space}

private theorem discount {g : S.Gauge} {X A B : Cut S} (p : g.Paid X)
    (a : g.Flat A) (b : g.Flat B) (d : Disjoint A B)
    (e : X ⊓ A ⊔ X ⊓ B = X) :
    g.cash X ≤ g.cash (X ⊔ A) + g.cash (X ⊓ A) := by
  have meet : (X ⊔ A) ⊓ B = X ⊓ B := by
    have f : X ⊔ A = X ⊓ B ⊔ A :=
      le_antisymm (sup_le (e.ge.trans (sup_le
        (inf_le_right.trans le_sup_right) le_sup_left)) le_sup_right)
        (sup_le_sup inf_le_left le_rfl)
    rw [f, sup_inf_assoc_of_le _ (inf_le_right : X ⊓ B ≤ B), d.eq_bot, sup_bot_eq]
  have k := (p.sup (g.paid_flat a)).submod (g.paid_flat b)
  have j := (p.inf (g.paid_flat a)).submod (p.inf (g.paid_flat b))
  rw [meet, g.cash_flat b, add_zero] at k
  rw [e] at j
  exact (le_add_of_nonneg_right (g.cash_nonneg _)).trans (j.trans (by
    rw [add_comm]
    exact add_le_add ((le_add_of_nonneg_left (g.cash_nonneg _)).trans k) le_rfl))

theorem Cap.discount (d : Disjoint i.range j.range) (C : Cap h v)
    {X : Cut T.space} (s : Supports i.range X) (b : X ≤ Cut.unit) (p : (T.gauge h).Paid X) :
    (T.gauge h).cash X ≤
      (T.gauge h).cash (X ⊔ dot T j C.cell) + C.scale * (T.gauge h).cash X := by
  obtain ⟨z, f, dis, eq⟩ := C.split
  rw [← C.pad_cash d s b]
  refine Duet.discount p (C.dot_split T j).flat (dot_flat T h j z f) ?_ ?_
  · rw [disjoint_iff, ← dot_meet, dis.eq_bot, dot_bot]
  · rw [meet_tensor b (dot_le ..), meet_tensor b (dot_le ..),
      ← Cut.tensor_sup (dot_bare _) (dot_bare _)
        (active_apart d s _).symm (active_apart d s _).symm,
      ← dot_join, eq, dot_top, Cut.tensor_unit]

private theorem local_floor {g : S.Gauge} {X : Cut S} (p : g.Paid X)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ Y, dist Y X < δ → ∀ c, Pays (g.cut Y) c → g.cash X ≤ c + ε := by
  rcases le_or_gt (g.cash X) ε with le|gt
  · exact ⟨1, one_pos, fun _ _ _ pay => le.trans (le_add_of_nonneg_left pay.nonneg)⟩
  have pos := sub_pos.mpr gt
  have lt : ENNReal.ofReal (g.cash X - ε) < g.cut X :=
    (ENNReal.ofReal_lt_ofReal_iff (he.trans gt)).mpr (sub_lt_self _ he) |>.trans_eq p.ofReal
  obtain ⟨δ, d, k⟩ := Metric.eventually_nhds_iff.mp (g.cut_objective.lsc X _ lt)
  exact ⟨δ, d, fun Y near c pay => sub_le_iff_le_add.mp
    ((ENNReal.ofReal_le_ofReal_iff pay.nonneg).mp ((k near).le.trans pay.le))⟩

private theorem add_base {X : Cut T.space} {lo : Row K u} {c : ℝ}
    (p : Prints T h i (fun _ => True) X c) (f : h u lo = 0) (le : dot T i lo ≤ X) :
    Prints T h i (lo ≤ ·) X c := by
  intro ε he
  obtain ⟨x, _, near, pay⟩ := p ε he
  refine ⟨x ⊔ lo, le_sup_right, ?_, pay.sub ?_⟩
  · have k := Cut.dist_sup_le (dot T i x) X (dot T i lo) (dot T i lo)
    rw [← dot_join, sup_eq_left.mpr le, dist_self, add_zero] at k
    exact k.trans near
  · have k := (h u).submod x lo
    rw [f, add_zero] at k
    exact le_self_add.trans k

theorem Cap.print (d : Disjoint i.range j.range) (C : Cap h v)
    {lo : Row K u} (flo : h u lo = 0)
    {X : Cut T.space} (s : Supports i.range X) (b : X ≤ Cut.unit)
    (le : dot T i lo ≤ X) (p : (T.gauge h).Paid X)
    (pr : Press T h (i.pair j d) X) :
    Prints T h (i.pair j d) (C.valid lo) (X ⊓ dot T j C.cell)
      (C.scale * (T.gauge h).cash X) := by
  intro ε he
  let loc := i.pair j d
  obtain ⟨δ, hd, k⟩ := local_floor
    (p.sup ((T.gauge h).paid_flat (C.dot_split T j).flat)) _ (half_pos he)
  have f : h (u.pair v) (K.cyl (u.inl v) lo) = 0 :=
    le_antisymm ((h.cyl_le ..).trans_eq flo) bot_le
  obtain ⟨η, hy, lt⟩ := exists_between (lt_min hd (half_pos he))
  obtain ⟨lt1, lt2⟩ := lt_min_iff.mp lt
  obtain ⟨x, xl, near, px⟩ :=
    add_base (pr p) f (by rw [dot_cyl]; exact le) η hy
  let a := K.cyl (u.inr v) C.cell
  have da : dot T loc a = dot T j C.cell := dot_cyl ..
  have fee := (h (u.pair v)).submod x a
  rw [show h (u.pair v) a = 0 from le_antisymm
      ((h.cyl_le ..).trans_eq C.flat) bot_le, add_zero] at fee
  obtain ⟨c, r, pay, raw, cheap⟩ := (px.sub fee).split
  have low := k (dot T loc (x ⊔ a)) (by
    rw [dot_join, da]
    refine (Cut.dist_sup_le ..).trans_lt ?_
    rw [dist_self, add_zero]
    exact near.trans_lt lt1) c (pay.atDot T loc)
  refine ⟨x ⊓ a, ⟨inf_le_inf xl le_rfl, ?_⟩, ?_, raw.mono ?_⟩
  · rw [pad, RawPP.Hom.app_top, top_inf_eq]
    exact inf_le_right
  · change dist (dot T loc _) _ ≤ _
    rw [dot_meet, da]
    refine (Cut.dist_inf_le ..).trans ?_
    rw [dist_self, add_zero]
    exact near.trans (lt2.trans (half_lt_self he)).le
  · linear_combination cheap + low + C.discount d s b p + lt2.le

end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
