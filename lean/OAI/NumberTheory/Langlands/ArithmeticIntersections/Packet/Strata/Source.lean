module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Sample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Backed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Stage
import OAI.NumberTheory.Langlands.ArrayCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.MobileAction

/-!
# Sampling from a stage with corroborated layers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Space}
  {ι : Type} [LinearOrder ι] {T : Stage G ι S}

/-- Stage layers for all horizons. Also permanence of the good cell
predicate. -/
structure Source (T : Stage G ι S) where
  layer {i j : ι} (h : i < j) (c : Cell G) : Layer S
  same {i j : ι} (h : i < j) (c : Cell G) (d) :
    Same (layer h c d) (T.horizon j i c d)
  good (g : Sym) {p a c} : T.good p a c → T.good (g • p) a c

namespace Source

theorem exists_of_backed
    (hb : ∀ i j, i < j → ∀ c, Backed (fun d => T.horizon j i c d))
    (hg : ∀ g : Sym, ∀ p a c, T.good p a c → T.good (g • p) a c) :
    Nonempty (Source T) := by
  choose L hL using hb
  exact ⟨⟨L _ _, hL _ _, fun g => hg g _ _ _⟩⟩

variable (R : Source T) (s : Sample G) {i j : ι} (h : i < j)

theorem scale (b : Bin G) (d) :
    (s.mix (R.layer h) b d).scale = s.mass b * d :=
  s.scale _ _ _ fun c => (R.same h c d).scale.trans (T.scale h c d.coe_nonneg)

theorem rect (b : Bin G) (d) : (s.mix (R.layer h) b d).Rect := by
  intro x y p q hpq
  rw [← RankPP.Window.bonus_zero_iff_rect, s.bonus]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun c _ => ?_
  rw [(R.same h c d).bonus, S.smul_cols, S.smul_rows, RankPP.Window.bonus_zero_iff_rect]
  exact T.rect h c d.coe_nonneg _ _ (hpq.smul _)

theorem early (p : Pack) (u v : Strip G) {a : ℝ}
    (hu : u.age ≤ a) (hv : v.age ≤ a) (gu : T.good p a u.cell) (gv : T.good p a v.cell)
    (b : Bin G) {d : ℝ≥0} (hd : 0 < d) (hm : b.Early u v d) :
    (s.mix (R.layer h) b d).sp (T.slot p (.single i u.profile)) ≤
      (s.mix (R.layer h) b d).sp (T.slot p (.single j v.profile)) := by
  intro k
  rw [s.sp, s.sp, ← T.slot_smul, ← T.slot_smul, (R.same h k.2 d).inc]
  have hb := closure_mono (s.mem_sub.mp k.2.property).2
  exact T.early h _ _ _ hu hv (R.good _ gu) (R.good _ gv) _ hd
    ⟨fun z hz => hm.1 z (hb hz), hm.2⟩

theorem late (p : Pack) (u v : Strip G) {a : ℝ}
    (hu : u.age ≤ a) (hv : v.age ≤ a) (gu : T.good p a u.cell) (gv : T.good p a v.cell)
    (b : Bin G) {d : ℝ≥0} (hd : 0 < d) (hm : b.Late u v d) :
    (s.mix (R.layer h) b d).sp (T.slot p (.single j u.profile)) ≤
      (s.mix (R.layer h) b d).sp (T.slot p (.single i v.profile)) := by
  intro k
  rw [s.sp, s.sp, ← T.slot_smul, ← T.slot_smul, (R.same h k.2 d).inc]
  have hb := closure_mono (s.mem_sub.mp k.2.property).2
  exact T.late h _ _ _ hu hv (R.good _ gu) (R.good _ gv) _ hd
    ⟨fun z hz => hm.1 z (hb hz), hm.2⟩

theorem pays (j : ι) {K : Type} [Fintype K] (i : K → ι)
    (b : K → Bin G) (d : K → ℝ≥0) (h : ∀ k, i k < j)
    (hd : Pairwise fun k l => i k = i l → Disjoint (b k).set (b l).set) :
    (T.gauge j).Pays (fun _ => 1) (fun k => s.mix (R.layer (h k)) (b k) (d k)) := by
  intro a p q
  let f (g : s.sym) := ∑ k, ∑ c : s.sub (b k),
    (T.horizon j (i k) c (d k)).bonus ((g : Sym) • p) ((g : Sym) • q)
  obtain ⟨g, _, hg⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hav : (∑ k, 1 * (s.mix (R.layer (h k)) (b k) (d k)).bonus p q) ≤ f g := by
    have e k (c : Cell G) := (R.same (h k) c (d k)).bonus (a := a)
    simp only [one_mul, s.bonus, ← Finset.mul_sum, e]
    rw [Finset.sum_comm, ← s.avg_const (f g)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hg) s.wt_pos.le
  apply le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hav))
  let J := Σ k, s.sub (b k)
  have dis : Pairwise fun (x y : J) =>
      i x.1 = i y.1 → Disjoint x.2.val.set y.2.val.set := by
    rintro ⟨k, c⟩ ⟨l, r⟩ hn he
    obtain ⟨hc, cb⟩ := s.mem_sub.mp c.property
    obtain ⟨hr, rb⟩ := s.mem_sub.mp r.property
    by_cases hkl : k = l
    · subst l
      apply s.disj hc hr
      intro e
      have : c = r := Subtype.ext e
      subst r
      exact hn rfl
    exact (hd hkl he).mono cb rb
  have pay := T.pays j (fun x : J => i x.1) (fun x => x.2.val) (fun x => d x.1)
    (fun x => h x.1) (fun x => (d x.1).coe_nonneg) dis ((g : Sym) • p) ((g : Sym) • q)
  rw [← S.smul_sup, ← S.smul_inf, Fintype.sum_sigma] at pay
  simpa only [one_mul, Space.Gauge.val_smul] using pay

end Source
end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
