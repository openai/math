module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Splitters on a length lattice

A `Fork` is an independent pair of pieces. A cut split along the fork
is just an element of the product of their down intervals. This is a
sublattice; thus elements split by any fixed family of forks form a
sublattice.

We also show complementedness passes to the closure of a meet-closed
family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof

open SharedCat

structure Fork (X : Type*) [CompleteLattice X] where
  l : X
  r : X
  dis : Disjoint l r

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    {u v u' v' x y z : X}

lemma dis_size (hd : Disjoint x y) : size (x ⊔ y) = size x + size y := by
  simpa only [hd.eq_bot, size_bot, zero_add] using size_inf_add_size_sup x y

namespace Fork

variable (s : Fork X)

def swap : Fork X := ⟨s.r,s.l,s.dis.symm⟩

abbrev span := s.l ⊔ s.r
def mix (x y) := (x ⊓ s.l) ⊔ (y ⊓ s.r)
def Splits (x : X) : Prop := s.mix x x = x

lemma proj_left (hu : u ≤ s.l) (hv : v ≤ s.r) : (u ⊔ v) ⊓ s.l = u := by
  rw [sup_inf_assoc_of_le _ hu, (s.dis.symm.mono_left hv).eq_bot, sup_bot_eq]


lemma proj_right (hu : u ≤ s.l) (hv : v ≤ s.r) : (u ⊔ v) ⊓ s.r = v := by
  rw [sup_comm]
  exact s.swap.proj_left hv hu

lemma splits_pair (hu : u ≤ s.l) (hv : v ≤ s.r) : s.Splits (u ⊔ v) := by
  rw [Splits,mix,s.proj_left hu hv,s.proj_right hu hv]

lemma splits_left (hu : u ≤ s.l) : s.Splits u := by
  simpa using s.splits_pair hu bot_le

lemma splits_right (hv : v ≤ s.r) : s.Splits v := by
  simpa using s.splits_pair bot_le hv

lemma splits_le_l (hu : s.l ≤ u) (hb : u ≤ s.span) : s.Splits u := by
  rw [Splits,mix,inf_eq_right.mpr hu,inf_comm,← sup_inf_assoc_of_le _ hu,inf_eq_right.mpr hb]

lemma splits_le_r (hu : s.r ≤ u) (hb : u ≤ s.span) : s.Splits u := by
  rw [Splits,mix,sup_comm,inf_eq_right.mpr hu,inf_comm,← sup_inf_assoc_of_le _ hu,sup_comm,
    inf_eq_right.mpr hb]

lemma plus_size (hu : u ≤ s.l) (hv : v ≤ s.r) : size (u ⊔ v) = size u + size v :=
  dis_size (s.dis.mono hu hv)

lemma pair_inf (hu : u ≤ s.l) (hv : v ≤ s.r) (hu' : u' ≤ s.l) (hv' : v' ≤ s.r) :
    (u ⊔ v) ⊓ (u' ⊔ v') = (u ⊓ u') ⊔ (v ⊓ v') := by
  symm
  refine eq_of_le_of_size_eq
    (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)) ?_
  have h := size_inf_add_size_sup (u ⊔ v) (u' ⊔ v')
  rw [sup_sup_sup_comm, s.plus_size (sup_le hu hu') (sup_le hv hv'),
    s.plus_size hu hv, s.plus_size hu' hv'] at h
  rw [s.plus_size (inf_le_of_left_le hu) (inf_le_of_left_le hv)]
  linarith [size_inf_add_size_sup u u', size_inf_add_size_sup v v']

variable {s}

lemma Splits.sup (hx : s.Splits x) (hy : s.Splits y) : s.Splits (x ⊔ y) := by
  rw [← hx, ← hy, mix, mix, sup_sup_sup_comm]
  exact s.splits_pair (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)

lemma Splits.inf (hx : s.Splits x) (hy : s.Splits y) : s.Splits (x ⊓ y) := by
  rw [← hx, ← hy, mix, mix,
    s.pair_inf inf_le_right inf_le_right inf_le_right inf_le_right]
  exact s.splits_pair (inf_le_of_left_le inf_le_right) (inf_le_of_left_le inf_le_right)

lemma Splits.size_eq (hx : s.Splits x) :
    size x = size (x ⊓ s.l) + size (x ⊓ s.r) :=
  (congrArg size hx.symm).trans (s.plus_size inf_le_right inf_le_right)

lemma Splits.left_sup (hx : s.Splits x) (hy : s.Splits y) :
    (x ⊔ y) ⊓ s.l = (x ⊓ s.l) ⊔ (y ⊓ s.l) := by
  calc
    _ = (s.mix x x ⊔ s.mix y y) ⊓ s.l := by rw [hx,hy]
    _ = _ := by
      rw [mix,mix,sup_sup_sup_comm]
      exact s.proj_left (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)


lemma Splits.right_sup (hx : s.Splits x) (hy : s.Splits y) :
    (x ⊔ y) ⊓ s.r = (x ⊓ s.r) ⊔ (y ⊓ s.r) := by
  calc
    _ = (s.mix x x ⊔ s.mix y y) ⊓ s.r := by rw [hx,hy]
    _ = _ := by
      rw [mix,mix,sup_sup_sup_comm]
      exact s.proj_right (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)

lemma mix_sup (hx : s.Splits x) (hy : s.Splits y) (hz : s.Splits z) :
    s.mix x y ⊔ z = s.mix (x ⊔ z) (y ⊔ z) := by
  rw [mix,mix,hx.left_sup hz,hy.right_sup hz, sup_sup_sup_comm (x ⊓ _) (z ⊓ _)]
  exact congrArg _ hz.symm

lemma mix_inf (hz : s.Splits z) :
    s.mix x y ⊓ z = s.mix (x ⊓ z) (y ⊓ z) := by
  calc
    _ = s.mix x y ⊓ s.mix z z := by rw [hz]
    _ = _ := by
      rw [mix,mix,mix,s.pair_inf inf_le_right inf_le_right inf_le_right inf_le_right,
        inf_inf_inf_comm x, inf_inf_inf_comm y, inf_idem, inf_idem]

end Fork


lemma comp_of_dis (hd : Disjoint x y) (h : IsComplemented (x ⊔ y)) : IsComplemented x :=
  let ⟨_, he⟩ := h
  ⟨_, hd.isCompl_sup_right_of_isCompl_sup_left he⟩

lemma portion (hc : IsComplemented x) (hx : x ≤ y) :
    ∃ z, Disjoint x z ∧ x ⊔ z = y :=
  let ⟨c, hc⟩ := hc
  ⟨c ⊓ y, hc.disjoint.mono_right inf_le_left, by
    rw [← sup_inf_assoc_of_le _ hx, hc.sup_eq_top, top_inf_eq]⟩

lemma Fork.mix_comp {s : Fork X} (hs : IsComplemented s.span)
    (hx : s.Splits x) (hy : s.Splits y)
    (cx : IsComplemented x) (cy : IsComplemented y) :
    IsComplemented (s.mix x y) := by
  have cl : IsComplemented (x ⊓ s.l) := comp_of_dis
    (s.dis.mono inf_le_right (show x ⊓ s.r ≤ _ from inf_le_right)) ((congrArg IsComplemented hx).mpr cx)
  have cr : IsComplemented (y ⊓ s.r) := comp_of_dis
    (s.dis.symm.mono inf_le_right (show y ⊓ s.l ≤ _ from inf_le_right)) (by
      rw [sup_comm]; exact (congrArg IsComplemented hy).mpr cy)
  obtain ⟨a,da,ea⟩ := portion cl inf_le_right
  obtain ⟨b,db,eb⟩ := portion cr inf_le_right
  refine comp_of_dis (y := a ⊔ b) (disjoint_iff.mpr ?_) ?_
  · rw [mix, s.pair_inf inf_le_right inf_le_right
      (le_sup_right.trans ea.le) (le_sup_right.trans eb.le),
      da.eq_bot, db.eq_bot, sup_idem]
  · rw [mix, sup_sup_sup_comm, ea, eb]
    exact hs


/-! ## Complementation in a closure -/

lemma downComp (h : IsCompl x u) (hle : y ≤ x) (hc : IsComplemented y) :
    ∃ v, IsCompl y v ∧ u ≤ v := by
  obtain ⟨z,d,e⟩ := portion hc hle
  exact ⟨z ⊔ u, d.isCompl_sup_right_of_isCompl_sup_left (by rw [e]; exact h), le_sup_right⟩

lemma upComp (h : IsCompl x u) (hle : x ≤ y) (hc : IsComplemented y) :
    ∃ v, IsCompl y v ∧ v ≤ u := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨v,hv,l⟩ := downComp (X := Xᵒᵈ) h.dual hle ⟨_,hc.dual⟩
  exact ⟨_,hv.dual,l⟩

lemma compl_size (h : IsCompl x u) : size x + size u = size (⊤ : X) := by
  rw [← dis_size h.disjoint, h.sup_eq_top]

lemma passComp (h : IsCompl x u) (hc : IsComplemented y) (hm : IsComplemented (x ⊓ y)) :
    ∃ v, IsCompl y v ∧ dist u v ≤ dist x y := by
  obtain ⟨z,d,le⟩ := downComp h inf_le_left hm
  obtain ⟨v,e,l⟩ := upComp d inf_le_right hc
  refine ⟨v,e,(dist_triangle _ z _).trans ?_⟩
  rw [dist_comm u z, dist_eq_size_sub le, dist_eq_size_sub l,
      dist_eq_dirDist_add]
  unfold dirDist
  rw [inf_comm y]
  linarith [compl_size h,compl_size d,compl_size e]


open Filter Topology

lemma closure_comp [CompleteSpace X] {s : Set X}
    (hi : ∀ a ∈ s, ∀ b ∈ s, a ⊓ b ∈ s)
    (hc : ∀ a ∈ s, IsComplemented a)
    (hx : x ∈ closure s) : IsComplemented x := by
  choose a ha hd using fun n : ℕ =>
    Metric.mem_closure_iff.mp hx ((1/2)^n) (pow_pos (by norm_num) _)
  have hta : Tendsto a atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm ..).le.trans (hd n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  let C n := {c // IsCompl (a n) c}
  have h (n) (c : C n) : ∃ d : C (n+1), dist c.val d.val ≤ dist (a n) (a (n+1)) := by
    obtain ⟨v,e,hv⟩ := passComp c.property (hc _ (ha (n+1)))
      (hc _ (hi _ (ha _) _ (ha _)))
    exact ⟨⟨v,e⟩,hv⟩
  choose f hf using h
  obtain ⟨c,hc⟩ := hc _ (ha 0)
  let u := Nat.rec (motive := C) ⟨c,hc⟩ f
  have hcu : CauchySeq (fun n => (u n).val) := by
    refine cauchySeq_of_le_geometric (1/2) 2 (by norm_num) fun n => ?_
    refine (hf n (u n)).trans ((dist_triangle _ x _).trans ?_)
    rw [dist_comm (a n)]
    have hn := hd (n+1)
    rw [pow_succ] at hn
    linarith [hd n, dist_nonneg (x := x) (y := a n)]
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨b, disjoint_iff.mpr ?_,codisjoint_iff.mpr ?_⟩
  · exact tendsto_nhds_unique (hta.inf_nhds hb)
      (tendsto_const_nhds.congr (fun n => (u n).property.inf_eq_bot.symm))
  · exact tendsto_nhds_unique (hta.sup_nhds hb)
      (tendsto_const_nhds.congr (fun n => (u n).property.sup_eq_top.symm))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof
