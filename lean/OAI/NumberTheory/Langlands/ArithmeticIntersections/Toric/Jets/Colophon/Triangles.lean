module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon.Harmony

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.Shutter.Curtain
import OAI.NumberTheory.Langlands.RankMonoHom

/-!
# Triangles in age and jet depth

Specialization preserves their rectangular generators, including taking
their supremum. This lets us deduce the triangle change rule from the slab
inclusion in `Jets.Laws`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon
open scoped Ac

open Filter Topology
open scoped RankMetric

section

variable {X Y : Type*} [CompleteLattice X] [CompleteLattice Y]
  [Ranked X] [Ranked Y] [CutOK X]
  [MetricSpace X] [MetricSpace Y] [RankMetric X] [RankMetric Y]


private lemma stairs {ι : Type*} [LinearOrder ι] (r : RankMono X Y)
    (c : Continuous r) (A B : ι → X) (ma : Monotone A) (mb : Antitone B)
    (meet : ∀ i j, r (A i ⊓ B j) = r (A i) ⊓ r (B j))
    {V} (h : ∀ i, r (A i) ⊓ r (B i) ≤ V) :
    r (⨆ i, A i ⊓ B i) ≤ V := by
  let f i := A i ⊓ B i
  have fin (s : Finset ι) : r (s.sup f) ≤ V := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert j s hi ih =>
      rw [Finset.sup_insert]
      have g : r (f j) ≤ V := (meet j j).trans_le (h j)
      rcases s.eq_empty_or_nonempty with rfl|ns
      · simpa using g
      rw [(r.map_sup_iff_map_inf ..).mpr ?_]
      · exact sup_le g ih
      apply le_antisymm (r.monotone.map_inf_le ..)
      let i := s.max' ns
      have mem : i ∈ s := s.max'_mem _
      have le := (hi i mem).le
      have sub : s.sup f ≤ A i := Finset.sup_le fun k hk => inf_le_left.trans
        (ma (s.le_max' k hk))
      refine le_trans (b := r (A i ⊓ B j)) ?_ (r.monotone (le_inf (inf_le_inf (ma le) le_rfl)
        ((inf_le_inf le_rfl (mb le)).trans (Finset.le_sup (f:=f) mem))))
      rw [meet i j, inf_comm (r (A i))]
      exact inf_le_inf (r.monotone inf_le_right) (r.monotone sub)
  have lim := tendsto_atTop_iSup (f:=fun s : Finset ι => s.sup f) (fun _ _ => Finset.sup_mono)
  refine le_trans (r.monotone ?_) (le_of_tendsto ((c.tendsto _).comp lim) (Eventually.of_forall fin))
  exact iSup_le fun i => le_iSup_of_le ({i} : Finset ι) (by simp [f])

private lemma open_stairs (r : RankMono X Y) (c : Continuous r)
    {H : ℝ} (A B : ℝ → X) (ma : MonotoneOn A (Set.Ioc 0 H)) (mb : Monotone B)
    (cb : Continuous B)
    (meet : ∀ i ∈ Set.Ioc 0 H, ∀ j, r (A i ⊓ B j) = r (A i) ⊓ r (B j))
    (t) {k} (pos : 0 < k) :
    r (⨆ i ∈ Set.Ioc 0 H, A i ⊓ B ((t-i)/k)) =
      ⨆ i ∈ Set.Ioc 0 H, ⨆ d, ⨆ (_ : i + k*d < t), r (A i) ⊓ r (B d) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => iSup₂_le fun d hd => ?_)
  · rw [← iSup_subtype'']
    apply stairs r c (fun i : Set.Ioc 0 H => A i) (fun i => B ((t-i)/k))
      (fun i j => ma i.2 j.2)
      (fun i j le => mb (div_le_div_of_nonneg_right (sub_le_sub_left (show i.val ≤ j.val from le) _) pos.le))
      (fun i j => meet i i.2 _)
    intro i
    have g : Continuous (fun d => r (A i) ⊓ r (B d)) :=
      continuous_const.inf (c.comp cb)
    apply le_of_tendsto ((g.tendsto ((t-i)/k)).mono_left (nhdsWithin_le_nhds (s:=Set.Iio ((t-i)/k))))
    filter_upwards [self_mem_nhdsWithin] with d (hd : d < (t-i)/k)
    exact le_iSup₂_of_le (i:ℝ) i.2 (le_iSup₂_of_le d
      (by linarith [(lt_div_iff₀ pos).mp hd]) le_rfl)
  · rw [←meet i hi]
    exact r.monotone (le_iSup₂_of_le i hi
      (inf_le_inf le_rfl (mb ((le_div_iff₀ pos).mpr (by linarith)))))

end

variable {B : Base} {L : ℝ} {J : Jets B L} (h : J.Laws)
  {a : Shape} {I K : Box L} {w : ℝ}
include h

lemma extend_age (hk : K ≤ I) (band : K.band = I.band) {u} (hu : u ≤ K.age) :
    ((J.tape a).resG I K w).push (J.age a K w u) = J.age a I w u := by
  unfold age
  split
  next pos =>
    let U : Box L := ⟨K.band,u,pos⟩
    rw [← band]
    rw [←Mor.range_seq]
    unfold ETape.resG
    rw [Arith.Bundle.map_seq_map,(h.tape a).res_res w hk (show U ≤ K from ⟨le_rfl,hu⟩)]
  simp

lemma age_mono {s t} (le : s ≤ t) (hi : t ≤ I.age) :
    J.age a I w s ≤ J.age a I w t := by
  rcases lt_or_ge 0 s with p|n
  · have pt := p.trans_le le
    let K : Box L := ⟨I.band,t,pt⟩
    rw [← extend_age h (show K ≤ I from ⟨le_rfl,hi⟩) rfl le]
    conv_rhs => rw [age,dite_eq_left pt]
    exact Mor.push_le_range ..
  rw [age,dite_eq_right (not_lt.mpr n)]
  exact bot_le

variable [B.Valid]

lemma tri (i p d) {k} (pos : 0 < k) :
    J.pkt a I w i p d ≤ J.triangle a I w i p k (I.age + k*d) := by
  have e : J.age a I w I.age = ⊤ := by
    rw [age,dite_eq_left I.pos]
    simp [ETape.resG,(h.tape a).res_self]
  refine le_iSup₂_of_le I.age (show I.age ∈ Set.Ioc 0 I.age from ⟨I.pos,le_rfl⟩) ?_
  rw [e, top_inf_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ pos.ne']

variable [Arith.HaveCanSpec]

lemma openness : J.OpenRule where
  triangle a I w i p t _ pos :=
    open_stairs (RankMono.id _) continuous_id (J.age a I w) (J.pkt a I w i p)
      (fun _ _ _ mt le => age_mono h le mt.2) (h.mono ..)
      (packet_cont h ..) (fun _ _ _ => rfl) t pos
  sp_triangle v _ _ a I w i p t _ hp xy ov pos :=
    open_stairs (spec v _ _ J a I w)
      ((B.place _ (.finite v)).canSpec.continuous_sp ..)
      (J.age a I w) (J.pkt a I w i p)
      (fun _ _ _ mt le => age_mono h le mt.2) (h.mono ..)
      (packet_cont h ..)
      (fun u hu d => (specialized h v hp xy (J.age a I w u)
        (.inr ⟨⟨I.band,u,hu.1⟩,⟨le_rfl,hu.2⟩,dite_eq_left hu.1⟩)).inf_base i d ov)
      t pos

variable {F : LField} (v : FinPlace F) {x y : ℝ} (hp : 5 ≤ v.p.val) (xy : x ≤ y)
include hp xy

lemma move (i) {p q : Site} {s d d' r : ℝ} (ov : p.Over F) (ow : q.Over F)
    (pos : 0 < Site.contact v p q) (hs : s ∈ Set.Ioc 0 I.age) (hr : 0 ≤ r) (le : r ≤ s)
    (time : y-x ≤ I.band.lower * ((d'-d)*Site.contact v p q - (s-r)*logPrime v.p)) :
    J.sp v x y (J.age a I w s) ⊓ J.sp v x y (J.pkt a I w i p d) ≤
      J.sp v x y (J.age a I w r) ⊔ J.sp v x y (J.pkt a I w i q d') := by
  let K : Box L := ⟨I.band,s,hs.1⟩
  have hk : K ≤ I := ⟨le_rfl,hs.2⟩
  rw [show J.age a I w s = J.part a I w K from dite_eq_left hs.1,sp_part_inf h v hp xy _ _ _ hk ov]
  refine le_trans ((J.resLocal v x y a I K w).push_mono
    (h.slab v a K w i hp xy ov ow pos hr le time)) ?_
  rw [Mor.push_sup, ← sp_part_inf h v hp xy _ _ _ hk ow]
  exact sup_le_sup
    ((B.place F (.finite v)).canSpec.push_sp_le x y _ _ _ (extend_age h hk rfl le).le) inf_le_right


lemma triangle_change (i) {p q : Site} {k t t'}
    (ov : p.Over F) (ow : q.Over F) (pos : 0 < k)
    (slope : k * logPrime v.p ≤ Site.contact v p q)
    (duration : k * (y - x) ≤ (t' - t) * I.band.lower * Site.contact v p q) :
    J.sp v x y (J.triangle a I w i p k t) ≤ J.sp v x y (J.triangle a I w i q k t') := by
  let L := Site.contact v p q
  have g : 0 < logPrime v.p := Real.log_pos (by exact_mod_cast v.p.property.one_lt)
  have c : 0 < L := (mul_pos pos g).trans_le slope
  rw [(openness h).sp_triangle v a I w i p t hp xy ov pos]
  refine iSup₂_le fun s hs => iSup₂_le fun d hd => ?_
  let R := spec v x y J a I w
  let A u := R (J.age a I w u)
  let B' u := R (J.pkt a I w i q ((t'-u)/k))
  let U := A s ⊓ R (J.pkt a I w i p d)
  have m : 0 < t - (s + k*d) := sub_pos.mpr hd
  have zero : A 0 = ⊥ := by simp [A,age]
  have small (r z : ℝ) (p0 : 0 ≤ r) (rz : r ≤ z) (zs : z ≤ s)
      (gap : z-r < t - (s+k*d)) : U ≤ A r ⊔ B' z := by
    refine move h v hp xy i ov ow c hs p0 (rz.trans zs) ?_
    apply le_of_mul_le_mul_left _ pos
    refine duration.trans ?_
    rw [mul_comm (t'-t),mul_assoc,mul_left_comm k]
    apply mul_le_mul_of_nonneg_left _ I.band.lower_pos.le
    rw [mul_sub, ← mul_assoc, mul_sub, mul_div_cancel₀ _ pos.ne']
    have le : s-r ≥ 0 := sub_nonneg.mpr (rz.trans zs)
    unfold L at c
    linarith only [mul_le_mul_of_nonneg_left slope le, mul_le_mul_of_nonneg_right gap.le c.le]
  refine Shutter.curtain A B' hs.1.le
    (fun _ le hi => R.monotone (age_mono h le (hi.trans hs.2)))
    (fun _ le _ => R.monotone (h.mono _ _ _ _ _
      (div_le_div_of_nonneg_right (sub_le_sub_left le _) pos.le)))
    m small ?_ inf_le_left ?_
  · simpa [zero] using! small 0 0 le_rfl le_rfl hs.1.le (by simpa using m)
  · intro r p0 le
    rcases p0.eq_or_lt with rfl|p'
    · rw [zero,bot_inf_eq]; exact bot_le
    have hi := le.trans hs.2
    exact ((specialized h v hp xy (J.age a I w r)
      (.inr ⟨⟨I.band,r,p'⟩,⟨le_rfl,hi⟩,dite_eq_left p'⟩)).inf_base i _ ow).ge.trans
      (R.monotone (le_iSup₂_of_le r (show r ∈ Set.Ioc 0 I.age from ⟨p',hi⟩) le_rfl))

omit hp xy

lemma extra : J.Extra where
  cont := packet_cont h
  rank := packet_rank h
  part_inf _ _ _ _ := part_inf h
  sp_part_inf v _ _ _ _ _ _ i p d hp xy := sp_part_inf h v hp xy i p d
  harmony _ _ _ := harmonic h
  sp_harmony v _ _ _ _ _ A hp xy := sp_harmonic h v hp xy A
  pkt_triangle _ _ _ := tri h
  triangle_change v _ _ _ _ _ i _ _ _ _ _ hp xy := triangle_change h v hp xy i

omit [B.Valid] [Arith.HaveCanSpec] in
lemma rect_rational (a I w s P d) : (J.S a I w).Rational (J.rect a I w s P d) := by
  induction s using Finset.induction_on with
  | empty => simp [rect]
  | insert i s _ ih =>
    rw [rect,Finset.inf_insert]
    exact (h.rational ..).inf ih

lemma exactness : J.Exactness where
  toOpenRule := openness h
  rational := rect_rational h
  intersections A s P d ok := ((ordinary h A ok).intersections s P d (by simp)).symm
  sp_joint v _ _ _ _ _ A hp xy := joint h v hp xy A

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon
