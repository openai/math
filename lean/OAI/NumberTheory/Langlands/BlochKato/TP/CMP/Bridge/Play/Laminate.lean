module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bridge.Play.Tracer
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Bite
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.PolyRoom
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.WinRoom

/-!
# Laminating quantitative slot bounds
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC


open Cello Function

namespace Bridge.Play

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {W : Nominal E.R} {B : Album W} {F : Coef → Fabric E.R (Paint K)}
variable {A : Affix F B} {M : Coef} {α : Dye M}
variable {b : ℕ → ℝ} {S : Finset VPlace} {h : ℝ}
variable (p : Play A α b S h)
variable {I J : Finset ℕ} {r : ℕ} {d e : ℝ} {w v u : Windows}

include p in
private lemma card_one : (1 : ℝ) ≤ S.card := by
  exact_mod_cast Finset.card_pos.mpr p.nonempty

lemma charge_dp (d) : charge (p.dp d) = S.card * d := by
  classical
  have e : p.dp d = ∑ v ∈ S, Finsupp.single v d := by
    rw [p.dp_eq]
    ext
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp [e]

lemma le_charge_dp (n : 0 ≤ d) : d ≤ charge (p.dp d) := by
  rw [charge_dp]
  exact le_mul_of_one_le_left n (card_one p)

private lemma shrink_good {a : Cello.Test} (l : I ⊆ J) (g : a.Good J r w) : a.Good I r w :=
  ⟨⟨fun i hi => g.unit i (l hi), (Nat.cast_le.mpr (Finset.card_le_card l)).trans g.size⟩,
    fun i hi => g.win i (Finset.erase_subset_erase r l hi)⟩

private lemma shrink_paired {a : Cello.Test} (l : I ⊆ J) (g : a.Paired J r w v) :
    a.Paired I r w v :=
  ⟨shrink_good l g.upper, shrink_good l g.lower,
    fun i hi => g.le i (Finset.erase_subset_erase r l hi)⟩

private lemma weight_nn (le : Thinner I r v w) : 0 ≤ weight I r w v :=
  Finset.prod_nonneg fun i hi => sub_nonneg.mpr (Win.mass_mono (le i hi))

private lemma warm_of_surj {R : Type} [Ring R] {X Y : DC R} {f : X ⟶d Y}
    (n : Y.Nonneg) (s : Surjective (f.H 0)) : Surjective (f.cycles 0) := by
  intro y
  obtain ⟨x,hx⟩ := s (Y.mkH 0 y)
  obtain ⟨x,rfl⟩ := X.mkH_surjective 0 x
  exact ⟨x,n.inj hx⟩

private lemma cold_of_pure {R : Type} [Ring R] {X : DC R} (n : X.Nonneg) (h : X.Pure 1) :
    Subsingleton (X.cycles 0) := by
  have : Subsingleton (X.H 0) := h 0 (by decide)
  exact n.inj.subsingleton

open Clutch

lemma lights {G : Fabric E.R (Paint K)} (n : G.Pos) (gaps : Gaps G)
    (reg : ∀ k, Forest (shortRoad K) k → G.Reg k)
    {ν} (bite : Bite G b ν) : Lights G where
  gaps := gaps
  reg := reg _
  warm {X Y} s := by
    obtain ⟨T,t⟩ := bite.hot s
    refine ⟨-T, fun d hd => ?_⟩
    have hh : ∀ f : G.To (X.cut K) (-drip K X.root d) (Y.cut K) (-drip K Y.root d),
        Surjective (f.map.cycles 0) :=
      fun _ => warm_of_surj (n.slot _ _) (t d hd)
    rwa [s.root] at hh

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma wear {a : Cello.Test} (hr : r ∈ I) {C : Set (Seam K)}
    {k} (hk : k ≤ a.k) (hm : 1 ≤ a.M) (h : Runs C a.L k a.M)
    (g : a.Paired I r w v) : Wear a.b C a.M (fan hr w) v := by
  have l {u : Win} (s : a.Small u) : Clipped a.L k a.M u := ⟨s.range, s.jet.lower hk⟩
  refine ⟨g.le, ?_, fun i hi => (g.upper.unit i hi).le.trans hm, h.zero,
    fun _ hi => h.run (l (g.lower.win _ hi)),
    fun _ hi => h.run (l (g.upper.win _ hi)),
    fun _ hi => h.sub (l (g.upper.win _ hi)) (l (g.lower.win _ hi))⟩
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset ..))) g.upper.size

private lemma critical_patch {G : Fabric E.R (Paint K)}
    {ν P T : ℝ} {C} {D} (te : Teeth G b ν C P T D)
    {I' J'} (f : Flag I J I' J' r w v)
    (g : Wear b C P (fan (f.il f.rooted) w) v) (unit : ∀ i ∈ J', b i = 1) :
    Patch G
      (bite K (fan f.rooted w) v D)
      (bite K (fan (f.ij f.rooted) w) v D)
      (bite K (fan (f.ik f.rooted) w) v D)
      (bite K (fan (f.il f.rooted) w) v D) 1 := by
  rcases f with ⟨i,j,hr,ne,ni,nj,mi,mj,vi,vj,rfl,rfl,rfl⟩
  exact te.critical (X := fan hr w) ne ni nj
    (mi.trans (unit _ (by simp)).symm) (mj.trans (unit _ (by simp)).symm) g vi vj

private lemma price {ν T t : ℝ} (nn : 0 ≤ ν) (nt : 0 ≤ t) (bd : ν * (S.card+1) ≤ t)
    (le : Thinner I r v w) (unit : ∀ i ∈ I, b i = 1)
    (hr : r ∈ I) (ht : T ≤ t) (hd : t ≤ d) :
    ν * (jaw K (fan hr w) v).weight b * (charge (p.dp d) + T) ≤ t*(1+d)*weight I r w v := by
  have one : ∏ i ∈ (fan hr w).face, b i = 1 := Finset.prod_eq_one unit
  rw [Clutch.jaw_weight, one, div_one, p.charge_dp, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (weight_nn le)
  calc
    _ ≤ ν * (S.card+1) * d := by
      rw [mul_assoc, add_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (ht.trans hd)) nn
    _ ≤ _ := mul_le_mul bd (le_add_of_nonneg_left zero_le_one) (nt.trans hd) nt

variable [SysAPI]
variable {ν : ℝ} (pos : (F M).Pos) (tr : (F M).Triangles) (nn : 0 ≤ ν)
  (law : Bite (F M) b ν)
include pos tr nn law

private lemma crackle {L P : ℝ} {k k' : ℕ} (hk : k' ≤ k) (hp : 1 ≤ P)
    {C T} (nT : 0 ≤ T) (room : Room (F M) b C P T) (runs : Runs C L k' P)
    {t} (ht : T ≤ t) (bd : ν * (S.card+1) ≤ t) (g : p.Trace L P k t) :
    Crackle p.scope ⟨b,h,L,k,P⟩ t := by
  let a : Cello.Test := ⟨b,h,L,k,P⟩
  have nt := nT.trans ht
  have te {d} (hd : t ≤ d) : Teeth (F M) b ν C P T (p.dp d) :=
    law.teeth room nT _ ((ht.trans hd).trans (p.le_charge_dp (nt.trans hd)))
  have worn {I r} (hr : r ∈ I) {w v} (hw : a.Paired I r w v) :
      Wear b C P (fan hr w) v := wear hr hk hp runs hw
  have soc {I r} (hr : r ∈ I) {w v} (hw : a.Paired I r w v)
      {d} (hd : t ≤ d) : p.Socket hr w v d (bite K (fan hr w) v (p.dp d)) := by
    have c := (te hd).chew (worn hr hw)
    exact p.socket (fun i hi => (hw.upper.win i hi).short) hw.le
      (bite_inc ..) c.inj c.range
  constructor
  · intro I r hr v w u hw hu le d e hd de
    have pair : a.Paired I r u v := ⟨hu,hw.lower,hw.le.trans le⟩
    have shr : (fan hr w).Shrink (fan hr u) := ⟨rfl,rfl,le⟩
    have inside : Inside (fan hr w) v := hw.le
    exact (soc hr hw hd).raise (soc hr pair (hd.trans de)) le de
      (lower_inc _ inside shr (p.mono de)) (law.lower inside shr (p.mono de))
  · intro I r hr v w hw d hd
    exact (soc hr hw hd).length.trans (((te hd).length (worn hr hw)).trans
      (ENNReal.ofReal_le_ofReal (p.price nn nt bd hw.le hw.upper.unit hr ht hd)))
  · intro I J I' J' r w v f hw d hd
    exact Socket.critical f
      (soc _ (shrink_paired f.il hw) hd)
      (soc _ (shrink_paired f.jl hw) hd)
      (soc _ (shrink_paired f.kl hw) hd)
      (soc _ hw hd)
      (critical_patch (te hd) f (worn _ hw) hw.upper.unit)
  · intro I r hr w hw i hi l z m sp hl hr' hm d hd
    refine g.detect nt ?_ hr hw hi sp hl hr' hm hd
    intro I r hr w hw d hd
    exact cold_of_pure (pos.slot _ _) ((te hd).pure (worn hr ⟨hw,hw,.refl⟩))
  · intro I J ij r s hr hs ne w v u hw hu path d e hd he lag guard
    exact g.death tr hr hs ne hu path (nt.trans he) guard (soc hr hw hd)

lemma brittle (l : Lights (F M)) (bk : A.Brokers) (poly : PolyRoom (F M) b) :
    Brittle p.scope b h := by
  refine ⟨p.clear, ?_⟩
  intro L hL
  obtain ⟨k,c,hc,slots⟩ := poly.win L hL
  obtain ⟨d,-,traces⟩ := p.traces bk l hL
  let a := max c (max d (ν * (S.card+1)))
  have ca : c ≤ a := le_max_left ..
  have da : d ≤ a := le_max_of_le_right (le_max_left ..)
  have nc := zero_le_one.trans hc
  have na := nc.trans ca
  refine ⟨max k 1, 3, a, hc.trans ca, ?_⟩
  intro P hP
  obtain ⟨C,room,runs⟩ := slots P hP
  have cp : c*P^2 ≤ a*P^3 :=
    mul_le_mul ca (pow_le_pow_right₀ hP (by decide)) (sq_nonneg _) na
  have p3 : 1 ≤ P^3 := one_le_pow₀ hP
  exact p.crackle pos tr nn law (le_max_left ..) hP (mul_nonneg nc (sq_nonneg _)) room runs cp
    ((le_max_of_le_right (le_max_right ..)).trans (le_mul_of_one_le_right na p3))
    (traces P hP _ (le_max_right ..) _ (mul_le_mul_of_nonneg_right da (zero_le_one.trans p3)))

end Bridge.Play

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
