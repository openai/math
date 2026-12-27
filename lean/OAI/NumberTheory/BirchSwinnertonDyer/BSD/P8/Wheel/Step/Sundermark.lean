module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Pair

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Bollard

/-!
# One-place and everywhere-surjective steps

Descent, invariant count, and the point-spanning test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Function Function
namespace BSD.P8.Wheel
open Common GS

attribute [local instance_reducible] AddMonoid.End
attribute [local instance] AV.fg

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m]
  {W : Wheel E n} {V : Wheel E m} (L : Step W V)
  {p : Nat.Primes}

namespace Step

/-- Trace defects only at v, and there with image exactly the multiples. -/
structure Ashore (v : Place ℚ) : Prop where
  away (w : Place ℚ) : w ≠ v → Surjective (L.tr.onPts w.Completion)
  defect (x) : ∃ y, L.degree • y = L.tr.onPts v.Completion x

/-- Trace surjective everywhere locally. -/
def Hushed := ∀ v : Place ℚ, Surjective (L.tr.onPts v.Completion)

/-- Control conditions for the contact pairing. -/
structure Quiet (p : Nat.Primes) : Prop where
  sound : L.Sound
  stage : Stage W p
  base : NoP V.X.Sha p
  calm : L.Calm p
  cover : SmoothExact.Cover L.tr

lemma tr_Δ_onPts {R : Type} [CommRing R] [Algebra ℚ R] (y : V.X.pts R) :
    L.tr.onPts R (L.Δ.onPts R y) = L.degree • y :=
  congrArg (fun f : V.X.Hom V.X => f.onPts R y) L.Δ_tr

lemma tr_surjective_one (h : L.degree = 1)
    {R : Type} [CommRing R] [Algebra ℚ R] : Surjective (L.tr.onPts R) :=
  fun y => ⟨_,by rw [L.tr_Δ_onPts y, h, one_smul]⟩

variable {L} {P : Biext E.toGS E.toGS} {v : Place ℚ}

/-- Top Selmer invariants under the relative generator. -/
def strand (_L : Step W V) (D : Slice) : AddSubgroup (W.X.SelSlice D) :=
  ((W.s ^ m).onSel D - .id _).ker

lemma mem_strand (L : Step W V) (D : Slice) (x) :
    x ∈ L.strand D ↔ (W.s ^ m).onSel D x = x :=
  sub_eq_zero

lemma mem_strand_pri (L : Step W V) (x : W.S p) :
    x ∈ L.strand (.pri p) ↔ (W.σ p ^ m) x = x := by
  rw [mem_strand,σ_pow_eq]

namespace Sound
variable (s : L.Sound) (c : Stage W p)
include s c

lemma descend {D : Slice} (hD : D ≤ .pri p) (x : W.X.SelSlice D) :
    x ∈ L.strand D ↔ ∃ y, L.Δ.s1 D y = x.val := by
  rw [mem_strand,(s.pass hD c.noP).2, s1_val]
  exact Subtype.ext_iff


lemma strand_lev {k : ℕ} [NeZero k] (hk : Slice.lev k ≤ .pri p) (e : L.Calm p)
    (x : W.X.SelLev k) (hx : x ∈ L.strand (.lev k)) :
    ∃ y, L.Δ.onSel (.lev k) y = x := by
  obtain ⟨z,hz⟩ := e (W.X.selRaise hk x) (by
    rw [← L.mem_strand_pri,mem_strand,onSel_selRaise,(L.mem_strand _ x).mp hx])
  obtain ⟨y,rfl⟩ := (V.X.selPri_smul_iff k hk z).mp
    (L.inj_up s c (by
      rw [map_nsmul,hz,← map_nsmul,W.X.smul_selLev,map_zero,map_zero]))
  unfold up at hz
  rw [onSel_selRaise] at hz
  exact ⟨y,W.X.injective_selRaise_pri k hk c.noP hz⟩

lemma detect {k : ℕ} [NeZero k] (hk : Slice.lev k ≤ .pri p) (e : L.Calm p)
    (y : V.X.S1 (.lev k)) (hy : L.Δ.s1 (.lev k) y ∈ W.X.selSlice _) :
    y ∈ V.X.selSlice _ := by
  obtain ⟨z,hz⟩ := s.strand_lev c hk e ⟨_,hy⟩ ((s.descend c hk _).mpr ⟨y,rfl⟩)
  have : z.val = y := (s.pass hk c.noP).1 (Subtype.ext_iff.mp hz)
  exact this ▸ z.property

lemma calm_iff_card (hs : NoP V.X.Sha p) :
    L.Calm p ↔ Nat.card (L.strand (.lev p.val)) = p.val ^ V.X.rank := by
  have hp := Slice.lev_le_pri p
  let f := (L.Δ.onSel (.lev p.val)).codRestrict (L.strand (.lev p.val))
    (fun y => (s.descend c hp _).mpr ⟨y.val,rfl⟩)
  have inj : Injective f := fun _ _ h =>
    Subtype.ext ((s.pass hp c.noP).1 (Subtype.ext_iff.mp (Subtype.ext_iff.mp h)))
  have count : Nat.card (V.X.SelLev p.val) = p.val ^ V.X.rank :=
    V.X.card_selLev_noprimary p (c.down L).noP hs
  constructor
  · intro e
    have surj : Surjective f := by
      intro x
      obtain ⟨y,hy⟩ := s.strand_lev c hp e x.val x.property
      exact ⟨y,Subtype.ext hy⟩
    rw [← count]
    exact Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm
  intro h
  have : Finite (L.strand (.lev p.val)) := Nat.finite_of_card_ne_zero
    (by rw [h]; exact pow_ne_zero _ p.prop.ne_zero)
  have surj := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,count.trans h.symm⟩).2
  let g := (L.up p).codRestrict (L.strand (.pri p))
    (fun y => (L.mem_strand_pri _).mpr (L.pow_up y))
  suffices Surjective g by
    intro x hx
    obtain ⟨y,hy⟩ := this ⟨x,(L.mem_strand_pri _).mpr hx⟩
    exact ⟨y,Subtype.ext_iff.mp hy⟩
  apply pri_surj p.val g (bottom_div hs)
    (fun x => (W.X.pri_selPri x.val).imp fun _ h => Subtype.ext h)
  rintro ⟨x,hx⟩ hk
  obtain ⟨x,rfl⟩ := (W.X.selPri_smul_iff _ hp x).mp (Subtype.ext_iff.mp hk)
  rw [mem_strand,onSel_selRaise,(W.X.injective_selRaise_pri _ hp c.noP).eq_iff] at hx
  obtain ⟨y,hy⟩ := surj ⟨x,(L.mem_strand _ _).mpr hx⟩
  exact ⟨V.X.selRaise hp y,Subtype.ext ((V.X.onSel_selRaise hp L.Δ y).trans
    (congrArg _ (Subtype.ext_iff.mp hy)))⟩
end Sound

namespace Hushed
variable (h : L.Hushed)
include h

lemma isLocal (y) : L.IsLocal y := fun v => h v _

lemma cover : SmoothExact.Cover L.tr := fun _ => ⟨0,fun v => h v _⟩

lemma exact_trace (p : Nat.Primes) : Exact (L.inA p) (L.pushS p) :=
  L.tr_exact.exact_onSel (fun _ => L.tr_exact.is_sha h) p

lemma calm (s : L.Sound) (c : Stage W p) (hd : P.IsDuality) : L.Calm p := by
  intro x hx
  obtain ⟨y,hy⟩ := (s.descend c le_rfl x).mp ((L.mem_strand_pri _).mpr hx)
  refine ⟨⟨y,(V.X.sel_coast _ y).mpr ?_⟩,Subtype.ext hy⟩
  apply AV.recover_sha (L.px_Δ P) (V.px_isDuality hd) h
  rw [← coast_s1, hy]
  exact x.property

lemma quiet (s : L.Sound) (c : Stage W p) (hd : P.IsDuality) (hs : NoP V.X.Sha p) :
    L.Quiet p :=
  ⟨s,c,hs,h.calm s c hd,h.cover⟩

end Hushed

namespace Ashore
variable (h : L.Ashore v)
include h

lemma local_iff (y : V.X.pts ℚ) :
    L.IsLocal y ↔ ∃ z, L.degree • z = V.X.extend ℚ v.Completion y := by
  constructor
  · intro e
    obtain ⟨x,hx⟩ := e v
    rw [← hx]
    exact h.defect x
  · rintro ⟨z,hz⟩ w
    by_cases he : w = v
    · subst w
      exact ⟨_,(L.tr_Δ_onPts z).trans hz⟩
    · exact h.away w he _

lemma cover (hb : V.X.Berthed v L.degree) : SmoothExact.Cover L.tr := by
  intro y
  obtain ⟨z,t,ht⟩ := (V.X.berthed_iff _ _).mp hb (y v)
  refine ⟨z,fun w => ?_⟩
  by_cases he : w = v
  · subst w
    rw [← ht,add_sub_cancel_left]
    exact ⟨_,L.tr_Δ_onPts _⟩
  · exact h.away w he _

lemma hushed (hm : ∀ y : V.X.pts v.Completion, ∃ z, L.degree • z = y) :
    L.Hushed := by
  intro w
  by_cases he : w = v
  · subst w
    intro y
    obtain ⟨z,rfl⟩ := hm y
    exact ⟨_,L.tr_Δ_onPts z⟩
  · exact h.away w he


/-- The relaxed group gives classes upstairs. -/
def Funnel (L : Step W V) (v : Place ℚ) (p : Nat.Primes) :=
  ∀ y ∈ V.X.slack v p.val, L.Δ.s1 (.lev p.val) y ∈ W.X.selSlice _

variable (s : L.Sound) (c : Stage W p) (hd : P.IsDuality) (hs : NoP V.X.Sha p)
include s c hd hs

lemma count (hf : Funnel L v p) :
    Nat.card (L.strand (.lev p.val)) =
      p.val ^ V.X.rank * (V.X.harbor v p.val).index := by
  have hp := Slice.lev_le_pri p
  let f (y : V.X.slack v p.val) : L.strand (.lev p.val) :=
    ⟨⟨_,hf _ y.property⟩,(s.descend c hp _).mpr ⟨_,rfl⟩⟩
  have inj : Injective f := fun _ _ h =>
    Subtype.ext ((s.pass hp c.noP).1 (Subtype.ext_iff.mp (Subtype.ext_iff.mp h)))
  have surj : Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := (s.descend c hp _).mp hx
    refine ⟨⟨y,(V.X.mem_slack _ _ _).mpr (fun w hw => ?_)⟩,Subtype.ext (Subtype.ext hy)⟩
    apply (AV.recover_one (L.px_Δ P) (V.px_isDuality hd) (h.away w hw) _).mp
    rw [← coast_s1,hy]
    exact (W.X.mem_sha_iff _).mp x.property w
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)]
  have e : Nat.card (V.X.selSlice (.lev p.val)) = p.val ^ V.X.rank :=
    V.X.card_selLev_noprimary p (c.down L).noP hs
  rw [← V.X.slack_index (V.px_isDuality hd) v _ hs,← e,← Nat.card_congr
    (AddSubgroup.addSubgroupOfEquivOfLe (V.X.sel_le_slack v _)).toEquiv]
  exact (AddSubgroup.card_mul_index _).symm

lemma calm (hb : V.X.Berthed v p.val) : L.Calm p := by
  have he : (V.X.harbor v p.val).index = 1 := AddSubgroup.index_eq_one.mpr hb
  have : V.X.slack v p.val ≤ V.X.selSlice _ :=
    AddSubgroup.relIndex_eq_one.mp ((V.X.slack_index (V.px_isDuality hd) v _ hs).trans he)
  have hf : Funnel L v p := fun _ hy => s1_mem _ _ (this hy)
  rw [s.calm_iff_card c hs,h.count s c hd hs hf,he,mul_one]

lemma calm_iff (hf : p.val ∣ L.degree → Funnel L v p) : L.Calm p ↔ V.X.Berthed v L.degree := by
  obtain ⟨a,ha⟩ := c.degree L
  cases a with
  | zero =>
    rw [pow_zero] at ha
    exact iff_of_true (L.clear_degree_one ha).calm ((V.X.berthed_iff _ _).mpr
      (fun x => ⟨0,x,by simp [ha]⟩))
  | succ a =>
    rw [s.calm_iff_card c hs,h.count s c hd hs (hf (by rw [ha,pow_succ']; exact dvd_mul_right _ _))]
    rw [Nat.mul_eq_left (pow_ne_zero _ p.prop.ne_zero),AddSubgroup.index_eq_one,ha]
    constructor
    · intro hb
      exact AV.Berthed.pow hb _
    · intro hb
      change V.X.Berthed v p.val
      rw [AV.berthed_iff] at hb ⊢
      intro x
      obtain ⟨y,z,rfl⟩ := hb x
      rw [pow_succ',mul_smul]
      exact ⟨_,_,rfl⟩

lemma quiet (hf : p.val ∣ L.degree → Funnel L v p) (hb : V.X.Berthed v L.degree) : L.Quiet p :=
  ⟨s,c,hs,(h.calm_iff s c hd hs hf).mpr hb,h.cover hb⟩
end Ashore

end Step
end BSD.P8.Wheel

end OAI.NumberTheory.BirchSwinnertonDyer
