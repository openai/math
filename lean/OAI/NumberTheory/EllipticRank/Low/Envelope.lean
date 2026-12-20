module
public import OAI.NumberTheory.EllipticRank.QBar.Reduction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {P : NSA.Obj.{0}} {s : HFinset P} [G.Light s] {D : G.R}
    {K : Sig G} {A B : K.Wire}

section
variable {C : HX G K}

def rink (U V : C.Zone A) := U.leak V + V.leak U

theorem rink_nonneg (U V : C.Zone A) : 0 ≤ rink U V :=
  add_nonneg (U.leak_nonneg V) (V.leak_nonneg U)

@[simp] theorem rink_self (U : C.Zone A) : rink U U = 0 := by simp [rink]

theorem rink_prod (U V : C.Zone A) (W Z : C.Zone B) :
    rink (U.prod W) (V.prod Z) = rink U V + rink W Z := by
  simp only [rink,Zone.leak_prod]
  ring

theorem rink_tri (U V W : C.Zone A) : rink U W ≤ rink U V + rink V W := by
  unfold rink
  linarith [U.leak_triangle V W,W.leak_triangle V U]

-- Cf. RC Por Refund in subspaces
theorem leak_grade (U V : C.Zone A) (f : K.Arr A B) :
    (U.ker f).leak (V.ker f) + (U.image f).leak (V.image f) ≤ U.leak V := by
  have k : (U ⊓ V).ker f ≤ U.ker f ⊓ V.ker f := by
    rw [Zone.le_iff]
    simp only [Zone.mem_inf,Zone.mem_ker]
    rintro _ ⟨⟨h,w⟩,e⟩; exact ⟨⟨h,e⟩,w,e⟩
  have i : (U ⊓ V).image f ≤ U.image f ⊓ V.image f := le_inf
    (Zone.image_mono _ inf_le_left) (Zone.image_mono _ inf_le_right)
  unfold Zone.leak
  linarith [Zone.dim_mono k,Zone.dim_mono i,U.dim_ker_add_image f,(U ⊓ V).dim_ker_add_image f]

theorem rink_grade (U V : C.Zone A) (f : K.Arr A B) :
    rink (U.ker f) (V.ker f) + rink (U.image f) (V.image f) ≤ rink U V := by
  unfold rink; linarith [leak_grade U V f, leak_grade V U f]

end

def back (q : QBar G P s D K) (U : q.C.Zone A) (f : K.Arr A B) :=
  Scale.sumOn s (fun p => D * (U.image f).dim - ((q.red p U).image f).dim)

def factor (_q : QBar G P s D K) := Scale.sumOn s (fun _ => D)

theorem factor_nonneg (q : QBar G P s D K) : 0 ≤ factor q :=
  Scale.sumOn_nonneg s (by legal) fun _ _ => q.depth_nonneg

theorem back_lip (q : QBar G P s D K) (U V : q.C.Zone A) (f : K.Arr A B) :
    back q U f ≤ back q V f + factor q * rink U V := by
  unfold back factor
  rw [mul_comm (Scale.sumOn _ _), ← Scale.sumOn_mul, ← Scale.sumOn_add]
  · refine Scale.sumOn_mono s (by legal) (by legal) fun p hp => ?_
    have cold := ((U.image f).dim_le_add_leak (V.image f)).trans
      (add_le_add le_rfl (U.leak_image_le V f))
    have vc := q.leak_red_le p V U
    rw [QBar.active, ite_eq_left hp] at vc
    have hot := (((q.red p V).image f).dim_le_add_leak ((q.red p U).image f)).trans
      (add_le_add le_rfl ((Zone.leak_image_le ..).trans vc))
    unfold rink
    linarith [mul_le_mul_of_nonneg_left cold q.depth_nonneg]
  all_goals legal

/-- Bid prices and their minimum. -/
structure Pool (q : QBar G P s D K) (τ δ : G.R) where
  Bid {A : K.Wire} (U : q.C.Zone A) (x : G.R) : Prop
  ht {A : K.Wire} (U : q.C.Zone A) : G.R
  legal_ht : Legal (@ht)
  lip_nn : 0 ≤ τ
  pct_nn : 0 ≤ δ
  minimum {A : K.Wire} (U : q.C.Zone A) :
    ∃ V x, Bid V x ∧ ht U = x + τ * rink U V
  offered {A : K.Wire} (U : q.C.Zone A) {V : q.C.Zone A} {x} :
    Bid V x → ht U ≤ x + τ * rink U V
  nonneg {A : K.Wire} {U : q.C.Zone A} {x} : Bid U x → 0 ≤ x
  prod {A B : K.Wire} {U : q.C.Zone A} {V : q.C.Zone B} {x y} :
    Bid U x → Bid V y → ∃ z, Bid (U.prod V) z ∧ z ≤ x + y
  grade {A B : K.Wire} {U : q.C.Zone A} {x} (f : K.Arr A B) : Bid U x → ∃ y z,
    Bid (U.ker f) y ∧ Bid (U.image f) z ∧ y+z ≤ x ∧
    y+z+back q U f ≤ (1+δ)*x

namespace Pool
variable {q : QBar G P s D K} {τ δ : G.R} (p : Pool q τ δ)

theorem weight : IsWeight (@p.ht) where
  isLegal := p.legal_ht
  nonneg U := by
    obtain ⟨_,_,k,e⟩ := p.minimum U
    rw [e]; exact add_nonneg (p.nonneg k) (mul_nonneg p.lip_nn (rink_nonneg ..))
  prod_le U V := by
    obtain ⟨_,_,k,e⟩ := p.minimum U
    obtain ⟨_,_,j,d⟩ := p.minimum V
    obtain ⟨_,t,w⟩ := p.prod k j
    apply (p.offered _ t).trans
    rw [e,d,rink_prod]
    linarith
  grade U f := by
    obtain ⟨V,_,k,e⟩ := p.minimum U
    obtain ⟨_,_,h,g,le,-⟩ := p.grade f k
    rw [e]
    apply (add_le_add (p.offered _ h) (p.offered _ g)).trans
    linarith [mul_le_mul_of_nonneg_left (rink_grade U V f) p.lip_nn]

theorem pay (μ : G.R) (m : δ ≤ μ) (n : factor q ≤ μ * τ)
    (U : q.C.Zone A) (f : K.Arr A B) :
    p.ht (U.ker f) + p.ht (U.image f) + back q U f ≤ (1+μ)*p.ht U := by
  obtain ⟨V,x,k,e⟩ := p.minimum U
  obtain ⟨_,_,h,g,-,le⟩ := p.grade f k
  rw [e]
  apply (add_le_add (add_le_add (p.offered _ h) (p.offered _ g)) (back_lip q U V f)).trans
  linarith [mul_le_mul_of_nonneg_left (rink_grade U V f) p.lip_nn,
    mul_le_mul_of_nonneg_right m (p.nonneg k), mul_le_mul_of_nonneg_right n (rink_nonneg U V)]

theorem change (U V : q.C.Zone A) : p.ht U ≤ p.ht V + τ * rink U V := by
  obtain ⟨W,_,k,e⟩ := p.minimum V
  rw [e]
  apply (p.offered U k).trans
  linarith [mul_le_mul_of_nonneg_left (rink_tri U V W) p.lip_nn]

abbrev gauge (μ : G.R) (m : δ ≤ μ) (n : factor q ≤ μ * τ) : QGauge G P s D K where
  toQBar := q
  δ := μ
  δ_nonneg := p.pct_nn.trans m
  lip := τ
  lip_nonneg := p.lip_nn
  ht := p.ht
  ht_isWeight := p.weight
  ht_grade := p.pay μ m n
  ht_change := p.change

end Pool
