module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Disc
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Money
import OAI.NumberTheory.Langlands.BlochKato.TP.EdgePulse
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog

/-!
# Diagonal guard coupons

Rebate permits using a penalty on the z axis to force a penalty on the x axis,
modulo diagonal disc. Guard requires x and z widths large; later
we descend by a unary CRT to modest width in z.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open _root_.Topology
open scoped NNReal

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

def Minted (x : Pole K) : Prop := ∃ X, Mint X ∧ x = Pole.anchor X

theorem Minted.nn {x : Pole K} (h : Minted x) : 0 ≤ x := by
  obtain ⟨_,m,rfl⟩ := h
  exact anchor_nn m.nn

theorem minted [T2Space K] [HaveEdgeGeometry] {a : ℝ} (ha : 0 ≤ a) :
    ∃ x : Pole K, Minted x ∧ mass x = a := by
  obtain ⟨X,m,w⟩ := Mint.generate (K := K) ha
  exact ⟨_, ⟨X,m,rfl⟩, (mass_anchor _).trans w⟩

structure Coupon (a e : ℝ) (x : Pole K) : Prop where
  minted : Minted x
  lower : a-e ≤ mass x
  upper : mass x ≤ a

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Rebate (R : Rates K) (F : Profile K) (a e : ℝ) (x y : Pole K) : Prop where
  nn : 0 ≤ y
  le : y ≤ x
  upper : mass x ≤ a
  width : mass y = a-3*e
  guard : R.catalog.PulseGuard (F,0) (0, Pi.single true y)
    (0, Pi.single false x) (2*a)

private theorem split {a e : ℝ} (he : 0 < e) (lt : 3*e < a) :
    ∃ α β : ℝ≥0, α+β = 1 ∧ 0 < α ∧ (β:ℝ) * (a-2*e) = a-3*e := by
  have p := sub_pos.mpr lt
  have q : 0 < a-2*e := by linarith
  let b : ℝ≥0 := ⟨_, div_nonneg p.le q.le⟩
  have l : b < 1 := NNReal.coe_lt_coe.mp ((div_lt_one q).mpr (by linarith))
  exact ⟨1-b, b, tsub_add_cancel_of_le l.le, tsub_pos_of_lt l,
    div_mul_cancel₀ _ q.ne'⟩

variable (R : Rates K) {a e : ℝ}

private theorem coupons (he : 0 < e) (lt : 3*e < a) {α β : ℝ≥0}
    (sum : α + β = 1) (frac : (β:ℝ) * (a-2*e) = a-3*e)
    {s : Finset (Pole K)} (ok : ∀ x ∈ s, Coupon a e x) :
    ∃ U ∈ 𝓝 (1 : TimeGroup K), ∃ h : ℝ, 0 < h ∧
      ∀ G, R.Rated G e → (∀ z, G z ≤ h) → (∀ z, 0 < G z → z ∈ U) →
      ∀ x ∈ s, ∃ y, Rebate R (α • G) a e x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, Filter.univ_mem, _, one_pos, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨V,nv,h,pos,all⟩ := ih (fun x hx => ok x (Finset.mem_insert_of_mem hx))
    obtain ⟨⟨X,m,rfl⟩,lo,up⟩ := ok x (Finset.mem_insert_self ..)
    rw [mass_anchor] at lo
    obtain ⟨Y,my,w,l,U,nu,d,p,c⟩ := m.erode_cover
      (show 0 ≤ a-2*e by linarith) (by linarith)
    refine ⟨_, Filter.inter_mem nv nu, _, lt_min pos p, fun G rate cap near z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · have cover : MaxCover G Y X := fun a z ha hz =>
        (max_le_max ((cap a).trans (min_le_right _ _)) le_rfl).trans
          (c a (near a ha).2 z hz)
      have le : (β:ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (sum ▸ le_add_self)
      refine ⟨_, anchor_nn (my.times β.coe_nonneg).nn,
        ⟨le_rfl, fun x => (mul_le_of_le_one_left (my.nn x) le).trans (l x)⟩,
        up, ?_, Rates.pulse_anchor sum my.nn m.nn cover rate ?_⟩
      · rw [mass_anchor, map_smul, smul_eq_mul, w, frac]
      · rw [mass_anchor] at up
        linarith
    exact all G rate (fun z => (cap z).trans (min_le_left _ _))
      (fun z p => (near z p).1) _ hz

theorem rebates [R.Valid] [HaveEdgeGeometry] (he : 0 < e) (lt : 3*e < a)
    {s : Finset (Pole K)} (ok : ∀ x ∈ s, Coupon a e x)
    {U : Set (TimeGroup K)} {h d : ℝ} (nu : U ∈ 𝓝 1) (pos : 0 < h) (p : 0 < d) :
    ∃ m ≤ d, ∃ F, Disc R e m F ∧ (∀ x, F x ≤ h) ∧ (∀ x, 0 < F x → x ∈ U) ∧
      ∀ x ∈ s, ∃ y, Rebate R F a e x y := by
  obtain ⟨α,β,sum,pα,f⟩ := split he lt
  have l : α ≤ 1 := sum ▸ le_self_add
  obtain ⟨V,nv,g,pg,all⟩ := coupons R he lt sum f ok
  obtain ⟨m,md,F,w,cap,near⟩ := disc R (Filter.inter_mem nu nv) (lt_min pos pg) he p
  exact ⟨_, (mul_le_of_le_one_left w.pos.le l).trans md, _, w.times pα l,
    fun x => (mul_le_mul_of_nonneg_left ((cap x).trans (min_le_left _ _)) α.coe_nonneg).trans
      (mul_le_of_le_one_left pos.le l),
    fun x hx => (near x (pos_of_mul_pos_right hx α.coe_nonneg)).1,
    all F w.rate (fun x => (cap x).trans (min_le_right _ _))
      (fun x hx => (near x hx).2)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
