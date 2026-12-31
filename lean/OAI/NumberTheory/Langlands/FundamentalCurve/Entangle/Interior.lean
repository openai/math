module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ProbeLimit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Bill
import Mathlib.Analysis.Convex.Continuous

/-! Interior criteria, and basic facts on chart fuel. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open Filter Topology Ledger

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {ι : Type} [Fintype ι]
  {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}

omit [CutOK L] in
lemma BaseAX.warm (h : BaseAX c κ e) {X} (hx : X ∈ tests ι) :
    Warm c.reg (c.d X) := ⟨c.goodRaw hx, h.finite X hx⟩

namespace Chart

variable {n} {G : FlagChain L n}

omit [CutOK L] in
lemma Good.usable (h : c.Good G) {X} (hx : X ∈ tests ι) :
    Usable G c.reg (c.d X) := ⟨c.goodRaw hx,h.reg,h.finite _ hx⟩

variable (c)

omit [CutOK L] in
lemma w_sym (X) : c.w (sym X) = c.w X :=
  fuel_congr c.reg_top (fun _ hx => c.deg_sym hx X)

lemma gW_sym (hG : c.IsGrade G) (X) : c.gW G (sym X) = c.gW G X := by
  unfold gW
  rw [FlagChain.chainFuel_eq, FlagChain.chainFuel_eq]
  refine Finset.sum_congr rfl fun i _ => fuel_congr (hG _) (fun z hz => ?_)
  simp only [cellD,d,c.deg_sym hz,c.deg_sym (show c.reg (G.lo i) from hG _)]

lemma gW_one {X} (hx : X ∈ tests ι) :
    c.gW FlagChain.one X = c.w X := one_fuel (c.raw hx)

omit [CutOK L] [Ranked L] in
lemma isGrade_one : c.IsGrade FlagChain.one :=
  one_all (c.raw (tests_cone ι).zero)

lemma w_smul {X} (hx : X ∈ tests ι) {a : ℝ} (ha : 0 ≤ a) :
    c.w (a • X) = (ENNReal.ofReal a)^2 * c.w X := by
  unfold w; rw [d_smul]
  exact (c.raw hx).fuel_mul ha

variable {c}

lemma tracks_ray {X Y}
    (hx : Warm c.reg (c.d X)) (hy : Warm c.reg (c.d Y)) :
    c.Tracks (𝓝[>] (0:ℝ)) (fun s => X + s^2 • Y) X := by
  intro K _ u s hs
  have hl : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (tendsto_id (x:=𝓝 (0:ℝ))).pow 2
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact pow_pos hs _
  simp only [d_add,d_smul,add_right_comm (c.d X) _ (bill u s)]
  exact ((hx.bill u hs).ray hy).comp hl

lemma tracks_pd (hf : ∀ X ∈ interior (tests ι), c.w X ≠ ∞)
    {α : Type*} {l : Filter α} {g : α → Test ι} {X} (hx : X ∈ interior (tests ι))
    (hg : Tendsto g l (𝓝 X)) : c.Tracks l g X := by
  intro K _ u s hs
  have hw (Y) (hy : Y ∈ interior (tests ι)) :
      Warm c.reg (c.d Y + bill u s) :=
    Warm.bill ⟨c.goodRaw (interior_subset hy),hf Y hy⟩ _ hs
  have hc : ConvexOn ℝ (interior (tests ι))
      (fun Y => (fuel c.reg (c.d Y + bill u s)).toReal) := by
    constructor
    · apply Convex.interior
      intro x hx y hy a b ha hb _
      exact (tests_cone ι).add ((tests_cone ι).smul ha hx) ((tests_cone ι).smul hb hy)
    · intro y hy z hz a b ha hb hab
      have he := (hw y hy).convex (hw z hz) ha hb hab
      rw [smul_add,smul_add,add_add_add_comm,←add_smul,hab,one_smul,
        ←d_smul, ←d_smul, ←d_add] at he
      exact he
  exact ((hc.continuousOn isOpen_interior).continuousAt
    (isOpen_interior.mem_nhds hx)).tendsto.comp hg

/-- Rectangle criterion testing only interior probe arrays. -/
lemma ofPD (h : BaseAX c κ e)
    (hr : ∀ {I J : Type} [Fintype I] [Fintype J] (X : Probes ι I) (Y : Probes ι J),
      X.test ∈ interior (tests ι) → Y.test ∈ interior (tests ι) → c.Rect κ e X Y) :
    AX c κ e :=
  ofPD_aux h (fun _ hx _ hy => tracks_ray (h.warm hx) (h.warm hy)) hr

omit [CutOK L] in
lemma via_probes (hs : ∀ X Y, e (sym X) Y = e X Y)
    {X Y} (hx : X ∈ tests ι) (hy : Y ∈ tests ι)
    (hr : ∀ {I J : Type} [Fintype I] [Fintype J] (A : Probes ι I) (B : Probes ι J),
      A.test = sym X → B.test = sym Y → c.Rect κ e A B) :
    (c.w X).toReal + 2*e X Y ≤ (c.w (X+Y)).toReal := by
  obtain ⟨A,hA⟩ := Probes.exists_eq hx
  obtain ⟨B,hB⟩ := Probes.exists_eq hy
  have h := rect_iff_reach.mp (hr A B hA hB) .refl 1 zero_lt_one
  rw [one_smul, mul_one] at h
  change (c.w A.test).toReal + 2*e A.test B.test ≤
    (fuel c.reg (c.d A.test + c.d B.test)).toReal at h
  rw [←d_add] at h
  change _ ≤ (c.w _).toReal at h
  rwa [hA,hB,←map_add,w_sym,w_sym,hs,e.sym,hs,e.sym] at h

/-- Interior criterion with no boundary finiteness hypothesis. -/
lemma of_interior (hκ : ∀ b, κ b ∈ Set.Ioc 0 1)
    (hs : ∀ X Y, e (sym X) Y = e X Y)
    (hf : ∀ X ∈ interior (tests ι), c.w X ≠ ∞)
    (hr : ∀ {I J : Type} [Fintype I] [Fintype J] (X : Probes ι I) (Y : Probes ι J),
      X.test ∈ interior (tests ι) → Y.test ∈ interior (tests ι) → c.Rect κ e X Y) :
    AX c κ e := by
  refine ofPD ⟨hκ,hs,?_⟩ hr
  intro X hx
  have hp {X Y} (he : Y = sym X) (hx : X ∈ interior (tests ι)) :
      Y ∈ interior (tests ι) := by
    rwa [he, interior_iff_posDef, sym_sym, ←interior_iff_posDef]
  classical
  let Z : Test ι := 1
  have hz : Z ∈ interior (tests ι) := one_interior
  let g := fun s : ℝ =>
    (c.w (X+Z)).toReal - 2*e (X + s • Z) ((1-s) • Z)
  have hg : Continuous g := by
    dsimp [g]
    simp only [Form.smul2,Form.add1,Form.smul1]
    fun_prop
  refine Warm.finite_of_ray (c.raw hx) (c.raw (interior_subset hz))
    (tendsto_nhdsWithin_of_tendsto_nhds (hg.tendsto 0)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs'
  rw [←d_smul, ←d_add]
  have ha := (tests_cone ι).add_int hx ((tests_cone ι).smul_int hs'.1 hz)
  have hb := (tests_cone ι).smul_int (sub_pos.mpr hs'.2) hz
  have h := via_probes hs (interior_subset ha) (interior_subset hb)
    (fun A B hA hB => hr A B (hp hA ha) (hp hB hb))
  rw [show X + s • Z + (1-s) • Z = X+Z by module] at h
  exact ⟨hf _ ha,le_sub_iff_add_le.mpr h⟩

end Chart

lemma BaseAX.good_one (h : BaseAX c κ e) : c.Good FlagChain.one :=
  ⟨c.isGrade_one,fun X hx => by rw [c.gW_one hx]; exact h.finite X hx⟩

omit [CutOK L] in
lemma AX.euler (h : AX c κ e) {X Y} (hx : X ∈ tests ι) (hy : Y ∈ tests ι) :
    (c.w X).toReal + 2*e X Y ≤ (c.w (X+Y)).toReal :=
  Chart.via_probes h.sym hx hy (fun A B _ _ => h.rect A B)

lemma BaseAX.convex (h : BaseAX c κ e) :
    ConvexOn ℝ (tests ι) (fun X => (c.w X).toReal) where
  left := by
    intro x hx y hy a b ha hb _
    exact (tests_cone ι).add ((tests_cone ι).smul ha hx) ((tests_cone ι).smul hb hy)
  right := by
    intro X hx Y hy a b ha hb hab
    simp only [Chart.w,Chart.d_add, Chart.d_smul]
    exact (h.warm hx).convex (h.warm hy) ha hb hab

namespace Chart

variable {I J : Type} [Fintype I] [Fintype J]
  {X : Probes ι I} {Y : Probes ι J}

lemma warm_reach (hx : Warm c.reg (c.d X.test)) (hy : Warm c.reg (c.d Y.test))
    {R} (hr : (c.packet κ e X Y).Reach (fun x p => c.reg x ∧ X.Allowed Y p) R) :
    Warm c.reg R.a ∧ Warm c.reg R.b := by
  obtain ⟨_,_,u,r,h,rfl⟩ := hr.exists_charge
  rw [packet_charge_a, packet_charge_b]
  exact ⟨hx.bill u (fun i => (h i).2.causal.1), hy.bill u (fun i => (h i).2.causal.2.1)⟩

lemma Good.usable_reach {n} {G : FlagChain L n} (hg : c.Good G)
    {R} (hr : (c.packet κ e X Y).Reach (fun x p => c.reg x ∧ X.Allowed Y p) R) :
    Usable G c.reg R.a ∧ Usable G c.reg R.b := by
  obtain ⟨_,_,u,r,h,rfl⟩ := hr.exists_charge
  rw [packet_charge_a, packet_charge_b]
  exact ⟨(Bonus.of_bill u (fun i => (h i).2.causal.1)).usable (hg.usable X.mem),
    (Bonus.of_bill u (fun i => (h i).2.causal.2.1)).usable (hg.usable Y.mem)⟩
