module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Send

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.ModP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.DensityStrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Clean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeHigh


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

variable (L : Layer n Q c X x y)

open Cyc RankCalc Topology
local notation "τ" => Phase.period p

variable {E : Cut Seam}

private lemma partition {ι : Type*} {V : ι → Set (Pair p)}
    (mv : ∀ i, MeasurableSet (V i))
    (P : Set (Pair p) → Prop) (emp : P ∅)
    (union : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t →
      P s → P t → P (s ∪ t))
    (small : ∀ s, MeasurableSet s → ∀ i, s ⊆ V i → P s)
    (u : Finset ι) {s} (m : MeasurableSet s)
    (cov : ∀ z ∈ s, ∃ i ∈ u, z ∈ V i) : P s := by
  classical
  induction u using Finset.induction_on generalizing s with
  | empty =>
    have : s = ∅ := by simpa [Set.ext_iff] using cov
    exact this.symm ▸ emp
  | @insert i u _ ih =>
    rw [← Set.inter_union_sdiff s (V i)]
    refine union _ _ (m.inter (mv i)) (m.diff (mv i)) (Set.disjoint_left.mpr fun _ a b => b.2 a.2)
      (small _ (m.inter (mv i)) i Set.inter_subset_right)
      (ih (m.diff (mv i)) ?_)
    rintro z ⟨hz,ni⟩
    obtain ⟨j,hj,h⟩ := cov z hz
    exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction),h⟩

private lemma sum_cells (hE : E.val.Compact)
    (N : Set (Pair p) → ℝ) {A : ℝ} (ha : 0 ≤ A) (emp : N ∅ = 0)
    (un : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → N (s∪t) ≤ N s + N t)
    (cell : ∀ s, MeasurableSet s → ∀ h : EdgeProfile p, h.Covers E.val s →
      ∀ R : ℝ, 0 ≤ R → (∀ z ∈ s, z.2.delta ≤ R) →
      N s ≤ A * (R * h.yCost) * volume.real s) :
    N Set.univ ≤ A * mass (rev E.val) := by
  let cost := EdgeProfile.cost (p := p) E.val E.2 hE
  have mc := EdgeProfile.measurable_cost (p := p) E.val E.2 hE
  have ic := EdgeProfile.integrable_cost (p := p) E.val E.2 hE
  have lim : Tendsto (fun r => A * (E.val.nu + (τ+1)*r)) (𝓝[>] 0) (𝓝 (A * E.val.nu)) := by
    simpa using (((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 0))).const_mul (τ+1)).const_add E.val.nu).const_mul A
  rw [Seam.mass_rev]
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (ep : 0 < ε)
  obtain ⟨S,fs,approx⟩ := EdgeProfile.finite_approx E.val E.2 hE p ep
  let w (h : EdgeProfile p) := ε / (h.yCost + 1)
  have wp h : 0 < w h := div_pos ep (by linarith [h.yCost_nonneg])
  let J := Σ h : S, Fin (⌈τ / w h⌉₊+1)
  let : Fintype S := fs.fintype
  let f z := cost z + (τ+1)*ε
  have i : Integrable f := ic.add (integrable_const _)
  let R (j : J) := j.2.val * w j.1.val
  let V (j : J) := j.1.val.overSet E.val ∩ {z | z.2.delta ≤ R j} ∩
    {z | R j * j.1.val.yCost ≤ f z}
  have mv (j : J) : MeasurableSet (V j) :=
    ((j.1.val.measurableSet_overSet _).inter (measurableSet_le (by fun_prop) measurable_const)).inter
      (measurableSet_le measurable_const (mc.add_const _))
  suffices N Set.univ ≤ A * ∫ z in Set.univ, f z by
    rwa [← EdgeProfile.integral_cost E.val E.2 hE p,
      show (τ+1)*ε = ∫ _ : Pair p, (τ+1)*ε by simp,
      ← integral_add ic (integrable_const _), ← setIntegral_univ]
  refine partition mv (fun s => N s ≤ A * ∫ z in s, f z) (by simp [emp]) ?_ ?_
    Finset.univ MeasurableSet.univ ?_
  · intro s t ms mt d hs ht
    rw [setIntegral_union d mt i.integrableOn i.integrableOn,mul_add]
    exact (un _ _ ms mt d).trans (add_le_add hs ht)
  · intro s ms j sub
    refine (cell _ ms j.1.val (.of_forall fun _ hz => (sub hz).1.1) (R j)
      (mul_nonneg (by positivity) (wp _).le) (fun _ hz => (sub hz).1.2)).trans ?_
    rw [mul_assoc,mul_comm _ (volume.real s), ← smul_eq_mul (volume.real s), ← setIntegral_const]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrable_const _).integrableOn
      i.integrableOn ms fun _ hz => (sub hz).2) ha
  · intro z _
    obtain ⟨h,hS,o,lt⟩ := approx z
    let j : J := ⟨⟨h,hS⟩, ⟨⌈z.2.delta / w h⌉₊, Nat.lt_succ_of_le <| Nat.ceil_mono
      (div_le_div_of_nonneg_right z.2.delta_le (wp h).le)⟩⟩
    refine ⟨j,Finset.mem_univ _,⟨o,(div_le_iff₀ (wp h)).mp (Nat.le_ceil _)⟩,?_⟩
    have le : R j ≤ z.2.delta + w h :=
      (mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (div_nonneg z.2.delta_pos.le (wp h).le)).le (wp h).le).trans_eq
          (by rw [add_mul,div_mul_cancel₀ _ (wp h).ne',one_mul])
    refine (mul_le_mul_of_nonneg_right le h.yCost_nonneg).trans ?_
    unfold f cost EdgeProfile.cost
    have e : w h * (h.yCost + 1) = ε := div_mul_cancel₀ _ (by linarith [h.yCost_nonneg])
    nlinarith [mul_le_mul_of_nonneg_left lt.le z.2.delta_pos.le,
      mul_le_mul_of_nonneg_right z.2.delta_le ep.le,wp h]

/-- An annihilation test against the excess samples at seam E. -/
def Test (E : Cut Seam) (P : Ops X x y → Prop) : Prop :=
  ∀ (s : Set (Pair p)) (_ : MeasurableSet s) (h k : EdgeProfile p),
    h.Covers E.val s → Strict h k →
      ∀ A : Cyc.Chart p, A.Stable k →
        ∀ᶠ u in A.sampling k, P (L.crop s (A.product (amb p) false u))

private lemma test_yCost (A : Cyc.Chart p) (h : EdgeProfile p) :
    Tendsto (fun u => A.emp u (fun _ => 1)) (A.sampling h) (𝓝 h.yCost) := by
  have e : h.yCost = moment h (fun _ => 1) := by
    simp [EdgeProfile.yCost,moment,rho,scale,mul_comm]
  rw [e]
  exact A.test _ ⟨.const _,fun _ _ _ => rfl⟩

variable (xy : Twins x y)

include xy in
private lemma test_bound (hE : E.val.Compact)
    {a b t} {Z : LengthInf.Fin D} (f : L.room a b t ⟶ Z)
    (test : L.Test E (fun w => (L.onRoom a b t w).coeHom ≫ f = 0)) :
    rk f ≤ c * (a * τ) * mass (rev E.val) := by
  rw [← Category.id_comp f, ← End.coeHom_one, ← _root_.map_one (L.onRoom a b t), ← Events.univ L.proj]
  refine sum_cells hE (fun s => rk ((L.onRoom a b t (L.proj s)).coeHom ≫ f))
    (mul_nonneg (L.c_nonneg xy) (mul_nonneg a.coe_nonneg (Phase.period_pos p).le)) ?_ ?_ ?_
  · rw [Events.empty,_root_.map_zero,End.coeHom_zero,zero_comp,rk_zero]
  · intro s v ms mv d
    rw [Events.union _ ms mv,d.inter_eq,Events.empty,sub_zero,map_add,End.coeHom_add,Preadditive.add_comp]
    exact rk_add_le ..
  intro s m h cover R hr hd
  have lim : Tendsto (fun z => z*h.yCost) (𝓝[>] 1) (𝓝 h.yCost) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 1)
      (tendsto_id (x := 𝓝 (1:ℝ)))).mul_const h.yCost
  refine ge_of_tendsto ((((lim.const_mul R).const_mul _).mul_const _)) ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 1 < z)
  let k := h.scale z
  have st : Strict h k := fun i hi => by
    rw [h.scale_apply (zero_le_one.trans hz.le)]
    exact lt_mul_of_one_lt_left (h.mem_support.mp hi) hz
  obtain ⟨A,hA⟩ := (Chart.stable_profile k).exists
  rw [← h.yCost_scale (zero_le_one.trans hz.le)]
  refine ge_of_tendsto ((((test_yCost A k).const_mul R).const_mul _).mul_const _) ?_
  filter_upwards [test s m h k cover st A hA] with u hu
  refine le_trans ?_ (L.loss_product xy m hr (.of_forall hd) A u a b t)
  rw [loss,le_sub_iff_add_le',crop_eq, ← (L.proj_bi ..).eq, map_mul, End.coeHom_mul]
  refine (rk_frobenius _ _ _).trans ?_
  rw [← Category.assoc, ← End.coeHom_mul, ← map_mul, (L.proj_bi ..).eq, ← L.crop_eq, hu,rk_zero,zero_add]

variable {ps qs : List (Cut (Twist I (RefinedPole p) Seam))}
variable (l : QSlot.Live X (pins p x y) qs)

def Dark (d : Cut T) (w : Ops X x y) : Prop :=
  ∀ t, QSlot.inc (QSlot X qs) d t ≫ (TowerEnd.slot _ l w).coeHom.app t = 0

local notation "ray" => (Atlas.rays I Seam (atlas (RefinedPole p)))

include L in
lemma dark_high (r : QSlot.Regular X qs) (d : Cut T) (w : Ops X x y)
    (h : ∀ᶠ t in (ray).high,
      Q.map ((Γ (QSlot X qs)).map (homOfLE (le_add_of_nonneg_right d.2))) ≫
        (TowerEnd.probe Q _ l (t+d) w).coeHom = 0) :
    Dark l d w := by
  let u := (Sat.id (QSlot X qs)).relax d.2
  have e : u.append (TowerEnd.slot _ l w).coeHom = 0 := by
    have := L.setting.full
    apply L.setting.measures.sat_ext (L.setting.mat r) (L.setting.mat r)
    filter_upwards [h] with t ht
    unfold u
    rw [Sat.Γ_append,Sat.Γ_relax,Sat.Γ_id,Sat.append_app,Sat.relax_app,Sat.id_app,Q.map_comp,
      Sat.Γ_zero, Sat.zero_app,Q.map_zero]
    exact ht
  intro t
  exact congrArg (fun f : Sat (QSlot X qs) (QSlot X qs) d =>
    f.app (t-d) t (sub_add_cancel ..).le) e

omit [Finite I] [LinearOrder I] in
include l in
lemma past_window (i : Side) :
    ∃ a, QSlot.Killed (QSlot X qs) (window p (i.axis x y) a) := by
  obtain ⟨a,k⟩ := l _ (i.sub List.mem_cons_self)
  rw [← map_nsmul,nsmul_eq_mul,mul_one] at k
  exact ⟨a,k.mono (expPin_le_window ..)⟩

include L l in
private lemma span (hE : E.val.Compact) :
    ∃ a b, QSlot.Restr X (box p x y a b) qs ∧
      QSlot.Restr X (box p x y a b) (contactCuts p x y E a) := by
  obtain ⟨a,ka⟩ := past_window l .fst
  obtain ⟨b,kb⟩ := past_window l .snd
  obtain ⟨d,kd⟩ := L.killed_y hE a
  simp only [QSlot.Restr,box,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  exact ⟨a,max b d,⟨ka,kb.mono (OrderHomClass.monotone _ (le_max_left ..))⟩,
    killed_x,kd.mono (OrderHomClass.monotone _ (le_max_right ..))⟩

lemma epi_high (r : QSlot.Regular X ps) (r' : QSlot.Regular X qs)
    (k : QSlot.Restr X ps qs) :
    ∀ᶠ t in (ray).high,
      Epi (L.S.send r r' (QSlot.Step.self.mpr k) (x := t)) := by
  have := L.setting.right
  have := L.setting.left
  filter_upwards [L.setting.epi_res r' k] with t h
  apply L.S.send_epi
  rwa [QSlot.Step.sections_res]

private theorem compare_length {C : Type*} [Category* C] [Abelian C] [Length C]
    {B B' Y Y' K : C}
    (q : B ⟶ K) [Epi q] (r : B ⟶ Y) (w : Y ⟶ Y)
    (bound : rk (prod.lift q (r ≫ w)) ≤ len K)
    (i : B' ⟶ B) (zero : i ≫ q = 0)
    (r' : B' ⟶ Y') [Epi r'] (j : Y' ⟶ Y) (comm : r' ≫ j = i ≫ r) :
    j ≫ w = 0 := by
  have h : i ≫ prod.lift q (r ≫ w) = 0 := by
    have fro := rk_frobenius i (prod.lift q (r ≫ w)) prod.fst
    rw [prod.lift_fst,rk_of_epi q,zero,rk_zero,zero_add] at fro
    exact (rk_eq_zero _).mp (le_antisymm
      (le_of_add_le_add_right ((fro.trans bound).trans_eq (zero_add _).symm)) (rk_nonneg _))
  rw [← cancel_epi r',← Category.assoc,comm,Category.assoc,← prod.lift_snd q (r ≫ w),
    ← Category.assoc,h,zero_comp,comp_zero]

include xy in
/-- On a live regular slot, a test operator annihilates the seam image. -/
theorem dark_of_test (falls : L.FallsLaw)
    (r : QSlot.Regular X qs) (hE : E.val.Compact)
    (w : Ops X x y) (test : L.Test E (fun g => TowerEnd.slot _ l (w*g) = 0)) :
    Dark l (seamCut x y E) w := by
  obtain ⟨a,b,i,j⟩ := L.span l hE
  let rB := L.box_regular a b
  let rC := L.regular E a
  let lB := box_live (p := p) (x := x) (y := y) (X := X) a b
  let lC := L.live hE a
  let d := (seamCut x y E : Cut T)
  apply L.dark_high l r
  filter_upwards [L.epi_high rB r i,
    ((ray).high_shift d.val).eventually (L.epi_high rB rC j)]
    with t epi epi'
  let u := t + d.val
  let f := prod.lift (L.S.send rB rC (QSlot.Step.self.mpr j) (x := u))
    (L.S.send rB r (QSlot.Step.self.mpr i) ≫ (L.S.listen _ r u _ l w).coeHom)
  have bound : rk f ≤ len (L.S.read _ rC u) := by
    refine (L.test_bound xy hE f ?_).trans_eq (L.S.len_contact p xy hE a u).symm
    intro s m h k cov st A hk
    filter_upwards [test s m h k cov st A hk, falls hE a m cov st A hk] with z op con
    have ho := (L.hear _ r _).mp op u
    have hc := (L.hear _ rC _).mp ((L.mem_relations ..).mp (con false)) u
    unfold onRoom f
    apply prod.hom_ext
    · rw [Category.assoc,prod.lift_fst, ← L.S.send_listen _ _ _ _ lB lC,
        hc,End.coeHom_zero,comp_zero,zero_comp]
    · rw [Category.assoc,prod.lift_snd, ← L.S.send_listen_assoc _ _ _ _ lB l,
        ← End.coeHom_mul, ← map_mul, ho, End.coeHom_zero,comp_zero,zero_comp]
  have le : t ≤ u := le_add_of_nonneg_right d.2
  have target := compare_length (L.S.send rB rC (QSlot.Step.self.mpr j) (x := t+d.val))
    (L.S.send rB r (QSlot.Step.self.mpr i)) (L.S.listen _ r u _ l w).coeHom bound
    (L.S.send rB rB (.inc le))
    (by rw [L.S.send_trans]
        exact L.S.send_zero _ _ _ (QSlot.killed _ List.mem_cons_self) le_rfl)
    (L.S.send rB r (QSlot.Step.self.mpr i)) (L.S.send r r (.inc le))
    (by rw [L.S.send_trans,L.S.send_trans])
  apply_fun (·.hom) at target
  simp only [ObjectProperty.FullSubcategory.comp_hom,Sounder.hom_send,QSlot.Step.sections_map] at target
  exact target

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
