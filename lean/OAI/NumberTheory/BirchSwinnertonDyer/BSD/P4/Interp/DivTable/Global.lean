module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Criteria
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Certified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Normalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ExpFamily
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilGrowth

/-!
# Global arithmetic recovery from extended jets

Full jet data through e(d+1) rows recover degree d by a matrix of
controlled height. First we get just exponential growth, at some pole;
this will give fixed integrality off finitely many base places. Then,
given AllWindows, a sharp bound place by place. Finally, at one finite
level make these uniform.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable

open BSD.Common BSD.P2 PowerSeries Filter
local notation "Ω" => AlgebraicClosure ℚ

structure Tame (s : Ω⟦X⟧) : Prop where
  growth : SeriesGrowth s
  field : ∀ᶠ L in atTop, SeriesAtLevel s L

namespace Tame
variable {s t : Ω⟦X⟧}

lemma one : Tame 1 := ⟨.one, Eventually.of_forall fun _ => .one⟩

lemma zero : Tame 0 := ⟨.zero, Eventually.of_forall fun _ => .zero⟩

lemma add (hs : Tame s) (ht : Tame t) : Tame (s+t) :=
  ⟨hs.growth.add ht.growth, (hs.field.and ht.field).mono fun _ h => h.1.add h.2⟩

lemma mul (hs : Tame s) (ht : Tame t) : Tame (s*t) :=
  ⟨hs.growth.mul ht.growth, (hs.field.and ht.field).mono fun _ h => h.1.mul h.2⟩

lemma pow (hs : Tame s) (n : ℕ) : Tame (s^n) :=
  ⟨hs.growth.pow _, hs.field.mono fun _ h => h.pow _⟩

lemma neg (hs : Tame s) : Tame (-s) :=
  ⟨hs.growth.neg, hs.field.mono fun _ h => by simpa using SeriesAtLevel.zero.sub h⟩

lemma inv (hs : Tame s) : Tame s⁻¹ :=
  ⟨hs.growth.inv, hs.field.mono fun _ h => h.inv⟩

lemma sum {ι : Type} [Fintype ι] {s : ι → Ω⟦X⟧} (h : ∀ i, Tame (s i)) :
    Tame (∑ i, s i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

lemma smul (hs : Tame s) (x : Ω) : Tame (x • s) := by
  obtain ⟨L,hL⟩ := Level.exists_mem x
  have : Tame (C x) := ⟨.C x,(eventually_ge_atTop L).mono fun _ h => .C (h hL)⟩
  rw [Algebra.smul_def]
  exact this.mul hs

end Tame

lemma seriesAtLevel_group {s : Ω⟦X⟧} {L : Level} (hs : SeriesAtLevel s L)
    {e : ℕ} (r : Fin e) : SeriesAtLevel (group r s) L := by
  intro n; rw [coeff_group]; exact hs _

lemma family_group {ι : Type} {w : ι → ℕ} {f : ι → Ω⟦X⟧}
    (hf : SeriesFamily w f) {e : ℕ} (r : Fin e) :
    SeriesFamily w (fun i => group r (f i)) := by
  unfold SeriesFamily
  simp_rw [coeff_group]
  refine (ExpFamily.comp hf (fun x : ι × ℕ => (x.1,e*x.2+r.val))).scale (e+1) ?_
  rintro ⟨i,n⟩
  simp only [add_mul,mul_add,mul_one,one_mul]
  omega

lemma Tame.grouped {s : Ω⟦X⟧} (hs : Tame s) {e : ℕ} (r : Fin e) :
    Tame (group r s) :=
  ⟨(family_group (SeriesFamily.const (w:=id) hs.growth) r).growth 0,
    hs.field.mono fun _ h => seriesAtLevel_group h r⟩

variable {T : Tower} (U S : DivTable T) {n : ℕ+}
open scoped Classical

namespace Index
variable {U}

local instance : (U.pencil n).IsArith := (U.isGeom n).radical.isArith

lemma tame_total (a : U.Index n) {d : ℕ} (s : ((T.line n)^d).Section) :
    Tame (a.total.read s) := by
  obtain ⟨z,rfl⟩ := ((U.data n).sections d).surjective s
  rw [← read_id,read_apply]
  apply Tame.sum
  intro m
  rw [PowerSeries.map_id,id_eq,term,gen_self,cross_self, ← a.radical.2]
  have h := (U.pencil n).eventually_goodPoint (U.point n a.pt)
  refine Tame.smul (Tame.mul ?_ (Tame.pow ?_ _)) _
  · exact ⟨Pencil.IsArith.growth_tGen _ _, h.mono fun _ h' => h'.tGen _⟩
  · exact ⟨Pencil.IsArith.growth_tX _, h.mono fun _ h' => h'.tX⟩

lemma tame_gen (a : U.Index n) (g : S.Gen n) : Tame (a.gen S g) := a.tame_total _

lemma tame_cross (a : U.Index n) : Tame (a.cross S) := by
  simpa [cross] using a.tame_total ((S.sec n).pow 1)

end Index

lemma tame_V (i j : U.Gen n) : Tame (U.V n i j) := by
  have h := good_det_adj Tame (fun _ _ => Tame.add) (fun _ _ => Tame.mul)
    (fun _ => Tame.neg) Tame.one (U.F n)
    (fun i j => ((U.slot n i).1.tame_gen U j).grouped (U.slot n i).2)
  exact h.1.inv.mul (h.2 i j)

lemma term_level (n : ℕ+) :
    ∀ᶠ L in atTop, ∀ (a : U.Index n) (d : ℕ) (m : S.Mon n d), SeriesAtLevel (a.term S m) L := by
  refine eventually_all.mpr fun a => ?_
  filter_upwards [(a.tame_cross S).field,
    eventually_all.mpr (fun g => (a.tame_gen S g).field)] with L hc hg d m
  exact (hg _).mul (hc.pow _)

lemma term_family (a : U.Index n)
    {ι : Type} (d : ι → ℕ) (m : ∀ i, S.Mon n (d i)) :
    SeriesFamily d (fun i => a.term S (m i)) := by
  unfold Index.term
  apply SeriesFamily.mul
  · exact SeriesFamily.choose (fun i => (m i).1.gen)
      (g := fun g _ => a.gen S g) (fun g => .const (a.tame_gen S g).growth)
  · exact ((SeriesFamily.powers (a.tame_cross S).growth).comp (fun i => (m i).1.x)).mono
      (fun i => S.x_le (m i))

lemma step_level (n : ℕ+) :
    ∀ᶠ L : Level in atTop, ∀ i : U.Gen n, ∀ d m j,
      U.step S d i m j ∈ L.toIntermediateField := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [U.term_level S n,
    eventually_all.mpr (fun g => (U.tame_V g i).field)] with L ht hv d m j
  exact ((hv _).mul (seriesAtLevel_group (ht _ _ _) _)) _

lemma step_bound {ι : Type} (d : ι → ℕ) (i : ι → U.Gen n)
    (m : ∀ x, U.Mon n (d x)) (j : ∀ x, S.Mon n (d x)) :
    ExpFamily d (fun x => U.step S (d x) (i x) (m x) (j x)) := by
  refine ExpFamily.choose i (g := fun i x => U.step S (d x) i (m x) (j x)) ?_
  intro k
  have hv : SeriesFamily d (fun x => U.V n (m x).1.gen k) :=
    SeriesFamily.choose (fun x => (m x).1.gen)
      (fun g => SeriesFamily.const (U.tame_V g k).growth)
  refine ((hv.mul (family_group (U.term_family S (U.slot n k).1 d j)
    (U.slot n k).2)).coeff (fun x => (m x).1.x)).scale 2 ?_
  intro x
  have := U.x_le (m x)
  omega

lemma restore_level (n : ℕ+) :
    ∀ᶠ L : Level in atTop, ∀ a : U.Index n, ∀ d m j,
      U.restore S d a m j ∈ L.toIntermediateField := by
  filter_upwards [U.step_level S n,S.step_level U n] with L h h' a d m j
  simp only [restore,Matrix.mul_apply,Matrix.sum_apply]
  exact sum_mem fun _ _ => mul_mem (sum_mem fun _ _ => h' ..) (sum_mem fun _ _ => h ..)

lemma restore_bound (a : U.Index n)
    {ι : Type} (d : ι → ℕ) (m j : ∀ x, S.Mon n (d x)) :
    ExpFamily d (fun x => U.restore S (d x) a (m x) (j x)) := by
  simp only [restore,Matrix.mul_apply,Matrix.sum_apply]
  refine ExpFamily.sum (U.pencil n).deg (fun x => ?_) ?_
  · rw [mul_comm]; exact Pencil.card_hMon_upper ..
  apply ExpFamily.mul
  · refine ExpFamily.sum (Fintype.card (S.Gen n))
      (fun x => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_
    exact S.step_bound U
      (fun x : Σ _ : Σ i, U.Mon n (d i), S.Gen n => d x.1.1)
      (fun x => x.2) (fun x => m x.1.1) (fun x => x.1.2)
  · refine ExpFamily.sum a.mult (fun x => by simp [mul_add]) ?_
    exact U.step_bound S
      (fun x : Σ _ : Σ i, U.Mon n (d i), Fin a.mult => d x.1.1)
      (fun x => (U.slot n).symm ⟨a,x.2⟩) (fun x => x.1.2)
      (fun x => j x.1.1)

lemma restore_uniform (n : ℕ+) :
    ∃ p : Pole, p.IsPin ∧ 0 ≤ p ∧ ∀ (a : U.Index n) d m j (v : AbsPlace),
      v.abs (U.restore S d a m j) ≤ Real.exp ((d+1)*p (.inl v)) := by
  let I := U.Index n × (Σ d, S.Mon n d × S.Mon n d)
  obtain ⟨p,hp,h0,hb⟩ := ExpFamily.choose (fun x : I => x.1)
    (fun a => U.restore_bound S a _ (fun x : I => x.2.2.1) (fun x => x.2.2.2))
  exact ⟨p,hp,h0,fun a d m j v => hb v (a,⟨d,m,j⟩)⟩

variable {U S} {M : ℕ}

/-- Choose local embedding admitting windows at an arbitrary place. -/
public theorem AllWindows.local_exists {B : Pole} (h : U.AllWindows S n M B) (x : AbsPlace) :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : CompleteSpace K),
      IsAlgClosed K ∧ RegularField K ∧ (x.base ≠ .infinite ratInf → IsUltrametricDist K) ∧
      ∃ σ : Qbar →+* K, (∀ z, ‖σ z‖ = x.abs z) ∧ U.Windows S n σ M (B (.inl x)) := by
  cases hx : x.base with
  | finite p =>
    let q : Nat.Primes := p
    obtain ⟨σ,hσ⟩ := AbsPlace.exists_padic (p := q) hx ℂ_[q]
    exact ⟨ℂ_[q], inferInstance, inferInstance, inferInstance, inferInstance, fun _ => inferInstance,
      σ, hσ, h.finite x σ.toRingHom hσ⟩
  | infinite p =>
    obtain rfl : p = ratInf := Subsingleton.elim ..
    obtain ⟨σ,hσ⟩ := AbsPlace.IsArch.exists_complex hx
    exact ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance, fun hf => (hf rfl).elim,
      σ, hσ, h.arch x σ hσ⟩

variable {K : Type} [NormedField K] [CompleteSpace K] [IsAlgClosed K]
  {σ : AlgebraicClosure ℚ →+* K} {L : ℝ}

open Real (exp)

lemma step_rate (h : U.Assay S n σ M L) (g : U.Assay U n σ M L) :
    ∀ᶠ d in atTop, ∀ (i : U.Gen n) m j,
      ‖σ (U.step S d i m j)‖ ≤ exp (10 * rate M L * d) := by
  filter_upwards [g.spool,h.forward_coeff,eventually_ge_atTop 1] with d hp hd hd' i m j
  rw [step,Matrix.of_apply,← coeff_map,map_mul,← group_map,← Index.read_single]
  rw [show 10 * rate M L * d = 4 * rate M L*d + 6 * rate M L*d by ring, Real.exp_add]
  apply hp _ _ _ (Real.exp_pos _).le
  intro k hk
  have hc : (U.slot n i).1.mult ≤ M := h.cap _
  have hk' : k ≤ 4*M*d :=
    hk.le.trans ((Nat.mul_le_mul hc (show d+1 ≤ 4*d by omega)).trans (le_of_eq (by ring)))
  simpa [Pi.norm_single] using hd (U.slot n i).1 (Pi.single j 1) k hk'

lemma sum_exp {ι : Type} [Fintype ι] {R : Type} [NormedAddCommGroup R]
    {f : ι → R} {A B : ℝ} (hb : Fintype.card ι ≤ exp B)
    (hf : ∀ i, ‖f i‖ ≤ exp A) :
    ‖∑ i, f i‖ ≤ exp (B+A) := by
  rw [Real.exp_add]
  apply (norm_sum_le_of_le _ (fun i _ => hf i)).trans
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

lemma restore_rate (h : U.SetUp S n σ M L) :
    ∀ᶠ d in atTop, ∀ (a : U.Index n) m j,
      ‖σ (U.restore S d a m j)‖ ≤ exp (23 * rate M L * d) := by
  have hr := h.ss.rate_pos
  filter_upwards [step_rate h.us h.uu,step_rate h.su h.ss,
    U.absorb_mon n hr (show (0:ℝ) ≤ 1 by simp),
    exp_absorb hr (Fintype.card (S.Gen n)),exp_absorb hr M] with d h₁ h₂ hd hS hM a m j
  rw [mul_one] at hd
  simp only [restore,Matrix.mul_apply,Matrix.sum_apply,map_sum,map_mul]
  let B := rate M L * d
  let A := 10 * rate M L * d
  rw [show 23 * rate M L * d = B + ((B+A)+(B+A)) by unfold A B; ring]
  apply sum_exp hd
  intro i
  rw [norm_mul,Real.exp_add]
  refine mul_le_mul (sum_exp hS (fun _ => h₂ ..))
    (sum_exp ?_ (fun _ => h₁ ..)) (norm_nonneg _) (Real.exp_pos _).le
  exact (Nat.cast_le.mpr (by simpa using h.us.cap a.base)).trans hM

variable {B : Pole} {w : ℚ}

lemma AllWindows.rate (h : U.AllWindows S n M B) (x : AbsPlace) (hw : 0 < w)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ (a : U.Index n) m j,
      x.abs (U.restore S (S.degAt n w l.factorial) a m j) ≤
        exp (l.factorial * (constant M * w * B (.inl x) + ε)) := by
  obtain ⟨K,_,_,_,_,_,σ,hσ,hW⟩ := h.local_exists x
  obtain ⟨b,hb,hcost⟩ := choose_cost M (w:=w) (by positivity) hW.nonneg hε
  have hall := hW.almost.2 b hb
  filter_upwards [(S.degAt_top n hw).eventually (restore_rate hall),
    S.eventually_degAt n hw.le] with l hd he a m j
  rw [← hσ]
  refine (hd a m j).trans (Real.exp_le_exp.mpr ?_)
  rw [he,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have : 0 ≤ constant M * w * B (.inl x) :=
    mul_nonneg (mul_nonneg (constant_pos M).le (by positivity)) hW.nonneg
  linarith only [this,hcost,mul_nonneg hall.ss.rate_pos.le (show 0 ≤ (w:ℝ) by positivity)]

lemma eventually_inverse (U S : DivTable T) (n : ℕ+) (hw : 0 < w)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, (U.table S n w).Inverse (.id Ω) ε l.factorial
      (U.restore S (S.degAt n w l.factorial)) := by
  have hv : ∀ᶠ l : ℕ in atTop, ∀ a : U.Index n, a.mult ≤ (l.factorial : ℝ)* ε :=
    eventually_all.mpr fun a =>
      (factorial_real_top.atTop_mul_const' hε).eventually (eventually_ge_atTop _)
  filter_upwards [S.eventually_degAt n hw.le,hv] with l hd hl
  set d := S.degAt n w l.factorial
  refine ⟨?_,?_⟩
  · intro a z hz
    apply U.restore_kills
    rw [Masks.JetZero, show ((RingHom.id Ω) : Ω → Ω) = id from rfl, Matrix.map_id] at hz
    apply le_trans _ ((a.order_read_id_iff S z _).mpr hz)
    norm_cast
    apply Nat.le_floor
    rw [table_dep,depth]
    push_cast
    rw [hd]
    linarith only [hl a]
  · rw [show ∑ a : U.Index n, U.restore S d a = 1 from ?_, sub_self, Matrix.rank_zero,
      Nat.cast_zero]
    · positivity
    · apply Matrix.ext_of_mulVec_single
      intro i
      rw [Matrix.one_mulVec, Matrix.sum_mulVec, sum_restore]

public theorem AllWindows.recovers (h : U.AllWindows S n M B) (hw : 0 < w) :
    ∃ F E, (U.table S n w).Rec F E ((constant M * (w : ℝ)) • B) := by
  obtain ⟨p,-,-,hp⟩ := U.restore_uniform S n
  obtain ⟨F,hF,hpF,hB⟩ := ((U.restore_level S n).and
    (p.eventually_atLevel.and B.eventually_atLevel)).exists
  let D := (p.finite_support_down F).toFinset
  let E := D.image (Place.below ℚ)
  refine ⟨F,E,fun ε hε => ?_⟩
  filter_upwards [U.eventually_inverse S n hw hε, (eventually_all_finset D).mpr
    (fun v _ => h.rate (F.above v) hw hε)] with l hl hb
  refine ⟨_,hl,fun a m j => ⟨hF a _ m j, fun x => ?_⟩⟩
  rw [Pole.smul_apply]
  by_cases hd : x.res F ∈ D
  · have he : x.base ∈ E := Finset.mem_image.mpr ⟨_,hd,x.below F⟩
    have hx := hb _ hd a m j
    rw [hB.place (Level.res_above (x.res F))] at hx
    rw [_root_.ite_eq_left he]
    let r : F := ⟨_,hF a _ m j⟩
    change x.abs (r:Ω) ≤ _
    change (F.above _).abs (r:Ω) ≤ _ at hx
    rw [← AbsPlace.abs_res,Level.res_above,x.abs_res] at hx
    exact hx
  · have h0 : p (.inl x) = 0 := by simpa [D,hpF.down_res] using hd
    apply (hp a _ m j x).trans
    rw [h0,mul_zero,Real.exp_le_exp]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg (mul_nonneg (constant_pos M).le (by positivity)) (h.nonneg _))
        (by split; exact hε.le; simp))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable
