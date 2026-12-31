module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.PoleData
import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-!
# Shells under the pole projection lie in any boundary collar
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open BLine Pole

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {A : S.Star}

section
variable {X Ω : Type*} [TopologicalSpace X] {T : Ω → Cp p}

def shell (T : Ω → Cp p) : Filter Ω := comap (fun y => ‖T y‖) (𝓝[<] 1)

lemma shell_iff {P : Ω → Prop} :
    (∀ᶠ y in shell T, P y) ↔ ∃ r, r < 1 ∧ ∀ y, r < ‖T y‖ → ‖T y‖ < 1 → P y := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨r,hr,hi⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
    exact ⟨r,hr,fun y h₁ h₂ => h (hi ⟨h₁,h₂⟩)⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨Set.Ioo r 1, mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨r,hr,subset_rfl⟩,
      fun y hy => h y hy.1 hy.2⟩

lemma shell_avoid {P : Ω → Prop} {r : ℝ} (hr : r < 1)
    (h : ∀ x, P x → ∀ y, P y → dist (T x) (T y) ≤ r) :
    ∀ᶠ y in shell T, ¬ P y := by
  rw [shell_iff]
  by_cases hx : ∃ x, P x ∧ ‖T x‖ < 1
  · obtain ⟨x,hx,ht⟩ := hx
    exact ⟨_,max_lt hr ht,fun y hy _ py => hy.not_ge
      (Ultra.via ((h y py x hx).trans (le_max_left ..)) (le_max_right ..))⟩
  exact ⟨r,hr,fun y _ hy py => hx ⟨y,py,hy⟩⟩

def SmallOsc (q : Ω → X) (x : X) (f : Ω → Cp p) :=
  ∃ s ∈ 𝓝 x, ∃ r, r < 1 ∧ ∀ y, q y ∈ s → ∀ z, q z ∈ s → dist (f y) (f z) ≤ r

variable {q : Ω → X} {x : X} {f g : Ω → Cp p}

lemma shell_escape {B : Set X} (hB : IsCompact B) (h : ∀ x ∈ B, SmallOsc q x T) :
    ∀ᶠ y in shell T, q y ∉ B := by
  have hu x (hx : x ∈ B) : ∃ s ∈ 𝓝 x, ∀ᶠ y in shell T, q y ∉ s := by
    obtain ⟨s,hs,r,hr,hd⟩ := h x hx
    exact ⟨s,hs,shell_avoid hr hd⟩
  choose! s hs ha using hu
  obtain ⟨t,ht,hc⟩ := hB.elim_nhds_subcover s hs
  have : ∀ᶠ y in shell T, ∀ x ∈ t, q y ∉ s x :=
    (eventually_all_finset _).mpr (fun x hx => ha x (ht x hx))
  filter_upwards [this] with y hy hmem
  obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp (hc hmem)
  exact hy x hx hxy

lemma SmallOsc.const (c : Cp p) : SmallOsc q x (fun _ => c) :=
  ⟨_,univ_mem,_,zero_lt_one,by simp⟩

lemma SmallOsc.add (hf : SmallOsc q x f) (hg : SmallOsc q x g) :
    SmallOsc q x (fun y => f y + g y) := by
  obtain ⟨s,hs,r,hr,hf⟩ := hf
  obtain ⟨t,ht,b,hb,hg⟩ := hg
  exact ⟨_,inter_mem hs ht,_,max_lt hr hb,fun y hy z hz =>
    Ultra.dist_add ((hf y hy.1 z hz.1).trans (le_max_left ..))
      ((hg y hy.2 z hz.2).trans (le_max_right ..))⟩

lemma SmallOsc.sum {ι : Type*} {s : Finset ι} {f : ι → Ω → Cp p}
    (h : ∀ i ∈ s, SmallOsc q x (f i)) : SmallOsc q x (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h _ (by simp)) (ih (fun j hj => h j (by simp [hj])))

end

variable {x : BLine (Tilt p (Cp p))} (L : Sheet A)

private lemma oscillates_near {d : Disk K} {e : Disk (Cp p)}
    (h : DiskLift p L.N d e) (hne : x ≠ d.g) (hx : x d.c ≤ d.r)
    {f : SheetDom A → Cp p} (hf : ∀ y z, dist (f y) (f z) ≤ dist (L.z y) (L.z z) / e.r) :
    SmallOsc (fun y : SheetDom A => pt (A.z y)) x f := by
  obtain ⟨b,hb⟩ := exists_eval_lt (show x.rad < d.r from
    lt_of_not_ge fun hr => hne (eq_gauss hr hx))
  obtain ⟨r,hr,hlt⟩ := exists_between hb
  have rp := (x.nonneg b).trans hr.le
  have ht : sheetScale p L.N r < e.r := h.r_eq.symm ▸ (scale_lt rp d.pos.le).mpr hlt
  refine ⟨{y | y b ≤ r}, (continuous_eval b).continuousAt (ge_mem_nhds hr), _,
    (div_lt_one e.pos).mpr (max_lt ht h.thick), fun y hy z hz => ?_⟩
  refine (hf y z).trans (div_le_div_of_nonneg_right ?_ e.pos.le)
  refine (le_max_left _ (3/4)).trans ?_
  rw [L.dist_z]
  exact max_le_max ((scale_le dist_nonneg rp).mpr
    (Ultra.trans (show dist (A.z y) b ≤ r from hy) ((dist_comm ..).trans_le hz))) le_rfl

private lemma oscillates_far {d : Disk K} {e : Disk (Cp p)}
    (h : DiskLift p L.N d e) (hc : ‖d.c‖ ≤ 1) (hx : d.r < x d.c) :
    SmallOsc (fun y : SheetDom A => pt (A.z y)) x (fun y => inside e (L.z y)) := by
  obtain ⟨r,hr,hlt⟩ := exists_between hx
  have rp := d.pos.le.trans hr.le
  have ht : e.r < sheetScale p L.N r := h.r_eq.trans_lt ((scale_lt d.pos.le rp).mpr hr)
  have hp := e.pos.trans ht
  have hi (y : SheetDom A) (hy : r ≤ dist (A.z y) d.c) :
      ‖inside e (L.z y)‖ ≤ e.r / sheetScale p L.N r := by
    have ny := L.norm_z y
    rw [L.z_eq, val_one] at ny
    rw [norm_inside]
    apply div_le_div_of_nonneg_left e.pos.le hp
    apply (le_max_iff.mp (show sheetScale p L.N r ≤ max _ (3/4) from ?_)).resolve_right
      (not_le.mpr (h.thick.trans ht))
    rw [dist_capped ny hc (by rw [L.z_eq, dist_self]; norm_num) h.dist_le]
    exact ((scale_le rp dist_nonneg).mpr hy).trans (le_max_left ..)
  refine ⟨{y | r ≤ y d.c}, (continuous_eval _).continuousAt (le_mem_nhds hlt), _,
    (div_lt_one hp).mpr ht, fun y hy z hz => ?_⟩
  rw [dist_eq_norm]
  exact Ultra.sub (hi y hy) (hi z hz)

private lemma osc (hx : x ∈ A.base.set) (hne : x ∉ A.base.bd) (c : Cp p) :
    SmallOsc (fun y : SheetDom A => pt (A.z y)) x (fun y => T L.base c (L.z y)) := by
  classical
  refine SmallOsc.add (oscillates_near L L.outer_lift ?_ hx.1
    (fun _ _ => (dist_outside ..).le)) (.add (.sum ?_) (.const _))
  · rintro rfl
    exact hne (by simp [Box.bd])
  · intro e he
    obtain ⟨d,hd⟩ := L.holes.surjective ⟨e,he⟩
    have h := L.hole_lift d
    rw [hd] at h
    rcases le_or_gt (x d.val.c) d.val.r with hl|hl
    · refine oscillates_near L h ?_ hl (fun y z => dist_inside
        ((L.maps y).2 e he) ((L.maps z).2 e he))
      rintro rfl
      apply hne
      unfold Box.bd
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ d.2)
    exact oscillates_far L h (star_hole d.2) hl

lemma collar {V : Set (BLine K)} (hV : IsOpen V) (hb : ↑A.dom.bd ⊆ V) (c : Cp p) :
    ∀ᶠ y in shell (fun y => T L.base c (L.z y)), pt y.val ∈ V := by
  have hi := (A.dom.isCompact.diff hV).image_of_continuousOn
    (A.continuous_proj.mono Set.sdiff_subset)
  have h x (hx : x ∈ A.proj '' (A.dom.set \ V)) :
      SmallOsc (fun y : SheetDom A => pt (A.z y)) x (fun y => T L.base c (L.z y)) := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact osc L (A.maps_proj hy.1) (fun he => hy.2 (hb ((A.proj_bd hy.1).mp he))) _
  filter_upwards [shell_escape hi h] with y hy
  by_contra hn
  exact hy ⟨_,⟨y.2,hn⟩,A.proj_pt _ y.2⟩

open Polynomial Study

lemma shell_poly_margin (c : Cp p) (P : (Cp p)[X]) (hp : P ≠ 0) :
    ∃ d, 0 < d ∧ ∀ᶠ y in shell (fun y => T L.base c (L.z y)), d ≤ ‖P.eval (L.z y)‖ := by
  induction hn : P.natDegree generalizing P with
  | zero =>
    have eq := eq_C_of_natDegree_eq_zero hn
    have hz : P.coeff 0 ≠ 0 := fun h => hp (eq.trans (by rw [h,map_zero]))
    exact ⟨_,norm_pos_iff.mpr hz, .of_forall fun y => by nth_rw 2 [eq]; rw [eval_C]⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root P
      (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr ha
    have hq : Q ≠ 0 := right_ne_zero_of_mul hp
    rw [(monic_X_sub_C _).natDegree_mul' hq, natDegree_X_sub_C] at hn
    obtain ⟨d,hd,b⟩ := ih Q hq (by omega)
    have av : ∀ᶠ y in shell (fun y => T L.base c (L.z y)), ¬dist (L.z y) a ≤ 1/2 :=
      shell_avoid (show ((1:ℝ)/2) / (3/4) < 1 by norm_num) fun y hy z hz =>
        (T_lip L (L.maps y) (L.maps z) c).trans (div_le_div_of_nonneg_right
          (Ultra.trans hy ((dist_comm ..).trans_le hz)) (by norm_num))
    refine ⟨(1/2)*d, by positivity, ?_⟩
    filter_upwards [av,b] with y hav hb
    rw [eval_mul, eval_sub, eval_X, eval_C, norm_mul, ← dist_eq_norm]
    exact mul_le_mul (not_le.mp hav).le hb hd.le dist_nonneg

lemma shell_deriv {c} (hc : c ∈ Sheet.diskRing p) :
    ∃ d, 0 < d ∧ ∀ᶠ y in shell (fun y => T L.base c (L.z y)),
      d ≤ ‖(derivative (baseEval (eqn L.base c) (T L.base c (L.z y)))).eval (L.z y)‖ := by
  obtain ⟨d,hd,h⟩ := shell_poly_margin L c _ (wronsk_ne L.base c)
  have hd' : PolyBound (den L.base) 1 := fun i => ((L.data_mem hc).2 i).2
  refine ⟨d,hd,?_⟩
  filter_upwards [h] with y hy
  rw [wronsk_eq _ (L.maps y), norm_mul] at hy
  exact hy.trans (mul_le_of_le_one_right (norm_nonneg _) (hd'.eval (L.norm_z y)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
