module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Occult
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Spanning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Link
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.DetectionPatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! Matrix estimate: impose the tilde demands and compare reductions. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Finset
open scoped Classical Topology
open BSD.H.Mat

noncomputable section

namespace BSD.P2.Detection
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat
variable {A : Arith} [Shifts A]

section Split

variable {F : Level} {p : Pole}

lemma depth_sum (data : Data A.depth F)
    {K : Type*} (s : Finset K) (q : K → Pole) (hq : ∀ k, Effective F (q k)) :
    Effective F (∑ k ∈ s, q k) ∧
      A.depth (∑ k ∈ s, q k) = ∑ k ∈ s, A.depth (q k) := by
  induction s using Finset.induction_on with
  | empty => simp [Effective.zero]
  | insert k s hk ih =>
    rw [sum_insert hk,sum_insert hk,data.add (hq k) ih.1,ih.2]
    exact ⟨(hq k).add ih.1, rfl⟩

omit [Shifts A] in
lemma le_down_sum {K : Type*} (s : Finset K) (q : K → Depth A)
    (hq : Pairwise (fun i j => (q i).Coprm (q j)))
    {X : A.C} (S : Subobject X)
    (h : ∀ i ∈ s, S ≤ (q i).down X) :
    S ≤ (∑ k ∈ s, q k).down X := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hc : (q k).Coprm (∑ i ∈ s, q i) :=
      Depth.coprm_sum_right fun i hi => hq (ne_of_mem_of_not_mem hi hk).symm
    rw [sum_insert hk,hc.down_inf]
    exact le_inf (h k (by simp)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma le_down_depth (data : Data A.depth F) (hp : Effective F p)
    {X : A.C} (S : Subobject X)
    (h : ∀ z, 0 < p.down F z → S ≤ (A.shiftAt F z (p.down F z)).down X) :
    S ≤ (A.depth p).down X := by
  let s := (p.downFinsupp F).support
  let q z := p.down F z • (Cell.place F z).pole
  have hq z : Effective F (q z) := (Effective.place F z).smul (Pole.down_nonneg hp.nonneg z)
  have he : p = ∑ z ∈ s, q z :=
    hp.valid.1.pin_eq.symm.trans hp.valid.2.pin_eq_ofPlaces
  have hc : Pairwise (fun i j => (A.depth (q i)).Coprm (A.depth (q j))) := by
    intro i j hij
    apply data.coprm (hq i) (hq j)
    refine le_antisymm ?_ (le_inf (hq i).nonneg (hq j).nonneg)
    rintro (v|z)
    · by_cases h : v.res F = i
      · simp [q,h,hij]
      · simp [q,Cell.place_pole_inl,h]
    · exact min_le_of_left_le ((hq i).valid.1 z).le
  rw [he,(depth_sum data s q hq).2]
  refine le_down_sum _ _ hc _ (fun z hz => ?_)
  unfold q; rw [A.depth_place _ _ (Pole.down_nonneg hp.nonneg z)]
  exact h z ((Pole.down_nonneg hp.nonneg z).lt_of_ne
    (Finsupp.mem_support_iff.mp hz).symm)

end Split

omit [Shifts A] in
lemma carries_down {X Y : A.C} [Bundle Y] (f : X ⟶ Y)
    (d : Depth A) (h : imageSubobject f ≤ d.down Y) :
    Carries 0 d (A.η.map f) := by
  rw [Carries.from_zero_iff]
  refine ⟨(d.down Y).factorThru f (Subobject.image_le_iff.mp h) ≫ inv (d.lift Y), ?_⟩
  rw [Category.assoc, ← d.lift_arrow, IsIso.inv_hom_id_assoc, Subobject.factorThru_arrow]


namespace Probe

variable (r : Probe) {T : Tape A} {w : ℝ}
variable {I : Type} [Fintype I] (p : BudgetPlan r.F I)

def tabs (j : I) : Finset (I × Place r.F) :=
  univ.biUnion fun i => ((p.w i j).downFinsupp r.F).support.image (Prod.mk i)

def cash (j) (x : I × Place r.F) := (p.w x.1 j).down r.F x.2

lemma tabs_iff (i j z) : (i,z) ∈ r.tabs p j ↔ 0 < r.cash p j (i,z) := by
  simp [tabs,cash]
  exact Pole.down_nonneg (p.w_eff i j).nonneg z

@[expose] public def price (v : Place r.F) (s : ℝ) :=
  (r.ρ*s) • (Cell.place r.F (r.image v)).pole

variable (V Y : I → Cut (T.obj w))

@[expose] public def Bridges : Prop :=
  ∀ i j z, let c := (p.w i j).down r.F (r.image z)
    0 < c → (∃ y, z = Place.finite y) ∧
      V i ≤ Y j ⊔ T.cut w ((c / r.ρ) • (Cell.place r.F z).pole)

def charge (A : Arith) [Shifts A] (j) (x : I × Place r.F) :=
  A.shiftAt r.F x.2 (r.cash p j x)

def lineCut (T : Tape A) (w : ℝ) (j) (x : I × Place r.F) :=
  T.cut w ((r.cash p j x / r.ρ) • (Cell.place r.F (r.g • x.2)).pole)

def tax (T : Tape A) (w : ℝ) (n : ℕ) (j) :=
  ∑ x ∈ r.tabs p j, (r.charge p A j x).leak (r.e T w n) (r.lineCut p T w j x)

lemma tabs_map (x : Place r.F) : r.image (r.g • x) = x := inv_smul_smul ..

variable (bridge : r.Bridges p V Y)
include bridge

omit [Shifts A] in
lemma event {j} {x : I × Place r.F} (hx : x ∈ r.tabs p j) :
    0 < r.cash p j x ∧
    (∃ y, r.g • x.2 = Place.finite y) ∧
    V x.1 ≤ Y j ⊔ r.lineCut p T w j x := by
  obtain ⟨i,z⟩ := x
  have hc := (r.tabs_iff p ..).mp hx
  have h := bridge i j (r.g • z)
  rw [r.tabs_map] at h
  exact ⟨hc,h hc⟩

variable [Good A] [T.Good]

lemma tax_limit (j) :
    Tendsto (fun n => r.tax p T w n j / r.vol n) atTop (𝓝 0) := by
  unfold tax
  simp_rw [Finset.sum_div]
  rw [← sum_const_zero (s := r.tabs p j)]
  refine tendsto_finsetSum _ fun x hx => ?_
  obtain ⟨hc,⟨y,hy⟩,_⟩ := r.event p V Y bridge hx
  have h := r.finite T (w := w) y (div_pos hc r.ρ_pos) (le_refl 0)
  unfold leak line drop at h
  simp_rw [← hy,r.tabs_map,mul_div_cancel₀ _ r.ρ_pos.ne', zero_smul,add_zero] at h
  exact h

variable (data : Data A.depth r.F)
variable (y : ∀ i, Clear (Y i))
variable {v : _} {s : ℝ} (hd : p.d = r.price (.infinite v) s) (hs : 0 < s)
include data y hd hs
variable {n : ℕ} (hw : r.vol n ≤ w)

lemma column (j) :
    ∃ Z, ∃ g : r.screen n (Y j) ⟶ Z,
      Bundle Z ∧ IsIso (A.η.map g) ∧ deg Z ≤ r.fee T w n + r.tax p T w n j ∧
      IsIso ((A.depth p.d).redMap g) ∧ IsIso ((A.depth p.e).redMap g) ∧
      ∀ i, (A.depth (p.w i j)).thru
        ((r.e T w n ≫ r.readout n (Y j)) ≫ g) (V i) = ⊥ := by
  have := r.read_bundle n (y j).rational
  obtain ⟨Z,g,b,k,t,h,hg⟩ := patch (r.e T w n ≫ r.readout n (Y j))
    (r.tabs p j) (r.charge p A j) (r.lineCut p T w j)
  refine ⟨Z,g,b,k,t.trans ?_,hg _ ?_, hg _ ?_, ?_⟩
  · exact add_le_add ((r.read_cost n (y j)).trans (r.fee_le T w n))
      (sum_le_sum fun _ _ => Depth.leak_comp ..)
  · intro x hx
    obtain ⟨_,⟨z,hz⟩,_⟩ := r.event p V Y bridge hx
    rw [hd,price,A.depth_place _ _ (mul_pos r.ρ_pos hs).le]
    exact A.shiftAt_coprm _ (fun e => by
      rw [← e,image,smul_inv_smul] at hz; cases hz) _ _
  · rintro ⟨i,z⟩ hx
    refine (A.shiftAt_coprm_depth p.e_eff.nonneg p.e_eff.valid.1 p.e_eff.valid.2 ?_ _).symm
    have eq := Pole.down_inf p.e (p.w i j) _ z
    rw [p.w_sep,Pole.down_zero] at eq
    exact ((min_choice ..).resolve_right (fun h =>
      ((r.tabs_iff p ..).mp hx).ne (eq.trans h))).symm.trans eq.symm
  · intro i
    rw [Depth.thru_eq_bot]
    apply le_down_depth data (p.w_eff i j)
    intro z hz
    have hx := (r.tabs_iff p ..).mpr hz
    obtain ⟨hc,_,hle⟩ := r.event p V Y bridge hx
    rw [← Depth.thru_eq_bot, ← le_bot_iff]
    refine (Depth.thru_split _ _ (y j) ?_ hle ?_).trans (h _ hx).le
    · exact T.clear_cut_pin w
        (smul_nonneg (div_pos hc r.ρ_pos).le (Cell.pole_nonneg _))
        ((Cell.isPin_place _ _).smul _)
    · rw [pushCut_comp, le_bot_iff.mp (r.read_kills n (y j).rational),pushCut_bot]

variable (x : ∀ i, Clear (V i))
include hw x

lemma matrix {a} (sig : Signal p a) :
    (∑ i, (A.depth p.d).leak (r.e T w n ≫ r.readout n (Y i)) (V i)) * p.e.width ≤
      (a * (r.vol n * p.e.width) +
        ∑ j, (r.fee T w n + r.tax p T w n j)) * p.d.width := by
  choose Z g bun gen charge localIso _ paid using r.column p V Y bridge data y hd hs (n := n)
  let c i := r.readout n (Y i) ≫ g i
  let q i := r.e T w n ≫ c i
  let f i := (sat (V i)).arrow ≫ r.e T w n
  have := r.epi T hw
  have epi (i) : Epi (A.η.map (q i)) := by
    simp only [q,c,Functor.map_comp]
    infer_instance
  have hit i j : Carries 0 (A.depth (p.w i j)) (A.η.map (f i ≫ c j)) := by
    apply carries_down
    rw [show f i = _ ≫ _ from rfl,Category.assoc]
    simpa only [Category.assoc] using! (Depth.thru_eq_bot ..).mp (paid j i)
  have := fun i => (x i).neutral
  have h := link data sig q f c hit
  rw [data.cost p.d_eff,data.cost p.e_eff,r.mass_S] at h
  refine le_trans (le_of_eq (congrArg (· * _) (sum_congr rfl ?_))) (h.trans ?_)
  · intro i _
    rw [← Depth.leak_comp_mono _ _ _ (g i),Depth.leak_eq,Depth.thru_as_image]
    simp only [f,c,Category.assoc]
  · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (sum_le_sum fun j _ => charge j))
      (Pole.width_nonneg p.d_eff.nonneg)

omit hw in
/-- Upper bound on the total length, normalized by slot volume
(arbitrary strict slack). -/
public theorem total {a} (sig : Signal p a) (he : 0 < p.e.width) (hw : 0 < w)
    {c : ℝ} (hc : (a + Fintype.card I * (r.ρ*w)/p.e.width)*p.d.width < c) :
    ∀ᶠ n in atTop,
      (∑ i, (A.depth p.d).leak (r.e T w n ≫ r.readout n (Y i)) (V i)) / r.vol n < c := by
  have h := tendsto_finsetSum univ fun i _ => (r.fee_limit T w).add
    (r.tax_limit p V Y bridge i)
  simp_rw [add_zero, ← add_div, ← sum_div] at h
  rw [sum_const, nsmul_eq_mul, card_univ] at h
  filter_upwards [r.vol_small hw, (((h.div_const p.e.width).const_add
    (a:ℝ)).mul_const p.d.width).eventually (gt_mem_nhds hc)] with n hn h
  have m := r.matrix p V Y bridge data y hd hs hn x sig
  have := r.vol_pos n
  refine lt_of_le_of_lt ?_ h
  rw [div_le_iff₀ this, ← mul_le_mul_iff_left₀ he]
  exact m.trans_eq (by field_simp)

end Probe
end BSD.P2.Detection

end
end OAI.NumberTheory.BirchSwinnertonDyer
