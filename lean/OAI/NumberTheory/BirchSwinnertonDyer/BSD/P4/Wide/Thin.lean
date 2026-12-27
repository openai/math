module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.Pro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank

/-!
# Recovery helpers on bands

Freyd–Mitchell detection; squeeze by bands of small length.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat FM
open scoped ENNReal
variable {C : Type*} [Category* C] [Abelian C]

def Band.Thin [LengthInf C] (Y : Band C) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ d : ℝ, 0 < d ∧
    ∀ k l, l-k = d → elen (Y.B k l) < ε

variable [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]

namespace Band

variable {X Y : Band C} {s t : ℝ} {x y : PEl X.L}

def Dark (X : Band C) (s : ℝ) (x : PEl X.L) : Prop := x ∈ asP (X.depth s)

theorem dark_iff : X.Dark s x ↔ ∃ y, pap (X.jetι s) y = x :=
  asP_image ..

theorem dark_zero : X.Dark s 0 := Submodule.zero_mem _
theorem Dark.add (p : X.Dark s x) (q : X.Dark s y) : X.Dark s (x+y) := Submodule.add_mem _ p q
theorem Dark.sub (p : X.Dark s x) (q : X.Dark s y) : X.Dark s (x-y) := Submodule.sub_mem _ p q
theorem Dark.neg (p : X.Dark s x) : X.Dark s (-x) := Submodule.neg_mem _ p

theorem Dark.weaken (p : X.Dark s x) (h : t ≤ s) : X.Dark t x :=
  asP_le.mpr (X.depth_anti h) p

theorem dark_jet (x : PEl (X.J s)) : X.Dark s (pap (X.jetι s) x) :=
  dark_iff.mpr ⟨_,rfl⟩

variable [AB5OfSize.{0,0} C] {T : C}

theorem dark_jet_iff (x : PEl (X.J s)) :
    X.Dark t (pap (X.jetι s) x) ↔ pap (X.jetπ s t) x = 0 := by
  rw [Dark,← asP_pull,X.pull_depth,asP_ker]

omit [AB5OfSize.{0,0} C] in
private theorem dark_all (f : T ⟶ X.L) (s : ℝ) :
    (∀ u, X.Dark s (pap f u)) ↔ (⊤ : Subobject T) ≤ (X.depth s).pull f := by
  rw [← asP_le,asP_top]
  simp only [SetLike.le_def,Submodule.mem_top, true_implies,asP_pull]
  rfl

theorem zero_of_dark [SubobjectComplete C] (f : T ⟶ X.L)
    (h : ∀ s u, X.Dark s (pap f u)) :
    f = 0 := by
  have hd : (⊤ : Subobject T) ≤ kernelSubobject f := by
    rw [← Subobject.pull_bot,← X.iInf_depth, Subobject.pull_iInf]
    exact le_iInf fun s => (dark_all ..).mp (h s)
  exact pap_ext fun u => by
    rw [pap_zero,← asP_ker]
    exact asP_le.mpr hd (by simp)

variable [LengthInf C]

theorem defect_depth (X : Band C) (s t : ℝ) :
    edefect (X.depth s) (X.depth t) ≤ elen (X.B s t) := by
  rw [X.depth_eq_image s,← Subobject.push_top, edefect_push,X.pull_depth,
    ← esize_push_eq_edefect]
  exact esize_le_elen _

/-- Force x to be dark at s: it suffices to check this whenever a separate signal
y, always dark at l, stays dark to l+d, provided we can do it for all d>0. -/
theorem Thin.squeeze (thin : Y.Thin) (x : T ⟶ X.L)
    (test : ∀ d : ℝ, 0 < d → ∃ (l : ℝ) (y : T ⟶ Y.L),
      (∀ u, Y.Dark l (pap y u)) ∧
      (∀ u, Y.Dark (l+d) (pap y u) → X.Dark s (pap x u))) :
    ∀ u, X.Dark s (pap x u) := by
  rw [dark_all, ← edefect_eq_zero]
  by_contra ne
  obtain ⟨d,dp,hd⟩ := thin _ ne
  obtain ⟨l,y,ly,h⟩ := test d dp
  have le : (Y.depth (l+d)).pull y ≤ (X.depth s).pull x := by
    rw [← asP_le,SetLike.le_def]
    simp only [asP_pull]
    exact fun _ => h _
  exact (hd l (l+d) (by ring)).not_ge <|
    (edefect_mono ((dark_all ..).mp ly) le).trans <|
      (edefect_pull_le ..).trans (defect_depth ..)

theorem Thin.closed (thin : X.Thin) (x : T ⟶ X.L)
    (h : ∀ t < s, ∀ u, X.Dark t (pap x u)) :
    ∀ u, X.Dark s (pap x u) :=
  thin.squeeze x fun d dp => ⟨s-d, x, h _ (by linarith), by simp⟩

end Band

/-! ## Regular meromorphic sections -/

variable [SubobjectComplete C] {V : Type} (X : Wide V C) {S : Set V}

open Subobject

theorem cap_reg (finite : Finite S)
    (x : PEl (X.M S))
    (h : ∀ v ∈ S, (X.band v).Dark 0 (pap (X.loc S v) x)) :
    pap (X.mero S).arrow x ∈ asP (X.cap 0) := by
  rw [← asP_pull,← window_full_cap _ (fun _ _ => rfl), window]
  let := Fintype.ofFinite S
  have e (f : S → Subobject (X.M S)) : ⨅ i, f i = Finset.univ.inf f := by
    simp [Finset.inf_eq_iInf]
  rw [e,asP_fin_inf]
  intro v _
  rw [asP_pull]
  have : depths S 0 v = 0 := by simp [depths]
  rw [this]
  exact h _ v.property

theorem approximate [Finite S] [AB5OfSize.{0,0} C]
    (high : X.High 0) (x : ∀ v : S, PEl ((X.band v).L)) :
    ∃ y : PEl (X.M S), ∀ v : S, (X.band v).Dark 0 (x v - pap (X.loc S v) y) := by
  classical
  have : Epi (X.cutParts S S 0) := by
    rw [show 0 = depths S 0 by ext; simp [depths]]
    exact X.epi_cutParts le_rfl ⟨0,high, fun _ _ => rfl⟩
  let := Fintype.ofFinite S
  let z (v : S) : PEl (X.cuts S 0 v) := pap ((X.band v).depth 0).proj (x v)
  obtain ⟨y,hy⟩ := surjective_pap (X.cutParts S S 0) (∑ v, pap (Pi.ι _ v) (z v))
  refine ⟨y,fun v => ?_⟩
  change (X.band v).Dark ((0 : S → ℝ) v) _
  rw [Band.Dark,← pap_proj_zero,map_sub,← pap_comp,← cutParts_π X S S 0 v,
    pap_comp,hy,map_sum, Finset.sum_eq_single v]
  · rw [← pap_comp, Pi.ι_π_eq_id, pap_id]; exact sub_self _
  · intro w _ hw; rw [← pap_comp,Pi.ι_π,_root_.dite_eq_right hw,pap_zero]
  · simp

theorem Band.zero_test_depth [AB5OfSize.{0,0} C]
    {T : C} {A : Pro C} {I : Type} [Finite I] {Y : I → Band C}
    (probe : ∀ i, Pro.const.obj T ⟶ Pro.const.obj (Y i).L)
    {f : Pro.const.obj T ⟶ A}
    (test : ∀ (U : C) (r : U ⟶ T) (h : ℝ), 0 < h →
      (∀ i u, (Y i).Dark (-h) (ap (probe i) (pap r u))) →
      Pro.const.map r ≫ f = 0) :
    f = 0 := by
  apply zero_test_bounded probe (J:=ℝ) (fun i t => (Y i).depth (-t))
  · intro i t s e
    exact (Y i).depth_anti (neg_le_neg e)
  · intro i
    refine top_unique ((Y i).iSup_depth.symm.trans_le ?_)
    exact iSup_le fun t => le_iSup_of_le (-t) (by rw [neg_neg])
  · intro U r t h
    exact test U r (max t 1) (by positivity) fun i u =>
      Dark.weaken (h i u) (neg_le_neg (le_max_left ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
