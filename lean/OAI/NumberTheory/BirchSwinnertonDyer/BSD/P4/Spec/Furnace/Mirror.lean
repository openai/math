module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace.FromPane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Geography
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Thermo.Heat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MoreOps

/-!
# Geometry of the prescribed heat window
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace

open P3.Raw P2 Ribbon _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

section Mirror
variable {C : Context} (a : Spokes) (v : Place ℚ) (m n : ℤ)

local notation "X" => Sheet.ribbon (Sheet.base C) a

/-- Dose formula on named sheets. -/
def Mirror (F : Sheet C) : Prop :=
  ∀ i, F i =
    if i = a.root then C.R.ref + (n : ℝ) • Pole.atBase v + ((n : ℝ) - C.R.b) • Pole.atBase v.spare
    else if i ∈ a.face then C.R.ref + (m : ℝ) • Pole.atBase v.spare
    else C.R.ref

variable (C)

def moss (i : ℝ) : ℝ :=
  (X).width i + (if i ∈ (X).leaves then (m : ℝ) else 0)

abbrev pot := (X).reset v.spare (moss C a m)

local notation "E" => pot C a v m

lemma bare_off (i) (hi : i ∉ (X).leaves) : moss C a m i = (X).width i := by
  simp [moss, hi]

lemma reset_pot : Reset E X v.spare := (Reset.reset _ _ _ (bare_off C a m)).symm

lemma bare_root : (E).base a.root = C.R.ref :=
  (X).reset_of_eq _ _ (bare_off _ _ _ _ (fun h => ((X).mem_leaves.mp h).2 rfl))

lemma bare_not_root {i} (h : i ≠ a.root) : (E).base i =
    if i ∈ a.face then C.R.ref + (m : ℝ) • Pole.atBase v.spare else C.R.ref := by
  rw [base_reset,moss,add_sub_cancel_left]
  have : i ∈ (X).leaves ↔ i ∈ a.face := (X).mem_leaves.trans (and_iff_left h)
  by_cases hi : i ∈ a.face
  · rw [ite_eq_left hi, ite_eq_left (this.mpr hi)]; rfl
  · rw [ite_eq_right hi, ite_eq_right (this.not.mpr hi),zero_smul, add_zero]; rfl

lemma off_pot_width : (E).width a.root = C.R.b := by
  rw [width,bare_root]
  exact Sheet.base_width (C:=C) a.root

lemma fat : ∃ m₀ : ℤ, ∀ m ≥ m₀, (pot C a v m).Fat := by
  obtain ⟨M,hM⟩ := ((X).leaves.finite_toSet.image (fun i => ((X).star.spoke i).mass - (X).width i)).bddAbove
  obtain ⟨z,hz⟩ := exists_int_gt M
  refine ⟨z,fun m hm i hi => ?_⟩
  change i ∈ (X).leaves at hi
  rw [width_reset,moss,ite_eq_left hi,← sub_lt_iff_lt_add']
  exact (hM ⟨_,hi,rfl⟩).trans_lt (hz.trans_le (Int.cast_le.mpr hm))

variable {C a v m n} {F : Sheet C}

lemma valid_pot (ha : P3.Raw.Valid C a) : (E).Valid C :=
  ((Sheet.base C).valid ha).reset _ _
    (fun _ h => bare_off _ _ _ _ (fun e => h ((X).mem_leaves.mp e).1))

lemma Mirror.restrict (mir : Mirror a v m n F) (rise : Sheet.base C ≤ F) :
    Restrict E (F.ribbon a) := by
  refine ⟨le_rfl,rfl,rfl,fun i => ?_⟩
  obtain rfl|h := eq_or_ne i a.root
  · rw [bare_root]
    exact rise _
  rw [bare_not_root _ _ _ _ h]
  change _ ≤ F i
  rw [mir,ite_eq_right h]

lemma Mirror.frame (mir : Mirror a v m n F) (hn : 0 ≤ (n : ℝ))
    (hy : (E).pane.Valid C) :
    (E).pane.frameRect C v (-n : ℤ) n = F.box := by
  rw [Int.cast_neg]
  apply Box.ext; intro i
  rw [mir]
  obtain rfl|h := eq_or_ne i a.root
  · rw [ite_eq_left rfl]
    erw [frameRect_root,frameRoot]
    change (E).base a.root + _ + (max _ 0 + _ - (E).width a.root) • _ = _
    rw [bare_root,neg_neg, off_pot_width,max_eq_left (by linarith)]
    ring_nf
  rw [ite_eq_right h]
  exact (hy.frameRect_ne v _ _ h).trans (bare_not_root C a v m h)

structure Preheat (E' : Ribbon) (a : Spokes) (v : Place ℚ) (F : Sheet C) (n : ℤ) : Prop where
  tall : 0 ≤ n
  restrict : Restrict E' (F.ribbon a)
  pane : Window E'.pane F v (-n : ℤ) n

lemma high_frame (C : Context) (Y : Ribbon) (v) :
    ∃ n₀ : ℤ, ∀ n ≥ n₀, 0 ≤ n ∧
      (Y.wide C).High (Y.frameCap v (-n : ℤ) n) := by
  obtain ⟨z,hz⟩ := exists_int_gt (Y.ceil C + Y.width Y.star.root)
  refine ⟨max z 0, fun n hn => ?_⟩
  obtain ⟨hz',hn⟩ := max_le_iff.mp hn
  refine ⟨hn, ?_⟩
  have : 0 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [frameCap, Int.cast_neg,neg_neg, max_eq_left (by linarith)]
  simp
  linarith [hz.trans_le (Int.cast_le.mpr hz')]

structure Hearthstone (C : Context) (a : Spokes) (v : Place ℚ) (E' : Ribbon) : Prop where
  valid : E'.Valid C
  fat : E'.Fat
  reset : Reset E' ((Sheet.base C).ribbon a) v.spare

lemma prepare (ha : P3.Raw.Valid C a) (v) :
    ∃ m₀ : ℤ, ∀ m ≥ m₀, ∃ Y n₀, Hearthstone C a v Y ∧ ∀ n ≥ n₀, ∀ F : Sheet C,
      Mirror a v m n F → Sheet.base C ≤ F → Preheat Y a v F n := by
  obtain ⟨m₀,h⟩ := fat C a v
  refine ⟨m₀,fun m hm => ?_⟩
  let Y := pot C a v m
  obtain ⟨n₀,g⟩ := high_frame C Y.pane v
  have he : Y.Valid C := valid_pot ha
  have hy : Y.pane.Valid C := he.pane ((h m hm).passive he)
  refine ⟨Y,n₀,⟨he,h m hm,reset_pot ..⟩,fun n hn F mir rise => ?_⟩
  obtain ⟨tall,high⟩ := g n hn
  exact ⟨tall,mir.restrict rise,
    hy,pane_pane _,rfl,mir.frame (by exact_mod_cast tall) hy,high⟩

end Mirror

variable {I : Type} {u : I → ℝ}

lemma neg {n : I → ℤ} (hn : ExpLin u (fun i => n i)) :
    ExpLin u (fun i => (-n i : ℤ)) := by
  simpa using hn.neg

lemma fuel {C : Context} {a : Spokes} {v : Place ℚ} {E : Ribbon}
    {F : I → Sheet C} {n : I → ℤ} (ha : P3.Raw.Valid C a)
    (he : Hearthstone C a v E)
    (rise : ∀ i, Sheet.base C ≤ F i)
    (views : ∀ i, Preheat E a v (F i) (n i))
    (hn : ExpLin u (fun i => n i)) :
    Box.Fast (.basic u) (fun i => (F i).rect) ∧
    ∃ f g, C.tame.GoodMap u f ∧ C.tame.GoodMap u g ∧
      ∀ i, g i ≫ f i = 𝟙 _ ∧ Feed a (Sheet.base C) (F i) v (-n i : ℤ) (n i) (f i) := by
  constructor
  · have ctrl := Ctrl.const u (he.valid.pane (he.fat.passive he.valid))
    have sv : ExpLin u (fun _ => v.sizeR) := .const ..
    exact ((ctrl.frameRect sv (neg hn) hn).congr fun i => (views i).pane.shape).fast.physical
  exact feeds ha he.valid he.fat he.reset (neg hn).moderate hn.moderate
    (fun i => ⟨le_rfl,rfl,rfl,rise i⟩) (fun i => (views i).restrict) (fun i => (views i).pane)

open P3.Spec BSDSpec Ports Thermo Laurent

variable {B : Basin} {J : Finset ℝ} {live : ↑J ⊆ B.model.axes}
    {S : Finset Nat.Primes} {v : (scene S).W.V} {a : Laurent.Shape J}
    {m n : ℤ} {d : Chart SAC.weights J}

local notation "L" => lookout B J live
local notation "root" => Scene.arch (scene S)

lemma mirror
    (h : (scene S).range v ⟨2,Nat.prime_two⟩)
    (hd : Dose L (scene S) v a m n d) :
    Mirror (spokes a) (root).val m n (sheet B.toContext live d) := by
  have e : v.val = (root).val.spare := by
    rw [(scene_range ..).mp h, BSD.Place.spare, ite_eq_right]
    · rfl
    intro e; cases e
  intro i
  change _ = if i = a.root then _ else if i ∈ a.face then _ else _
  by_cases hi : i ∈ J
  · let j : J := ⟨i,hi⟩
    have base : SAC.poles ((L).base.val j) = B.R.ref := by
      rw [←sheet_hit B.toContext live _ j, sheet_base]
      rfl
    have pin : ∀ w, SAC.poles ((scene S).W.pin w ⊤) = Pole.atBase w.val := fun _ => pin_top_eq
    change sheet _ _ _ j = if j.val = _ then _ else if j.val ∈ _ then _ else _
    rw [sheet_hit, hd j]
    split
    · rw [map_add,map_add,map_smul,map_smul,base,pin,pin,e]
    split
    · rw [map_add,map_smul,base,pin,e]
    · exact base
  · have off : i ∉ a.face := fun e => hi (a.sub e)
    rw [sheet_miss _ _ _ hi,ite_eq_right (ne_of_mem_of_not_mem a.root_mem off).symm,ite_eq_right off]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace
