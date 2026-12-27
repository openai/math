module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Tube

/-!
# Joining a pile of sites in a slab
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary Mesh

variable [LinearOrder ι] [Fintype ι] {M : Mesh r} {i : WithBot ι}

/-! ## Pile line lengths -/

abbrev Mesh.Line (M : Mesh r) (i : WithBot ι) := Label r i × M.Col i

namespace Mesh.Pile
variable (P : M.Pile i)

def fiber (l : M.Line i) : Finset M.Age := {a | (l.1,l.2,a) ∈ P}

lemma mem_fiber {a l} : a ∈ P.fiber l ↔ (l.1,l.2,a) ∈ P := by simp [fiber]

def depth (l : M.Line i) := 𝔼 a, ind (a ∈ P.fiber l)

lemma depth_bounds (l) : P.depth l ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact expect_nonneg fun _ _ ↦ ind_nonneg _
  · unfold depth; rw [← Fintype.expect_const (ι:=M.Age) (1:ℝ)]
    exact expect_le_expect fun _ _ ↦ ind_le _

lemma depth_card (l) : P.depth l * M.n = (P.fiber l).card := by
  rw [depth,e_ind,M.card_age,div_mul_cancel₀ _ M.n_pos.ne']

lemma depth_sum :
    ∑ l, P.depth l * M.n = P.card := by
  simp_rw [P.depth_card]
  have e (l) : ((P.fiber l).card : ℝ) =
      ∑ a : M.Age, if (l.1,l.2,a) ∈ P then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [fiber]
  simp_rw [e]
  trans ∑ z : Label r i × M.Site i, if z ∈ P then (1:ℝ) else 0
  · rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [Site,Fintype.sum_prod_type]
  · rw [← sum_filter]
    simp

lemma mass_eq (s : Stage r) :
    P.mass s = ∑ l, (M.area s i * M.n) * P.depth l := by
  rw [mass, ← P.depth_sum,mul_sum]
  apply sum_congr rfl; intro l _; ring

variable {P}

lemma Down.peak (h : P.Down) {l} (ne : (P.fiber l).Nonempty) :
    M.upper ((P.fiber l).max' ne) = P.depth l := by
  apply M.peak ne; intro a ha b hb
  obtain hb|rfl := hb.lt_or_eq
  · rw [mem_fiber] at *
    exact h ha ⟨rfl,hb⟩
  · exact ha

lemma Down.mem (h : P.Down) {l a} (m : a ∈ P.fiber l) : M.upper a ≤ P.depth l := by
  rw [← h.peak ⟨_,m⟩]
  exact M.upper_mono.monotone ((P.fiber l).le_max' _ m)

lemma depth_zero {l} (he : P.fiber l = ∅) : P.depth l = 0 := by
  rw [depth,e_ind,he]; simp

end Mesh.Pile

lemma Mesh.Key.OK.before_depth {s : Stage r} {k : M.Key i} {z} (h : k.OK s z) :
    M.lower z.2 ≤ k.before.depth (k.label,z.1) := by
  rw [← M.e_young (M.lower_point z.2)]
  apply expect_le_expect; intro a _
  apply ind_mono; intro ha
  rw [Pile.mem_fiber]
  apply h.first
  refine ⟨rfl,M.upper_mono.lt_iff_lt.mp ?_⟩
  exact (M.mem_young.mp ha).trans_lt (M.lower_lt _)

/-! ## Entering an axis -/

namespace Slab
variable {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (S : Slab I X) (V : Venue r I X) (s : Stage r)

def Start : WithBot ι → Prop :=
  WithBot.recBotCoe (S = root V) (fun i ↦ S.Good V ∧ S.frame.Blank i)

/-- Slab prefix at relative age `y`. -/
def mark {i} : M.Line i → ℝ → X :=
  WithBot.recBotCoe
    (fun l y ↦ V.ray (M.column s l.1 l.2) y)
    (fun i l y ↦ S.frame.cut V i (some l.1) (y * s.v i)) i

def take (P : M.Pile i) : X :=
  S.base ⊔ ⨆ z ∈ P, S.mark V s (z.1,z.2.1) (M.upper z.2.2)

lemma mark_bot (l : M.Line ⊥) (y) :
    S.mark V s l y = V.ray (M.column s l.1 l.2) y := rfl

lemma mark_coe {i : ι} (l : M.Line i) (y) :
    S.mark V s l y = S.frame.cut V i (some l.1) (y * s.v i) := rfl

lemma base_take (P : M.Pile i) : S.base ≤ S.take V s P := le_sup_left

lemma mark_take {P : M.Pile i} {l z} (m : (l,z) ∈ P) :
    S.mark V s (l,z.1) (M.upper z.2) ≤ S.take V s P :=
  le_trans (le_iSup₂_of_le _ m le_rfl) le_sup_right

lemma take_mono {P Q : M.Pile i} (h : P ⊆ Q) :
    S.take V s P ≤ S.take V s Q :=
  sup_le (base_take ..) (iSup₂_le fun _ m ↦ mark_take _ _ _ (h m))

lemma take_empty : S.take V s (∅ : M.Pile i) = S.base := by simp [take]

lemma take_union (P Q : M.Pile i) :
    S.take V s (P ∪ Q) = S.take V s P ⊔ S.take V s Q := by
  apply le_antisymm _
    (sup_le (take_mono _ _ _ subset_union_left) (take_mono _ _ _ subset_union_right))
  refine sup_le ((S.base_take V s P).trans le_sup_left) (iSup₂_le ?_)
  intro z m
  rcases mem_union.mp m with m|m
  · exact (S.mark_take V s m).trans le_sup_left
  · exact (S.mark_take V s m).trans le_sup_right

lemma take_insert (P : M.Pile i) (l z) :
    S.take V s (insert (l,z) P) = S.take V s P ⊔ S.mark V s (l,z.1) (M.upper z.2) := by
  rw [take,← Finset.sup_eq_iSup,Finset.sup_insert, Finset.sup_eq_iSup,
      sup_comm (S.mark ..), ← sup_assoc]
  rfl

lemma mark_congr {t : Stage r} (h : s.face i = t.face i) :
    S.mark (M:=M) (i:=i) V s = S.mark V t := by
  funext l y
  cases i with
  | bot => rw [mark_bot,mark_bot,M.column_congr s h]
  | coe i => rw [mark_coe,mark_coe, s.v_coe,t.v_coe]; unfold Stage.depth Stage.turn; rw [h]

lemma take_congr {t : Stage r} (h : s.face i = t.face i) (P : M.Pile i) :
    S.take V s P = S.take V t P := by
  rw [take,take,S.mark_congr V s h]

namespace Start
variable {S V} (h : S.Start V i)
include h

lemma le : S.base ≤ S.tip := by
  cases i with
  | bot => change S = root V at h; subst S; exact bot_le
  | coe i => exact h.1.le

lemma mark_tip (l : M.Line i) {y} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    S.mark V s l y ≤ S.tip := by
  cases i with
  | bot => change S = root V at h; subst S; exact le_top
  | coe i =>
    rw [mark_coe]
    have hv := M.ok.v_pos s i
    have hu : s.v i ≤ 1 := M.extent_le s i
    exact h.1.project _ (h.1.frame.cut_le h.2 _ ⟨mul_nonneg hy.1 hv.le,
      (mul_le_of_le_one_left hv.le hy.2).trans hu⟩)

lemma take_tip (P : M.Pile i) : S.take V s P ≤ S.tip :=
  sup_le h.le (iSup₂_le fun _ _ ↦ h.mark_tip s _ ⟨(M.upper_pos _).le,M.upper_le _⟩)

lemma mark_zero (l : M.Line i) : S.mark V s l 0 = ⊥ := by
  cases i with
  | bot => rw [mark_bot]; exact V.ray_zero (M.column_placed ..).usable
  | coe i => rw [mark_coe,zero_mul]; exact h.1.frame.cut_zero i _

lemma mark_mono (l : M.Line i) {y z} (hy : 0 ≤ y) (le : y ≤ z) (hz : z ≤ 1) :
    S.mark V s l y ≤ S.mark V s l z := by
  cases i with
  | bot =>
    rw [mark_bot,mark_bot]
    exact V.ray_mono (M.column_placed ..).usable hy le hz
  | coe i =>
    rw [mark_coe,mark_coe]
    have hv := (M.ok.v_pos s i).le
    exact h.1.frame.cut_mono i _ (mul_nonneg hy hv)
      (mul_le_mul_of_nonneg_right le hv) (_root_.le_trans (_root_.mul_le_of_le_one_left hv hz) (M.extent_le s i))

lemma mark_depth {P : M.Pile i} (hd : P.Down) (l : M.Line i) :
    S.mark V s l (P.depth l) ≤ S.take V s P := by
  rcases (P.fiber l).eq_empty_or_nonempty with he|ne
  · rw [Pile.depth_zero he, h.mark_zero]; exact bot_le
  rw [← hd.peak ne]
  exact S.mark_take V s ((P.mem_fiber).mp ((P.fiber l).max'_mem ne))

lemma take_eq {P : M.Pile i} (hd : P.Down) :
    S.take V s P = S.base ⊔ ⨆ l, S.mark V s l (P.depth l) := by
  apply le_antisymm _ (sup_le (base_take ..) (iSup_le (h.mark_depth s hd)))
  rw [take]
  exact sup_le_sup le_rfl (iSup₂_le fun _ m ↦ le_iSup_of_le _
    (h.mark_mono s _ (M.upper_pos _).le (hd.mem (P.mem_fiber.mpr m)) (P.depth_bounds _).2))

variable {s} [CompleteSpace X]

lemma take_size {P : M.Pile i} (hp : P.OK s) :
    size (S.take V s P) - size S.base = S.len * P.mass s := by
  rw [h.take_eq s hp.down]
  cases i with
  | bot =>
    let C (l : M.Line ⊥) := M.column s l.1 l.2
    have f : (∑ l, (C l).μ * r.tint * P.depth l / r.W) = P.mass s := by
      rw [P.mass_eq]
      apply sum_congr rfl; intro l _
      rw [show (C l).μ * r.tint * P.depth l / r.W =
        ((C l).μ * r.tint / r.W) * P.depth l by ring]
      unfold C
      rw [M.column_μ, M.area_bot]
      linear_combination - (s.v ⊥ * M.step * P.depth l) * M.step_mul
    have hh := V.ray_stack C P.depth (fun _ ↦ (M.column_placed ..).usable)
      P.depth_bounds (M.column_disjoint s) (f.le.trans hp.mass)
    rw [f] at hh
    simp_rw [mark_bot]
    change S = root V at h; subst S
    simpa [root,Chord.len] using hh
  | coe i =>
    simp_rw [mark_coe]
    let d (a : Label r i) := P.depth (a,default) * s.v i
    have dd (a) : d a ∈ Set.Icc (0:ℝ) 1 := by
      have hv := (M.ok.v_pos s i).le
      exact ⟨mul_nonneg (P.depth_bounds _).1 hv,
        (mul_le_of_le_one_left hv (P.depth_bounds _).2).trans (M.extent_le s i)⟩
    have f : ∑ a, d a = P.mass s := by
      rw [P.mass_eq,Fintype.sum_prod_type]
      apply sum_congr rfl; intro a _
      rw [Fintype.sum_unique,M.area_coe,mul_right_comm M.step,M.step_mul,one_mul,mul_comm]
    have hh := h.1.stack h.2 d dd (f.le.trans hp.mass)
    rw [f] at hh
    rw [← hh]
    suffices e : (⨆ l : M.Line i, S.frame.cut V i (some l.1) (P.depth l * s.v i)) =
        ⨆ a, S.frame.cut V i (some a) (d a) by rw [e]
    apply le_antisymm
    · apply iSup_le; rintro ⟨a,c⟩
      rw [show c = default from Subsingleton.elim ..]
      exact le_iSup_of_le a le_rfl
    · exact iSup_le fun a ↦ le_iSup_of_le (a,default) le_rfl

end Start
end Slab
end BSD.H.Restrict.Geo

/-!
# One step of a scheduling path
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary Mesh

variable [LinearOrder ι] [Fintype ι] {M : Mesh r} {i : WithBot ι}

def Mesh.Cmd.label (c : M.Cmd i) : Option (Label r i) := c.map Key.label

namespace Slab
variable {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (S : Slab I X) (V : Venue r I X) (s : Stage r)

/-- Column chosen at arithmetic axis; fallback box `dummy`. -/
def box (s : Stage r) (z : M.Site ⊥) (c : M.Cmd ⊥) :=
  c.elim dummy (fun k ↦ M.column s k.label z.1)

def nextFrame {i} : M.Site i → M.Cmd i → Frame I :=
  WithBot.recBotCoe
    (fun z c ↦ V.baseFrame (box s z c) (c.lo s z) (c.hi s z))
    (fun i z c ↦ S.frame.step V i c.label (c.lo s z) (c.hi s z)) i

def bypass {i} : M.Site i → Chord X :=
  WithBot.recBotCoe
    (fun _ ↦ S.toChord)
    (fun i z ↦ ⟨S.base ⊔ S.frame.cut V i none (Cmd.lo none s z),
       S.base ⊔ S.frame.cut V i none (Cmd.hi none s z)⟩) i

/-- Step within a slab by one site, resulting in a smaller slab.
Active: base and tip are the pile joins before/through this step.
Bypass: use the corresponding slice of the reserve line read in
reverse (no pile). -/
def step (z : M.Site i) (c : M.Cmd i) : Slab I X where
  toChord := c.elim (S.bypass V s z)
    (fun k ↦ ⟨S.take V s k.before,S.take V s (k.through z)⟩)
  frame := S.nextFrame V s z c

lemma step_base (z) (k : M.Key i) :
    (S.step V s z (some k)).base = S.take V s k.before := rfl

lemma step_tip (z) (k : M.Key i) :
    (S.step V s z (some k)).tip = S.take V s (k.through z) := rfl

lemma step_bot (z : M.Site ⊥) (c) :
    (S.step V s z c).frame =
      V.baseFrame (box s z c) (c.lo s z) (c.hi s z) := rfl

lemma step_coe {i : ι} (z : M.Site i) (c) :
    (S.step V s z c).frame =
      S.frame.step V i c.label (c.lo s z) (c.hi s z) := rfl

lemma bypass_base {i : ι} (z : M.Site i) :
    (S.step V s z none).base = S.base ⊔ S.frame.cut V i none (Cmd.lo none s z) := rfl

lemma bypass_tip {i : ι} (z : M.Site i) :
    (S.step V s z none).tip = S.base ⊔ S.frame.cut V i none (Cmd.hi none s z) := rfl

lemma step_congr {t : Stage r} (h : s.face i = t.face i) (z : M.Site i) (c) :
    S.step V s z c = S.step V t z c := by
  have ex : extent s i = extent t i := by
    cases i
    · rfl
    · rw [extent_coe,extent_coe,s.v_coe,t.v_coe]
      unfold Stage.depth Stage.turn; rw [h]
  have el (c : M.Cmd i) : c.lo s z = c.lo t z := by rw [Cmd.lo,Cmd.lo,ex]
  have eh (c : M.Cmd i) : c.hi s z = c.hi t z := by rw [Cmd.hi,Cmd.hi,ex]
  have eb : S.bypass V s z = S.bypass V t z := by
    cases i
    · rfl
    · simp only [bypass,WithBot.recBotCoe_coe, el, eh]
  have ef : S.nextFrame V s z c = S.nextFrame V t z c := by
    cases i
    · simp only [nextFrame,WithBot.recBotCoe_bot,box,M.column_congr s h,el,eh]
    · simp only [nextFrame,WithBot.recBotCoe_coe,el,eh]
  simp only [step,eb,ef,S.take_congr V s h]

namespace Start
variable {S V s} (h : S.Start V i)
variable {z : M.Site i} {c : M.Cmd i}
include h

lemma within (hc : c.OK s z) :
    (S.step V s z c).Within S.toChord := by
  cases c with
  | some k => exact ⟨S.base_take ..,h.take_tip s _⟩
  | none =>
    cases i with
    | bot => exact (hc rfl).elim
    | coe i =>
      refine ⟨le_sup_left,sup_le h.le (h.1.project _ (h.1.frame.cut_le h.2 _ ?_))⟩
      exact ⟨(Cmd.nonneg ..).trans (Cmd.le ..),Cmd.unit ..⟩

lemma frame (hc : c.OK s z) : (S.step V s z c).frame.Good V := by
  cases i with
  | bot =>
    cases c with
    | none => exact (hc rfl).elim
    | some k =>
      rw [step_bot]
      exact V.baseFrame_good (M.column_placed s k.label z.1).usable
        (Cmd.nonneg ..) (Cmd.le ..) (Cmd.unit ..)
  | coe i =>
    rw [step_coe]
    exact h.1.frame.step i _ (Cmd.nonneg ..) (Cmd.le ..) (Cmd.unit ..)

lemma vol (hc : c.OK s z) :
    (S.step V s z c).frame.vol V = S.len * M.area s i := by
  cases i with
  | bot =>
    change S = root V at h; subst S
    cases c with
    | none => exact (hc rfl).elim
    | some k =>
      rw [step_bot, Venue.baseFrame_vol, Cmd.diff, extent_bot]
      have cl := M.column_placed s k.label z.1
      simp only [box,Option.elim_some,root,Chord.len,size_bot,sub_zero]
      rw [V.good.pad_size _ cl.usable, ← V.tint_eq, M.area_bot]
      linear_combination size (⊤:X) * M.step * M.column_μ s k.label z.1
  | coe i =>
    rw [step_coe, Frame.step_vol h.2, Cmd.diff,extent_coe, M.area_coe, h.1.len]

lemma rim (hc : c.OK s z) : (S.step V s z c).frame.rim V ≤ (S.step V s z c).base := by
  cases c with
  | some k =>
    change k.OK s z at hc
    have le : S.mark V s (k.label,z.1) (M.lower z.2) ≤ S.take V s k.before :=
      (h.mark_mono s _ (M.lower_nonneg _) hc.before_depth (k.before.depth_bounds _).2).trans
        (h.mark_depth s hc.down _)
    rw [step_base]
    cases i with
    | bot =>
      rw [step_bot]
      apply le_trans (V.baseFrame_rim (M.column_placed s k.label z.1).usable
        (Cmd.nonneg ..) (Cmd.le ..) (Cmd.unit ..))
      simpa only [mark_bot,Cmd.lo,Option.elim_some,extent_bot,mul_one] using le
    | coe i =>
      rw [step_coe]
      exact (h.1.frame.rim_step h.2 _ (Cmd.nonneg ..) (Cmd.le ..) (Cmd.unit ..)).trans
        (sup_le (h.1.rim.trans (base_take ..)) le)
  | none =>
    cases i with
    | bot => exact (hc rfl).elim
    | coe i =>
      rw [step_coe,bypass_base]
      exact (h.1.frame.rim_step h.2 _ (Cmd.nonneg ..) (Cmd.le ..) (Cmd.unit ..)).trans
        (sup_le_sup h.1.rim le_rfl)

lemma tip (hc : c.OK s z) :
    (S.step V s z c).tip = (S.step V s z c).base ⊔ (S.step V s z c).frame.roof V := by
  cases c with
  | some k =>
    rw [step_base,step_tip,Key.through,take_insert]
    cases i with
    | bot =>
      rw [step_bot]
      simp only [Cmd.hi,Option.elim_some,extent_bot,mul_one]; rfl
    | coe i => rfl
  | none =>
    cases i with
    | bot => exact (hc rfl).elim
    | coe i =>
      rw [bypass_base,bypass_tip,step_coe,Frame.step_roof,sup_assoc,Cmd.label,Option.map_none,
          sup_eq_right.mpr (h.1.frame.cut_mono i none (Cmd.nonneg ..) (Cmd.le none s z)
            (Cmd.unit ..))]

lemma step_len [CompleteSpace X] (hc : c.OK s z) :
    (S.step V s z c).len = S.len * M.area s i := by
  rw [Chord.len]
  cases c with
  | some k =>
    rw [step_base,step_tip]
    change k.OK s z at hc
    have h₁ := h.take_size hc.before
    have h₂ := h.take_size hc.through
    rw [hc.mass] at h₂
    linear_combination h₂ - h₁
  | none =>
    cases i with
    | bot => exact (hc rfl).elim
    | coe i =>
      rw [bypass_base,bypass_tip, M.area_coe, ← extent_coe, ← Cmd.diff none s z]
      have p := Cmd.nonneg none s z
      have l := Cmd.le none s z
      have u := Cmd.unit none s z
      linear_combination h.1.single h.2 none ⟨p.trans l,u⟩ -
        h.1.single h.2 none ⟨p,l.trans u⟩

lemma good [CompleteSpace X] (hc : c.OK s z) : (S.step V s z c).Good V :=
  ⟨h.frame hc,h.rim hc,h.tip hc,(h.step_len hc).trans (h.vol hc).symm⟩

lemma apart {z' : M.Site i} {c' : M.Cmd i} (hc : c.OK s z) (a : Cmd.Apart c c' z z') :
    (S.step V s z c).Apart (S.step V s z' c').toChord := by
  cases c <;> cases c'
  case some.some => exact Or.imp (S.take_mono V s) (S.take_mono V s) a
  case none.some => exact False.elim a
  case some.none => exact False.elim a
  cases i with
  | bot => exact (hc rfl).elim
  | coe i =>
    have f {u v : M.Site (i:WithBot ι)} (lt : v.2 < u.2) :
        (S.step V s u none).tip ≤ (S.step V s v none).base := by
      have e : Cmd.hi none s u ≤ Cmd.lo none s v :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right
          (M.upper_le_lower lt) (M.extent_pos ..).le) _
      rw [bypass_tip,bypass_base]
      exact sup_le_sup le_rfl (h.1.frame.cut_mono i none
        ((Cmd.nonneg ..).trans (Cmd.le ..)) e ((Cmd.le ..).trans (Cmd.unit ..)))
    have ne : z'.2 ≠ z.2 := fun eq ↦ a (Prod.ext (Subsingleton.elim ..) eq.symm)
    exact Or.imp f f (lt_or_gt_of_ne ne)

end Start
end Slab
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
