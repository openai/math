module

public import OAI.NumberTheory.BSD.C04.Ambient.LocalGap
public import OAI.NumberTheory.BSD.C05.Flags.Scut
import OAI.NumberTheory.BSD.C05.Flags.Joint

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C04

variable {L : Type*} {L' : Type*} [RankLat L] [RankLat L']

namespace SpecSet

variable (S : SpecSet L) {x y : L} {f : F L}

lemma flag_anchor (t) : S.flag (anchor t) := S.flag_shift S.flag_zero _

lemma cut_scut (h : S.flag f) (t) : S.cut (scut f t) :=
  ⟨_, S.flag_shift h (-t), by rw [scut_shift, zero_sub, neg_neg]⟩

lemma cut_bot : S.cut ⊥ := by simpa [scut_zero] using S.cut_scut S.flag_zero 0

lemma cut_top : S.cut ⊤ := by simpa [scut_anchor] using S.cut_scut (S.flag_anchor 1) 0

lemma cut_sup (hx : S.cut x) (hy : S.cut y) : S.cut (x ⊔ y) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  exact ⟨_, S.flag_sup hf hg, scut_sup ..⟩

lemma cut_finset_sup {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, S.cut (f i)) :
    S.cut (s.sup f) :=
  Finset.sup_induction S.cut_bot (fun _ ha _ hb => S.cut_sup ha hb) h

lemma cut_iSup {ι : Sort*} [Finite ι] (f : ι → L) (h : ∀ i, S.cut (f i)) :
    S.cut (⨆ i, f i) := by
  classical
  let := Fintype.ofFinite (PLift ι)
  rw [← PLift.down_surjective.iSup_comp f]
  simpa [Finset.sup_eq_iSup] using
    S.cut_finset_sup Finset.univ (fun i : PLift ι => f i.down) (fun _ _ => h _)

lemma cut_support (hx : S.cut x) : ∃ f, S.flag f ∧ 0 ≤ f ∧ scut f 0 = x := by
  obtain ⟨f, hf, rfl⟩ := hx
  exact ⟨_, S.flag_sup hf S.flag_zero, le_sup_right, by simp [scut_sup, scut_zero]⟩

section

variable {c : ℝ} {p : L → L'} (hp : Push c p) (hs : ∀ x y, p (x ⊔ y) = p x ⊔ p y)

lemma flag_map (hf : S.flag f) : (S.map hp hs).flag (pushF p f) := ⟨_, hf, rfl⟩

lemma cut_map (hx : S.cut x) : (S.map hp hs).cut (p x) := by
  obtain ⟨f, hf, rfl⟩ := hx
  exact ⟨_, S.flag_map hp hs hf, hp.scut_pushF ..⟩

lemma cut_map_iff {x' : L'} : (S.map hp hs).cut x' ↔ ∃ x, S.cut x ∧ p x = x' := by
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨_, S.cut_scut hf 0, (hp.scut_pushF ..).symm⟩
  · rintro ⟨_, hx, rfl⟩
    exact S.cut_map hp hs hx

end

lemma flag_above (hf : S.flag f) (x) : (S.above x).flag (pushF (toAbove x) f) :=
  ⟨_, hf, rfl⟩

lemma cut_above (hy : S.cut y) (x) : (S.above x).cut (toAbove x y) :=
  S.cut_map _ _ hy

lemma cut_above_iff (hx : S.cut x) {y : Set.Ici x} :
    (S.above x).cut y ↔ S.cut y.val := by
  rw [above, cut_map_iff]
  constructor
  · rintro ⟨_, hy, rfl⟩
    exact S.cut_sup hy hx
  · exact fun hy => ⟨_, hy, Subtype.ext (sup_eq_left.mpr y.prop)⟩

end SpecSet

namespace FlagMatch

variable {S : SpecSet L} {m : FlagMatch L L' S}
variable {x y : L} {x' y' : L'} {f g : F L} {f' g' : F L'}

lemma Rel.spec (h : m.Rel f f') : S.flag f := (m.specified _).mpr ⟨_, h⟩

lemma Cut.spec (h : m.Cut x x') : S.cut x := by
  obtain ⟨_, _, hf, e, -⟩ := h
  exact ⟨_, hf.spec, e⟩

lemma Rel.shift (h : m.Rel f f') (t) : m.Rel (shift f t) (shift f' t) := m.rel_shift h t

lemma Rel.dil (h : m.Rel f f') (t) : m.Rel (dil t f) (dil t f') := m.rel_dil h t

lemma Rel.sup (h : m.Rel f f') (k : m.Rel g g') : m.Rel (f ⊔ g) (f' ⊔ g') :=
  m.rel_sup h k

lemma Rel.cut (h : m.Rel f f') (t) : m.Cut (scut f t) (scut f' t) := by
  refine ⟨_, _, h.shift (-t), ?_, ?_⟩ <;> rw [scut_shift, zero_sub, neg_neg]

lemma Cut.len_eq (h : m.Cut x x') : len x' = len x := by
  obtain ⟨_, _, hf, rfl, rfl⟩ := h
  exact m.len_scut_eq hf _

lemma Cut.sup (h : m.Cut x x') (k : m.Cut y y') : m.Cut (x ⊔ y) (x' ⊔ y') := by
  obtain ⟨_, _, hf, rfl, rfl⟩ := h
  obtain ⟨_, _, hg, rfl, rfl⟩ := k
  exact ⟨_, _, hf.sup hg, scut_sup .., scut_sup ..⟩

lemma Cut.gap_eq (h : m.Cut x x') (k : m.Cut y y') : gap x' y' = gap x y := by
  rw [gap_eq_sup, gap_eq_sup, (h.sup k).len_eq, k.len_eq]

lemma Cut.len_inf (h : m.Cut x x') (k : m.Cut y y') : len (x' ⊓ y') = len (x ⊓ y) := by
  have e := h.gap_eq k
  rw [HeckeWeil.AR.gap_eq, HeckeWeil.AR.gap_eq, h.len_eq] at e
  exact sub_right_injective e

lemma Cut.dist_eq (h : m.Cut x x') (k : m.Cut y y') : dist x' y' = dist x y := by
  rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq, h.gap_eq k, k.gap_eq h]

lemma Cut.le_iff (h : m.Cut x x') (k : m.Cut y y') : x' ≤ y' ↔ x ≤ y := by
  rw [← gap_eq_zero, ← gap_eq_zero, h.gap_eq k]

lemma Cut.eq_iff (h : m.Cut x x') (k : m.Cut y y') : x' = y' ↔ x = y := by
  rw [le_antisymm_iff, le_antisymm_iff, h.le_iff k, k.le_iff h]

lemma Rel.le_iff (h : m.Rel f f') (k : m.Rel g g') : f' ≤ g' ↔ f ≤ g := by
  rw [le_iff_scut, le_iff_scut]
  exact forall_congr' fun t => (h.cut t).le_iff (k.cut t)

lemma Rel.eq_iff (h : m.Rel f f') (k : m.Rel g g') : f' = g' ↔ f = g := by
  rw [le_antisymm_iff, le_antisymm_iff, h.le_iff k, k.le_iff h]

variable (m)

lemma rel_anchor (t) : m.Rel (anchor t) (anchor t) := m.rel_zero.shift _

lemma rel_flag (h : S.flag f) : m.Rel f (m.flag f) := by
  have e := (m.specified f).mp h
  rw [flag, dite_eq_left e]
  exact e.choose_spec

lemma specified_cut (x) : S.cut x ↔ ∃ x', m.Cut x x' := by
  constructor
  · rintro ⟨_, hf, rfl⟩
    exact ⟨_, (m.rel_flag hf).cut _⟩
  · rintro ⟨_, h⟩; exact h.spec

lemma cut_cut (h : S.cut x) : m.Cut x (m.cut x) := by
  have e := (m.specified_cut x).mp h
  rw [cut, dite_eq_left e]
  exact e.choose_spec

lemma Cut_bot : m.Cut ⊥ ⊥ := by simpa [scut_zero] using m.rel_zero.cut 0

lemma Cut_top : m.Cut ⊤ ⊤ := by simpa [scut_anchor] using (m.rel_anchor 1).cut 0

include m in
lemma total_eq : total L' = total L := m.Cut_top.len_eq

variable {m}

lemma Rel.flag_eq (h : m.Rel f f') : m.flag f = f' :=
  ((m.rel_flag h.spec).eq_iff h).mpr rfl

lemma Cut.cut_eq (h : m.Cut x x') : m.cut x = x' :=
  ((m.cut_cut h.spec).eq_iff h).mpr rfl

lemma Rel.nonneg_iff (h : m.Rel f f') : 0 ≤ f' ↔ 0 ≤ f := m.rel_zero.le_iff h

lemma Rel.inCap_iff (h : m.Rel f f') (a b) : InCap a b f' ↔ InCap a b f :=
  and_congr ((m.rel_anchor a).le_iff h) (h.le_iff (m.rel_anchor b))

lemma Rel.capped (h : m.Rel f f') : Capped f' :=
  let ⟨a,b,hb⟩ := S.capped h.spec
  ⟨a, b, (h.inCap_iff a b).mpr hb⟩

variable (m)

lemma flag_zero : m.flag 0 = 0 := m.rel_zero.flag_eq

lemma flag_anchor (t) : m.flag (anchor t) = anchor t := (m.rel_anchor t).flag_eq

lemma flag_shift (h : S.flag f) (t) :
    m.flag (shift f t) = shift (m.flag f) t := ((m.rel_flag h).shift t).flag_eq

lemma flag_dil (h : S.flag f) (t) :
    m.flag (dil t f) = dil t (m.flag f) := ((m.rel_flag h).dil t).flag_eq

lemma flag_sup (h : S.flag f) (k : S.flag g) :
    m.flag (f ⊔ g) = m.flag f ⊔ m.flag g := ((m.rel_flag h).sup (m.rel_flag k)).flag_eq

lemma flag_le_iff (h : S.flag f) (k : S.flag g) : m.flag f ≤ m.flag g ↔ f ≤ g :=
  (m.rel_flag h).le_iff (m.rel_flag k)

lemma flag_eq_iff (h : S.flag f) (k : S.flag g) : m.flag f = m.flag g ↔ f = g :=
  (m.rel_flag h).eq_iff (m.rel_flag k)

lemma cut_bot : m.cut ⊥ = ⊥ := m.Cut_bot.cut_eq

lemma cut_top : m.cut ⊤ = ⊤ := m.Cut_top.cut_eq

lemma cut_sup (h : S.cut x) (k : S.cut y) :
    m.cut (x ⊔ y) = m.cut x ⊔ m.cut y := ((m.cut_cut h).sup (m.cut_cut k)).cut_eq

lemma cut_le_iff (h : S.cut x) (k : S.cut y) : m.cut x ≤ m.cut y ↔ x ≤ y :=
  (m.cut_cut h).le_iff (m.cut_cut k)

lemma cut_eq_iff (h : S.cut x) (k : S.cut y) : m.cut x = m.cut y ↔ x = y :=
  (m.cut_cut h).eq_iff (m.cut_cut k)

lemma len_cut (h : S.cut x) : len (m.cut x) = len x := (m.cut_cut h).len_eq

lemma dist_cut (h : S.cut x) (k : S.cut y) : dist (m.cut x) (m.cut y) = dist x y :=
  (m.cut_cut h).dist_eq (m.cut_cut k)

lemma cut_scut (h : S.flag f) (t) :
    m.cut (scut f t) = scut (m.flag f) t := ((m.rel_flag h).cut t).cut_eq

lemma Cut_finset_sup {ι : Type*} (s : Finset ι) {x : ι → L} {x' : ι → L'}
    (h : ∀ i ∈ s, m.Cut (x i) (x' i)) : m.Cut (s.sup x) (s.sup x') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact m.Cut_bot
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (h i (Finset.mem_insert_self ..)).sup (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

lemma Cut_iSup {ι : Sort*} [Finite ι] {x : ι → L} {x' : ι → L'}
    (h : ∀ i, m.Cut (x i) (x' i)) : m.Cut (⨆ i, x i) (⨆ i, x' i) := by
  classical
  let := Fintype.ofFinite (PLift ι)
  rw [← PLift.down_surjective.iSup_comp x, ← PLift.down_surjective.iSup_comp x']
  simpa [Finset.sup_eq_iSup] using
    m.Cut_finset_sup Finset.univ (fun (i : PLift ι) _ => h i.down)

lemma cut_finset_sup {ι : Type*} (s : Finset ι) (x : ι → L) (h : ∀ i ∈ s, S.cut (x i)) :
    m.cut (s.sup x) = s.sup (fun i => m.cut (x i)) :=
  (m.Cut_finset_sup s (fun _ hi => m.cut_cut (h _ hi))).cut_eq

lemma cut_iSup {ι : Sort*} [Finite ι] (x : ι → L) (h : ∀ i, S.cut (x i)) :
    m.cut (⨆ i, x i) = ⨆ i, m.cut (x i) :=
  (m.Cut_iSup (fun i => m.cut_cut (h i))).cut_eq

section

variable {b : L} {b' : L'} (hb : m.Cut b b')

/-- Matching descends through a matched cut. -/
def quotient (hb : m.Cut b b') :
    FlagMatch (Set.Ici b) (Set.Ici b') (S.above b) where
  Rel y y' := ∃ f f', m.Rel f f' ∧ pushF (toAbove b) f = y ∧ pushF (toAbove b') f' = y'
  specified _ := by
    constructor
    · rintro ⟨f, h, rfl⟩
      exact ⟨_, _, _, m.rel_flag h, rfl, rfl⟩
    · rintro ⟨_, _, _, h, e, -⟩
      exact ⟨_, h.spec, e⟩
  rel_zero := ⟨_, _, m.rel_zero, (push_toAbove b).pushF_zero, (push_toAbove b').pushF_zero⟩
  rel_shift := by
    rintro _ _ ⟨_, _, h, rfl, rfl⟩ t
    exact ⟨_, _, h.shift t, (push_toAbove b).pushF_shift .., (push_toAbove b').pushF_shift ..⟩
  rel_dil := by
    rintro _ _ ⟨_, _, h, rfl, rfl⟩ t
    exact ⟨_, _, h.dil t, (push_toAbove b).pushF_dil .., (push_toAbove b').pushF_dil ..⟩
  rel_sup := by
    rintro _ _ _ _ ⟨_, _, h, rfl, rfl⟩ ⟨_, _, k, rfl, rfl⟩
    exact ⟨_, _, h.sup k, (push_toAbove b).pushF_sup_of_sup (toAbove_sup _) ..,
      (push_toAbove b').pushF_sup_of_sup (toAbove_sup _) ..⟩
  len_scut_eq := by
    rintro _ _ ⟨_, _, h, rfl, rfl⟩ d
    rw [(push_toAbove b).scut_pushF, (push_toAbove b').scut_pushF, len_Ici, len_Ici, hb.len_eq]
    exact congrArg (· - len b) (((h.cut d).sup hb).len_eq)

lemma quotient_Rel (h : m.Rel f f') :
    (m.quotient hb).Rel (pushF (toAbove b) f) (pushF (toAbove b') f') :=
  ⟨_, _, h, rfl, rfl⟩

lemma quotient_Cut (h : m.Cut x x') :
    (m.quotient hb).Cut (toAbove b x) (toAbove b' x') := by
  obtain ⟨_, _, hf, rfl, rfl⟩ := h
  exact ⟨_, _, m.quotient_Rel hb hf, (push_toAbove b).scut_pushF ..,
    (push_toAbove b').scut_pushF ..⟩

lemma quotient_Cut_iff {y y'} : (m.quotient hb).Cut y y' ↔ m.Cut y y' := by
  constructor
  · rintro ⟨_, _, ⟨_, _, h, rfl, rfl⟩, rfl, rfl⟩
    rw [(push_toAbove b).scut_pushF, (push_toAbove b').scut_pushF]
    exact (h.cut 0).sup hb
  · intro h
    have q := m.quotient_Cut hb h
    have e : toAbove b y = y := Subtype.ext (sup_eq_left.mpr y.prop)
    have e' : toAbove b' y' = y' := Subtype.ext (sup_eq_left.mpr y'.prop)
    rwa [e, e'] at q

end

end FlagMatch

variable {V : Type*} {A : Ambient V} {B : Ambient V} {S : SpecSet A.L}

namespace Match

variable (m : Match A B S)

lemma ht_cut {x} (h : S.cut x) : B.ht (m.cut x) = A.ht x := m.ht_eq (m.cut_cut h)

variable {b : A.L} {b' : B.L} (hb : m.Cut b b') (hz : A.ht b = 0)

/-- Quotient by a matched height-zero cut. -/
def above :
    Match (A.above b hz) (B.above b' ((m.ht_eq hb).trans hz)) (S.above b) where
  toFlagMatch := m.quotient hb
  ht_eq h := m.ht_eq ((m.quotient_Cut_iff hb).mp h)

lemma above_Cut_iff {y : Set.Ici b} {y' : Set.Ici b'} :
    (m.above hb hz).Cut y y' ↔ m.Cut y y' :=
  m.quotient_Cut_iff hb

lemma above_Rel {f f'} (h : m.Rel f f') :
    (m.above hb hz).Rel (pushF (toAbove b) f) (pushF (toAbove b') f') :=
  m.quotient_Rel hb h

lemma above_Cut {x x'} (h : m.Cut x x') : (m.above hb hz).Cut (toAbove b x) (toAbove b' x') :=
  m.quotient_Cut hb h

lemma above_flag {f} (h : S.flag f) :
    (m.above hb hz).flag (pushF (toAbove b) f) = pushF (toAbove b') (m.flag f) :=
  (m.above_Rel hb hz (m.rel_flag h)).flag_eq

lemma above_cut {x} (h : S.cut x) :
    (m.above hb hz).cut (toAbove b x) = toAbove b' (m.cut x) :=
  (m.above_Cut hb hz (m.cut_cut h)).cut_eq

lemma coe_above_cut {x : Set.Ici b} (h : (S.above b).cut x) :
    ((m.above hb hz).cut x : Set.Ici b').val = m.cut x :=
  ((m.above_Cut_iff hb hz).mp ((m.above hb hz).cut_cut h)).cut_eq.symm

end Match

namespace Ambient

variable (A) (v : V)

lemma above_includesOver {b} (h : A.ht b = 0) (x : Set.Ici b) (f) (z : Set.Ici b) :
    (A.above b h).IncludesOver v x (pushF (toAbove b) f) z ↔ A.IncludesOver v x f z := by
  unfold IncludesOver
  refine forall_congr' fun d => imp_congr_right fun _ => ?_
  rw [(push_toAbove b).scut_pushF]
  change A.localGap v d ((scut f d : A.L) ⊔ b ⊔ x.val) z.val = 0 ↔ _
  rw [sup_assoc, sup_eq_right.mpr x.prop]

lemma above_disjointOver {b} (h : A.ht b = 0) (x y z : Set.Ici b) :
    (A.above b h).DisjointOver v x y z ↔ A.DisjointOver v x y z := by
  unfold DisjointOver
  refine forall_congr' fun d => imp_congr_right fun hd => ?_
  rw [above_overlap, len_Ici, mul_sub, max_eq_left hd.le, sub_left_inj]

end Ambient

namespace LocalMatch

variable {m : Match A B S} {v : V} (H : LocalMatch m v)

include H

lemma above {b : A.L} {b' : B.L} (hb : m.Cut b b') (hz : A.ht b = 0) :
    LocalMatch (m.above hb hz) v where
  includesOver := by
    rintro x x' _ _ z z' hx ⟨_, _, hf, rfl, rfl⟩ hz' hle hfin
    rw [m.above_Cut_iff] at hx hz'
    rw [A.above_includesOver, B.above_includesOver]
    exact H.includesOver hx hf hz' hle hfin
  disjointOver hx hy hz' hy₁ hz₁ hfx hfz := by
    rw [m.above_Cut_iff] at hx hy hz'
    rw [A.above_disjointOver, B.above_disjointOver]
    exact H.disjointOver hx hy hz' hy₁ hz₁ hfx hfz

lemma inclusions {f f' z z'} (hf : m.Rel f f') (hz : m.Cut z z') (hfin : A.ht z ≠ ⊤)
    (h : ∀ d, 0 < d → A.localGap v d (scut f d) z = 0) :
    ∀ d, 0 < d → B.localGap v d (scut f' d) z' = 0 := by
  simpa only [Ambient.IncludesOver, sup_bot_eq] using H.includesOver m.Cut_bot hf hz bot_le hfin
    (by simpa only [Ambient.IncludesOver, sup_bot_eq] using h)

lemma disjoint {y y' z z'} (hy : m.Cut y y') (hz : m.Cut z z') (hfin : A.ht z ≠ ⊤)
    (h : ∀ d, 0 < d → A.overlap v d y z = 0) :
    ∀ d, 0 < d → B.overlap v d y' z' = 0 := by
  have hb : A.ht ⊥ ≠ ⊤ := by rw [A.ht_bot]; exact WithTop.zero_ne_top
  simpa only [Ambient.DisjointOver, len_bot, mul_zero] using
    H.disjointOver m.Cut_bot hy hz bot_le bot_le hb hfin
      (by simpa only [Ambient.DisjointOver, len_bot, mul_zero] using h)

end LocalMatch

end OAI.NumberTheory.BSD.C04

namespace OAI.NumberTheory.BSD.C04.FlagMatch

/-! ## Joint laws -/

open Filter Topology

variable {L L' : Type*} [RankLat L] [RankLat L']
variable {S : SpecSet L} {m : FlagMatch L L' S}
variable {f g : F L} {f' g' : F L'}

/-- Matching of strict levels, even if the flags aren't specified (e.g., indicators). -/
def ScutRel (m : FlagMatch L L' S) (f : F L) (f' : F L') : Prop :=
  ∀ t, m.Cut (scut f t) (scut f' t)

lemma Rel.scutRel (h : m.Rel f f') : m.ScutRel f f' := h.cut

lemma Cut.indic {x x'} (hx : m.Cut x x') : m.ScutRel (indic x) (indic x') := by
  intro t
  rw [ShaFiniteness.indic, ShaFiniteness.indic, scut_ind, scut_ind]
  split_ifs
  all_goals first | exact hx | exact m.Cut_bot | exact m.Cut_top

lemma ScutRel.joint_eq (h : m.ScutRel f f') (k : m.ScutRel g g') :
    joint f' g' = joint f g := by
  apply eq_joint
  intro s t
  rw [joint_tail']
  apply congrArg ENNReal.ofReal
  refine tendsto_nhds_unique_of_eventuallyEq
    (((tendsto_scut_left f' s).comp tendsto_fst).inf_nhds
      ((tendsto_scut_left g' t).comp tendsto_snd)).len
    (((tendsto_scut_left f s).comp tendsto_fst).inf_nhds
      ((tendsto_scut_left g t).comp tendsto_snd)).len ?_
  exact Eventually.of_forall fun x => (h x.1).len_inf (k x.2)

lemma ScutRel.pair_eq (h : m.ScutRel f f') (k : m.ScutRel g g') :
    pair f' g' = pair f g := by
  rw [← integral_mul_joint, ← integral_mul_joint, h.joint_eq k]

lemma ScutRel.displ_eq (h : m.ScutRel f f') (k : m.ScutRel g g') :
    displ f' g' = displ f g := by
  rw [← map_sub_joint, ← map_sub_joint, h.joint_eq k]

lemma ScutRel.len_eq (h : m.ScutRel f f') :
    len f' = len f := by
  simpa only [pair_anchor, one_mul] using h.pair_eq (m.rel_anchor 1).scutRel

lemma ScutRel.size_eq (h : m.ScutRel f f') :
    size f' = size f := by
  rw [← sq_eq_sq₀ (size_nonneg _) (size_nonneg _), ← pair_self, ← pair_self, h.pair_eq h]

lemma ScutRel.dist_eq (h : m.ScutRel f f') (k : m.ScutRel g g') :
    dist f' g' = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, h.size_eq, k.size_eq,
    h.pair_eq k]

lemma Rel.joint_eq (h : m.Rel f f') (k : m.Rel g g') :
    joint f' g' = joint f g :=
  h.scutRel.joint_eq k.scutRel

lemma Rel.pair_eq (h : m.Rel f f') (k : m.Rel g g') :
    pair f' g' = pair f g :=
  h.scutRel.pair_eq k.scutRel

lemma Rel.displ_eq (h : m.Rel f f') (k : m.Rel g g') :
    displ f' g' = displ f g :=
  h.scutRel.displ_eq k.scutRel

lemma Rel.len_eq (h : m.Rel f f') :
    len f' = len f :=
  h.scutRel.len_eq

lemma Rel.size_eq (h : m.Rel f f') :
    size f' = size f :=
  h.scutRel.size_eq

lemma Rel.dist_eq (h : m.Rel f f') (k : m.Rel g g') :
    dist f' g' = dist f g :=
  h.scutRel.dist_eq k.scutRel

private lemma eq_cadd_iff (f g z : F L) :
    z = cadd f g ↔ size z ^ 2 + size f ^ 2 + size g ^ 2 + 2 * pair f g ≤
    2 * (pair f z + pair g z) := by
  refine ⟨?_, eq_cadd⟩
  rintro rfl
  rw [size_sq_cadd, pair_comm f (cadd ..), pair_comm g (cadd ..),
    pair_cadd_left, pair_cadd_right]
  exact le_of_eq (by ring)

lemma ScutRel.cadd_iff {z z'} (hz : m.ScutRel z z')
    (h : m.ScutRel f f') (k : m.ScutRel g g') :
    z' = cadd f' g' ↔ z = cadd f g := by
  rw [eq_cadd_iff, eq_cadd_iff, hz.size_eq, h.size_eq, k.size_eq, h.pair_eq k,
    h.pair_eq hz, k.pair_eq hz]

lemma Rel.cadd (h : m.Rel f f') (k : m.Rel g g') (hz : S.flag (cadd f g)) :
    m.Rel (cadd f g) (cadd f' g') := by
  have r := m.rel_flag hz
  rw [← (r.scutRel.cadd_iff h.scutRel k.scutRel).mpr rfl]
  exact r

lemma flag_cadd (m : FlagMatch L L' S) (h : S.flag f) (k : S.flag g) (hz : S.flag (cadd f g)) :
    m.flag (cadd f g) = cadd (m.flag f) (m.flag g) :=
  ((m.rel_flag h).cadd (m.rel_flag k) hz).flag_eq

end OAI.NumberTheory.BSD.C04.FlagMatch
