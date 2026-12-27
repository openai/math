module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Tempo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reroot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts

/-!
# The margin for triangle guards
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


namespace Theme
variable (T)

lemma clock_thick (e : Edge ℝ) (a b : TimeAxis) :
    (T.clock e).seam.thick a b =
      a.R * T.W e.1 e.2 (a.t - b.t) := by
  unfold Profile.thick
  rw [T.clock_seam,TimeType.div_t]

variable {T} {z : ℝ}

private lemma mul_exp (a b : TimeAxis) : a.R * Real.exp (b.t - a.t) = b.R := by
  rw [TimeType.R,← Real.exp_add,add_sub_cancel]; rfl

lemma span_clock (h : T.Span x y z) (a b c : TimeAxis)
    (ha : 0 < (T.clock (x,y)).seam.thick a b)
    (hb : 0 < (T.clock (y,z)).seam.thick b c) :
    3 * ((T.clock (x,y)).seam.thick a b + (T.clock (y,z)).seam.thick b c) ≤
      (T.clock (x,z)).seam.thick a c := by
  simp only [clock_thick] at ha hb ⊢
  have q := mul_le_mul_of_nonneg_left (h _ _
    ((mul_pos_iff_of_pos_left a.R_pos).mp ha)
    ((mul_pos_iff_of_pos_left b.R_pos).mp hb)) a.R_pos.le
  rwa [sub_add_sub_cancel, neg_sub, mul_left_comm _ 3, mul_add a.R,
    ← mul_assoc a.R, mul_exp] at q

lemma horn_clock (h : T.Horn x y z) (a b c : TimeAxis)
    (ha : 0 < (T.clock (x,z)).seam.thick a c)
    (hb : 0 < (T.clock (y,z)).seam.thick b c) :
    3 * ((T.clock (x,z)).seam.thick a c + (T.clock (y,z)).seam.thick b c) ≤
      (T.clock (x,y)).seam.thick a b := by
  simp only [clock_thick] at ha hb ⊢
  have q := mul_le_mul_of_nonneg_left (h _ _
    ((mul_pos_iff_of_pos_left a.R_pos).mp ha)
    ((mul_pos_iff_of_pos_left b.R_pos).mp hb)) a.R_pos.le
  rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, mul_left_comm _ 3,
    mul_add a.R, ← mul_assoc a.R, mul_exp] at q

end Theme

namespace Perf

variable (X : Perf C T v u)

def chip (e : Edge ℝ) (n : ℕ) : Cut (Ctrl (Budget.basic u).u Seam) :=
  ⟨X.S.sc (.const v ((n:ℝ)⁻¹ • (T.clock e).seam)),
    map_nonneg _ (fun _ => (smul_nonneg (by positivity) (T.clock e).seam_nonneg))⟩

lemma chip_eq (e n k) :
    (X.chip e n).val k = (n:ℝ)⁻¹ • (X.spoke e k).seam := by
  rw [chip,Scale.sc_apply,(X.zoom e k).seam]
  exact smul_comm ..

lemma chip_edge (e n) : edge (X.chip e n).val := by
  have eq : (X.chip e n).val.val = fun k => (n:ℝ)⁻¹ • (X.spoke e k).seam :=
    funext fun k => X.chip_eq ..
  rw [Ctrl.edge_iff, eq]
  exact (X.spoke_ctrl e).short.smul _

lemma chip_rev_edge (e n) : edge (revCut (X.chip e n)).val :=
  Seam.Short.rev (X.chip_edge ..)

lemma chip_thick (e n k a b) :
    ((X.chip e n).val k).thick a b =
      (X.place k).len * (n:ℝ)⁻¹ * (T.clock e).seam.thick a b := by
  rw [chip,Scale.sc_apply,Ctrl.const_apply,Seam.toProfile_smul,Profile.thick_smul,
    Seam.toProfile_smul,Profile.thick_smul,mul_assoc]

lemma chip_rev_thick (e n k a b) :
    ((revCut (X.chip e n)).val k).thick a b =
      (X.place k).len * (n:ℝ)⁻¹ * (T.clock e).seam.thick b a := by
  rw [← chip_thick]
  exact Profile.thick_transpose ..

variable {z : ℝ} {n : ℕ}

private lemma margin_mul {a b c r : ℝ} (hr : 0 < r) (hn : 0 < n)
    (g : 0 < a → 0 < b → 3 * (a + b) ≤ c) :
    0 < r * (n:ℝ)⁻¹ * a → 0 < r * (n:ℝ)⁻¹ * b →
      r * (n:ℝ)⁻¹ * a + r * (n:ℝ)⁻¹ * b ≤
        r * ((↑(3*n)):ℝ)⁻¹ * c := by
  rw [mul_pos_iff_of_pos_left (by positivity), mul_pos_iff_of_pos_left (by positivity),
    Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
  intro ha hb
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (g ha hb)
    (show 0 ≤ r * ((n:ℝ)⁻¹ * 3⁻¹) from by positivity))
  ring

lemma horn_tri (g : T.Horn x y z) (hn : 0 < n) :
    Triangles.triangle (revCut (X.chip (x,z) n)).val
      (revCut (X.chip (y,z) n)).val (X.chip (x,y) (3*n)).val := by
  intro k c a b
  rw [chip_rev_thick,chip_rev_thick,chip_thick]
  exact margin_mul (X.place k).len_pos hn (Theme.horn_clock g a b c)

lemma span_tri (g : T.Span x y z) (hn : 0 < n) :
    Triangles.triangle (revCut (X.chip (x,y) n)).val
      (X.chip (y,z) n).val (X.chip (x,z) (3*n)).val := by
  intro k b a c
  rw [chip_rev_thick,chip_thick,chip_thick]
  exact margin_mul (X.place k).len_pos hn (Theme.span_clock g a b c)

def shard (s) (e) (n) := X.magnify s (T.scene.slice e n)

lemma shard_live (h : Live (o.axes T) e) (n) :
    X.shard (o.axes T) e n = LegTwist.edgeCut h.src h.dst (X.chip e n) := by
  apply Subtype.ext
  rw [shard,magnify_val,Theme.slice_live h.active,X.amp_pair h.tail h.head]; rfl

lemma shard_dead (h : ¬Live s e) (n) : X.shard s e n = 0 := by
  by_cases g : Live T.all e
  · apply Subtype.ext
    rw [shard,magnify_val,Theme.slice_live g]
    exact X.amp_dead (crop_pair_zero (not_and_or.mp fun q => h ⟨q.1,q.2,g.lt⟩) _)
  rw [shard,Theme.slice_dead g,map_zero]

lemma shard_one (s e) : X.shard s e 1 = X.cut s e := by
  rw [shard,cut,← T.scene.full e Nat.one_pos,one_smul]

lemma rule {f g} (h : T.scene.guard e f g)
    (he : Live (o.axes T) e) (hf : Live (o.axes T) f) (hn : 0 < n) :
    ∃ p q r, FrameRule p q r ∧
      LegTwist.plainCut p = X.shard (o.axes T) e n ∧
      LegTwist.plainCut q = X.shard (o.axes T) f n ∧
      LegTwist.plainCut r = X.shard (o.axes T) g (3*n) := by
  rw [X.shard_live he, X.shard_live hf]
  cases h with
  | @horn x y z t g =>
    have l : Live (o.axes T) (x,y) := ⟨he.tail,hf.tail,t.xy⟩
    rw [X.shard_live l, ← LegTwist.edgeCut_rev he.dst he.src, ← LegTwist.edgeCut_rev hf.dst hf.src]
    exact ⟨_,_,_,FrameRule.triangle he.lt'.ne' hf.lt'.ne' l.lt'.ne
      (X.chip_rev_edge ..) (X.chip_rev_edge ..) (X.chip_edge ..)
      (X.horn_tri g hn), rfl,rfl,rfl⟩
  | @span x y z t g =>
    have l : Live (o.axes T) (x,z) := ⟨he.tail,hf.head,t.long.lt⟩
    rw [X.shard_live l, ← LegTwist.edgeCut_rev he.dst he.src]
    exact ⟨_,_,_,FrameRule.triangle he.lt'.ne' hf.lt'.ne l.lt'.ne
      (X.chip_rev_edge ..) (X.chip_edge ..) (X.chip_edge ..)
      (X.span_tri g hn), rfl,rfl,rfl⟩

end Perf
variable {F G : List (Edge ℝ)}

/-- All edges active. -/
def Lit (s : Finset ℝ) (F : List (Edge ℝ)) := ∀ e ∈ F, Live s e

@[simp] lemma lit_nil : Lit s [] := by simp [Lit]

@[simp] lemma lit_cons : Lit s (e::F) ↔ Live s e ∧ Lit s F := by simp [Lit]

@[simp] lemma lit_append : Lit s (F++G) ↔ Lit s F ∧ Lit s G := by
  simp [Lit,or_imp,forall_and]

lemma Lit.mono (h : Lit s F) (a : s ⊆ t) : Lit t F :=
  fun e he => (h e he).mono a

lemma Lit.subset (h : Lit s F) (a : G ⊆ F) : Lit s G :=
  fun e he => h e (a he)

lemma lit_arms {K : Finset ℝ} {j} (hj : j ∈ s)
    (h : ∀ i ∈ K, i ∈ s ∧ i < j) : Lit s (arms K j) := by
  rintro ⟨i,j⟩ he
  obtain ⟨hi,rfl⟩ := mem_arms.mp he
  exact ⟨(h i hi).1,hj,(h i hi).2⟩

lemma lit_before {K : Finset ℝ} {j} (hj : j ∈ s)
    (h : K ⊆ s) : Lit s (arms (before K j) j) :=
  lit_arms hj fun _ hi => ⟨h (mem_before.mp hi).1,(mem_before.mp hi).2⟩

lemma Ahead.lit_arms {K L : Finset ℝ} {j} (p : Ahead K L)
    (k : K ⊆ s) (l : L ⊆ s) (hj : j ∈ L) : Lit s (arms K j) :=
  Snake.lit_arms (l hj) fun _ hi => ⟨k hi,p hi hj⟩

lemma Lit.entails (h : Lit s F) (p : T.scene.Entails F e) : Live s e := by
  induction p with
  | mem he => exact h _ he
  | guard g _ _ l r =>
    cases g with
    | horn t _ => exact ⟨l.tail,r.tail,t.xy⟩
    | span t _ => exact ⟨l.tail,r.head,t.long.lt⟩

lemma Lit.covers (h : Lit s F) (p : T.scene.Covers F G) : Lit s G :=
  fun e he => h.entails (p e he)

/-- Axes at the edge tails. -/
def Lit.srcs : ∀ {F : List (Edge ℝ)}, Lit s F → List ↥s
  | [], _ => []
  | _::_, h => (lit_cons.mp h).1.src :: (lit_cons.mp h).2.srcs

lemma Lit.srcs_val (h : Lit s F) :
    h.srcs.map Subtype.val = F.map Prod.fst := by
  induction F with
  | nil => rfl
  | cons _ _ ih =>
    rw [Lit.srcs,List.map_cons, ih]; rfl

lemma Lit.mem_srcs (h : Lit s F) (i : ↥s) :
    i ∈ h.srcs ↔ ∃ e ∈ F, e.1 = i.val := by
  rw [← List.mem_map, ← h.srcs_val,List.mem_map]
  exact ⟨fun a => ⟨_,a,rfl⟩,fun ⟨_,b,q⟩ => Subtype.ext q ▸ b⟩

private def height (a : ↥s) := s.card - idx s a.val

private lemma Live.height (h : Live s e) : height h.dst < height h.src := by
  have p := idx_strict h.tail h.lt
  have q := idx_le_card s e.2
  unfold Snake.height; dsimp [Live.dst,Live.src]; omega

namespace Perf

variable (X : Perf C T v u)
variable (R : Cut (Ctrl (Budget.basic u).u Seam) → Prop)
variable (good : ∀ q, edge q.val → R q)

include good in
lemma edge_cut (h : Live (o.axes T) e) :
    BothWays (LegTwist.Edge R) h.src h.dst (X.cut (o.axes T) e) := by
  rw [← X.shard_one, X.shard_live h]
  refine ⟨.seam _ (good _ (X.chip_edge ..)),?_⟩
  rw [← LegTwist.edgeCut_rev]
  exact .seam _ (good _ (X.chip_rev_edge ..))

include good in
lemma cuts_rooted (h : Lit (o.axes T) F) (f : Forest F) :
    Rooted ⊥ (BothWays (LegTwist.Edge R)) (X.cuts (o.axes T) F) h.srcs := by
  refine ⟨height, List.Nodup.of_map Subtype.val (h.srcs_val.symm ▸ f), ?_⟩
  clear f
  induction F with
  | nil => exact .nil
  | cons _ _ ih =>
    obtain ⟨a,b⟩ := lit_cons.mp h
    rw [Lit.srcs]
    exact .cons (.edge _ a.height (X.edge_cut R good a)) (ih b)

include good in
lemma cuts_free (h : Lit (o.axes T) F) (f : Forest F) :
    FreeForest (LegTwist.Edge R) (X.cuts (o.axes T) F) :=
  (X.cuts_rooted R good h f).forest

lemma cuts_dead (h : ¬ Lit s F) : 0 ∈ X.cuts s F := by
  unfold Lit at h
  push Not at h
  obtain ⟨e,m,g⟩ := h
  exact List.mem_map.mpr ⟨e,m,X.cut_dead g⟩

end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
