module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotAssembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Weave

/-!
# Assembling simplex levels from masks

On a fleet tape use the rectangular layout `Loom.weave`. Assemble each
strict level (nonnegative threshold) with the masks argument, using a finite
cover of the tint by shades with constant labels. This gives a principle of
induction from the generators (under independence hypotheses).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory OrderDual
open scoped Classical

namespace BSD.H.Slot
open SharedCat P2 P2.Count P2.Primary Model

variable {σ : Scale} {F : Level} {A : Plan σ F} {t : Tariff}
  {ι : Type} {c : Coords σ} {l : Loom ι c}

/-- A shade `s` in the tint with common labels `p`. -/
structure Solid (a : l.Pattern F) (s : Shade F) (p : l.Labels) : Prop where
  subset : s.colors ⊆ a.tint
  labels : ∀ g ∈ s.colors, a.labels g = p

lemma Solid.example {a : l.Pattern F} {s : Shade F} {p : l.Labels} (h : Solid a s p) :
    ∃ g ∈ a.tint, a.labels g = p := by
  obtain ⟨g,hg⟩ := s.colors_nonempty
  exact ⟨g,h.subset hg,h.labels _ hg⟩

section
variable [Fintype ι]

/-- Generators of a strict level, apart from the color specification.
Always use the whole band. -/
structure Step (a : l.Pattern F) (z : ℝ) where
  u : ℝ
  y : ι → ℝ
  pos : 0 < u
  cube : Cube y
  lt : z < a.value u y

namespace Step
variable {a : l.Pattern F} {z W : ℝ} (q : Step a z)

abbrev B := a.B.resize q.u q.pos

lemma u_le (ha : a.OK W) (hz : 0 ≤ z) : q.u ≤ a.B.h := by
  rw [← div_le_one a.B.pos]
  have hn : 0 ≤ ∑ i, a.k i * q.y i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ha.nn i) (q.cube.1 i)
  have := q.lt
  unfold Blob.value at this
  linarith

lemma le (ha : a.OK W) (hz : 0 ≤ z) : q.B ≤ a.B :=
  ⟨le_rfl, q.u_le ha hz⟩

lemma usable (ha : a.OK W) (hz : 0 ≤ z) : q.B.μ ≤ W :=
  (FreqBox.μ_mono (q.le ha hz)).trans ha.usable

lemma reach (ha : a.OK W) (hz : 0 ≤ z) (i : ι) :
    q.y i ≤ Loom.reach (a.k i) := by
  rw [Loom.reach, le_div_iff₀ (zero_lt_one.trans_le (le_max_left ..)), mul_comm,
    max_mul_of_nonneg _ _ (q.cube.1 i), one_mul]
  refine max_le (q.cube.2 i) ?_
  have := q.lt
  unfold Blob.value at this
  have h : a.k i * q.y i ≤ ∑ j, a.k j * q.y j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (ha.nn j) (q.cube.1 j)) (Finset.mem_univ i)
  linarith [div_pos q.pos a.B.pos]

end Step
end

namespace Fleet
variable (S : Fleet A t)

lemma world_good : S.world.Good := S.good
attribute [local instance] world_good

variable {W V z : ℝ}

abbrev base (c : Coords σ) (W : ℝ) (B : FreqBox) (s : Shade F) : A.Emit (wire F c W) :=
  toDual (S.ker c W B s)

lemma base_eq (c : Coords σ) (hw : 0 ≤ W) (B : FreqBox) (s : Shade F) :
    S.base c W B s = S.world.parcel c W B s.colors := by
  rw [base,S.ker_eq c hw]
  rfl

lemma size_base (c : Coords σ) {B : FreqBox} (h : B.μ ≤ W) (s : Shade F) :
    size (S.base c W B s) = s.units c * B.μ :=
  (size_eq_codim _).trans (S.codim_ker c B h s)

lemma free_base (c : Coords σ) {B : FreqBox} (h : B.μ ≤ W)
    {k : Type} [Fintype k] (s : k → Shade F)
    (hd : Pairwise (Function.onFun Disjoint fun i => (s i).colors)) :
    Free (fun i => S.base c W B (s i)) := by
  let t := fun i => (s i).colors
  have e : (⨆ i, S.world.parcel c W B (t i)) =
      S.world.parcel c W B (Finset.univ.biUnion t) := by
    simp only [World.parcel]
    refine le_antisymm
      (iSup_le fun i => iSup₂_le fun g hg =>
        le_iSup₂_of_le g (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hg⟩) le_rfl)
      (iSup₂_le fun g hg => ?_)
    obtain ⟨i,-,hi⟩ := Finset.mem_biUnion.mp hg
    exact le_iSup_of_le i (le_iSup₂_of_le g hi le_rfl)
  simp only [Free,S.base_eq _ (B.μ_pos.le.trans h)]
  rw [e, S.world.size_parcel _ h, Finset.card_biUnion (fun _ _ _ _ hne => hd hne)]
  simp only [S.world.size_parcel _ h, Nat.cast_sum,Finset.mul_sum]

abbrev block (W : ℝ) (B : FreqBox) (s : Shade F) (J : Mat c c) (m : Mask c) :
    A.Emit (wire F c W) :=
  S.world.probe W J m B s.colors

section
variable {B : FreqBox} {J : Mat c c}

lemma block_eq (hw : 0 ≤ W) (hv : W ≤ V) (B : FreqBox) (s : Shade F)
    {m : Mask c} (hm : Allowed σ F (V-W) (m.take J)) :
    S.block W B s J m = A.carry (feed F W V (m.take J)) (S.base m.coords V B s) := by
  rw [S.base_eq _ (hw.trans hv)]
  exact S.world.send_eq hw hv hm _ _

lemma block_le (hw : 0 ≤ W) (s : Shade F) (m : Mask c)
    {B' : FreqBox} (h : B ≤ B') :
    S.block W B s J m ≤ S.base c W B' s := by
  rw [S.base_eq _ hw]
  exact (S.world.send_le hw (m.take J) _ _).trans (S.world.parcel_mono _ hw h le_rfl)

lemma block_mono (hw : 0 ≤ W) (hj : Moderate σ F J) (s : Shade F)
    {m n : Mask c} (hm : m ≤ n) {B' : FreqBox} (h : B ≤ B') :
    S.block W B s J m ≤ S.block W B' s J n :=
  S.world.probe_mono hw hj hm h le_rfl

lemma block_sup (hw : 0 ≤ W) (hj : Moderate σ F J) (s : Shade F) (m n : Mask c) :
    S.block W B s J (m ⊔ n) = S.block W B s J m ⊔ S.block W B s J n :=
  S.world.probe_sup hw hj m n B _

lemma block_compl (hw : 0 ≤ W) (hj : Moderate σ F J) (hi : Inj σ J) (s : Shade F) (m : Mask c) :
    S.block W B s J m ⊔ S.block W B s J mᶜ = S.base c W B s := by
  rw [block, block, ← S.world.probe_sup hw hj, sup_compl_eq_top, S.world.probe_top hw hj hi,
    S.base_eq _ hw]

lemma block_disjoint (h : B.μ ≤ W) (hj : Moderate σ F J) (hi : Inj σ J)
    (s : Shade F) (m : Mask c) :
    Disjoint (S.block W B s J m) (S.block W B s J mᶜ) :=
  S.world.disjoint_probe hj hi disjoint_compl_right h _

lemma size_block (h : B.μ ≤ W) (hj : Moderate σ F J) (hi : Inj σ J)
    (s : Shade F) (m : Mask c) :
    size (S.block W B s J m) = s.units m.coords * B.μ :=
  calc
    _ = size (S.base m.coords W B s) := by
      rw [block,S.world.size_probe hj hi _ h, S.base_eq _ (B.μ_pos.le.trans h),
        S.world.size_parcel _ h]
    _ = _ := S.size_base _ h _

end

variable [Fintype ι]

abbrev score (W : ℝ) (a : l.Pattern F) : Score (A.Emit (wire F c W)) :=
  (l.weave S.world W).simplex a

include S in
lemma tape_size (hc : cap F c = 1) (hw : 0 ≤ W) :
    size (⊤ : A.Emit (wire F c W)) = W :=
  (Loom.Good.tape_size S.world hw).trans (by rw [hc, one_mul])

variable {a : l.Pattern F}

lemma strict_le_base (ha : a.OK W) (hz : 0 ≤ z) (s : Shade F) (hs : a.tint ⊆ s.colors) :
    (S.score W a).strict z ≤ S.base c W a.B s := by
  have hw := a.B.μ_pos.le.trans ha.usable
  rw [score,Layout.simplex_strict _ ha hz,S.base_eq _ hw]
  refine iSup₂_le fun q _ => ?_
  unfold Layout.piece
  exact (S.world.send_le hw _ _ _).trans
    (S.world.parcel_mono _ hw q.sub (Finset.singleton_subset_iff.mpr (hs q.mem)))

lemma strict_widen (hl : l.Good F) (ha : a.OK W) (hz : 0 ≤ z) (hv : W ≤ V) :
    A.carry (widen F c W V) ((S.score V a).strict z) = (S.score W a).strict z := by
  have ha' : a.OK V := ⟨ha.usable.trans hv, ha.nn⟩
  change conduct (S.world.through W V 1) ((S.score V a).strict z) = _
  rw [score,Layout.simplex_strict _ ha' hz,score,Layout.simplex_strict _ ha hz]
  simp only [conduct_iSup]
  refine iSup_congr fun p => iSup_congr fun _ => ?_
  unfold Layout.piece Loom.weave
  dsimp only
  rw [World.probe, S.world.pass_send (a.B.μ_pos.le.trans ha.usable) hv (.one (by linarith))
    ((hl.moderate _).take _)]
  simp [World.probe]

variable {s : Shade F} {p : l.Labels}

lemma step_le (hl : l.Good F) (ha : a.OK W) (hz : 0 ≤ z) (hs : Solid a s p)
    (q : Step a z) {m : Mask c} (hm : m ≤ l.pick q.y) :
    S.block W q.B s (l.basis p) m ≤ (S.score W a).strict z := by
  have hw := a.B.μ_pos.le.trans ha.usable
  rw [score,Layout.simplex_strict _ ha hz,block,World.probe,S.world.send_colors]
  refine iSup₂_le fun g hg => le_iSup₂_of_le
    (⟨g,q.B,q.y,hs.subset hg,q.le ha hz,q.cube⟩ : a.Piece)
    q.lt ?_
  unfold Layout.piece
  dsimp only
  rw [hs.labels g hg]
  exact S.world.probe_mono hw (hl.moderate p) hm le_rfl le_rfl

lemma piece_above (hl : l.Good F) (hw : 0 ≤ W) (B : FreqBox) (u : a.Piece)
    (h : u.B ≤ B) (hs : Solid a s p) (hc : u.c ∈ s.colors) :
    (l.weave S.world W).piece u ≤ S.block W B s (l.basis p) (l.pick u.y) := by
  rewrite [Layout.piece,hs.labels _ hc]
  exact S.world.probe_mono hw (hl.moderate _) le_rfl h
    (Finset.singleton_subset_iff.mpr hc)

section
variable {k : Type} (s : k → Shade F) (p : k → l.Labels)

lemma strict_eq (hl : l.Good F) (ha : a.OK W) (hz : 0 ≤ z)
    (solid : ∀ i, Solid a (s i) (p i))
    (cover : ∀ g ∈ a.tint, ∃ i, g ∈ (s i).colors) :
    (S.score W a).strict z =
      ⨆ i, ⨆ q : Step a z, S.block W q.B (s i) (l.basis (p i)) (l.pick q.y) := by
  refine le_antisymm ?_ <| iSup₂_le fun i q => S.step_le hl ha hz (solid i) q le_rfl
  rewrite [score,Layout.simplex_strict _ ha hz]
  refine iSup₂_le fun u hu => ?_
  obtain ⟨i,hi⟩ := cover _ u.mem
  let q : Step a z := ⟨u.B.h,u.y,u.B.pos,u.cube,hu⟩
  refine le_iSup₂_of_le i q ?_
  exact S.piece_above hl (a.B.μ_pos.le.trans ha.usable) q.B u
    ⟨u.sub.1,le_rfl⟩ (solid i) hi

lemma strict_assembly [Fintype k] {Y : Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
    {measure : A.Emit (wire F c W) → Y} {P : A.Emit (wire F c W) → Prop}
    (h : Assembly measure P) (hl : l.Good F) (ha : a.OK W) (hz : 0 ≤ z)
    (solid : ∀ i, Solid a (s i) (p i))
    (cover : ∀ g ∈ a.tint, ∃ i, g ∈ (s i).colors)
    (free : Free fun i => measure (S.base c W a.B (s i)))
    (disj : ∀ i m, Disjoint
      (measure (S.block W a.B (s i) (l.basis (p i)) m))
      (measure (S.block W a.B (s i) (l.basis (p i)) mᶜ)))
    (gen : ∀ i (q : Step a z), ∀ m ≤ l.pick q.y, P (S.block W q.B (s i) (l.basis (p i)) m)) :
    P ((S.score W a).strict z) := by
  have hw := a.B.μ_pos.le.trans ha.usable
  refine Eq.mpr (congrArg P (S.strict_eq s p hl ha hz solid cover)) <|
    h.join _ _ (fun i => iSup_le fun q => S.block_le hw _ _ (q.le ha hz)) free ?_
  intro i
  have hj := hl.moderate (p i)
  exact h.masks Step.u (fun q => l.pick q.y)
    (fun q => S.block W q.B (s i) (l.basis (p i))) _
    (fun q _ _ le => S.block_mono hw hj _ le (q.le ha hz))
    (fun _ _ _ _ age le => S.block_mono hw hj _ le ⟨le_rfl,age⟩)
    (fun _ _ _ => S.block_sup hw hj ..) (disj i) (gen i)

end
end Fleet
end BSD.H.Slot

end OAI.NumberTheory.BirchSwinnertonDyer
