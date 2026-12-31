module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Dance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Assemble
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Local
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Averaging Hall diagrams

The same Følner permutation trick as for mixed spindle assembly;
here with both the monomial and prime-index translations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Dance
open Mixed Arith Filter
open scoped Ac


lemma most_core {P : ∀ i, C i → Prop}
    (p : ∀ᶠ i in U.f, ∀ x, x ∉ (cells i).bad → P i x) :
    Most U.f P := by
  intro t ht
  filter_upwards [p,shrinks.eventually (gt_mem_nhds ht)] with i hi he
  refine ⟨_,(cells i).small.trans ?_,hi⟩
  simp [C]
  exact mul_le_mul_of_nonneg_right he.le (by positivity)

/-- Averaging and stage choices. -/
structure Cast (B : Base) where
  A : Agg U (fun _ => B.R) B.R C
  K : I → Set GField
  s : I → Stage B

namespace Cast

variable {B : Base} (D : Cast B)

structure Valid : Prop where
  agg : D.A.CanAssemble (fun _ => B.pal) D.K B.pal Set.univ
  stage (i) : (D.s i).Valid (H i) (D.K i)
  bridge (F : GField) (v : FinPlace F) :
    ∃ b : PlaceBridge D.A.p (fun _ => (B.pal F).place v) ((B.pal F).place v), b.CanSpec

abbrev crowd (a : Shape) (w : ℝ) : HubGrid (fun _ => B.R) C :=
  fun i x => (D.s i).hub (loc i a w x)

abbrev arr (a b : Shape) (w v : ℝ) : (D.crowd a w).X.Arrows (D.crowd b v).X :=
  fun i _ _ => (D.s i).arr _ _

abbrev perm {a b} (f : Slice a b) (j : Ix) : Agg.Perm C := fun i => move i f j

@[implicit_reducible]
def splice (a : Shape) : Splice (fun _ => B.R) C where
  grid := D.crowd a
  move _ _ := perm (.id a)
  rad _ _ _ := D.arr _ _ _ _

@[implicit_reducible]
def loom : Loom B where
  spindle a := D.A.spindle (D.splice a)
  proj f w := D.A.map _ _ (perm f 0) (D.arr _ _ w w)

variable {a b c : Shape} {w v u : ℝ} {j k : Ix}

abbrev morph (f : Slice a b) (w v : ℝ) (j : Ix) :
    Mor (D.loom.X a w).obj (D.loom.X b v).obj :=
  D.A.map _ _ (perm f j) (D.arr _ _ w v)

abbrev Route (f : Slice a b) (w v : ℝ) (j : Ix) (i) (x : C i) :=
  (H i).Fits (loc i a w x) ∧ (H i).Fits (loc i b v (perm f j i x)) ∧
    (loc i a w x).Via (loc i b v (perm f j i x)) f j

lemma route (f : Slice a b) (hj : Hop w v j) : Most U.f (Route f w v j) := by
  apply most_core
  filter_upwards [fits a hj.src, fits b hj.tgt,via f hj]
    with i h g p x hx using ⟨h _,g _,p x hx⟩

namespace Valid

variable {D} (h : D.Valid)
include h

lemma works (a) (hw : 0 ≤ w) :
    (D.crowd a w).Works U (fun _ => B.pal) D.K a.mult w :=
  (fits a hw).mono fun i m x => (h.stage i).works (m x)

lemma id (a) (hw : 0 ≤ w) : Most U.f (fun i x =>
    perm (.id a) 0 i x = x ∧ D.arr a a w w i x x = aid _) :=
  Most.all ((fits a hw).mono fun i m x => ⟨move_id i x,(h.stage i).id (m x)⟩)

lemma seq (f : Slice a b) (g : Slice b c) (hj : Hop w v j) (hk : Hop v u k) :
    Most U.f fun i x =>
      let y := perm f j i x
      let z := perm (f.trans g) (j+k) i x
      perm g k i y = z ∧
        D.arr a b w v i x y ≫ₐ D.arr b c v u i y z = D.arr a c w u i x z := by
  refine (((route f hj).and ((route g hk).perm (perm f j))).and
    (most_core (move_comp f g j k))).mono ?_
  rintro i x ⟨⟨p,q⟩,e⟩
  dsimp only
  unfold perm
  rw [← e]
  exact ⟨rfl, (h.stage i).comp p.1 q.1 q.2.1 p.2.2 q.2.2⟩

lemma comp (f : Slice a b) (g : Slice b c) (hj : Hop w v j) (hk : Hop v u k) :
    D.morph f w v j ≫ₐ D.morph g v u k = D.morph (f.trans g) w u (j+k) :=
  h.agg.laws.map_seq _ _ _ _ _ _ (h.works a hj.src).good
    (h.works b hj.tgt).good (h.works c hk.tgt).good (h.seq f g hj hk)

lemma spliced (a) : (D.splice a).Valid U (fun _ => B.pal) D.K a.mult where
  pos := a.mult_pos
  works := h.works a
  steps hop := (route (.id a) hop).mono fun i _ p =>
    ⟨(h.stage i).link p.1 p.2.1 p.2.2 rfl, (h.stage i).push p.1 p.2.1 p.2.2⟩
  id := h.id a
  seq hj hk := by
    have := h.seq (.id a) (.id a) hj hk
    rw [Slice.id_trans] at this; exact this

lemma field (F : GField) : ∀ᶠ i in U.f, F ∈ D.K i :=
  h.agg.reaches.fields trivial

omit h in
private lemma mono_iff (X Y Z : B.R.Bundle) (f : Mor X.obj Y.obj) (g : Mor X.obj Z.obj) :
    (bip.lift f g).Monic ↔ (X.map Y f).ker ⊓ (X.map Z g).ker = ⊥ := by
  rw [← X.monic_map_iff (Y.bip Z), X.map_lift, Mor.monic_iff_ker,bip.ker_lift]

lemma split {f : Slice a b} {g : Slice a c} {k} (sp : Slice.Split k f g)
    (hw : 0 ≤ w) :
    (bip.lift (D.morph f w w 0) (D.morph g w w 0)).IsIso := by
  have ga := (h.works a hw).good
  have A := h.agg.hub (h.works a hw)
  have B' := h.agg.hub (h.works b hw)
  have C := h.agg.hub (h.works c hw)
  apply B.R.isIso_of_deg
  · rw [mono_iff (D.A.bundle (D.crowd a w).X) (D.A.bundle (D.crowd b w).X)
      (D.A.bundle (D.crowd c w).X)]
    apply h.agg.laws.eq (h.agg.laws.inf
      (h.agg.laws.ker (perm f 0) _ ga (h.works b hw).good)
      (h.agg.laws.ker (perm g 0) _ ga (h.works c hw).good)) (h.agg.laws.bot ga)
    exact ((route f (Hop.zero hw)).and (route g (Hop.zero hw))).mono
      (fun i _ ⟨p,q⟩ => (mono_iff _ _ _ _ _).mp
        ((h.stage i).split p.1 p.2.1 q.2.1 p.2.2 q.2.2 sp).monic)
  · change B.R.rk (D.A.hub (D.crowd a w)).X.obj =
      B.R.rk ((D.A.hub (D.crowd b w)).X.bip (D.A.hub (D.crowd c w)).X).obj
    rw [← Bundle.rank_eq_rk, ← Bundle.rank_eq_rk,A.rank, ← sp.mult,add_mul,
      ← B'.rank, ← C.rank]
    exact (B.R.rank_bip ..).symm
  · exact (B'.neutral.bip C.neutral).obj.deg.le.trans A.neutral.obj.deg.ge

lemma loom_valid : D.loom.Valid where
  spindle a := h.agg.spindle (h.spliced a)
  id a _ hw := h.agg.laws.map_id (perm _ _) _ (h.works a hw).good (h.id a hw)
  comp f g _ hw := by
    exact (h.comp f g (Hop.zero hw) (Hop.zero hw)).trans (by rw [zero_add];rfl)
  rad f _ _ _ hop := by
    exact (h.comp (.id _) f hop (Hop.zero hop.tgt)).trans
      (by convert (h.comp f (.id _) (Hop.zero hop.src) hop).symm using 1
          rw [Slice.id_trans,Slice.trans_id,zero_add,add_zero]
          rfl)
  push f _ F g hw := by
    apply h.agg.laws.push_eq (σ:=perm f 0)
      (h.agg.cut_slot (h.works _ hw) trivial g) (h.agg.cut_slot (h.works _ hw) trivial g)
    refine (route f (Hop.zero hw)).mp (Most.all ?_)
    exact (h.field F).mono fun i m _ p => (h.stage i).push p.1 p.2.1 p.2.2 m g
  split := h.split

end Valid

-- Triangle limits

abbrev raw (a w) (J : FBand 0.54) (i : ℕ) (p : Site) (k d : ℝ) : (D.crowd a w).X.Cuts :=
  fun j x => (D.s j).tri (loc j a w x) J i p k d

@[implicit_reducible]
def tri : D.loom.Triangles :=
  fun a w J i p k d => D.A.cut (D.crowd a w).X (D.raw a w J i p k d)

namespace Valid

variable {D} (h : D.Valid)
include h

lemma triangles (a : Shape) (hw : 0 ≤ w) (F : GField) :
    ∀ᶠ j in U.f, ∀ x,
      Tri.Laws B (H j).axes F a w (D.crowd a w j x) ((D.s j).tri (loc j a w x)) := by
  filter_upwards [fits a hw,h.field F] with j m o x using (h.stage j).triangles (m x) o

omit h in
private lemma axis (i : ℕ) : ∀ᶠ j in U.f, i ∈ (H j).axes :=
  g_large.eventually (eventually_gt_atTop i)

variable {F : GField} {J : FBand 0.54} {i : ℕ} {p : Site} {k d : ℝ}

lemma triangle (hw : 0 ≤ w) (fit : Tri.Fits F a w J i p k d) :
    D.A.Cut (D.crowd a w).X (D.raw a w J i p k d) (D.tri a w J i p k d) := by
  have gd := (h.works a hw).good
  rcases le_or_gt (k*d) 0 with n|pos
  · apply Agg.Cut.self
    apply h.agg.laws.congr (h.agg.laws.bot gd)
    apply Most.all
    filter_upwards [h.triangles a hw F, axis i] with j g m x
    have le := (g x).bound m fit
    rw [Tri.strip,dite_eq_right n.not_gt] at le
    exact (bot_unique le).symm
  let b : Box 0.54 := ⟨J,k*d,pos⟩
  have broad : Tri.Broad a w b {i} (fun _ => p) k (fun _ => d) := by
    simpa [Tri.Broad,b,Box.mass] using
      (show k*d*J.len + Tri.overhead a i p < w from max_eq_left pos.le ▸ fit.wide)
  refine (h.agg.laws.lower gd _ (r:= -Tri.bid F a b w {i}
    (fun _ => p) k (fun _ => d)) ?_).1
  filter_upwards [h.triangles a hw F, axis i] with j g m x
  have le := (g x).bound m fit
  rw [Tri.strip,dite_eq_left pos] at le
  have bd := ((g x).rank_cost fit.pos
    (by simpa using And.intro m fit) broad).2
  rw [Tri.crop,Finset.inf_singleton,inf_eq_right.mpr le] at bd
  exact bd

lemma boxes (a) (hw : 0 ≤ w) (b : Box 0.54) :
    D.A.Cut (D.crowd a w).X (fun j x => Tri.box (D.crowd a w j x) b)
      (Tri.box (D.A.hub (D.crowd a w)) b) :=
  h.agg.cut_slot (h.works a hw) trivial _

lemma strips (a) (hw : 0 ≤ w) (J) (d) :
    D.A.Cut (D.crowd a w).X (fun j x => Tri.strip (D.crowd a w j x) J d)
      (Tri.strip (D.A.hub (D.crowd a w)) J d) := by
  unfold Tri.strip
  by_cases pos : 0 < d
  · simp only [pos,dite_eq_left]
    exact h.boxes a hw _
  · simp only [pos,dite_eq_right,not_false_eq_true]
    exact h.agg.laws.bot (h.works a hw).good

lemma crops (hw : 0 ≤ w) {b : Box 0.54} {s} {P} {d}
    (fit : ∀ i ∈ s, Tri.Fits F a w b.band i (P i) k (d i)) :
    D.A.Cut (D.crowd a w).X (fun j x => Tri.crop (D.crowd a w j x)
      ((D.s j).tri (loc j a w x)) b s P k d)
      (Tri.crop (D.A.hub (D.crowd a w)) (D.tri a w) b s P k d) := by
  unfold Tri.crop
  apply h.agg.laws.inf (h.boxes a hw b)
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.inf_empty]
    exact h.agg.laws.top (h.works a hw).good
  | insert i s _ ih =>
    simp only [Finset.inf_insert]
    rw [Finset.forall_mem_insert] at fit
    exact h.agg.laws.inf (h.triangle hw fit.1) (ih fit.2)

lemma projects (F : GField) (f : Slice a b) (hj : Hop w v j) :
    Tri.Projects Set.univ F f w v (D.loom.X a w) (D.loom.X b v)
      (D.morph f w v j) (D.tri a w) (D.tri b v) := by
  intro J i p k d _ fit fit'
  apply h.agg.laws.push_eq (σ:=perm f j) (h.triangle hj.src fit) (h.triangle hj.tgt fit')
  refine (route f hj).mp (Most.all ?_)
  filter_upwards [axis i,h.field F] with m ax mem x q
  exact (h.stage m).projects q.1 q.2.1 q.2.2 mem ax fit fit'

variable [Agg.LocAPI]

lemma wave (hw : 0 ≤ w) {v : FinPlace F}
    {b : PlaceBridge D.A.p (fun _ => (B.pal F).place v) ((B.pal F).place v)}
    (br : b.CanSpec) {l u} (le : l ≤ u) (fit : Tri.Fits F a w J i p k d) :
    D.A.Loc b l u (D.crowd a w).X
      (fun j x => Tri.sp B (D.crowd a w j x) F v l u (D.raw a w J i p k d j x))
      (Tri.sp B (D.A.hub (D.crowd a w)) F v l u (D.tri a w J i p k d)) := by
  let := h.agg.reaches.tgt.spec (F:=F) trivial v
  exact (Agg.LocAPI.laws _ _ h.agg.ready le).sp (fun _ => (B.pal F).spec v)
    ((B.pal F).spec v) br (h.triangle hw fit)

lemma laws (F : GField) (a) (hw : 0 ≤ w) :
    Tri.Laws B Set.univ F a w (D.A.hub (D.crowd a w)) (D.tri a w) where
  bound := by
    intro _ i _ _ _ _ fit
    apply h.agg.laws.le (h.triangle hw fit) (h.strips a hw _ _)
    apply Most.all
    filter_upwards [h.triangles a hw F, axis i] with _ m ax x using (m x).bound ax fit
  band := by
    intro _ _ i _ _ _ _ fit fit' le
    apply h.agg.laws.le (h.triangle hw fit) (h.triangle hw fit')
    apply Most.all
    filter_upwards [h.triangles a hw F, axis i] with _ m ax x using (m x).band ax fit fit' le
  region := by
    intro _ i _ _ _ _ _ _ _ _ fit fit' l r reg
    apply h.agg.laws.le (h.agg.laws.inf (h.triangle hw fit) (h.strips a hw _ _))
      (h.agg.laws.sup (h.triangle hw fit') (h.strips a hw _ _))
    apply Most.all
    filter_upwards [h.triangles a hw F, axis i] with _ m ax x
      using (m x).region ax fit fit' l r reg
  rank_cost := by
    intro b s P k d pos m broad
    have crop := h.crops (b:=b) hw (fun i n => (m i n).2)
    have ev : ∀ᶠ j in U.f, ∀ i ∈ s,
        i ∈ (H j).axes ∧ Tri.Fits F a w b.band i (P i) k (d i) :=
      (eventually_all_finset s).mpr fun i n => (axis i).mono fun _ ax => ⟨ax,(m i n).2⟩
    constructor
    · apply h.agg.laws.rank_eq crop
      apply Most.all
      filter_upwards [h.triangles a hw F, ev] with _ t g x
        using ((t x).rank_cost pos g broad).1
    · apply h.agg.laws.d_ge crop
      filter_upwards [h.triangles a hw F, ev] with _ t g x
        using ((t x).rank_cost pos g broad).2
  match_le := by
    intro v _ _ i _ _ _ _ _ _ _ _ f g large ram m le tm
    obtain ⟨b,br⟩ := h.bridge F v
    apply (Agg.LocAPI.laws _ b h.agg.ready le).le
      (h.wave hw br le f) (h.wave hw br le g)
    apply Most.all
    filter_upwards [h.triangles a hw F, axis i] with _ t ax x
      using (t x).match_le v ax f g large ram m le tm
  sp_indep := by
    classical
    intro v J i k l u s d _ fit large ram le sep sum p pm t sub n
    obtain ⟨b,br⟩ := h.bridge F v
    have loc := Agg.LocAPI.laws _ b h.agg.ready le
    have group (r : Finset Site) (rs : r ⊆ s) :
        D.A.Loc b l u (D.crowd a w).X
          (fun j x => r.sup fun q => Tri.sp B (D.crowd a w j x) F v l u
            (D.raw a w J i q k (d q) j x))
          (r.sup fun q => Tri.sp B (D.A.hub (D.crowd a w)) F v l u
            (D.tri a w J i q k (d q))) := by
      induction r using Finset.induction with
      | empty => simp only [Finset.sup_empty]; exact loc.bot (h.works a hw).good
      | insert q r _ ih =>
        rw [Finset.insert_subset_iff] at rs
        simp only [Finset.sup_insert]
        exact loc.sup (h.wave hw br le (fit q rs.1)) (ih rs.2)
    apply bot_unique
    apply loc.le (loc.inf (h.wave hw br le (fit p pm)) (group t sub))
      (loc.bot (h.works a hw).good)
    apply Most.all
    filter_upwards [h.triangles a hw F, axis i] with _ g ax x
    exact ((g x).sp_indep v s d ax fit large ram le sep sum p pm t sub n).le

lemma assembled : Assembled B := by
  exact ⟨D.loom,D.tri,h.loom_valid, fun F a _ => h.laws F a,
    fun F _ _ f _ hw => h.projects F f (Hop.zero hw), fun F a _ _ _ hj => h.projects F (.id a) hj⟩

end Valid
end Cast
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Dance

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Dance
open Mixed Arith Filter

lemma assembled [Agg.API] [Agg.LocAPI] [HubTransferAPI] [Avg.HubAPI]
    {B : Base}
    (A : Agg U (fun _ => B.R) B.R C)
    (ready : A.Ready)
    (pr : Palettes.Ready B.pal Set.univ)
    (bridge : ∀ (F : GField) (v : FinPlace F),
      ∃ b : PlaceBridge A.p (fun _ => (B.pal F).place v) ((B.pal F).place v), b.CanSpec)
    (prep : Prepared B) :
    Assembled B := by
  choose K inc stages using fun i => prep (H i) i.2.1
  choose s ok using stages
  let D : Cast B := ⟨A,K,s⟩
  have reach : Palettes.Reaches A.p (fun _ => B.pal) K B.pal Set.univ :=
    { src := fun i => pr.mono (Set.subset_univ _) (inc i (Set.mem_Iic.mpr bot_le))
      also := fun _ => pr
      tgt := pr
      fields := fun {F} _ => (watch F).mono fun i => @inc i F
      place := fun _ v => ⟨(bridge _ v).choose⟩ }
  have valid : D.Valid := ⟨Agg.canAssemble ready reach, ok, bridge⟩
  exact valid.assembled

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Dance
