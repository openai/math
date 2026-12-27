module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WorldLink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Decompose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Path


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube

open P2 Filter SharedCat Set
open scoped Topology

variable {ι : Type}

public abbrev Bin (ι : Type) := {J : Window ι // J ≤ unit ι}

/-- Filter on bins: all sufficiently nearby boxes. -/
@[expose] public def around (x : ι → ℝ) : Filter (Bin ι) where
  sets := {s | ∃ u ∈ 𝓝 x, ∀ J : Bin ι, BoxIntegral.Box.Icc J.val ⊆ u → J ∈ s}
  univ_sets := ⟨_, univ_mem, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨_,a,g⟩ h => ⟨_,a, fun _ e => h (g _ e)⟩

  inter_sets := fun ⟨_,a,g⟩ ⟨_,b,h⟩ => ⟨_, inter_mem a b,
    fun _ e => ⟨g _ (e.trans inter_subset_left),h _ (e.trans inter_subset_right)⟩⟩

public lemma anytime (x : ι → ℝ) {u : Set (ι → ℝ)} (h : u ∈ 𝓝 x) :
    ∀ᶠ J in around x, BoxIntegral.Box.Icc J.val ⊆ u :=
  ⟨_,h,fun _ e => e⟩

variable [Fintype ι]

/-- Box structure on a length lattice over a sensor family. -/
structure Loom (ι : Type) [Fintype ι] {L : Type*} [CompleteLattice L]
    {α : Type*} (v : α → P2.Score L) where
  cell : Bin ι → L
  full : cell ⟨unit ι,le_rfl⟩ = ⊤
  cut {i J K H} (j : J ≤ unit ι) (c : Cut i J K H) :
    cell ⟨J,j⟩ = cell ⟨K,c.le_left.trans j⟩ ⊔ cell ⟨H,c.le_right.trans j⟩

namespace Loom
variable {L : Type*} [CompleteLattice L] [MetricSpace L]
    [LengthLattice L] [CompleteSpace L]
    {α : Type*} {v : α → P2.Score L} (p : Loom ι v)

/-- Tracking a function by a sensor score, from one side. -/
structure Warm (q : (ι → ℝ) → ℝ) (f : P2.Score L) : Prop where
  reads : Readable v f
  integ : f.L1
  high (x a) : a < q x → ∀ᶠ J in around x, p.cell J ≤ f.level a

def Good (q : (ι → ℝ) → ℝ) :=
  ∃ f g, p.Warm q f ∧ p.Warm (-q) g ∧ f.trace + g.trace ≤ 0

variable {p} {q r : (ι → ℝ) → ℝ} {f g : P2.Score L}

lemma Warm.add (hf : p.Warm q f) (hg : p.Warm r g) : p.Warm (q+r) (f+g) := by
  refine ⟨hf.reads.add hg.reads, hf.integ.add hg.integ, fun x a lt => ?_⟩
  change a < q x + r x at lt
  obtain ⟨b,l,h⟩ := exists_between (sub_lt_iff_lt_add.mpr lt)
  filter_upwards [hf.high x b h,hg.high x (a-b) (by linarith)] with J u v
  exact (le_inf u v).trans (P2.Score.inf_le_level_add (by linarith))

lemma Warm.scale (hf : p.Warm q f) {c : ℝ} (h : 0 < c) :
    p.Warm (c • q) (f.scale c) := by
  refine ⟨hf.reads.scale _, hf.integ.scale _, fun x a lt => ?_⟩
  rw [P2.Score.level_scale _ h]
  exact hf.high _ _ ((div_lt_iff₀ h).mpr (by rw [mul_comm]; exact lt))

lemma Warm.const (p : Loom ι v) (c : ℝ) : p.Warm (fun _ => c) (.const c) := by
  refine ⟨.const .., .const _, fun x a lt => ?_⟩
  simp [lt.le]

lemma Warm.nonneg (hf : p.Warm 0 f) : 0 ≤ f := by
  rw [P2.Score.le_iff_slack]
  intro a b h
  rw [P2.Score.level_zero]
  split
  · rw [← p.full]
    refine bisect (p:=fun J => ∀ j : J ≤ unit ι, p.cell ⟨J,j⟩ ≤ f.level a) _ ?_ ?_ _
    · intro i J K H _ c l r j
      rw [p.cut j c]; exact sup_le (l _) (r _)

    intro x _
    obtain ⟨_,e,g⟩ := hf.high x a (lt_of_lt_of_le h ‹_›)
    exact ⟨_,e,fun _ _ sub _ => g _ sub⟩
  exact bot_le

namespace Good

lemma const (p : Loom ι v) (c : ℝ) : p.Good (fun _ => c) :=
  ⟨_,_,.const p c,.const p (-c), by simp⟩

lemma add (hf : p.Good q) (hg : p.Good r) : p.Good (q+r) :=
  let ⟨_,_,f,g,d⟩ := hf
  let ⟨_,_,f',g',d'⟩ := hg
  ⟨_,_,f.add f', by rw [neg_add]; exact g.add g', by
    rw [P2.Score.trace_add f.integ f'.integ,P2.Score.trace_add g.integ g'.integ]
    linarith⟩

lemma neg (hf : p.Good q) : p.Good (-q) :=
  let ⟨_,_,f,g,d⟩ := hf
  ⟨_,_,g, by rw [neg_neg]; exact f, by rwa [add_comm]⟩

lemma pos (hf : p.Good q) {c : ℝ} (h : 0 < c) : p.Good (c • q) :=
  let ⟨_,_,f,g,d⟩ := hf
  ⟨_,_,f.scale h, by rw [← smul_neg]; exact g.scale h, by
    rw [P2.Score.trace_scale _ h.le,P2.Score.trace_scale _ h.le,←mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos h.le d⟩

lemma smul (hf : p.Good q) (c : ℝ) : p.Good (c • q) := by
  rcases lt_trichotomy 0 c with h|rfl|h
  · exact hf.pos h
  · rw [zero_smul]; exact const _ _
  simpa using (hf.pos (neg_pos.mpr h)).neg

lemma affine (h : ∀ i, p.Good (fun x => x i)) (q : Score ι) : p.Good q := by
  classical
  let t (i : ι) := q.linear (Pi.single i 1) • (fun x : ι → ℝ => x i)
  have l (s : Finset ι) : p.Good (∑ i ∈ s, t i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact const _ _
    | insert i s e ih => rw [Finset.sum_insert e]; exact ((h i).smul _).add ih
  convert (l Finset.univ).add (const p (q 0)) using 1
  ext x
  have s : ∑ i, x i • (Pi.single i 1 : ι → ℝ) = x := by ext; simp [Pi.single_apply]
  calc
    q x = q.linear x + q 0 := by simpa using q.map_vadd 0 x
    _ = _ := by
      conv_lhs => rw [← s,map_sum]
      simp [t,mul_comm]

lemma halves (h : p.Good q) :
    ∃ U V, IsSensor v U ∧ IsSensor v V ∧ IsCompl U V ∧
      (∀ x, 0 < q x → ∀ᶠ J in around x, p.cell J ≤ U) ∧
      (∀ x, q x < 0 → ∀ᶠ J in around x, p.cell J ≤ V) := by
  obtain ⟨f,g,h,k,d⟩ := h
  have w : p.Warm 0 (f+g) := by simpa using h.add k
  have e : f+g = 0 := by
    refine (P2.Score.eq_of_le_of_trace (.const _) w.integ w.nonneg ?_).symm
    · simpa [P2.Score.trace_add h.integ k.integ]

  refine ⟨f.strict 0,g.level (-0),?_,(k.reads.level _).isSensor,
    (P2.Score.add_eq_zero_iff ..).mp e _,?_,fun x lt => k.high x _ (neg_lt_neg lt)⟩
  · obtain ⟨_,rfl⟩ := h.reads
    exact .strict _ _ _
  · intro x lt
    obtain ⟨_,a,b⟩ := exists_between lt
    exact (h.high x _ b).mono fun _ t => t.trans (f.level_le_strict a)

end Good
end Loom

open _root_.CategoryTheory CategoryTheory
section Depth
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {W : Wire C} (h : W.Standard)
variable {p : Pole} (s : Plane p)
include h

lemma low_sum :
    W.depth p s.pos + (W.depth p s.neg).shift (-1) ≤ 0 := by
  rw [P2.Score.add_le_iff']
  intro a b
  rw [P2.Score.level_zero]
  split
  · exact le_top
  rename_i n
  rw [P2.Score.level_shift,(h.below _).depth_level s.pos_gt,
    (h.below _).depth_level s.neg_gt,Sheet.meet]
  refine (size_eq_zero.mp ?_).le
  rw [Sheet.size_cut,h,posPart_eq_zero]
  let d := (b - -1)⁺
  have k : (p - a⁺ • s.pos) ⊓ (p - d • s.neg) ≤ s.slice a⁺ (1-d) := by
    rw [Plane.slice, sub_sub_cancel]
    intro x
    rcases Pole.apart_def.mp s.apart x with e | e <;> simp [e]
  refine (Pole.strictMono_width.monotone k).trans ?_
  rw [s.slice_width]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ s.wide.le
  unfold d; linarith [le_posPart a,le_posPart (b - -1)]

lemma pos_lit {a b} (l : 0 ≤ a) (r : b ≤ 1) :
    W.cut (s.le l r) ≤ (W.depth p s.pos).level a := by
  rw [(h.below _).depth_level s.pos_gt]
  have e : s.slice a b ≤ p - a⁺ • s.pos := by
    simpa [Plane.slice,l] using s.mono (le_refl a) r
  exact Sheet.cut_mono W e _

lemma neg_lit {a b} (l : 0 ≤ a) (r : b ≤ 1) :
    W.cut (s.le l r) ≤ ((W.depth p s.neg).shift (-1)).level (-b) := by
  rw [P2.Score.level_shift,show -b - -1 = 1-b by ring]
  exact (W.cut_congr _ _ (s.reverse a b)).le.trans
    (pos_lit h s.rev (by linarith) (by linarith))

omit [Length.Complete C] in
lemma wire_cut {x y z : Pole} (a : x ≤ p) (b : y ≤ p) (c : z ≤ p)
    (e : Box.UnarySplit x y z) :
    W.cut a = W.cut b ⊔ W.cut c := by
  refine (eq_of_le_of_size_le (sup_le (W.cut_mono e.left _) (W.cut_mono e.right _)) ?_).symm
  have f : (y ⊓ z).width = 0 := e.zero
  have s := size_inf_add_size_sup (W.cut b) (W.cut c)
  rw [Sheet.meet,Sheet.size_cut,h,f,posPart_zero,zero_add] at s
  rw [s]
  simp only [Sheet.size_cut,h _]
  have t := congrArg Pole.width (inf_add_sup y z)
  rw [Pole.width_add,Pole.width_add,f,zero_add,e.sup_eq] at t
  rw [t]
  exact max_le (add_le_add (le_posPart _) (le_posPart _)) (add_nonneg (posPart_nonneg _) (posPart_nonneg _))

end Depth

section Link

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [TensorExact C]
  [SymmetricCategory C] [Length C] [Length.Multiplicative C] [Length.Complete C]
  {W : Wire C} {j : ∀ p, JetIndex → P2.Score (Subobject (W.obj p))}
  {R : Realization} {D : R.Rect} (b : Board D ι) (L : R.Link W j)

omit [TensorExact C] [Length C] [Length.Multiplicative C] [Length.Complete C] in
lemma tensor_join [TensorRightExact C] {X : ι → C} (i : ι)
    (r l t : ∀ i, Subobject (X i)) (h : r i = l i ⊔ t i)
    (a : ∀ k ≠ i, l k = r k) (c : ∀ k ≠ i, t k = r k) :
    Subobject.tensorAll r = Subobject.tensorAll l ⊔ Subobject.tensorAll t := by
  classical
  have e := Subobject.tensorAll_update_sup r i (l i) (t i)
  rw [←h,Function.update_eq_self,
    show Function.update r i (l i) = l by
      funext k
      by_cases d : k=i
      · subst k; simp
      · simp [d,a],
    show Function.update r i (t i) = t by
      funext k
      by_cases d : k=i
      · subst k; simp
      · simp [d,c]] at e
  exact e

def wove : Loom ι (W.onRect j b.top) where
  cell J := Subobject.tensorAll fun i => W.cut (b.le J.property i)
  full := by
    have e i : W.cut (b.le le_rfl i) = ⊤ :=
      (W.cut_congr _ _ (congrFun b.cell_unit i)).trans (W.cut_refl _)
    simp [e]
  cut hj c := tensor_join _ _ _ _
    (wire_cut L.standard _ _ _ (b.cut c))
    (fun _ n => W.cut_congr _ _ (b.left c n))
    (fun _ n => W.cut_congr _ _ (b.right c n))

lemma good (i : ι) : (wove b L).Good (fun x => x i) := by
  let X k := W.obj (b.top k)
  let v k := W.readout (b.top k) (j _)
  let s := b.s i
  let f := W.depth (b.top i) s.pos
  let g := (W.depth (b.top i) s.neg).shift (-1)
  let F := f.cylinder X i
  let G := g.cylinder X i
  have rf : Readable (v i) f := (L.standard.below _).readable_depth ..
  have rg : Readable (v i) g := ((L.standard.below _).readable_depth _ _).shift _
  have rf' := rf.cylinder X v i
  have rg' := rg.cylinder X v i
  have bd := L.restricts.onRect_bounded (R:=b.top)
  have hf : F.L1 := (rf'.bounded bd).l1
  have hg : G.L1 := (rg'.bounded bd).l1
  have l (J : Bin ι) : 0 ≤ J.val.lower i := BoxIntegral.Box.antitone_lower J.property i
  have r (J : Bin ι) : J.val.upper i ≤ 1 := BoxIntegral.Box.monotone_upper J.property i
  refine ⟨F,G,⟨rf',hf,?_⟩,⟨rg',hg,?_⟩,?_⟩
  · intro x a lt
    filter_upwards [anytime x ((continuous_apply i).continuousAt.eventually (lt_mem_nhds lt))]
      with J e
    have h : a < J.val.lower i := e J.val.lower_mem_Icc
    refine Subobject.tensorAll_le_cylinder _ i ((pos_lit L.standard s (l J) (r J)).trans ?_)
    exact f.antitone h.le
  · intro x a lt
    have h : x i < -a := lt_neg.mp lt
    filter_upwards [anytime x ((continuous_apply i).continuousAt.eventually (gt_mem_nhds h))]
      with J e
    have h' : J.val.upper i < -a := e J.val.upper_mem_Icc
    refine Subobject.tensorAll_le_cylinder _ i ((neg_lit L.standard s (l J) (r J)).trans ?_)
    exact g.antitone (lt_neg.mp h').le
  · have u : F+G ≤ 0 := by
      simpa [P2.Score.cylinder_add] using P2.Score.cylinder_mono X i (low_sum L.standard s)
    simpa [P2.Score.trace_add hf hg] using P2.Score.trace_mono (hf.add hg) (.const _) u

end Link

variable {R : Realization} {D : R.Rect}

/-- Complementary fields tracking a half-space cut. -/
public structure Sides (b : Board D ι) (q : Score ι) (S T : R.B.Privacy) : Prop where
  inf : S ⊓ T = R.q
  left : S ≤ R.rect D
  right : T ≤ R.rect D
  widths : ∃ a c, S.Width R.q a ∧ T.Width R.q c ∧ (R.rect D).Width R.q (a+c)
  pos (x) : 0 < q x → ∀ᶠ J in around x, R.rect (b.rect J.val) ≤ S
  neg (x) : q x < 0 → ∀ᶠ J in around x, R.rect (b.rect J.val) ≤ T

lemma linked_sides
    {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [TensorExact C]
    [SymmetricCategory C] [Length C] [Length.Multiplicative C] [Length.Complete C]
    {W : Wire C} {j : ∀ p, JetIndex → P2.Score (Subobject (W.obj p))}
    (L : R.Link W j) (b : Board D ι) (q : Score ι) :
    ∃ S T, Sides b q S T := by
  obtain ⟨U,V,h,k,e,P,N⟩ := (Loom.Good.affine (good b L) q).halves
  let F := L.field b.k b.top
  have top : F ⊤ = R.rect D := (L.top _ _).trans (congrArg _ b.restore)
  have box (J : Bin ι) : F ((wove b L).cell J) = R.rect (b.rect J.val) :=
    L.tensorAll_cut b.k b.top (b.le J.property)

  refine ⟨F U,F V,?_, (L.mono _ _ le_top).trans top.le,(L.mono _ _ le_top).trans top.le,
    ⟨_,_,L.width _ h,L.width _ k,?_⟩,?_,?_⟩
  · unfold F; rw [← L.inf _ h k,e.inf_eq_bot,L.bot]
  · rw [← top, ← add_div, ← size_inf_add_size_sup,
      e.inf_eq_bot,e.sup_eq_top,size_bot,zero_add]
    exact L.width _ (.top _)
  · exact fun x hx => (P x hx).mono fun J h => (box J).ge.trans (L.mono _ _ h)
  · exact fun x hx => (N x hx).mono fun J h => (box J).ge.trans (L.mono _ _ h)

public lemma sides [R.World] (b : Board D ι) (q : Score ι) :
    ∃ S T, Sides b q S T := by
  obtain ⟨_,_,_,⟨L⟩⟩ := R.linked
  exact linked_sides L b q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube
