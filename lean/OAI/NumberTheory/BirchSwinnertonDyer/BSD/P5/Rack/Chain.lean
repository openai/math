module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Ticket.Ticket
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Removal support

If the elementary removal window is supported on [lo,hi],
removal uses only the attachment-relative differences in
[lo−ε,hi+ε]. This follows by shrinking freely on the removed
window, after first clipping the attachment window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Rack

open P3.Stars P4 P4.Slice CategoryTheory

variable {r : Rack} {M : Type} {W : M → Window}
variable {a b : Test r} {t : Ticket M}

lemma Test.time_bounded (a : Test r) {i} (hi : i ∈ a.face) :
    ∃ L R : ℝ, ∀ z ∈ a.times, r.time i z ∈ Set.Icc L R := by
  by_cases e : i = r.center
  · subst i; exact ⟨0,0,by simp [time]⟩
  have leaf := Test.leaf_iff.mpr ⟨hi,e⟩
  obtain ⟨l,h,_,hh⟩ := Test.short leaf
  refine ⟨l,h,fun z hz => hh () _ ?_⟩
  rw [time, ← a.root]; exact hz i leaf

lemma Test.time_pos (a : Test r) {z} (hz : z ∈ a.times) {i} (hi : a.Leaf i) :
    0 < a.wind i (r.time i z) := by rw [time,← a.root]; exact hz i hi

variable {C : Type*} [Category* C] [Preadditive C]


section
variable {X : Slice r.domain C} {A : C}

/-- Detect on intervals of a single time variable. -/
lemma time_ext (l : X.Laws) {i} (hi : i ∈ a.face) {d} (hd : 0 < d)
    {f g : A ⟶ X.obj a}
    (loc : ∀ x, f ≫ X.cut a (r.time i ⁻¹' Set.Icc x (x+d)) =
      g ≫ X.cut a (r.time i ⁻¹' Set.Icc x (x+d))) :
    f = g := by
  obtain ⟨L,R,bound⟩ := a.time_bounded hi
  let P := l.proj a
  let Q := fun x => r.time i ⁻¹' Set.Ico L x
  have hs x : IsSector a.face (Q x) := .Ico hi a.root_mem ..
  have base (n : ℕ) : f ≫ P.cut (Q (L+n*d)) = g ≫ P.cut (Q (L+n*d)) := by
    induction n with
    | zero =>
      have e : Q (L+(0:ℕ)*d) = ∅ := by simp [Q]
      rw [e,P.empty,Limits.comp_zero,Limits.comp_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      let x := L+n*d
      let U := r.time i ⁻¹' Set.Ico x (x+d)
      have hu : IsSector a.face U := .Ico hi a.root_mem ..
      have un : Q (x+d) = Q x ∪ U := by
        have hx : L ≤ x := le_add_of_nonneg_right (by positivity)
        rw [show Q x ∪ U = r.time i ⁻¹' (Set.Ico L x ∪ Set.Ico x (x+d)) from rfl,
          Set.Ico_union_Ico_eq_Ico hx (by linarith)]

      have hv : IsSector a.face (r.time i ⁻¹' Set.Icc x (x+d)) := .Icc hi a.root_mem ..
      rw [un, P.union (hs _) hu (Set.disjoint_left.mpr fun _ h k => h.2.not_ge k.1),
        Preadditive.comp_add, Preadditive.comp_add, ih,
        ← P.comp_of_superset hu hv (Set.preimage_mono Set.Ico_subset_Icc_self),
        ← Category.assoc, ← Category.assoc]
      exact congrArg (fun h => _ + (h ≫ P.cut U)) (loc x)
  obtain ⟨n,hn⟩ := exists_nat_gt ((R-L)/d)
  have e : P.cut (Q (L+n*d)) = 𝟙 _ :=
    l.cut_eq_id (hs _) fun z hz => ⟨(bound _ hz).1,
      lt_of_le_of_lt (bound _ hz).2 (by linarith [(div_lt_iff₀ hd).mp hn])⟩
  simpa only [e,Category.comp_id] using base n
end


/-- A footprint bound, including center possibility. -/
structure Span (a : Test r) (i : ℝ) (L R : ℝ) : Prop where
  center : i = r.center → 0 ∈ Set.Icc L R
  leaf : a.Leaf i → ∀ x, 0 < a.wind i x → x ∈ Set.Icc L R

lemma Span.mono {i L R} (h : Span a i L R) (g : a.Restrict b) (hi : i ∈ a.face) :
    Span b i L R :=
  ⟨h.center, fun k x hx =>
    have k' : a.Leaf i := Test.leaf_iff.mpr ⟨hi,(Test.leaf_iff.mp k).2⟩
    h.leaf k' x (hx.trans_le (g.wind k' _))⟩

lemma Span.mem {i L R} (h : Span a i L R) (hi : i ∈ a.face)
    {z} (hz : z ∈ a.times) : r.time i z ∈ Set.Icc L R := by
  by_cases e : i = r.center
  · rw [time,e,sub_self]; exact h.center e
  have leaf := Test.leaf_iff.mpr ⟨hi,e⟩
  exact h.leaf leaf _ (a.time_pos hz leaf)

lemma gate_span (a : Test r) {i x y d} (hd : 0 < d)
    (h : i = r.center → 0 ∈ Set.Icc (x-d) (y+d)) :
    Span ((Gate.intervalCut x y d hd).test a i) i (x-d) (y+d) where
  center := h
  leaf _ z hz := by
    rw [Gate.test_wind] at hz
    have p : 0 < Window.plateau x y d z :=
      pos_of_mul_pos_right hz ((a.wind i).nonneg _)
    exact Set.Ioo_subset_Icc_self ((Window.plateau_pos hd).mp p)


namespace Ticket
variable {X : Pond r.domain W C} (l : X.Laws) {lo hi : ℝ}

private lemma add_mem {l r x m n y : ℝ} (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc m n) :
    x+y ∈ Set.Icc (l+m) (r+n) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private lemma narrowJob (h : t.Ok W b) {L R} (s : Span b t.i L R)
    (bounds : ∀ x, 0 < W t.m x → x ∈ Set.Icc lo hi)
    {G : Gate}
    (region : Set.Icc (L+lo) (R+hi) ⊆ G.interval) :
    t.Ok W (G.test b t.j) where
  leaf := (G.test_shrink b t.j).leaf h.leaf
  attach := h.attach
  ne := h.ne
  center e x := by
    by_cases hx : 0 < W t.m x
    · rw [Gate.test_wind]
      have eq : G.factor x = 1 :=
        G.one x (region (by
          simpa using add_mem (s.center e) (bounds _ hx)))
      exact le_trans (h.center e x) (by simp [Gate.wind,eq])
    · exact (not_lt.mp hx).trans (Window.nonneg _ _)
  cover e x y hx hy := by
    rw [Gate.test_ne _ _ h.ne] at hx
    have mem := s.leaf (Test.leaf_iff.mpr ⟨h.attach,e⟩) x
      (hx.trans_le (t.gate.wind_le _ _))
    have eq : G.factor (x+y) = 1 :=
      G.one _ (region (add_mem mem (bounds _ hy)))
    rw [Gate.test_ne _ _ h.ne, Gate.test_wind]
    exact (h.cover e _ _ hx hy).trans (by simp [Gate.wind,eq])


include l

private lemma narrow_support (h : t.Ok W b) (g : a.Graft b t.j)
    (bounds : ∀ x, 0 < W t.m x → x ∈ Set.Icc lo hi)
    {L R} (s : Span b t.i L R)
    {ε : ℝ} (room : R - L < ε) :
    X.cut b {z | z t.j - z t.i ∈ Set.Icc (lo-ε) (hi+ε)} ≫ run X h g = run X h g := by
  have hd : 0 < ε-(R-L) := by linarith
  let G := Gate.intervalCut (L+lo) (R+hi) _ hd
  let d := G.test b t.j
  have k : t.Ok W d := narrowJob h s bounds Set.Subset.rfl
  have g' : a.Graft d t.j :=
    { fresh := g.fresh
      face := g.face
      center := a.root.symm
      wind := fun _ hv => (G.test_ne _ (ne_of_mem_of_not_mem hv.1 g.fresh)).trans (g.wind hv) }
  let f := (G.test_shrink b t.j).toRestrict
  have hj := gate_span b (i := t.j) (x := L+lo) (y := R+hi) hd
    (fun e => ((Test.leaf_iff.mp h.leaf).2 e).elim)

  rw [show run X h g = X.arr f.le ≫ run X k g' by
        rw [← run_arr l h k g g' f,l.arr_refl,Category.comp_id],
    l.toLaws.cut_arr_assoc f.le (.Icc h.leaf.1 h.attach ..),
    l.toLaws.cut_eq_id (.Icc k.leaf.1 k.attach ..) (by
      intro z hz
      obtain ⟨j₁,j₂⟩ := hj.mem k.leaf.1 hz
      obtain ⟨i₁,i₂⟩ := (s.mono f h.attach).mem k.attach hz
      unfold time at j₁ j₂ i₁ i₂
      constructor <;> linarith), Category.id_comp]

/-- A removal only uses inputs within its relative-time window
(with arbitrarily small margin). -/
@[reassoc]
lemma support (h : t.Ok W b) (g : a.Graft b t.j)
    (bounds : ∀ x, 0 < W t.m x → x ∈ Set.Icc lo hi)
    {ε : ℝ} (pos : 0 < ε) :
    X.cut b {z | z t.j - z t.i ∈ Set.Icc (lo-ε) (hi+ε)} ≫ run X h g = run X h g := by
  have hd : 0 < ε/4 := by positivity
  by_cases e : t.i = r.center
  · exact narrow_support l h g bounds
      (show Span b t.i 0 0 from
        ⟨fun _ => ⟨le_rfl,le_rfl⟩,fun w => ((Test.leaf_iff.mp w).2 e).elim⟩)
      (by linarith)
  apply time_ext l.toLaws (h.mem g) hd
  intro x
  let G := Gate.intervalCut x (x+ε/4) _ hd
  apply l.toLaws.cut_eq_of_arr (G.test_clip a (h.mem g))

  let f := (G.test_shrink b t.i).toRestrict
  have k := h.restrict f (G.test_ne b h.ne.symm)
  rw [Category.assoc, run_arr_assoc l h k g (G.test_graft g _) f,
    l.toLaws.cut_arr_assoc _ (.Icc h.leaf.1 h.attach ..),
    ← Category.assoc (X.cut (G.test b t.i) _),
    narrow_support l k _ bounds (gate_span b hd (by intro; contradiction)) (by linarith)]

@[reassoc]
lemma support_reset (h : t.Ok W b)
    (bounds : ∀ x, 0 < W t.m x → x ∈ Set.Icc lo hi)
    {ε : ℝ} (pos : 0 < ε) :
    X.cut b {z | z t.j - z t.i ∈ Set.Icc (lo-ε) (hi+ε)} ≫ reset X h = reset X h := by
  rw [reset,support_assoc l h _ bounds pos]


/-- Composite reset still sees the long lower (and upper) offset. -/
@[reassoc]
lemma support_pair {u : Ticket M}
    (h : t.Ok W b) (k : u.Ok W b) (eq : t.i = u.j)
    (ret : t.j ≠ u.i)
    {lo' hi' L H : ℝ}
    (b₁ : ∀ x, 0 < W t.m x → x ∈ Set.Icc lo hi)
    (b₂ : ∀ x, 0 < W u.m x → x ∈ Set.Icc lo' hi')
    (lbound : L < lo + lo')
    (ubound : hi + hi' < H) :
    X.cut b {z | z t.j - z u.i ∈ Set.Icc L H} ≫ reset X h ≫ reset X k =
      reset X h ≫ reset X k := by
  let ε := min ((lo + lo' - L)/2) ((H - (hi+hi'))/2)
  have pos : 0 < ε := lt_min (by linarith) (by linarith)
  let s := {z : ℝ → ℝ | z t.j - z t.i ∈ Set.Icc (lo-ε) (hi+ε)}
  let s' := {z : ℝ → ℝ | z u.j - z u.i ∈ Set.Icc (lo'-ε) (hi'+ε)}
  have write : X.cut b (s ∩ s') ≫ reset X h ≫ reset X k =
      reset X h ≫ reset X k := by
    have ne : u.j ≠ t.j := eq ▸ h.ne
    rw [l.cut_inter (.Icc h.leaf.1 h.attach ..) (.Icc k.leaf.1 k.attach ..),
      Category.assoc, ← reset_cut_assoc l h (.Icc
        (Finset.mem_erase.mpr ⟨ne,k.leaf.1⟩)
        (Finset.mem_erase.mpr ⟨ret.symm,k.attach⟩) ..),
      support_reset_assoc l h b₁ pos, support_reset l k b₂ pos]

  rw [← write]
  exact (l.toLaws.proj b).comp_of_superset_assoc
    ((IsSector.Icc h.leaf.1 h.attach ..).inter (.Icc k.leaf.1 k.attach ..))
    (.Icc h.leaf.1 k.attach ..)
    (by
      rintro z ⟨⟨x,y⟩,w,v⟩
      rw [eq] at x y
      have e₁ : ε ≤ (lo+lo'-L)/2 := min_le_left _ _
      have e₂ : ε ≤ (H-(hi+hi'))/2 := min_le_right _ _
      constructor <;> linarith)
    _

end Ticket
end BSD.P5.Rack


/-!
# Two-stage removal with one auxiliary

Insert y, remove j via y, remove y via i. Attaching at i
may use a gate.
-/

namespace BSD.P5.Rack
open P3.Stars P4 P4.Slice CategoryTheory

structure Chain (r : Rack) (M : Type) where
  j : ℝ
  y : ℝ
  i : ℝ
  inner : M
  outer : M
  gate : Gate
  w : Window
  axis : y ∈ r.axes
  short : ShortWind r.span (fun _ : Unit => w)

namespace Chain
variable {r : Rack} {M : Type}

abbrev u (p : Chain r M) : Ticket M := ⟨p.y,p.inner,p.i,p.gate⟩
abbrev t (p : Chain r M) : Ticket M := ⟨p.j,p.outer,p.y,.all⟩

abbrev add (p : Chain r M) (b : Test r) := b.add p.y p.w p.axis p.short
abbrev region (p : Chain r M) := p.u.region r

structure Ok (p : Chain r M) (W : M → Window) (b : Test r) : Prop where
  fresh : p.y ∉ b.face
  attach : p.i ∈ b.face
  ne : p.i ≠ p.j
  tok : p.t.Ok W (p.add b)
  uok : p.u.Ok W (p.add b)

variable {W : M → Window} {a b c d : Test r} {p q : Chain r M}

lemma Ok.extend (h : p.Ok W b) : b.Graft (p.add b) p.y :=
  b.graft_add h.fresh ..


lemma Ok.leaf (h : p.Ok W b) : b.Leaf p.j :=
  ((Test.graft_leaf_iff h.extend).mp h.tok.leaf).resolve_left (Ne.symm h.tok.ne)

lemma Ok.extendBase (h : p.Ok W b) {j} (g : a.Graft b j) :
    a.Graft (p.add a) p.y :=
  a.graft_add (fun e => h.fresh (g.restrict.sub e)) ..

lemma lift_graft (f : a.Graft (p.add a) p.y) (f' : b.Graft (p.add b) p.y)
    {j} (g : a.Graft b j) :
    (p.add a).Graft (p.add b) j where
  fresh e := ne_of_mem_of_not_mem (Test.graft_leaf g).1 f'.fresh
    ((Finset.mem_insert.mp e).resolve_right g.fresh)
  face := by rw [f'.face,g.face,f.face]; exact Finset.insert_comm ..
  center := rfl
  wind k hk := by
    rcases (Test.graft_leaf_iff f).mp hk with e|hk
    · subst k; rw [add, add, Test.wind_add, Test.wind_add]
    · rw [f'.wind (g.restrict.leaf hk), f.wind hk, g.wind hk]

lemma Ok.lift (h : p.Ok W b) {j} (g : a.Graft b j) :
    (p.add a).Graft (p.add b) j :=
  lift_graft (h.extendBase g) h.extend g

lemma Ok.lift_restrict (h : p.Ok W b) (h' : p.Ok W d) (f : b.Restrict d) :
    (p.add b).Restrict (p.add d) :=
  Test.restrict_lift h.extend h'.extend f (by
    rw [add,add,Test.wind_add,Test.wind_add])

lemma Ok.uBase (h : p.Ok W b) (g : a.Graft b p.j) :
    p.u.Ok W (p.add a) :=
  h.uok.drop (h.lift g) h.tok.ne h.ne

lemma Ok.mem (h : p.Ok W b) (g : a.Graft b p.j) : p.i ∈ a.face :=
  (Finset.mem_insert.mp (g.face ▸ h.attach)).resolve_left h.ne


lemma Ok.sprout (h : p.Ok W b) (f : b.Sprout d)
    (fresh : p.y ∉ d.face) : p.Ok W d := by
  let g := d.graft_add fresh p.w p.axis p.short
  have k : (p.add b).Sprout (p.add d) := {
    sub := Finset.insert_subset_insert _ f.sub
    wind := fun i hi => by
      rcases (Test.graft_leaf_iff h.extend).mp hi with e|hi
      · subst i
        rw [add,add,Test.wind_add,Test.wind_add]
      · exact (g.wind (f.leaf hi)).trans ((f.wind hi).trans (h.extend.wind hi).symm)
  }
  exact ⟨fresh,f.sub h.attach,h.ne,h.tok.sprout k,h.uok.sprout k⟩

lemma Ok.more (h : p.Ok W b) {k} (f : b.Graft d k)
    (hne : p.y ≠ k) : p.Ok W d :=
  h.sprout (Test.sprout_of_graft f)
    (fun e => h.fresh ((Finset.mem_insert.mp (f.face ▸ e)).resolve_left hne))

variable {C : Type*} [Category* C]

def run (X : Pond r.domain W C) (h : p.Ok W b) (g : a.Graft b p.j) :
    X.obj b ⟶ X.obj a :=
  X.arr h.extend.le ≫
    Ticket.run X h.tok (h.lift g) ≫
    Ticket.run X (h.uBase g) (h.extendBase g)

variable [Preadditive C] {X : Pond r.domain W C} (l : X.Laws)
include l


@[reassoc]
lemma run_region (h : p.Ok W b) (g : a.Graft b p.j) :
    run X h g ≫ X.cut a p.region = run X h g := by
  rw [run,Category.assoc,Category.assoc,Ticket.run_region l]

@[reassoc]
lemma run_cut (h : p.Ok W b) (g : a.Graft b p.j)
    {s} (hs : IsSector a.face s) :
    run X h g ≫ X.cut a s = X.cut b s ≫ run X h g := by
  rw [run,Category.assoc,Category.assoc, Ticket.run_cut l _ _ hs,
    Ticket.run_cut_assoc l _ _ (hs.mono (h.extendBase g).restrict.sub),
    l.arr_cut_assoc _ (hs.mono g.restrict.sub)]

@[reassoc]
lemma section_run (h : p.Ok W b) (g : a.Graft b p.j) :
    X.arr g.le ≫ run X h g = X.cut a p.region := by
  rw [run,l.toLaws.arr_arr_assoc, l.arr_trans (h.extendBase g).le (h.lift g).le,
    Category.assoc, Ticket.section_run_assoc l,
    show p.t.region r = Set.univ from rfl, l.cut_univ, Category.id_comp,
    Ticket.section_run l]

@[reassoc]
lemma run_arr (h : p.Ok W b) (k : p.Ok W d)
    (g : a.Graft b p.j) (g' : c.Graft d p.j)
    (f : b.Restrict d) :
    run X h g ≫ X.arr (Test.restrict_base g g' f).le = X.arr f.le ≫ run X k g' := by
  have z := h.lift_restrict k f
  rw [run,run,Category.assoc,Category.assoc,
    Ticket.run_arr l _ (k.uBase g') _ (k.extendBase g') (Test.restrict_base (h.lift g) (k.lift g') z),
    Ticket.run_arr_assoc l _ k.tok _ (k.lift g') z,
    l.toLaws.arr_arr_assoc,l.toLaws.arr_arr_assoc]


@[reassoc]
lemma run_ticket {s : Ticket M}
    (h : p.Ok W b) (h' : p.Ok W d)
    (k : s.Ok W c) (k' : s.Ok W d)
    (g : a.Graft b p.j) (g' : c.Graft d p.j)
    (f : a.Graft c s.j) (f' : b.Graft d s.j) :
    run X h' g' ≫ Ticket.run X k f =
      Ticket.run X k' f' ≫ run X h g := by
  have j := k'.sprout (Test.sprout_of_graft h'.extend)
  have i := k.sprout (Test.sprout_of_graft (h'.extendBase g'))
  have nice := lift_graft (h.extendBase g) (h'.extendBase g') f
  rw [run,run,Category.assoc, Category.assoc,
    Ticket.run_run l (h.uBase g) (h'.uBase g') k i
      (h.extendBase g) (h'.extendBase g') f nice,
    Ticket.run_run_assoc l h.tok h'.tok i j (h.lift g) (h'.lift g') nice (h'.lift f'),
    Ticket.run_arr_assoc l k' j f' (h'.lift f') h'.extend.restrict]


@[reassoc]
lemma run_run (h : p.Ok W b) (h' : p.Ok W d)
    (k : q.Ok W c) (k' : q.Ok W d) (fresh : p.y ≠ q.y)
    (g : a.Graft b p.j) (g' : c.Graft d p.j)
    (f : a.Graft c q.j) (f' : b.Graft d q.j) :
    run X h' g' ≫ run X k f =
      run X k' f' ≫ run X h g := by
  have j := h'.more k'.extend fresh
  have i := h.more (k'.extendBase f') fresh
  have nice := lift_graft (k.extendBase f) (k'.extendBase f') g
  conv_lhs => arg 2; rw [run]
  conv_rhs => arg 1; rw [run]
  rw [run_arr_assoc l h' j g' (k'.lift g') k'.extend.restrict,
    run_ticket_assoc l i j k.tok k'.tok nice (k'.lift g') (k.lift f) (k'.lift f'),
    run_ticket l h i (k.uBase f) (k'.uBase f') g nice (k.extendBase f) (k'.extendBase f'),
    Category.assoc,Category.assoc]


/-- Express the composite via two resets on the auxiliary-enlarged
star. -/
@[reassoc]
lemma via_add (h : p.Ok W b) (g : a.Graft b p.j) :
    X.arr h.extend.le ≫ Ticket.reset X h.tok ≫ Ticket.reset X h.uok =
      run X h g ≫ X.arr g.le ≫ X.arr h.extend.le := by
  rw [Ticket.reset_eq l h.tok (h.lift g),
    Category.assoc, ← Ticket.reset_arr l (h.uBase g) h.uok (h.lift g).restrict,
    Ticket.reset_eq l _ (h.extendBase g),
    run]
  simp only [Category.assoc,l.toLaws.arr_arr]

@[reassoc]
lemma via_sprout (h : p.Ok W b) (g : a.Graft b p.j) (f : (p.add b).Sprout d) :
    X.arr ((h.extend.le).trans f.le) ≫
      Ticket.reset X (h.tok.sprout f) ≫ Ticket.reset X (h.uok.sprout f) =
    run X h g ≫ X.arr g.le ≫ X.arr ((h.extend.le).trans f.le) := by
  rw [l.arr_trans h.extend.le f.le, Category.assoc,
    ← Ticket.reset_arr_assoc l h.tok _ f.restrict,
    ← Ticket.reset_arr l h.uok _ f.restrict, via_add_assoc l]


@[reassoc]
lemma support (h : p.Ok W b) (g : a.Graft b p.j)
    {lo hi lo' hi' L H : ℝ}
    (b₁ : ∀ x, 0 < W p.outer x → x ∈ Set.Icc lo hi)
    (b₂ : ∀ x, 0 < W p.inner x → x ∈ Set.Icc lo' hi')
    (lbound : L < lo + lo')
    (ubound : hi + hi' < H) :
    X.cut b {z | z p.j - z p.i ∈ Set.Icc L H} ≫ run X h g =
      run X h g := by
  let U := Ticket.run X h.tok (h.lift g) ≫ Ticket.run X (h.uBase g) (h.extendBase g)
  have eq :
      X.arr h.extend.le ≫ Ticket.reset X h.tok ≫ Ticket.reset X h.uok ≫ U =
      run X h g := by
    rw [via_add_assoc l h g, show X.arr h.extend.le ≫ U = run X h g from rfl,
      section_run l, run_region l]
  rw [← eq, l.toLaws.cut_arr_assoc _ (.Icc h.leaf.1 h.attach ..),
    Ticket.support_pair_assoc l h.tok h.uok rfl h.ne.symm b₁ b₂ lbound ubound]

end Chain
end BSD.P5.Rack

end OAI.NumberTheory.BirchSwinnertonDyer
