module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Clamp.Closed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.P8.Clamp
open P3 Paired Vol Depth Lv StepDown

variable {P : Probe} [P.Saturated] {r : ℝ} {I : Type*} [AddCommGroup I] [One I]
  {Q : Pair (LCat (Ban ℂ P) r) I} {b : Q ⟶ Q} {ρ : Power} {s t : I → Speed}
  {X : LCat (Ban ℂ P) r}

def Still (f : X ⟶ X) : Prop :=
  ∀ j i, f.mat j i = Formal.const (f.mat j i 0)

lemma Still.static {f : X ⟶ X} (h : Still f) {p q} {g}
    (hg : Operates f p q g) : Static g := by
  unfold Static
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    rw [Formal.const_apply_succ]
    refine (hg.emits.coeff (i+1)).unique_of_eq Emits.zero ?_
    ext j k : 1
    change f.mat j k (i+1) = 0
    rw [h j k, Formal.const_apply_succ]

lemma fixed_unique {f : X ⟶ X} (h : Still f) {p} {q q' : Speed} {g g'}
    (hg : Operates f p (geo ρ q) g) (hg' : Operates f p (geo ρ q') g') :
    fixed g = fixed g' := by
  let a := Room.rise X ρ (le_max_left q q')
  let b := Room.rise X ρ (le_max_right q q')
  have e := (hg.post a).unique (hg'.post b)
  apply le_antisymm <;> apply Static.le
  · rw [← cancel_mono b.jump, assoc, ← e, ← assoc,
      (h.static hg).killed rfl, zero_comp, zero_comp]
  · rw [← cancel_mono a.jump, assoc, e, ← assoc,
      (h.static hg').killed rfl, zero_comp, zero_comp]

/-- Hypotheses besides schedule. -/
structure Stamp (b : Q ⟶ Q) (ρ : Power) (s : I → Speed) : Prop where
  idem : b ≫ b = b
  still (n) : Still (𝟙 _ - b.f n)
  bound (n) : ∃ l, LBound r l (b.f n).mat ∧ 0 ≤ l.a ∧
    (ρ.val = 1 → (s n : ℝ) * l.K < 1)

/-- The closed fixed subcomplex. -/
def Correct (b : Q ⟶ Q) (A : Fixed Q ρ s) (W : Window A.pair) : Prop :=
  ∀ n, ∃ t g, Operates (𝟙 _ - b.f n) (geo ρ (s n)) (geo ρ t) g ∧
    W.V n = fixed g

variable {A : Fixed Q ρ s} {W : Window A.pair}

lemma Correct.by_test (h : Correct b A W) (hb : Stamp b ρ s)
    {n t g} (hg : Operates (𝟙 _ - b.f n) (geo ρ (s n)) (geo ρ t) g) :
    W.V n = fixed g := by
  obtain ⟨_,_,k,m⟩ := h n
  exact m.trans (fixed_unique (hb.still n) k hg)

lemma Stamp.slack (hb : Stamp b ρ s) (h : Scheduled Q ρ s)
    (n) {x y : Speed} (hx : x ≤ s n) (hxy : x < y) :
    Slack (b.f n) ρ x y := by
  obtain ⟨l,k,ha,p⟩ := hb.bound n
  refine ⟨h.nonneg n, h.nonneg n, l,k,?_,fun e => ?_⟩
  · apply lt_of_le_of_lt _ (show (x:ℝ) < y from hxy)
    exact mul_le_of_le_one_right x.pos.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ρ.pos.le))
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx l.pos.le) (p e)

lemma Stamp.test (hb : Stamp b ρ s) (h : Scheduled Q ρ s)
    (n) {t} (ht : s n < t) :
    ∃ g, Operates (𝟙 _ - b.f n) (geo ρ (s n)) (geo ρ t) g :=
  ⟨_, (Room.rise _ _ ht.le).operates.sub (hb.slack h n le_rfl ht).operates⟩

/-- Emits a morphism. -/
def Acts (b : Q ⟶ Q) (X : Fixed Q ρ s) (Y : Fixed Q ρ t) (f : X.pair ⟶ Y.pair) : Prop :=
  ∀ n, Operates (b.f n) (geo ρ (s n)) (geo ρ (t n)) (f.f n)

lemma acts (X : Fixed Q ρ s) (Y : Fixed Q ρ t)
    (h : ∀ n, Slack (b.f n) ρ (s n) (t n)) :
    ∃ f, Acts b X Y f :=
  ⟨⟨fun n => (h n).operator, .of_get fun τ n =>
    ((h n).operates.comp (Y.operates τ n)).unique_of_eq
      ((X.operates τ n).comp (h _).operates) (b.comm.get τ n)⟩,
    fun n => (h n).operates⟩

def rise (X : Fixed Q ρ s) (Y : Fixed Q ρ t) (h : ∀ n, s n < t n) : X.pair ⟶ Y.pair :=
  ⟨fun n => (Room.rise _ _ (h n).le).jump, .of_get fun τ n =>
    (X.operates τ n).square (Y.operates τ n) ..⟩

lemma rise_acts (X : Fixed Q ρ s) (Y : Fixed Q ρ t) (h : ∀ n, s n < t n) :
    Acts (𝟙 _) X Y (rise X Y h) :=
  fun n => (Room.rise _ _ (h n).le).operates

lemma delta_op (A : Fixed Q ρ s) (τ n) : Operates (δ Q τ n)
    (geo ρ (s n)) (geo ρ (s (τ.dst n))) (δ A.pair τ n) := by
  unfold δ
  rw [Blocks.sub_get, Blocks.sub_get]
  refine (A.operates τ n).sub ?_
  cases τ
  · exact .zero
  · exact .zero
  · exact .zero
  · exact .id

/-- Nearby systems common to all idempotents. -/
structure Frame (A : Fixed Q ρ s) where
  sched : Scheduled Q ρ s
  lo : I → Speed
  hi : I → Speed
  less (n) : lo n < s n
  more (n) : s n < hi n
  L : Fixed Q ρ lo
  G : Fixed Q ρ hi
  d : Down (rise L A less)

lemma frame (A : Fixed Q ρ s) (h : Scheduled Q ρ s) :
    Nonempty (Frame A) := by
  choose l price fit using fun τ n => (h τ n).bound
  obtain ⟨lo,less,k⟩ := lower fit
  obtain ⟨hi,more,g⟩ := upper fit
  have hL : Scheduled Q ρ lo := fun τ n =>
    ⟨h.nonneg _, h.nonneg _, _, price τ n, weaken (k τ n) (less n).le le_rfl⟩
  have hG : Scheduled Q ρ hi := fun τ n =>
    ⟨h.nonneg _, h.nonneg _, _, price τ n, weaken (g τ n) le_rfl (more _).le⟩
  have soft (τ n) : Slack (δ Q τ n) ρ (s n) (lo (τ.dst n)) :=
    ⟨h.nonneg _, h.nonneg _, _, price τ n,k τ n⟩
  refine ⟨h,lo,hi,less,more,hL.fixed,hG.fixed,fun τ n => (soft τ n).operator,
    fun n => (rise_acts _ _ _ n).id_mono,fun τ n => ?_⟩
  exact ((soft τ n).operates.post (.rise _ _ (less _).le)).unique (delta_op A τ n)

namespace Frame
variable (D : Frame A)

abbrev v := rise A D.G D.more
abbrev i := rise D.L A D.less

lemma tests (hb : Stamp b ρ s) :
    ∃ g, Acts (𝟙 _ - b) A D.G g := by
  obtain ⟨z,k⟩ := acts A D.G fun n => hb.slack D.sched n le_rfl (D.more n)
  exact ⟨D.v - z, fun n => (rise_acts A D.G D.more n).sub (k n)⟩

lemma pattern (hb : Stamp b ρ s) (hw : Correct b A W) :
    ∃ p : Pattern W D.i D.v, Acts b D.L A p.b ∧ Acts b A D.G (D.v - p.test) := by
  obtain ⟨g,k⟩ := D.tests hb
  obtain ⟨f,m⟩ := acts D.L A fun n => hb.slack D.sched n (D.less n).le (D.less n)
  have v : Acts (𝟙 _) A D.G D.v := rise_acts _ _ D.more
  have i : Acts (𝟙 _) D.L A D.i := rise_acts _ _ D.less
  have z : Acts b A D.G (D.v - g) := by
    rw [← sub_sub_cancel (𝟙 _) b]
    exact fun n => (v n).sub (k n)
  refine ⟨⟨fun n => (v n).id_mono, g, fun n => (hb.still n).static (k n),
    fun n => hw.by_test hb (k n), f, ?_, ?_⟩,m,z⟩
  · intro n
    refine ((m n).comp (k n)).unique_of_eq .zero ?_
    have e : b ≫ (𝟙 _ - b) = 0 := by rw [Preadditive.comp_sub, hb.idem, comp_id, sub_self]
    exact congrArg (fun f => f.f n) e
  · intro n
    refine ((m n).comp (v n)).unique_of_eq ((i n).comp (z n)) ?_
    exact (comp_id _).trans (id_comp _).symm

end Frame

/-- Existence and uniqueness. -/
theorem restriction (A : Fixed Q ρ s) (h : Scheduled Q ρ s) (hb : Stamp b ρ s) :
    ∃! W, Correct b A W := by
  obtain ⟨D⟩ := frame A h
  obtain ⟨g,k⟩ := D.tests hb
  obtain ⟨W,m⟩ := window (f := g) fun n => (hb.still n).static (k n)
  exact ⟨W, fun n => ⟨_,_,k n,m n⟩, fun _ e =>
    Window.unique fun n => (Correct.by_test e hb (k n)).trans (m n).symm⟩

variable {N : Type*} [Fintype N]

lemma sum_acts (X : Fixed Q ρ s) (Y : Fixed Q ρ t)
    {b : N → (Q ⟶ Q)} {f : N → (X.pair ⟶ Y.pair)} (h : ∀ n, Acts (b n) X Y (f n)) :
    Acts (∑ n, b n) X Y (∑ n, f n) := by
  classical
  induction (Finset.univ : Finset N) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact fun _ => .zero
  | insert n _ hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact fun k => (h n k).add (ih k)

theorem split_restrictions (h : Scheduled Q ρ s)
    {b : N → (Q ⟶ Q)} {W : N → Window A.pair}
    (hb : ∀ n, Stamp (b n) ρ s)
    (orth : ∀ n m, n ≠ m → b n ≫ b m = 0)
    (sum : ∑ n, b n = 𝟙 _)
    (hw : ∀ n, Correct (b n) A (W n)) :
    Split W := by
  obtain ⟨D⟩ := frame A h
  choose p k z using fun n => D.pattern (hb n) (hw n)
  refine split D.d p ?_ ?_
  · intro n m e i
    refine ((k n i).comp (z m i)).unique_of_eq .zero ?_
    exact congrArg (fun f => f.f i) (orth n m e)
  · have t := sum_acts _ _ k
    rw [sum] at t
    exact Pair.hom_ext fun i => (t i).unique (rise_acts _ _ D.less i)

variable {E : Type*} [Category E] [Abelian E]
  {F : LSeries (Ban ℂ P) r ⥤ E} [F.Additive] {β : Slow}
  {m : ∀ i, Nursery β F (Q.R i)}

def Pooled (b : Q ⟶ Q) (U : Taken Q m) (z : U.pair ⟶ U.pair) : Prop :=
  ∀ n, Pools (m n) (m n) (b.f n) (z.f n)

lemma pooled (b : Q ⟶ Q) (U : Taken Q m) :
    ∃ z, Pooled b U z := by
  let z (n) : U.pair.R n ⟶ U.pair.R n := (m n).map (m n) (b.f n)
  have k (n) : Pools (m n) (m n) (b.f n) (z n) := (m n).pools _ _
  exact ⟨⟨z,.of_get fun τ n => ((k n).comp (U.pools τ n)).unique_of_eq
    ((U.pools τ n).comp (k _)) (b.comm.get τ n)⟩,k⟩

lemma pooled_id (U : Taken Q m) : Pooled (𝟙 _) U (𝟙 _) := fun _ => .id

variable {U : Taken Q m} {z : U.pair ⟶ U.pair}

lemma Pooled.out (hz : Pooled b U z) {X : Fixed Q β s} {Y : Fixed Q β t}
    {g : X.pair ⟶ Y.pair} (hg : Acts b X Y g) :
    Pair.mapHom F g ≫ Y.leg U = X.leg U ≫ z :=
  Pair.hom_ext fun n => ((hz n).square (hg n)).symm

lemma Pooled.into (hz : Pooled b U z) {X : Fixed Q linear s} {Y : Fixed Q linear t}
    {g : X.pair ⟶ Y.pair} (hg : Acts b X Y g) (hq : ∀ i, (Q.R i).toShape.Nonneg) :
    U.send X hq ≫ Pair.mapHom F g = z ≫ U.send Y hq :=
  Pair.hom_ext fun n => (hz n).comm_send (hg n) (hq n) (hq n)

attribute [local instance] lSums

private lemma join {L K A : Pair (LSeries (Ban ℂ P) r) I} (f : L ⟶ K) (g : K ⟶ A) :
    Pair.mapHom F f ≫ Pair.mapHom F g = Pair.mapHom F (f ≫ g) :=
  ((Pair.mapFunctor I F).map_comp f g).symm

section
variable {A : Fixed Q β s} {W : Window A.pair}

lemma iso_leg (hR : Reach F) (h : Scheduled Q β s)
    (exp : ∃ t, Scheduled Q linear t) (A : Fixed Q β s) (U : Taken Q m) (n f) :
    IsIso ((reading _ n f).map (A.leg U)) := by
  have k : HomotopyComparison (A.leg U) := by
    rw [Subsingleton.elim A h.fixed]
    obtain ⟨_,e⟩ := exp
    exact (compare_levels h e U hR).1
  exact read_comparison _ k (fun i => (h.pivot i).leg_runup hR (A.pivot i) (U.pivot i)) _ _

theorem summand_slow (hR : Reach F) (h : Scheduled Q β s)
    (exp : ∃ t, Scheduled Q linear t)
    (hb : Stamp b β s) (hw : Correct b A W)
    (hz : Pooled b U z) (n f) :
    Summand ((reading _ n f).map (Pair.mapHom F W.j) ≫
      (reading _ n f).map (A.leg U)) ((reading _ n f).map z) := by
  have := iso_leg hR h exp A U n f
  obtain ⟨D⟩ := frame A h
  obtain ⟨p,k,_⟩ := D.pattern hb hw
  apply (D.d.read_balance n (p.core _) F f).out
  simp only [← Functor.map_comp]
  rw [← assoc, join, p.B_comp, hz.out k, ← assoc _ _ z,
    (pooled_id U).out (rise_acts D.L A D.less), comp_id]

end

section
variable {A : Fixed Q linear s} {W : Window A.pair}

lemma iso_send (hR : Reach F) (h : Scheduled Q linear s)
    (A : Fixed Q linear s) (U : Taken Q m) (n f) :
    IsIso ((reading _ n f).map (U.send A h.nonneg)) := by
  have k : HomotopyComparison (U.send A h.nonneg) := by
    rw [Subsingleton.elim A h.fixed]
    exact (compare_levels (h.temper β) h U hR).2.1
  exact read_comparison _ k (fun i => (h.pivot i).send_runup hR (U.pivot i) (A.pivot i)) _ _

theorem summand_linear (hR : Reach F) (h : Scheduled Q linear s)
    (hb : Stamp b linear s) (hw : Correct b A W)
    (hz : Pooled b U z) (n f) :
    letI := iso_send hR h A U n f
    Summand ((reading _ n f).map (Pair.mapHom F W.j) ≫
      inv ((reading _ n f).map (U.send A h.nonneg))) ((reading _ n f).map z) := by
  have := iso_send hR h A U n f
  obtain ⟨D⟩ := frame A h
  obtain ⟨p,k,_⟩ := D.pattern hb hw
  apply (D.d.read_balance n (p.core _) F f).into _
    ((reading _ n f).map (U.send D.L h.nonneg))
  · rw [← Functor.map_comp, (pooled_id U).into (rise_acts D.L A D.less), id_comp]
  · simp only [← Functor.map_comp]
    rw [join, p.B_comp, hz.into k]

end

lemma δ_map {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (Y : Pair C I) (τ n) :
    δ (Y.map F) τ n = F.map (δ Y τ n) := by
  unfold δ
  rw [← Blocks.map_get, Blocks.map_sub, Blocks.map_basic]
  rfl

variable {D E : Germ.Disk} {Q : Pair (LCat (Ban ℂ P) E.r) I} {b : Q ⟶ Q} (g : Travel D E)

lemma schedule_pull (h : Scheduled Q ρ s) :
    Scheduled (Q.map (g.substituteCat _)) ρ s := by
  intro τ n
  change Slack (δ (Q.map (g.substituteCat _)) τ n) ρ _ _
  rw [δ_map]
  obtain ⟨_,_,l,k,t⟩ := h τ n
  exact ⟨h.nonneg _, h.nonneg _, l,k.walk g,t⟩

abbrev pulled (A : Fixed Q ρ s) :
    Fixed (Q.map (g.substituteCat _)) ρ s where
  blocks := A.blocks.map (g.substitute _)
  operates τ n := by
    rw [Pair.map_blocks, Blocks.map_get, Blocks.map_get]
    exact (A.operates τ n).emits.walk (A.blocks.get τ n).isLocal g

lemma pull_test (b : Q ⟶ Q) (n) :
    𝟙 _ - (Pair.mapHom (g.substituteCat _) b).f n =
      (g.substituteCat _).map (𝟙 _ - b.f n) := by
  rw [Functor.map_sub, CategoryTheory.Functor.map_id]
  rfl

lemma Stamp.pull (h : Stamp b ρ s) :
    Stamp (Pair.mapHom (g.substituteCat _) b) ρ s where
  idem := ((Pair.mapFunctor _ (g.substituteCat _)).map_comp b b).symm.trans
    (congrArg (Pair.mapHom (g.substituteCat _)) h.idem)
  still n := by
    rw [pull_test]
    intro j i
    let f := (𝟙 _ - b.f n).mat j i
    change g.pull f = Formal.const (g.pull f 0)
    rw [show f = _ from h.still n j i, g.pull_const]
    rfl
  bound n := by
    obtain ⟨l,k,p⟩ := h.bound n
    exact ⟨l,k.walk g,p⟩

lemma Correct.pull {A : Fixed Q ρ s} {W : Window A.pair} (h : Correct b A W)
    (hb : Stamp b ρ s) :
    Correct (Pair.mapHom (g.substituteCat _) b) (pulled g A) (W.pull g) := by
  intro n
  obtain ⟨t,f,k,w⟩ := h n
  refine ⟨t,(g.substitute _).map f,?_,?_⟩
  · rw [pull_test]
    exact k.emits.walk f.isLocal g
  · refine w.trans ?_
    change fixed f = Ban.ker (g.pull f.series 0)
    rw [(hb.still n).static k, g.pull_const]
    rfl

end BSD.P8.Clamp

end OAI.NumberTheory.BirchSwinnertonDyer
