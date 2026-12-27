module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Foundation

/-!
# Generic algebra semantics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open Arena
variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι}

/-- Generic model of the arena, centered at c. The relation `Holds s x u` says that
`u` stands for `x` at state s. -/
structure Core (A : Arena K z) (c : ι → Base) extends Foundation K where
  proj : Page → Cell → X → X
  continuous (P U) : Continuous (proj P U)
  Holds : ∀ s : A.State, X → s.R → Prop
  more {s : A.State} {x u} : Holds s x u →
    ∀ ⦃w⦄ (l : s.w ≤ w), Holds (s.up l) x u
  dense : Dense {x : X | ∀ᶠ s in A.gen, ∃ u, Holds s x u}
  scalar (s : A.State) k : Holds s (algebraMap K X k) (algebraMap K s.R k)
  add {s x y u v} : Holds s x u → Holds s y v → Holds s (x+y) (u+v)
  mul {s x y u v} : Holds s x u → Holds s y v → Holds s (x*y) (u*v)
  part {s x u P U v} : Holds s x u → Part s.w c P U u v → Holds s (proj P U x) v
  sound {s x u b} : Holds s x u → Deep b x → Val s.w c b u
  reflect {x b} : (∀ᶠ s in A.gen, ∃ u, Holds s x u ∧ Val s.w c b u) → Deep b x
  vanish {s : A.State} {u} : Like s.w c u 0 → Holds s 0 u

variable {A : Arena K z} {c : ι → Base}

lemma Focus.exists_core {α : Type} (F : Focus A c α) :
    ∃ D : Core A c, ∀ i, ∃ x, ∀ s, D.Holds s x (F.atom s.j i) := by
  obtain ⟨D⟩ := F.stage
  choose proj cont pc using D.projection
  refine ⟨{
    toFoundation := D.toFoundation
    proj := proj
    continuous := cont
    Holds := fun s x u => ∃ t, D.den t = x ∧ F.In s t u
    more := ?_
    dense := ?_
    scalar := fun _ _ => ⟨_,D.scalar _,.scalar _⟩
    add := ?_
    mul := ?_
    part := ?_
    sound := ?_
    reflect := ?_
    vanish := ?_ }, fun i => ⟨D.den (.atom i),fun _ => ⟨_,rfl,.atom _⟩⟩⟩
  · rintro _ _ _ ⟨_,rfl,h⟩ _ l; exact ⟨_,rfl,h.mono l⟩
  · apply Dense.mono _ D.dense
    rintro _ ⟨t,rfl⟩
    filter_upwards [F.realized t] with _ ⟨_,h⟩ using ⟨_,_,rfl,h⟩
  · rintro _ _ _ _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩; exact ⟨_,D.add _ _,h.add k⟩
  · rintro _ _ _ _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩; exact ⟨_,D.mul _ _,h.mul k⟩
  · rintro _ _ _ _ _ _ ⟨_,rfl,h⟩ p
    exact ⟨_,(pc _ _ _).symm,h.proj p⟩
  · rintro _ _ _ _ ⟨_,rfl,h⟩ d
    exact (D.deep _ _).mp d _ _ h
  · intro x b h
    obtain ⟨_,_,⟨t,rfl,_⟩,_⟩ := h.exists
    rw [D.deep,F.level_iff]
    filter_upwards [h,F.realized t] with s ⟨u,⟨r,e,k⟩,v⟩ ⟨y,l⟩
    have eq : Like s.w c u y := fun a =>
      (D.deep a (r.sub t)).mp (by rw [D.sub,e,sub_self]; exact .zero _)
        _ _ (Focus.Stage.render_sub k l)
    exact ⟨_,l,eq.val v⟩
  · intro s u h
    refine ⟨.const 0,by simp [D.scalar],?_⟩
    simpa [Focus.In,Render]

namespace Core

variable {D : Core A c} {x y : D.X} {s : A.State} {u v : s.R}
  {P Q : Page} {U V : Cell} {b h : ℝ} {α : Type}

lemma zero (D : Core A c) (s : A.State) : D.Holds s 0 0 := by simpa using D.scalar s 0
lemma holds_one (D : Core A c) (s : A.State) : D.Holds s 1 1 := by simpa using D.scalar s 1

namespace Holds

lemma add (a : D.Holds s x u) (e : D.Holds s y v) : D.Holds s (x+y) (u+v) := D.add a e
lemma mul (a : D.Holds s x u) (e : D.Holds s y v) : D.Holds s (x*y) (u*v) := D.mul a e
lemma smul (a : D.Holds s x u) (k : K) : D.Holds s (k • x) (k • u) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact (D.scalar s k).mul a
lemma neg (a : D.Holds s x u) : D.Holds s (-x) (-u) := by
  simpa using a.smul (-1 : K)
lemma sub (a : D.Holds s x u) (e : D.Holds s y v) : D.Holds s (x-y) (u-v) := by
  simpa only [sub_eq_add_neg] using a.add e.neg

lemma part (a : D.Holds s x u) (p : Part s.w c P U u v) :
    D.Holds s (D.proj P U x) v := D.part a p

lemma val (a : D.Holds s x u) (dp : Deep b x) : Val s.w c b u :=
  D.sound a dp

lemma bounded (a : D.Holds s x u) : Bounded s.w c u :=
  (a.val (.of_log x)).bounded

lemma uniq (a : D.Holds s x u) (e : D.Holds s x v) :
    Like s.w c u v :=
  fun _ => (a.sub e).val (by simp)

lemma like (a : D.Holds s x u) (l : Like s.w c u v) :
    D.Holds s x v := by
  have z : Like s.w c (v-u) 0 := by simpa using l.symm.sub (Like.refl (x := u))
  simpa using (D.vanish z).add a

lemma congr (a : D.Holds s x u) (e : ∀ᶠ i in z.ul, u i = v i) :
    D.Holds s x v :=
  a.like (.congr e)

lemma sum {t : Finset α} {x : α → D.X} {u : α → s.R}
    (h : ∀ i ∈ t, D.Holds s (x i) (u i)) :
    D.Holds s (∑ i ∈ t, x i) (∑ i ∈ t, u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using D.zero s
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    exact h.1.add (ih h.2)

lemma prod {t : Finset α} {x : α → D.X} {u : α → s.R}
    (h : ∀ i ∈ t, D.Holds s (x i) (u i)) :
    D.Holds s (∏ i ∈ t, x i) (∏ i ∈ t, u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using D.holds_one s
  | @insert _ _ hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    exact h.1.mul (ih h.2)

/-- Every physical witness automatically serves in the germ estimate. -/
lemma germ (a : D.Holds s x u) {q : Plane}
    (depth : ∀ e < b, ∃ V : Cell, q ∈ V ∧ Deep e (D.proj P V x)) :
    OpenAt s.w c P u q b := by
  intro e l
  obtain ⟨f,ef,fb⟩ := exists_between l
  obtain ⟨_,m,dp⟩ := depth f fb
  exact ⟨_,m,window_of_piece a.bounded ef fun _ _ le p =>
    ((D.more a le).part p.part).val dp⟩

end Holds

lemma eq_zero (a : ∀ᶠ s in A.gen, D.Holds s x 0) : x = 0 := by
  refine Deep.eq_zero fun b => D.reflect ?_
  filter_upwards [a] with _ h using ⟨_,h,.zero⟩

lemma eq (a : ∀ᶠ s in A.gen, ∃ u, D.Holds s x u ∧ D.Holds s y u) : x = y := by
  refine sub_eq_zero.mp (eq_zero ?_)
  filter_upwards [a] with _ ⟨_,h,k⟩
  simpa using h.sub k

def Here (D : Core A c) (x : D.X) : Prop :=
  ∀ᶠ s in A.gen, ∃ u, D.Holds s x u

lemma Here.split (a : D.Here x) (P : Page) (U : Cell) :
    ∀ᶠ s in A.gen, ∃ u v, D.Holds s x u ∧ Piece s.w c P U u v := by
  intro s _ f
  obtain ⟨_,p,u,h⟩ := Arena.peel a s f
  obtain ⟨_,v,k,g⟩ := BN.split P U f h.bounded
  exact ⟨_,p.trans k,fun _ l => ⟨u,v,D.more h (k.le.trans l),g.mono l⟩⟩

lemma Here.parts (a : D.Here x) (P : Page) (U : Cell) :
    ∀ᶠ s in A.gen, ∀ u, D.Holds s x u → ∃ v, Part s.w c P U u v := by
  filter_upwards [a.split P U] with _ ⟨_,v,h,p⟩ _ k
  exact ⟨v,p.part.congr (h.uniq k) .refl⟩

lemma Here.proj (a : D.Here x) (P : Page) (U : Cell) :
    D.Here (D.proj P U x) := by
  filter_upwards [a.split P U] with _ ⟨_,v,h,p⟩ using ⟨v,h.part p.part⟩

variable (D)

/-- To see a vanishing after projection, one frequently starts with some
witness and needs a projected part for *that* witness. -/
lemma parts {x : D.X} (P : Page) (U : Cell)
    (h : ∀ᶠ s in A.gen, ∃ u, D.Holds s x u) :
    ∀ᶠ s in A.gen, ∀ u, D.Holds s x u → ∃ v, Part s.w c P U u v :=
  Here.parts h P U

@[elab_as_elim] lemma ind (x : D.X) {p : D.X → Prop}
    (closed : IsClosed {x | p x}) (here : ∀ x, D.Here x → p x) : p x :=
  D.dense.denseRange_val.induction_on x closed (fun y => here _ y.property)

@[elab_as_elim] lemma ind₂ (x y : D.X) {p : D.X → D.X → Prop}
    (closed : IsClosed {z : D.X × D.X | p z.1 z.2})
    (here : ∀ x y, D.Here x → D.Here y → p x y) : p x y :=
  D.dense.denseRange_val.induction_on₂ closed (fun x y => here _ _ x.property y.property) x y

@[elab_as_elim] lemma ind_pi (x : α → D.X) {p : (α → D.X) → Prop}
    (closed : IsClosed {x | p x}) (here : ∀ x, (∀ i, D.Here (x i)) → p x) : p x :=
  (DenseRange.piMap fun _ => D.dense.denseRange_val).induction_on x closed
    (fun y => here _ fun i => (y i).property)

attribute [local fun_prop] Core.continuous

variable (P U)

lemma proj_add (x y : D.X) :
    D.proj P U (x+y) = D.proj P U x + D.proj P U y := by
  induction x, y using D.ind₂ with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | here x y a b =>
    apply eq
    filter_upwards [a.split P U,b.split P U] with _ ⟨_,_,g,p⟩ ⟨_,_,k,q⟩
    exact ⟨_,(g.add k).part (p.part.add q.part),(g.part p.part).add (k.part q.part)⟩

lemma proj_zero : D.proj P U 0 = 0 := by simpa using D.proj_add P U 0 0

lemma proj_smul (r : K) (x : D.X) :
    D.proj P U (r • x) = r • D.proj P U x := by
  induction x using D.ind with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | here _ a =>
    apply eq
    filter_upwards [a.split P U] with _ ⟨_,_,g,p⟩
    exact ⟨_,(g.smul r).part (p.part.smul r),(g.part p.part).smul r⟩

lemma proj_norm (x : D.X) :
    ‖D.proj P U x‖ ≤ ‖x‖ := by
  induction x using D.ind with
  | closed => exact isClosed_le (by fun_prop) (by fun_prop)
  | here _ a =>
    refine Deep.norm_le_of_forall (fun _ d => D.reflect ?_) (norm_nonneg _)
    filter_upwards [a.split P U] with _ ⟨_,_,g,p⟩
    exact ⟨_,g.part p.part,p.part.val (g.val d)⟩

lemma proj_top (x : D.X) : D.proj P ⊤ x = x := by
  induction x using D.ind with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | here _ a =>
    apply eq
    filter_upwards [a] with _ ⟨_,g⟩ using ⟨_,g.part Patch.top,g⟩

lemma proj_proj (V) (x : D.X) :
    D.proj P U (D.proj P V x) = D.proj P (U ⊓ V) x := by
  induction x using D.ind with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | here _ a =>
    rw [inf_comm]
    apply eq
    filter_upwards [a.split P V,(a.proj P V).parts P U] with _ ⟨_,_,g,p⟩ k
    have a := g.part p.part
    obtain ⟨_,q⟩ := k _ a
    exact ⟨_,a.part q,g.part (p.part.inf q)⟩

lemma proj_tiling {t : Finset α} {V : α → Cell} (l : Tiling U t V) (x : D.X) :
    ∑ i ∈ t, D.proj P (V i) x = D.proj P U x := by
  induction x using D.ind with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | here x a =>
    apply eq
    filter_upwards [a,(eventually_all_finset t).mpr (fun i _ => a.parts P (V i))]
      with _ ⟨_,g⟩ k
    choose! y p using fun i m => k i m _ g
    exact ⟨_,Holds.sum (fun i m => g.part (p i m)),g.part (Patch.tiling l p)⟩

lemma proj_absorb {d e : Plane} (l : P.place d = Q.place e) (b : ℝ) (x : D.X) :
    D.proj Q (.cut e b) (D.proj P (.cut d b) x) = D.proj P (.cut d b) x := by
  by_cases hb : b = 0
  · simp [hb,D.proj_top]
  induction x using D.ind with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | here x a =>
    apply eq
    let U := Cell.cut d b
    filter_upwards [a.split P U,(a.proj P U).parts Q (.cut e b)] with _ ⟨_,_,g,p⟩ k
    have r := g.part p.part
    obtain ⟨_,q⟩ := k _ r
    have m := p.weight r.bounded (fun _ m => ((Cell.mem_cut hb).mp m).le)
    exact ⟨_,(r.part q).like ((m.change_page l).absorb hb q),r⟩

variable {D}

lemma proj_of_weight {d : Plane} (pos : ∀ q ∈ U, h < ⟪d,q⟫)
    (w : ∀ᶠ s in A.gen, ∃ u, D.Holds s x u ∧ Weight s.w c P d h u) :
    D.proj P U x = 0 := by
  have a : D.Here x := by
    filter_upwards [w] with _ ⟨_,g,_⟩ using ⟨_,g⟩
  apply eq_zero
  filter_upwards [w,a.parts P U] with _ ⟨_,g,k⟩ r
  obtain ⟨_,p⟩ := r _ g
  exact (g.part p).like (k.separated p pos)

lemma proj_prod {t : Finset α} {V : α → Cell}
    (l : ¬ ∃ q : α → Plane, (∀ i ∈ t, q i ∈ V i) ∧ ∑ i ∈ t, q i ∈ U)
    (x : α → D.X) :
    D.proj P U (∏ i ∈ t, D.proj P (V i) (x i)) = 0 := by
  induction x using D.ind_pi with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | here x a =>
    obtain ⟨_,_,v,pos⟩ := separate_sum l
    apply proj_of_weight _ _ pos
    filter_upwards [(eventually_all_finset t).mpr (fun i _ => (a i).split P (V i))] with _ k
    choose! x y g p using k
    have r := fun i m => (g i m).part (p i m).part
    exact ⟨_,Holds.prod r,
      Weight.prod (fun i m => (p i m).weight (r i m).bounded (v i m))⟩

def prism (D : Core A c) : Prism D.X where
  proj P U := ⟨⟨D.proj P U,D.proj_zero P U⟩,D.proj_add P U⟩
  proj_top := D.proj_top
  proj_proj := D.proj_proj
  proj_tiling _ _ _ _ _ k := D.proj_tiling _ _ k
  prod_support P {U α s V x} hx n := by
    by_contra no
    have := D.proj_prod P U no x
    change ∀ i ∈ s, D.proj P (V i) (x i) = x i at hx
    rw [Finset.prod_congr rfl hx] at this
    exact n this
  proj_absorb h := D.proj_absorb _ h

def band (D : Core A c) : BandAlg K where
  carrier := D.X
  norm_pow := D.pow
  pr := D.prism
  proj_norm_le := D.proj_norm
  proj_smul := D.proj_smul

lemma band_proj (x : D.X) : D.band.pr.proj P U x = D.proj P U x := rfl

end Core

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
