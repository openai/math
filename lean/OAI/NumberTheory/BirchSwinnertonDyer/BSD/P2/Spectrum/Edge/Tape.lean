module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Split

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]
variable {Op : Type v} [Ring Op] [Algebra ℚ Op]

/-!
# Infinite tap sets

Track the objective gap on cofinal finite subsets only. Thus when
extending we have the option to include auxiliary material in such
subsets. Contextual free
extensions have finite premises; this finitary notion passes to
directed unions.
-/

variable {M : Arena Op} {D : Market Op d} {T U : Tape M d} {t : Tap M d}

omit [Fintype d] in section

/-- Contexts contain any given finite subset of the tape. -/
def contexts (T : Tape M d) : Filter (Book M d) where
  sets := {p | ∃ s : Book M d, ↑s ⊆ T ∧ ∀ S, s ⊆ S → S ∈ p}
  univ_sets := ⟨∅, by simp, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨s, hs, h⟩ h'
    exact ⟨s, hs, fun S hS => h' (h S hS)⟩
  inter_sets := by
    rintro _ _ ⟨s, hs, h⟩ ⟨t, ht, h'⟩
    refine ⟨s ∪ t, by simpa using Set.union_subset hs ht, ?_⟩
    intro S hS
    obtain ⟨h1,h2⟩ := Finset.union_subset_iff.mp hS
    exact ⟨h S h1, h' S h2⟩

theorem often (ht : t ∈ T) : ∀ᶠ S in contexts T, t ∈ S :=
  ⟨{t}, by simpa, fun _ hs => hs (Finset.mem_singleton_self _)⟩

end

namespace Market

variable {S O : Book M d} {g g' z : ℝ}

def Good (D : Market Op d) (T : Tape M d) (O : Book M d) (g : ℝ) : Prop :=
  ∀ s : Book M d, ↑s ⊆ T → ∀ r < g, ∃ S, s ⊆ S ∧ ↑S ⊆ T ∧ D.Gap S O r

theorem Gap.good (h : D.Gap S O g) : D.Good S O g :=
  fun _ hs _ hr => ⟨S,hs,Set.Subset.rfl,h.mono hr.le⟩

theorem Good.mono (h : D.Good T O g) (hz : z ≤ g) : D.Good T O z :=
  fun s hs r hr => h s hs r (hr.trans_le hz)

theorem Good.over (h : D.Good T O g) (ho : ↑O ⊆ T) : g ≤ 0 := by
  by_contra! hg
  obtain ⟨r,hr,hg⟩ := exists_between hg
  obtain ⟨_,hs,_,hh⟩ := h O ho r hg
  exact hr.not_ge (hh.over hs)

theorem finite_stage {I X : Type*} [Nonempty I] {F : I → Set X}
    (hd : Directed (· ⊆ ·) F) {s : Finset X} (hs : ↑s ⊆ ⋃ i, F i) :
    ∃ i, ↑s ⊆ F i := by
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih =>
    simp only [Finset.coe_insert, Set.insert_subset_iff] at *
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs.1
    obtain ⟨j,hj⟩ := ih hs.2
    obtain ⟨k,h1,h2⟩ := hd i j
    exact ⟨k,h1 hi,hj.trans h2⟩

theorem good_union {I : Type*} [Nonempty I] {F : I → Tape M d}
    (hd : Directed (· ⊆ ·) F) (h : ∀ i, D.Good (F i) O g) :
    D.Good (⋃ i, F i) O g := by
  intro s hs r hr
  obtain ⟨i,hi⟩ := finite_stage hd hs
  obtain ⟨S,h1,h2,h3⟩ := h i s hi r hr
  exact ⟨S,h1,h2.trans (Set.subset_iUnion _ _),h3⟩

theorem Good.extend (h : D.Good T O g) (s s' : Book M d) (hs : ↑s ⊆ T)
    (he : ∀ S : Book M d, s ⊆ S → ↑S ⊆ T → ∀ z, D.Gap S O (g-z) →
      D.Gap (S ∪ s') O (g'-z)) : D.Good (T ∪ s') O g' := by
  intro w hw r hr
  have hw' : ↑(w \ s') ⊆ T := fun _ ht => by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp ht
    exact (hw h1).resolve_right h2
  obtain ⟨S,hS,hT,hg⟩ := h (s ∪ (w \ s'))
    (by simpa using Set.union_subset hs hw') (g - (g'-r)) (by linarith)
  obtain ⟨hs',hw'⟩ := Finset.union_subset_iff.mp hS
  refine ⟨S ∪ s', ?_, ?_, by simpa using he S hs' hT _ hg⟩
  · intro t ht
    by_cases ht' : t ∈ s'
    · exact Finset.mem_union_right _ ht'
    · exact Finset.mem_union_left _ (hw' (Finset.mem_sdiff.mpr ⟨ht,ht'⟩))
  · simpa using Set.union_subset_union hT (Set.Subset.refl (s' : Tape M d))

def Offer (D : Market Op d) (T : Tape M d) (t : Tap M d) (z : ℝ) : Prop :=
  ∀ᶠ S in contexts T, D.Cost S (insert t S) z

theorem Offer.mono (h : D.Offer T t z) (hz : z ≤ g) : D.Offer T t g :=
  Eventually.mono h fun _ h => h.mono hz

theorem Good.pay (h : D.Good T O g) (hz : D.Offer T t z) :
    D.Good (insert t T) O (g-z) := by
  obtain ⟨s,hs,hc⟩ := hz
  rw [show insert t T = T ∪ ↑({t} : Book M d) by simp]
  refine h.extend s _ hs (fun S hS _ r hr => ?_)
  rw [Finset.union_singleton, sub_right_comm]
  exact hr.pay (hc _ hS) (Finset.subset_insert ..)

theorem Good.split (h : D.Good T O g) (q : Request M d) {x : Fin q.n → M.Row}
    (hq : q.need ∈ T) (hi : Function.Injective x)
    (hx : ∀ j, ∀ t ∈ T, M.Fresh (x j) t.1)
    (ho : ∀ j, Fresh (x j) O) :
    D.Good (T ∪ q.gift x) O g := by
  let f : ℝ → Tap M d := fun a => (q.diff x,base a)
  let U := T ∪ ↑(q.booth x)
  have hz (a) : D.Good (insert (f a) U) O g := by
    rw [show insert (f a) U = T ∪ ↑(insert (f a) (q.booth x)) by simp [U]]
    exact h.extend {q.need} _ (by simpa) fun _ hS ht _ hr =>
      hr.split q (hS (Finset.mem_singleton_self _)) hi (fun j t h => hx j t (ht h)) ho a
  have hn (s : Finset ℝ) (a : ℝ) (ha : ∀ b ∈ s, b ≤ a) :
      D.Good ((insert (f a) U) ∪ (f '' s)) O g := by
    induction s using Finset.induction with
    | empty => simpa using hz a
    | @insert b s _ ih =>
      simp only [Finset.forall_mem_insert] at ha
      simp only [Finset.coe_insert,Set.image_insert_eq,Set.union_insert]
      apply Good.mono ((ih ha.2).pay (z := 0) ?_) (by simp)
      exact (often (t := f a) (Or.inl (Set.mem_insert ..))).mono fun _ ht =>
        ((local_tap ht).lower_base ha.1).cost
  let V := fun s : Finset ℝ => U ∪ (f '' ↑(insert 0 s))
  have hm : Monotone V := fun _ _ he => Set.union_subset_union (Set.Subset.refl _) <|
    Set.image_mono (Finset.insert_subset_insert _ he)
  have he : T ∪ q.gift x = ⋃ s, V s := by
    change T ∪ (↑(q.booth x) ∪ Set.range f) = _
    rw [← Set.union_assoc]
    refine Set.Subset.antisymm (Set.union_subset ?_ ?_)
      (Set.iUnion_subset fun _ =>
        Set.union_subset_union (Set.Subset.refl _) (Set.image_subset_range ..))
    · exact fun y hy => Set.mem_iUnion.mpr ⟨∅,Or.inl hy⟩
    · rintro _ ⟨b,rfl⟩
      exact Set.mem_iUnion.mpr ⟨{b},Or.inr ⟨_,by simp,rfl⟩⟩
  rw [he]
  refine good_union hm.directed_le fun s => ?_
  let r := insert (0:ℝ) s
  let a := r.max' (by simp [r])
  have hg := hn r a fun _ hb => Finset.le_max' _ _ hb
  rw [Set.insert_union,Set.insert_eq_of_mem (show f a ∈ U ∪ f '' r from Or.inr ⟨_,r.max'_mem _,rfl⟩)] at hg
  exact hg

theorem Good.push {N : Arena Op} (h : D.Good T O g) (L : Lift M N) :
    D.Good (L.taps '' T) (O.image L.taps) g := by
  intro s hs r hr
  choose t ht he using fun i : s => hs i.property
  have hs' : ↑(s.attach.image t) ⊆ T := by
    intro _ ha
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ha
    exact ht _
  obtain ⟨S,hS,hT,hg⟩ := h _ hs' _ hr
  refine ⟨_, fun i hi => ?_, ?_, hg.push L⟩
  · exact Finset.mem_image.mpr ⟨_,hS (Finset.mem_image_of_mem _ (s.mem_attach _)),he ⟨i,hi⟩⟩
  · simpa using Set.image_mono (f := L.taps) hT

def ClosedIn (D : Market Op d) (T U : Tape M d) : Prop :=
  ∀ t ∈ U, D.Offer T t 0 → t ∈ T

def Closed (D : Market Op d) (T : Tape M d) : Prop :=
  ∀ ⦃t⦄, D.Offer T t 0 → t ∈ T

def Strong (D : Market Op d) (T : Tape M d) : Prop :=
  ∀ ⦃t⦄, (∀ z > 0, D.Offer T t z) → t ∈ T

theorem Strong.closed (h : D.Strong T) : D.Closed T := fun _ h' => h (fun _ hz => h'.mono hz.le)

/-- Add taps offered at every cost satisfying p (p = "zero" or "strictly positive").
Can do it all at once: idempotent by simulation on finite premises. -/
private theorem fill (D : Market Op d) (hu : T ⊆ U) (p : ℝ → Prop)
    (p0 : ∀ {z}, p z → 0 ≤ z) (half : ∀ {z}, p z → p (z/2))
    (small : ∀ r > 0, ∃ z < r, p z) :
    ∃ V, T ⊆ V ∧ V ⊆ U ∧ (∀ ⦃O g⦄, D.Good T O g → D.Good V O g) ∧
      ∀ t ∈ U, (∀ z, p z → D.Offer V t z) → t ∈ V := by
  let V := {t ∈ U | ∀ z, p z → D.Offer T t z}
  have hv : T ⊆ V := fun t ht => ⟨hu ht,fun _ hp =>
    (often ht).mono fun _ h =>
      (cost_subset (Finset.insert_subset h Finset.Subset.rfl)).mono (p0 hp)⟩
  have addAll (s : Book M d) (hs : ↑s ⊆ V) {z} (hz : p z) :
      ∀ᶠ S in contexts T, D.Cost S (s ∪ S) z := by
    induction s using Finset.induction generalizing z with
    | empty => exact Eventually.of_forall fun _ => (cost_subset (by simp)).mono (p0 hz)
    | @insert t s _ ih =>
      rw [Finset.coe_insert,Set.insert_subset_iff] at hs
      obtain ⟨w,hw,hc⟩ := hs.1.2 _ (half hz)
      have hit : ∀ᶠ S in contexts T, w ⊆ S := ⟨w,hw,fun _ => id⟩
      filter_upwards [ih hs.2 (half hz), hit] with S hc' hS
      simpa using hc'.trans (hc _ (hS.trans Finset.subset_union_right))
  refine ⟨V,hv,fun _ h => h.1,?_,?_⟩
  · intro O g h s hs r hr
    obtain ⟨z,hz,hp⟩ := small (g - r) (by linarith)
    obtain ⟨w,hw,hc⟩ := addAll s hs hp
    obtain ⟨S,hS,hT,hg⟩ := h w hw (r + z) (by linarith)
    exact ⟨_,Finset.subset_union_left, by simpa using Set.union_subset hs (hT.trans hv),
      by simpa using hg.pay (hc _ hS) Finset.subset_union_right⟩
  · intro t ht h; refine ⟨ht,fun z hz => ?_⟩
    obtain ⟨s,hs,hc⟩ := h _ (half hz)
    have := addAll s hs (half hz)
    refine this.mono fun S hS => ?_
    simpa using (hS.trans (hc _ Finset.subset_union_left)).subset
      (Finset.insert_subset_insert t Finset.subset_union_right)

theorem close_in (D : Market Op d) (hu : T ⊆ U) :
    ∃ V, T ⊆ V ∧ V ⊆ U ∧ (∀ ⦃O g⦄, D.Good T O g → D.Good V O g) ∧ D.ClosedIn V U :=
  let ⟨_,ha,hb,hc,hd⟩ := fill D hu (· = 0) (fun {_} h => h.ge) (by simp)
    (fun _ hr => ⟨0,hr,rfl⟩)
  ⟨_,ha,hb,hc, fun t ht hf => hd t ht fun _ hz => hf.mono hz.ge⟩

theorem close (D : Market Op d) (T : Tape M d) :
    ∃ V, T ⊆ V ∧ (∀ ⦃O g⦄, D.Good T O g → D.Good V O g) ∧ D.Strong V :=
  let ⟨_,ha,_,hc,hd⟩ := fill D (Set.subset_univ T) (0 < ·)
    (fun {_} h => h.le) (fun {_} => half_pos) (fun _ hr => ⟨_,half_lt_self hr,half_pos hr⟩)
  ⟨_,ha,hc, fun t => hd t (Set.mem_univ _)⟩

/-! ## Closed tape rules -/

variable {f f' : M.A} {t t' t'' : Tag d}

theorem offer_zero : D.Offer T (0,t) 0 :=
  Eventually.of_forall fun _ => local_zero.cost

namespace Closed

variable (ht : D.Closed T)
include ht

theorem of_local (h : ∀ᶠ S in contexts T, D.Local S f t) : (f,t) ∈ T :=
  ht (h.mono fun _ h => h.cost)

theorem zero (t : Tag d) : (0,t) ∈ T := ht offer_zero

theorem add (h : (f,t) ∈ T) (h' : (f',t) ∈ T) : (f+f',t) ∈ T :=
  ht.of_local ((often h).mp ((often h').mono fun _ h' h =>
    (local_tap h).add (local_tap h')))

theorem smul (h : (f,t) ∈ T) (c : ℚ) : (c • f,t) ∈ T :=
  ht.of_local ((often h).mono fun _ h => (local_tap h).smul c)

theorem neg (h : (f,t) ∈ T) : (-f,t) ∈ T := by simpa using ht.smul h (-1)

theorem sub (h : (f,t) ∈ T) (h' : (f',t) ∈ T) : (f-f',t) ∈ T := by
  rw [sub_eq_add_neg]
  exact ht.add h (ht.neg h')

variable {a b c c' : ℝ} {u : Dir d} {w : ℝ} {P : Page d}

theorem lower_base (h : (f,base a) ∈ T) (ha : b ≤ a) : (f,base b) ∈ T :=
  ht.of_local ((often h).mono fun _ h => (local_tap h).lower_base ha)

theorem lower_facet (h : (f,facet P ⟨u,c⟩) ∈ T) (hc : c ≤ c') :
    (f,facet P ⟨u,c'⟩) ∈ T :=
  ht.of_local ((often h).mono fun _ h => (local_tap h).lower_facet hc)

theorem lower_mark (h : (f,mark ⟨w,a⟩) ∈ T) (ha : b ≤ a) :
    (f,mark ⟨w,b⟩) ∈ T := by
  apply ht.of_local
  filter_upwards [often h] with S h
  exact (local_tap h).lower rfl fun δ _ => mul_le_mul_of_nonneg_left ha (sq_nonneg δ)

theorem mul (h : (f,t) ∈ T) (h' : (f',t') ∈ T)
    (hs : t.site = t''.site) (hs' : t'.site = t''.site)
    (hb : ∀ δ, t''.bonus δ = t.bonus δ + t'.bonus δ) :
    (f*f',t'') ∈ T := by
  apply ht.of_local
  filter_upwards [often h, often h'] with S h h' using
    (local_tap h).mul (local_tap h') hs hs' hb

theorem one_base : (1,base 0) ∈ T := ht.of_local (Eventually.of_forall fun _ => local_one_base)
theorem mul_base (h : (f,base a) ∈ T) (h' : (f',base b) ∈ T) :
    (f*f',base (a+b)) ∈ T :=
  ht.mul h h' rfl rfl (fun _ => mul_add ..)

theorem mul_mark (h : (f,mark ⟨w,a⟩) ∈ T) (h' : (f',mark ⟨w,b⟩) ∈ T) :
    (f*f',mark ⟨w,a+b⟩) ∈ T :=
  ht.mul h h' rfl rfl (fun _ => mul_add ..)

theorem mul_facet (h : (f,facet P ⟨u,c⟩) ∈ T) (h' : (f',facet P ⟨u,c'⟩) ∈ T) :
    (f*f',facet P ⟨u,c+c'⟩) ∈ T :=
  ht.mul h h' rfl rfl fun δ => by simp [facet]; ring

theorem root {n : ℕ} (hn : 0 < n) (h : (f,mark ⟨w,a⟩) ∈ T)
    (hp : (f^n,mark ⟨w,n*b⟩) ∈ T) :
    (f,mark ⟨w,b⟩) ∈ T := by
  rcases le_total b a with hab|hab
  · exact ht.lower_mark h hab
  apply ht
  unfold Offer
  filter_upwards [often h, often hp] with S h hp using power hn h hp hab

theorem operator {I : Type*} {s : Finset I} {g : I → M.A} {coeff : I → Op}
    (he : M.ι f = ∑ i ∈ s, M.ι (g i) * .single 0 (coeff i))
    (hg : ∀ i ∈ s, (g i,base a) ∈ T) : (f,base a) ∈ T := by
  apply ht.of_local
  filter_upwards [(eventually_all_finset s).mpr (fun i hi => often (hg i hi))]
    with S h using local_operator he h

end Closed

end Market


def Facets (T : Tape M d) (f : M.A) (P : Page d) (R : Cell d) : Prop :=
  ∀ C ∈ R, (f,facet P C) ∈ T

def Based (T : Tape M d) : Prop := ∀ f, ∃ h, (f, base h) ∈ T

variable {f f' : M.A} {P : Page d} {C : Cut d} {R : Cell d} {L L' : Form}

omit [Fintype d] in section

theorem Facets.extend (h : Facets T f P R) (hu : T ⊆ U) : Facets U f P R :=
  fun C hc => hu (h C hc)

theorem Based.extend (h : Based T) (hu : T ⊆ U) : Based U :=
  fun f => (h f).imp fun _ h => hu h

end

namespace Market.Closed

theorem offer (hb : Based T) {z : ℝ} (hf : M.aug f = 0) (hc : Covers D.a R L L' z)
    (hm : (f,mark L) ∈ T) (h : Facets T f P R) :
    D.Offer T (f,mark L') z := by
  obtain ⟨_,ha⟩ := hb f
  unfold Offer
  filter_upwards [often ha, often hm, (eventually_all_finset R).mpr (fun C hc => often (h C hc))]
    with S hb hm ha using cost_mark hc hf (local_tap hb) (local_tap hm) (fun C hc => local_tap (ha C hc))

variable (ht : D.Closed T)
include ht

theorem compare (hb : Based T) (hf : M.aug f = 0) (hm : (f,mark L) ∈ T) (h : Facets T f P R)
    (hc : ∀ x ∈ region D.a R, L'.level x ≤ L.level x) : (f,mark L') ∈ T :=
  ht (offer hb hf (Covers.of_le hc) hm h)

theorem transfer (hb : Based T) (hf : M.aug f = 0) (hp : M.aug f' = 0)
    (hm : (f+f',mark L) ∈ T)
    (hl : (f,facet P C) ∈ T) (hr : (f',facet P (-C)) ∈ T) :
    (f,mark L) ∈ T := by
  obtain ⟨a,ha⟩ := hb f
  obtain ⟨b,hb⟩ := hb f'
  apply ht
  unfold Offer
  filter_upwards [often hm, often (ht.lower_base ha (min_le_left a b)),
    often (ht.lower_base hb (min_le_right a b)), often hl, often hr] with S hm ha hb hl hr
    using Market.transfer hf hp ha hb hl hr hm

theorem based (h : ∀ x, ∃ a, (M.X x,base a) ∈ T) : Based T := by
  have mon (i : M.Exp) : ∃ f a, M.ι f = .single i 1 ∧ (f,base a) ∈ T := by
    induction i using Finsupp.induction_linear with
    | zero => exact ⟨1,_, map_one _, ht.one_base⟩
    | add i j hi hj =>
      obtain ⟨f,a,he,hf⟩ := hi
      obtain ⟨g,b,he',hg⟩ := hj
      refine ⟨_,_,?_,ht.mul_base hf hg⟩
      rw [map_mul, he, he', AddMonoidAlgebra.single_mul_single, one_mul]
    | single x n =>
      have h' : ∃ a, (M.X x ^ n,base a) ∈ T := by
        induction n with
        | zero => rw [pow_zero]; exact ⟨_, ht.one_base⟩
        | succ n ih =>
          rw [pow_succ]
          exact ⟨_, ht.mul_base ih.choose_spec (h x).choose_spec⟩
      exact ⟨_,_,M.ι_X_pow x n,h'.choose_spec⟩
  choose g a he hg using mon
  intro f
  let c := (M.ι f).coeff
  obtain ⟨b,hb⟩ := (c.support.image a).bddBelow
  refine ⟨b, ht.operator (s := c.support) (g := g) (coeff := c) ?_
    (fun i hi => ht.lower_base (hg i) (hb (Finset.mem_image_of_mem _ hi)))⟩
  simp_rw [he,AddMonoidAlgebra.single_mul_single,add_zero,one_mul]
  exact (AddMonoidAlgebra.sum_coeff_single (M.ι f)).symm

end Market.Closed

def mainPage : Page d := ⟨fun _ => 0, fun _ => 1, fun _ => zero_ne_one⟩

theorem Market.Strong.height (ht : D.Strong T) (hb : Based T) (hf : M.aug f = 0)
    {w : ℝ} {b : ℝ} (h : ∀ a < b, (f,mark ⟨w,a⟩) ∈ T) :
    (f,mark ⟨w,b⟩) ∈ T := by
  apply ht
  intro z hz
  have hc : Continuous (fun δ => (lam d).real (region D.a ∅) * δ) := by fun_prop
  obtain ⟨δ,hδ,hz⟩ := (Eventually.and (eventually_mem_nhdsWithin)
    ((hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa using hz)))).exists
  change 0 < δ at hδ
  refine Market.Closed.offer (P := mainPage) (R := ∅) hb hf ((Covers.of_const D.B D.pos hδ.le ?_).mono hz.le)
    (h (b-δ) (by linarith)) (by simp [Facets])
  intro x _
  simp

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
