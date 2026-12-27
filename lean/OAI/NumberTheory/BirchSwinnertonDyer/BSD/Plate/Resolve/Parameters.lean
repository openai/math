module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Order

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

/-! Parameters and normal crossings, in infinitesimal terms. -/

open IsLocalRing

variable {k R S ι ι' : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I J : Ideal R}

/-- Tuple with split-surjective Jacobian. -/
def Par (k : Type) [Field k] [Algebra k R] (f : ι → R) : Prop :=
  ∀ g : ι → R, ∃ d : VF k R, ∀ i, d (f i) = g i

lemma Par.clean [Finite ι] {f : ι → R} (h : Par k f) :
    Clean k (Ideal.span (Set.range f)) := by
  classical
  cases nonempty_fintype ι
  choose d hd using fun i => h (fun j => if i = j then 1 else 0)
  refine ⟨∑ i, f i • d i,Euler.of_span _ rfl (fun x => ?_) ?_⟩
  · simp only [Along.sum_apply,Along.smul_apply]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))
  · rintro _ ⟨i,rfl⟩
    simp [hd]

variable [IsLocalRing R]

/-- Exact solution by pivoting modulo m. -/
lemma solve_of_pivots {M : Type} [AddCommGroup M] [Module R M]
    (p : ι → M →ₗ[R] R) (L : Submodule R M) {s : Set ι} (fin : s.Finite)
    (h : ∀ t ⊆ s, t.Nonempty → ∃ i ∈ t, ∃ x ∈ L,
      p i x ∉ maximalIdeal R ∧ ∀ j ∈ t, j ≠ i → p j x ∈ maximalIdeal R)
    (g : ι → R) :
    ∃ x ∈ L, ∀ i ∈ s, p i x = g i := by
  induction s using (measure (@Set.ncard ι)).wf.induction generalizing g L with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact ⟨0,L.zero_mem,by simp⟩
    obtain ⟨i,hi,x,hx,u,r⟩ := h s le_rfl ne
    have sol (b : R) : ∃ a : R, p i (a • x) = b := by
      obtain ⟨a,rfl⟩ := (notMem_maximalIdeal.mp u).dvd (a:=b)
      exact ⟨a,by rw [map_smul, smul_eq_mul, mul_comm]⟩
    obtain ⟨a,ha⟩ := sol (g i)
    obtain ⟨y,⟨hy,yi⟩,eq⟩ := ih (s \ {i})
      (Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hi) fin)
      (L ⊓ LinearMap.ker (p i)) (fin.subset Set.sdiff_subset) (by
        intro t ht hn
        obtain ⟨j,hj,z,hz,uz,rz⟩ := h t (ht.trans Set.sdiff_subset) hn
        obtain ⟨b,hb⟩ := sol (p i z)
        have e (k) (hk : k ∈ t) : p k (b • x) ∈ maximalIdeal R := by
          rw [map_smul]; exact Ideal.mul_mem_left _ _ (r k (ht hk).1 (ht hk).2)
        refine ⟨j,hj,z - b • x, ⟨L.sub_mem hz (L.smul_mem _ hx),?_⟩,?_,?_⟩
        · exact LinearMap.mem_ker.mpr (by rw [map_sub,hb,sub_self])
        · rwa [map_sub, Submodule.sub_mem_iff_left _ (e j hj)]
        intro k hk kj
        rw [map_sub]
        exact sub_mem (rz k hk kj) (e k hk)) (fun j => g j - p j (a • x))
    refine ⟨y + a • x,L.add_mem hy (L.smul_mem _ hx),fun j hj => ?_⟩
    rw [map_add]
    rcases eq_or_ne j i with rfl|ji
    · rw [LinearMap.mem_ker.mp yi,zero_add,ha]
    · rw [eq j ⟨hj,ji⟩,sub_add_cancel]

lemma par_of_pivots [Finite ι] {f : ι → R}
    (h : ∀ t : Set ι, t.Nonempty → ∃ i ∈ t, ∃ d : VF k R,
      d (f i) ∉ maximalIdeal R ∧ ∀ j ∈ t, j ≠ i → d (f j) ∈ maximalIdeal R) : Par k f := by
  intro g
  obtain ⟨d,-,e⟩ := solve_of_pivots (fun i => Along.eval (AlgHom.id k R) (f i)) ⊤
    Set.finite_univ (by
      intro t _ hn
      obtain ⟨i,hi,d,r⟩ := h t hn
      exact ⟨i,hi,d,trivial,r⟩) g
  exact ⟨d,fun i => e i trivial⟩

/-- Blind to an ideal at a point. -/
def Blind (d : VF k R) (I : Ideal R) : Prop :=
  ∀ x ∈ I, d x ∈ maximalIdeal R

namespace Blind

variable {d e : VF k R}

lemma mono (h : Blind d I) (le : J ≤ I) : Blind d J := fun x hx => h x (le hx)

@[simp] lemma bot (d : VF k R) : Blind d ⊥ := by simp [Blind]

lemma sup (h : Blind d I) (g : Blind d J) : Blind d (I ⊔ J) := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact add_mem (h _ hy) (g _ hz)

lemma smul (h : Blind d I) (a : R) : Blind (a • d) I := fun _ hx =>
  Ideal.mul_mem_left _ _ (h _ hx)

lemma sub_iff (h : Blind e I) : Blind (d-e) I ↔ Blind d I :=
  forall₂_congr fun x hx => Submodule.sub_mem_iff_left _ (h x hx)

lemma span {s : Set R} (ne : I ≠ ⊤) (eq : I = Ideal.span s) :
    Blind d I ↔ ∀ x ∈ s, d x ∈ maximalIdeal R := by
  subst I
  refine ⟨fun h x hx => h x (Ideal.subset_span hx),fun h x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem => exact h _ ‹_›
  | zero => simp
  | add => rw [map_add]; exact add_mem ‹_› ‹_›
  | smul a x hx g =>
    rw [smul_eq_mul,d.mul]
    exact add_mem (Ideal.mul_mem_left _ _ g)
      (Ideal.mul_mem_right _ _ (le_maximalIdeal ne hx))

lemma gen {x : R} (ne : I ≠ ⊤) (eq : I = Ideal.span {x}) :
    Blind d I ↔ d x ∈ maximalIdeal R := by rw [span ne eq]; simp

end Blind

/-- Normal crossings test on all subfamilies of the through walls with labels in `u`.
In applications, each through ideal W i is principal.
The extra ideal I is bottom by default in our applications,
but we can also use a center ideal to test crossings there. -/
def Axes (k : Type) [Field k] [Algebra k R]
    (I : Ideal R) (W : ι → Ideal R) (u : Set ι) : Prop :=
  ∀ t : Set ι, (∀ i ∈ t, i ∈ u ∧ W i ≠ ⊤) → t.Nonempty →
    ∃ i ∈ t, ∃ d : VF k R, Blind d I ∧ ¬ Blind d (W i) ∧ ∀ j ∈ t, j ≠ i → Blind d (W j)

variable {W V : ι → Ideal R} {u v : Set ι}

namespace Axes

lemma empty : Axes k I W ∅ := by
  rintro t ht ⟨i,hi⟩
  exact (ht i hi).1.elim

lemma transfer (a : Axes k I W u) {V : ι' → Ideal R} {v : Set ι'}
    (r : ι' → ι → Prop)
    (h : ∀ i ∈ v, V i ≠ ⊤ → ∃ j ∈ u, V i = W j ∧ r i j)
    (inj : ∀ ⦃i i' j⦄, r i j → r i' j → i = i') :
    Axes k I V v := by
  intro t ht hn
  let s := {j | ∃ i ∈ t, j ∈ u ∧ V i = W j ∧ r i j}
  obtain ⟨j,⟨i,hi,-,e,f⟩,d,b,p,z⟩ := a s (by
    rintro j ⟨i,hi,hj,e,-⟩; exact ⟨hj,e ▸ (ht i hi).2⟩) (by
      obtain ⟨i,hi⟩ := hn
      obtain ⟨j,g⟩ := h i (ht i hi).1 (ht i hi).2
      exact ⟨j,i,hi,g⟩)
  refine ⟨i,hi,d,b,e.symm ▸ p,fun i' hi' ne => ?_⟩
  obtain ⟨j',g⟩ := h i' (ht i' hi').1 (ht i' hi').2
  rw [g.2.1]
  exact z j' ⟨i',hi',g⟩ (by rintro rfl; exact ne (inj g.2.2 f))

lemma select (a : Axes k I W u) (h : ∀ i ∈ v, V i ≠ ⊤ → i ∈ u ∧ V i = W i) :
    Axes k I V v :=
  a.transfer Eq (fun i hi g => ⟨i,(h i hi g).1,(h i hi g).2,rfl⟩) (fun _ _ _ e g => e.trans g.symm)

lemma subset (a : Axes k I W u) (h : v ⊆ u) : Axes k I W v :=
  a.select fun _ hi _ => ⟨h hi,rfl⟩

lemma mono (a : Axes k I W u) (h : J ≤ I) : Axes k J W u := by
  intro t ht hn
  obtain ⟨i,hi,d,b,r⟩ := a t ht hn
  exact ⟨i,hi,d,b.mono h,r⟩

lemma single (a : Axes k I W u) {i} (hi : i ∈ u) (ne : W i ≠ ⊤) :
    ∃ d : VF k R, Blind d I ∧ ¬ Blind d (W i) := by
  obtain ⟨_,⟨⟩,d,b,p,-⟩ := a {i} (by simp [hi,ne]) (Set.singleton_nonempty _)
  exact ⟨d,b,p⟩

lemma par [Finite ι] (a : Axes k I W Set.univ) (ne : ∀ i, W i ≠ ⊤) {f : ι → R}
    (h : ∀ i, W i = Ideal.span {f i}) : Par k f := by
  refine par_of_pivots fun t hn => ?_
  obtain ⟨i,hi,d,-,p,z⟩ := a t (fun i _ => ⟨trivial,ne i⟩) hn
  exact ⟨i,hi,d,mt (Blind.gen (ne i) (h i)).mpr p,
    fun j hj n => (Blind.gen (ne j) (h j)).mp (z j hj n)⟩

end Axes

lemma Par.axes {f : ι → R} (a : Par k f) (h : ∀ i, W i = Ideal.span {f i}) :
    Axes k ⊥ W Set.univ := by
  classical
  rintro t ht ⟨i,hi⟩
  obtain ⟨d,e⟩ := a (fun j => if j = i then 1 else 0)
  refine ⟨i,hi,d,Blind.bot _,?_,fun j hj n => ?_⟩
  · rw [Blind.gen (ht i hi).2 (h i),e,_root_.ite_eq_left rfl]; exact notMem_maximalIdeal.mpr isUnit_one
  · rw [Blind.gen (ht j hj).2 (h j),e,_root_.ite_eq_right n]; exact zero_mem _

def Principal {A : Type} [CommRing A] (I : Ideal A) : Prop := ∃ x, I = Ideal.span {x}

namespace Axes

lemma cut (a : Axes k I W u) {i} (hi : i ∈ u) (ne : W i ≠ ⊤) (pr : Principal (W i)) :
    Axes k (I ⊔ W i) W (u \ {i}) := by
  intro t ht hn
  have inc j (hj : j ∈ t) := And.intro (ht j hj).1.1 (ht j hj).2
  have ni : i ∉ t := fun g => (ht i g).1.2 rfl
  obtain ⟨j,hj,d,b,p,z⟩ := a (insert i t) (by
    rintro _ (rfl|h)
    · exact ⟨hi,ne⟩
    · exact inc _ h) (Set.insert_nonempty _ _)
  rcases hj with h | h
  · subst j
    obtain ⟨l,hl,e,b',p',z'⟩ := a t inc hn
    obtain ⟨x,hx⟩ := pr
    rw [Blind.gen ne hx,notMem_maximalIdeal] at p
    obtain ⟨c,hc⟩ := p.dvd (a:=e x)
    have g j (hj : j ∈ t) : Blind (c • d) (W j) :=
      (z j (.inr hj) (ht j hj).1.2).smul c
    refine ⟨l,hl,e - c • d,Blind.sup ((b.smul c).sub_iff.mpr b') ?_,mt (g l hl).sub_iff.mp p',
      fun j hj n => (g j hj).sub_iff.mpr (z' j hj n)⟩
    rw [Blind.gen ne hx,Along.sub_apply,hc,Along.smul_apply,mul_comm,sub_self]; exact zero_mem _
  · exact ⟨j,h,d,b.sup (z i (.inl rfl) (ne_of_mem_of_not_mem h ni).symm),p,
      fun l hl => z l (.inr hl)⟩

lemma glue {i}
    (g : W i ≠ ⊤ → ∃ d : VF k R, Blind d I ∧ ¬ Blind d (W i))
    (a : Axes k (I ⊔ W i) W (u \ {i})) :
    Axes k I W u := by
  intro t ht hn
  by_cases b : (t \ {i}).Nonempty
  · obtain ⟨j,⟨hj,-⟩,d,b,p,z⟩ := a _ (fun l hl => ⟨⟨(ht l hl.1).1,hl.2⟩,(ht l hl.1).2⟩) b
    refine ⟨j,hj,d,b.mono le_sup_left,p,fun l hl n => ?_⟩
    rcases eq_or_ne l i with rfl|ne
    · exact b.mono le_sup_right
    · exact z l ⟨hl,ne⟩ n
  · obtain ⟨j,hj⟩ := hn
    have : j = i := by_contra fun e => b ⟨j,hj,e⟩
    subst j
    obtain ⟨d,r,p⟩ := g (ht i hj).2
    exact ⟨i,hj,d,r,p,fun l hl n => (b ⟨l,hl,n⟩).elim⟩

lemma on (a : Axes k I W u) :
    Axes k I (fun i : u => W i) Set.univ :=
  a.transfer (fun i j => ↑i = j)
    (fun i _ _ => ⟨i,i.property,rfl,rfl⟩)
    (fun _ _ _ e f => Subtype.ext (e.trans f.symm))

lemma clean (a : Axes k I W u) (fin : u.Finite)
    (p : ∀ i ∈ u, Principal (W i)) : Clean k (⨆ i ∈ u, W i) := by
  by_cases ne : ∀ i ∈ u, W i ≠ ⊤
  · have := fin.to_subtype
    choose f hf using fun i : u => p i i.property
    have h := (a.on.par (fun i => ne i i.property) hf).clean
    rw [Ideal.span_range_eq_iSup] at h
    simpa only [← hf,iSup_subtype] using h
  · push Not at ne
    obtain ⟨i,hi,e⟩ := ne
    have eq : (⨆ i ∈ u, W i) = ⊤ := top_unique (le_iSup₂_of_le i hi e.ge)
    rw [eq]
    exact ⟨0,⟨by simp,by simp [sq]⟩⟩

lemma cut_many (a : Axes k ⊥ W u) (fin : v.Finite) (sub : v ⊆ u)
    (p : ∀ i ∈ v, Principal (W i)) (ne : ∀ i ∈ v, W i ≠ ⊤) :
    Axes k (⨆ i ∈ v, W i) W (u \ v) := by
  induction v,fin using Set.Finite.induction_on with
  | empty => simpa
  | @insert i v hi _ ih =>
    have mem : i ∈ insert i v := Set.mem_insert _ _
    have c := (ih (fun _ h => sub (.inr h)) (fun _ h => p _ (.inr h)) (fun _ h => ne _ (.inr h))).cut
      ⟨sub mem,hi⟩ (ne _ mem) (p _ mem)
    rw [iSup_insert,sup_comm]
    exact c.subset (by grind)

lemma low (a : Axes k I W u) {i} (hi : i ∈ u) : vord R (W i) ≤ 1 := by
  rw [← _root_.ENat.natCast_one,en_small,le_vord]
  intro h
  have ne : W i ≠ ⊤ := by
    rintro g
    exact Ideal.IsPrime.ne_top' (top_unique ((g.ge.trans h).trans
      (Ideal.pow_le_self (Nat.succ_ne_zero _))))
  obtain ⟨d,-,p⟩ := a.single hi ne
  exact p (fun x hx => by simpa using d.low (h hx))

end Axes

lemma low_iff [Fine k R] [CharZero k] (ne : I ≠ ⊤) :
    vord R I ≤ 1 ↔ ∃ d : VF k R, ¬ Blind d I := by
  rw [← _root_.ENat.natCast_one,en_small,le_vord]
  constructor
  · intro h
    by_contra! g
    exact h (fun x hx => (clean_max k).high (le_maximalIdeal ne hx)
      (fun d => by simpa using g d x hx))
  · rintro ⟨d,p⟩ h
    exact p (fun x hx => by simpa using d.low (h hx))

def commut (d e : VF k R) : VF k R :=
  ⟨d.lin.comp e.lin - e.lin.comp d.lin, fun x y => by simp [Along.mul]; ring⟩

lemma Blind.improve {d : VF k R} (h : Blind d I) (ne : I ≠ ⊤) (c : Clean k I) :
    ∃ q : VF k R, (∀ x ∈ I, q x ∈ I) ∧ ∀ J, (Blind q J ↔ Blind d J) := by
  obtain ⟨e,u⟩ := c
  refine ⟨d - commut d e,fun x hx => ?_,fun J => ?_⟩
  · change d x - (d (e x) - e (d x)) ∈ I
    rw [sub_sub_eq_add_sub,add_sub_right_comm,← map_sub]
    exact add_mem (by simpa using d.low (n:=1) (u.eqn hx)) (u.mem _)
  · exact Blind.sub_iff (fun x _ => sub_mem (h _ (u.mem x)) (le_maximalIdeal ne (u.mem _)))

variable [IsLocalRing S]

section

variable {F : Type*} [FunLike F R S] [RingHomClass F R S] (p : F) [IsLocalHom p]

lemma map_mem_max {x} :
    p x ∈ maximalIdeal S ↔ x ∈ maximalIdeal R :=
  not_congr (isUnit_map_iff p x)

lemma map_ne : I.map p ≠ ⊤ ↔ I ≠ ⊤ := by
  refine ⟨mt (fun e => by rw [e,Ideal.map_top]),fun h e => ?_⟩
  have le : I.map p ≤ maximalIdeal S :=
    Ideal.map_le_iff_le_comap.mpr fun _ hx => (map_mem_max p).mpr (le_maximalIdeal h hx)
  exact Ideal.IsPrime.ne_top' (top_unique (e.ge.trans le))

lemma Blind.map {d : VF k R} {e : VF k S} (h : ∀ x, e (p x) = p (d x)) (ne : I ≠ ⊤) :
    Blind e (I.map p) ↔ Blind d I := by
  rw [Blind.span ((map_ne p).mpr ne) (show I.map p = Ideal.span (p '' I) from rfl)]
  simp only [Set.forall_mem_image,h,map_mem_max]
  rfl

end

lemma axes_quot [Fine k R] [Fine k S] {p : R →ₐ[k] S} [IsLocalHom p]
    (hp : Function.Surjective p) (kerle : ker p ≤ I) (ne : I ≠ ⊤) :
    Axes k (I.map p) (fun i => (W i).map p) u ↔ Axes k I W u := by
  simp only [Axes,map_ne]
  refine forall₃_congr fun t ht _ => exists_congr fun i => and_congr_right fun hi => ?_
  constructor
  · rintro ⟨e,b,r,z⟩
    obtain ⟨d,h⟩ := Along.lift hp (AlgHom.id k R) (e.pre p)
    have h (x) : e (p x) = p (d x) := (h x).symm
    exact ⟨d,(Blind.map p h ne).mp b, mt (Blind.map p h (ht i hi).2).mpr r,
      fun j hj n => (Blind.map p h (ht j hj).2).mp (z j hj n)⟩
  · rintro ⟨d,b,r,z⟩
    obtain ⟨q,m,g⟩ := (b.mono kerle).improve (ne_top_of_le_ne_top ne kerle)
      ((clean_ker_iff hp).mpr inferInstance)
    obtain ⟨e,h⟩ := Along.desc hp (v:=AlgHom.id k S) (q.post p) m
    have f {J} (n : J ≠ ⊤) : Blind e (J.map p) ↔ Blind d J :=
      (Blind.map p (d:=q) h n).trans (g _)
    exact ⟨e,(f ne).mpr b,mt (f (ht i hi).2).mp r,
      fun j hj n => (f (ht j hj).2).mpr (z j hj n)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
