module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Blow

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {k R S T ι : Type} [Field k] [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T]
    {p : R →ₐ[k] S}

def Loc (p : R →ₐ[k] S) : Prop :=
  letI := p.toAlgebra
  ∃ M : Submonoid R, IsLocalization M S

namespace Loc

lemma ext (h : Loc p) (a b : S →ₐ[k] T) (e : ∀ x, a (p x) = b (p x)) (y) :
    a y = b y := by
  let := p.toAlgebra
  obtain ⟨M,_⟩ := h
  have r : a.toRingHom = b.toRingHom := IsLocalization.ringHom_ext M (RingHom.ext e)
  exact DFunLike.congr_fun r y

lemma extend (h : Loc p) (d : Along p) :
    ∃ e : VF k S, ∀ x, e (p x) = d x := by
  let := p.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun _ => (p.commutes _).symm
  obtain ⟨M,_⟩ := h
  let a : S →ₐ[k] DualNumber S := IsLocalization.liftAlgHom (f:=d.dual)
    (fun y : M => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units S y))
  have m (x) : a (p x) = d.dual x := IsLocalization.lift_eq _ _
  refine ⟨Along.ofDual a (Loc.ext ⟨M,inferInstance⟩ ((forget k S).comp a) _
    (fun x => by rw [AlgHom.comp_apply,m]; rfl)), fun x => congrArg TrivSqZeroExt.snd (m x)⟩

lemma dext (h : Loc p) {q : S →ₐ[k] T} (a b : Along q)
    (e : ∀ x, a (p x) = b (p x)) (y) : a y = b y :=
  congrArg TrivSqZeroExt.snd
    (h.ext a.dual b.dual (fun x => TrivSqZeroExt.ext rfl (e x)) y)

lemma field (h : Loc p) (d : VF k R) :
    ∃ e : VF k S, ∀ x, e (p x) = p (d x) :=
  h.extend (d.post p)

lemma delta_map [Fine k R] (h : Loc p) (I : Ideal R) :
    (delta k I).map p = delta k (I.map p) :=
  ge_antisymm (delta_map_le p) (by
    apply map_delta_le
    intro d
    obtain ⟨e,z⟩ := h.field d
    exact ⟨e,fun x => (z x).symm⟩)

lemma frac (h : Loc p) {I : Ideal R} {y} (g : y ∈ I.map p) :
    ∃ a, IsUnit (p a) ∧ ∃ b ∈ I, y * p a = p b := by
  let := p.toAlgebra
  obtain ⟨M,_⟩ := h
  obtain ⟨⟨b,a⟩,e⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp g
  exact ⟨a,IsLocalization.map_units _ a,b,b.2,e⟩

lemma common (h : Loc p) [Finite ι] (I : ι → Ideal R) (y : ι → S)
    (g : ∀ i, y i ∈ (I i).map p) :
    ∃ a, IsUnit (p a) ∧ ∀ i, ∃ b ∈ I i, y i * p a = p b := by
  cases nonempty_fintype ι
  choose f u m using fun i => h.frac (g i)
  refine ⟨∏ i, f i, by rw [map_prod]; exact IsUnit.prod_iff.mpr (fun i _ => u i), fun i => ?_⟩
  obtain ⟨c,e⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  obtain ⟨b,r,z⟩ := m i
  exact ⟨b*c,Ideal.mul_mem_right _ _ r, by rw [e,map_mul,map_mul,← mul_assoc,z]⟩

lemma kill [IsNoetherianRing R] (h : Loc p) :
    ∃ a, IsUnit (p a) ∧ ∀ b, p b = 0 → a*b = 0 := by
  let := p.toAlgebra
  let I := RingHom.ker (algebraMap R S)
  obtain ⟨M,i⟩ := h
  have top : (col ⊥ I).map (algebraMap R S) = ⊤ := by
    rw [map_col_localization M (IsNoetherian.noetherian _), col_top,Ideal.map_bot,
      le_bot_iff,Ideal.map_eq_bot_iff_le_ker]
  obtain ⟨a,u,b,m,e⟩ := Loc.frac (p:=p) ⟨M,i⟩ (y:=1) (top.ge trivial)
  exact ⟨b,by rwa [← e,one_mul],mem_col.mp m⟩

lemma inject {r : R →ₐ[k] T} (h : Loc r) (g : T →ₐ[k] S)
    (zero : ∀ x, g (r x) = 0 → r x = 0) :
    Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro y e
  obtain ⟨a,u,b,_,m⟩ := h.frac (y:=y) (I:=⊤) (by rw [Ideal.map_top]; trivial)
  exact u.mul_left_cancel (by rw [mul_comm,m,mul_zero]; exact zero _ (by rw [← m,map_mul,e,zero_mul]))

end Loc

/-- Finite dual table. -/
def IdMatrix [DecidableEq ι] (f : ι → R) (d : ι → VF k R) : Prop :=
  ∀ i j, d i (f j) = if i = j then 1 else 0

lemma par_iff [Finite ι] [DecidableEq ι] (f : ι → R) :
    Par k f ↔ ∃ d : ι → VF k R, IdMatrix f d := by
  constructor
  · intro h
    choose d e using fun i => h (fun j => if i = j then 1 else 0)
    exact ⟨d,e⟩
  · rintro ⟨d,e⟩ g
    cases nonempty_fintype ι
    exact ⟨∑ i, g i • d i,fun j => by simp [e _ _]⟩

lemma Par.map [Finite ι] {f : ι → R} (h : Par k f)
    (p : R →ₐ[k] S) (g : ∀ d : VF k R, ∃ e : VF k S, ∀ x, e (p x) = p (d x)) :
    Par k (p ∘ f) := by
  classical
  obtain ⟨d,m⟩ := (par_iff _).mp h
  choose e z using fun i => g (d i)
  exact (par_iff _).mpr ⟨e,fun i j => by rw [Function.comp_apply,z,m]; split <;> simp⟩

private lemma spread_vf [Fine k R] [Finite ι] (h : Loc p) (d : ι → VF k S) :
    ∃ a, IsUnit (p a) ∧
      ∀ {T : Type} [CommRing T] [Algebra k T] (r : R →ₐ[k] T) (_ : Loc r)
        (q : T →ₐ[k] S), q.comp r = p → IsUnit (r a) →
        ∃ e : ι → VF k T, ∀ i y, d i (q y) = q (e i y) := by
  obtain ⟨t⟩ : Nonempty (Table k R) := Table.nonempty
  obtain ⟨a,u,g⟩ := h.common (fun _ => ⊤) (fun ij : ι × t.I => d ij.1 (p (t.f ij.2)))
    (fun _ => by rw [Ideal.map_top]; trivial)
  refine ⟨a,u,?_⟩
  rintro T _ _ r l q rfl ur
  have m (i j) : ∃ b, q b = d i (q (r (t.f j))) := by
    obtain ⟨x,_,z⟩ := g (i,j)

    obtain ⟨b,e⟩ := ur.dvd (a:=r x)
    exact ⟨b,u.mul_right_cancel (Eq.trans (by rw [AlgHom.comp_apply,← map_mul,mul_comm,← e]; rfl)
      z.symm)⟩
  choose b eq using m
  choose v ve using fun j => l.field (t.vf j)
  let e i := ∑ j, b i j • v j
  refine ⟨e,fun i => l.dext (q:=q) ((d i).pre q) ((e i).post q) (fun x => ?_)⟩
  change d i (q (r x)) = q ((e i) (r x))
  simp only [e,Along.sum_apply,Along.smul_apply,map_sum,map_mul,eq,ve]
  exact (t.repr ((d i).pre (q.comp r)) x).symm

private lemma spread_tuple [Fine k R] [Finite ι] (h : Loc p)
    (I : ι → Ideal R) {f : ι → S} (par : Par k f)
    (mem : ∀ i, f i ∈ (I i).map p) :
    ∃ a, IsUnit (p a) ∧
      ∀ {T : Type} [CommRing T] [Algebra k T] (r : R →ₐ[k] T) (_ : Loc r)
        (q : T →ₐ[k] S), q.comp r = p → IsUnit (r a) →
        ∃ b : ι → T, Par k b ∧ (∀ i, b i ∈ (I i).map r) ∧ q ∘ b = f := by
  classical
  have := Algebra.EssFiniteType.isNoetherianRing k R
  obtain ⟨x,xu,xg⟩ := h.kill
  obtain ⟨y,yu,yg⟩ := h.common I f mem
  obtain ⟨d,m⟩ := (par_iff _).mp par
  obtain ⟨z,zu,zg⟩ := spread_vf h d

  refine ⟨x*y*z,by rw [map_mul,map_mul]; exact (xu.mul yu).mul zu, ?_⟩
  rintro T _ _ r l q rfl u
  rw [map_mul,map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at u
  have inj := l.inject q (fun w e => u.1.1.mul_left_cancel
    (by rw [← map_mul,xg w e,map_zero,mul_zero]))
  have lift (i) : ∃ b ∈ (I i).map r, q b = f i := by
    obtain ⟨a,ma,e⟩ := yg i
    obtain ⟨b,g⟩ := u.1.2.dvd (a:=r a)
    refine ⟨b,(Ideal.unit_mul_mem_iff_mem _ u.1.2).mp (g ▸ Ideal.mem_map_of_mem _ ma),?_⟩
    exact yu.mul_right_cancel (by rw [e,AlgHom.comp_apply, AlgHom.comp_apply,← map_mul,mul_comm,g])
  choose b bm eq using lift
  obtain ⟨e,a⟩ := zg r l q rfl u.2
  exact ⟨b,(par_iff _).mpr ⟨e,fun i j => inj (by rw [← a,eq,m]; split <;> simp)⟩,bm, funext eq⟩

variable {X : Sch k}

abbrev ground (c : X.AffChart) : Algebra k c.S := c.a.toAlgebra

attribute [local instance] ground

variable {x : X.scheme.left}

def gr (c : X.AffChart) (m : x ∈ c.opens) : c.S →ₐ[k] X.stalk x :=
  { c.germ m with commutes' := DFunLike.congr_fun (c.germ_a m) }

lemma loc_gr (c : X.AffChart) (m : x ∈ c.opens) : Loc (gr c m) :=
  ⟨_,c.stalk_isLocalization m⟩

lemma chart_fine [Smooth X.scheme.hom] (c : X.AffChart) : Fine k c.S := by
  have : Algebra.Smooth k c.S := c.smooth
  exact ⟨⟩

lemma Idl.gr (I : Idl X) (c : X.AffChart) (m : x ∈ c.opens) :
    (I.val c.pt).map (gr c m) = I.st x := I.germ c m

open Sch.AffChart

private lemma shrink (c : X.AffChart) (m : x ∈ c.opens)
    (a : c.S) (h : IsUnit (gr c m a)) :
    ∃ (d : X.AffChart) (n : x ∈ d.opens) (r : c.S →ₐ[k] d.S),
      d ≤ c ∧ Loc r ∧ (gr d n).comp r = gr c m ∧ IsUnit (r a) ∧
      ∀ I : Idl X, (I.val c.pt).map r = I.val d.pt := by
  let d := c.away a
  have n : x ∈ d.opens := d.contains_localPt.mp
    ((c.contains_away_iff _ (c.contains_localPt.mpr m)).mpr h)
  have g : d ≤ c := c.away_le a
  let r : c.S →ₐ[k] d.S :=
    { res g with commutes' := DFunLike.congr_fun (res_a g) }
  refine ⟨d,n,r,g,?_,?_,?_,?_⟩

  · refine ⟨Submonoid.powers a, ?_⟩
    change letI := (res (c.away_le a)).toAlgebra; IsLocalization (Submonoid.powers a) (c.away a).S
    rw [c.res_away a]
    have : (algebraMap c.S (Localization.Away a)).toAlgebra = (inferInstance : Algebra c.S (Localization.Away a)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [this]
    exact (inferInstance : IsLocalization (Submonoid.powers a) (Localization.Away a))
  · have e := DFunLike.congr_fun (c.germ_res m g n)
    exact AlgHom.ext e
  · change IsUnit (res (c.away_le a) a)
    rw [c.res_away]
    exact IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away a) a
  · exact fun I => (I.nat _ _ (res_a g)).trans (congrArg I.val (map_res g))

variable [Smooth X.scheme.hom]

lemma par_spread [Finite ι] (I : ι → Idl X) {f : ι → X.stalk x}
    (par : Par k f) (mem : ∀ i, f i ∈ (I i).st x)
    {V : X.scheme.left.Opens} (v : x ∈ V) :
    ∃ (c : X.AffChart) (m : x ∈ c.opens) (b : ι → c.S),
      c.opens ≤ V ∧ Par k b ∧ (∀ i, b i ∈ (I i).val c.pt) ∧ gr c m ∘ b = f := by
  obtain ⟨c,m,g⟩ := Sch.exists_affChart_le v
  have := chart_fine c
  obtain ⟨a,u,t⟩ := spread_tuple (loc_gr c m) (fun i => (I i).val c.pt) par
    (fun i => by rw [Idl.gr]; exact mem i)
  obtain ⟨d,n,r,l,h,e,z,w⟩ := shrink c m a u

  obtain ⟨b,pr,mb,q⟩ := t r h _ e z
  simp only [w] at mb
  exact ⟨d,n,b, (show d.opens ≤ c.opens from l).trans g,pr,mb,q⟩

open Filter Topology

lemma par_nhds [Finite ι] (I : ι → Idl X) {f : ι → X.stalk x}
    (par : Par k f) (mem : ∀ i, f i ∈ (I i).st x) :
    ∀ᶠ y in 𝓝 x, ∃ f' : ι → X.stalk y, Par k f' ∧ (∀ i, f' i ∈ (I i).st y) ∧
      (∀ i, (I i).st x = Ideal.span {f i} → (I i).st y = Ideal.span {f' i}) := by
  obtain ⟨c,m,b,_,a,h,rfl⟩ := par_spread I par mem (V:=⊤) trivial
  have := chart_noeth c
  have eq (i) : ∀ᶠ y in 𝓝 x, ∀ n : y ∈ c.opens,
      (I i).st x = Ideal.span {gr c m (b i)} →
      (I i).st y ≤ Ideal.span {gr c n (b i)} := by
    by_cases e : (I i).st x = Ideal.span {gr c m (b i)}
    · filter_upwards [germ_le_nhds c (hp:=m) (I:=(I i).val c.pt) (J:=Ideal.span {b i})
        (IsNoetherian.noetherian _) (by rw [Ideal.map_span,Set.image_singleton,Idl.germ]; exact e.le)]
      rintro y ⟨n,p⟩ _ _
      rw [Ideal.map_span,Set.image_singleton,Idl.germ] at p
      exact p
    · exact Eventually.of_forall fun _ _ g => (e g).elim
  filter_upwards [c.opens.isOpen.mem_nhds m, eventually_all.2 eq] with y n e

  have mb (i) : gr c n (b i) ∈ (I i).st y :=
    (Idl.gr (I i) c n).le (Ideal.mem_map_of_mem _ (h i))
  exact ⟨_,a.map _ (loc_gr c n).field,mb,fun i w =>
    (e i n w).antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mb i)))⟩

lemma axes_nhds {W : ι → Idl X} {u : Set ι} (fin : u.Finite)
    (pr : ∀ i ∈ u, Principal ((W i).st x))
    (a : Axes k ⊥ (fun i => (W i).st x) u) :
    ∀ᶠ y in 𝓝 x, Axes k ⊥ (fun i => (W i).st y) u := by
  let s := {i ∈ u | x ∈ (W i).V}
  have : Finite s := (fin.subset (show s ⊆ u from fun _ => And.left)).to_subtype
  choose f e using fun i : s => pr i i.2.1
  have g : Axes k ⊥ (fun i : s => (W i).st x) Set.univ :=
    a.transfer (fun i j => i.val = j) (fun i _ _ => ⟨i,i.2.1,rfl,rfl⟩)
      (fun _ _ _ r t => Subtype.ext (r.trans t.symm))
  have sub : ∀ᶠ y in 𝓝 x, ∀ i ∈ u, y ∈ (W i).V → x ∈ (W i).V := by
    refine fin.eventually_all.mpr fun i _ => ?_
    by_cases h : x ∈ (W i).V
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [(W i).closed.isOpen_compl.mem_nhds h] with y p q using (p q).elim

  filter_upwards [par_nhds (fun i : s => W i) (g.par (fun i => i.2.2) e)
    (fun i => (e i).ge (Ideal.mem_span_singleton_self _)), sub]
  rintro y ⟨f',b,_,w⟩ m
  exact (b.axes fun i => w i (e i)).transfer (fun i j => i = j.val)
    (fun i p n => ⟨⟨i,p,m i p n⟩,trivial,rfl,rfl⟩) (fun _ _ _ r t => r.trans t.symm)

/-- Bound the dimension strictly by n. -/
def Level (n : ℕ) (X : Sch k) : Prop :=
  ∀ x (f : Fin n → X.stalk x), ¬ Par k f

lemma Loc.bound [Nontrivial S] (h : Loc p) (t : Table k R) {n : ℕ}
    {f : Fin n → S} (a : Par k f) : n ≤ Fintype.card t.I := by
  choose v e using fun i => h.field (t.vf i)
  rw [← Fintype.card_fin n]
  refine card_le_of_surjective S ((LinearMap.pi (fun i => Along.eval (AlgHom.id k S) (f i))).comp
    (Fintype.linearCombination S v)) (fun g => ?_)
  obtain ⟨d,z⟩ := a g
  refine ⟨fun i => d (p (t.f i)),funext fun i => ?_⟩
  rw [LinearMap.comp_apply,Fintype.linearCombination_apply]
  change (∑ j, d (p (t.f j)) • v j) (f i) = g i
  exact (h.dext _ d (fun x => by
    simp only [Along.sum_apply,Along.smul_apply,e]
    exact t.repr (d.pre p) x) (f i)).trans (z i)

lemma exists_level [QuasiCompact X.scheme.hom] : ∃ n, Level n X := by
  obtain ⟨m,g⟩ := uniform (fun m x => ∀ n (f : Fin n → X.stalk x), Par k f → n ≤ m)
    (fun x => by
      obtain ⟨c,h⟩ := X.exists_affChart x
      have := chart_fine c
      obtain ⟨t⟩ : Nonempty (Table k c.S) := Table.nonempty
      refine ⟨Fintype.card t.I,?_⟩
      filter_upwards [c.opens.isOpen.mem_nhds h] with y r n f
      exact (loc_gr c r).bound t)
    (fun i j => ⟨max i j,fun _ w n f a => le_max_iff.mpr (w.imp (· n f a) (· n f a))⟩)

  exact ⟨m+1,fun x f a => Nat.not_succ_le_self m (g x _ f a)⟩

private lemma rise [IsLocalRing R] [IsLocalRing S] [IsLocalHom p] [Fine k R]
    (sur : Function.Surjective p) {n : ℕ} {f : Fin n → S} (a : Par k f)
    (detect : ∃ d : VF k R, ¬ Blind d (RingHom.ker p)) :
    ∃ b : Fin (n+1) → R, Par k b := by
  classical
  obtain ⟨d,c⟩ := detect
  unfold Blind at c
  push Not at c
  obtain ⟨x,g,u⟩ := c
  choose y e using fun i => sur (f i)
  refine ⟨Fin.cons x y, par_of_pivots fun s ne => ?_⟩
  by_cases h : ∃ i, Fin.succ i ∈ s
  · obtain ⟨i,hi⟩ := h
    obtain ⟨w,m⟩ := a (fun j => if j = i then 1 else 0)
    obtain ⟨v,z⟩ := Along.lift sur (AlgHom.id _ _) (w.pre p)
    change ∀ x, p (v x) = w (p x) at z
    refine ⟨_,hi,v,?_,fun j _ l => ?_⟩
    · rw [Fin.cons_succ, ← map_mem_max p, z,e,m,_root_.ite_eq_left rfl]
      exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one
    rw [← map_mem_max p,z]
    cases j using Fin.cases with
    | zero => rw [Fin.cons_zero,RingHom.mem_ker.mp g,map_zero]; exact zero_mem _
    | succ j => rw [Fin.cons_succ,e,m,_root_.ite_eq_right (mt (congrArg _) l)]; exact zero_mem _

  · have only (i) (hi : i ∈ s) : i = 0 := by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact (h ⟨i,hi⟩).elim
    obtain ⟨i,hi⟩ := ne
    rw [only i hi] at hi
    exact ⟨0,hi,d,u, fun j hj n => (n (only j hj)).elim⟩

variable {n : ℕ} {Y : Sch k} {I : Idl X} {u : Y ⟶ X}

lemma Level.closed (h : Level (n+1) X) (g : Defines I u)
    (z : ∀ x ∈ I.V, ∃ d : VF k (X.stalk x), ¬ Blind d (I.st x)) : Level n Y := by
  intro y f a
  obtain ⟨b,r⟩ := rise (g.surj rfl) a (by rw [g.ker]; exact z _ (g.mem y))
  exact h _ b r

section
omit [Smooth X.scheme.hom]

lemma Loc.bij (h : Function.Bijective p) : Loc p := by
  let := p.toAlgebra
  refine ⟨⊥,(isLocalization_iff _ _).mpr ⟨?_,?_,fun e => ⟨1, by rw [h.1 e]⟩⟩⟩
  · rintro ⟨y,m⟩; change y = 1 at m; subst y; simp
  · intro y
    obtain ⟨x,rfl⟩ := h.2 y
    exact ⟨⟨x,1⟩, by simp; rfl⟩

lemma Level.restrict (h : Level n X) (u : Y ⟶ X) [Op u] :
    Level n Y := by
  intro y f a
  let e := AlgEquiv.ofBijective _ (sm_open u (q:=y) rfl)
  exact h (im u y) _ (a.map e.symm.toAlgHom (Loc.bij e.symm.bijective).field)

lemma Level.empty (h : Level 0 X) (x : X.scheme.left) : False :=
  h x Fin.elim0 (fun _ => ⟨0, fun i => i.elim0⟩)

end

lemma Level.dense (h : Level n Y) (u : Y ⟶ X) [Op u] (dense : DenseRange (im u)) :
    Level n X := by
  intro x f a
  obtain ⟨_,⟨b,g,_⟩,y,rfl⟩ := mem_closure_iff_nhds.mp (dense x) _
    (par_nhds (fun _ => ⊤) a (fun _ => trivial))
  exact h y _ (g.map _ (Loc.bij (sm_open u rfl)).field)

variable [CharZero k]

lemma gen_out (m : I.st x ≠ ⊥) : ∃ z, z ⤳ x ∧ z ∉ I.V := by
  have := domain k (R:=X.stalk x)
  let r := algebraMap (X.stalk x) (FractionRing (X.stalk x))
  refine ⟨_, Sch.specializes_support_map_localPt r rfl,fun h => ?_⟩
  have a := (I.support _).mpr h
  rw [← I.nat] at a
  have e := (Ideal.eq_bot_or_top _).resolve_right a
  rw [Ideal.map_eq_bot_iff_le_ker,
    (RingHom.injective_iff_ker_eq_bot r).mp (IsFractionRing.injective ..)] at e
  exact m (bot_unique e)

lemma Idl.Cartier.dense (h : I.Cartier) : Dense (I.V)ᶜ := by
  intro x
  obtain ⟨_,e,r⟩ := h x
  obtain ⟨z,s,n⟩ := gen_out (I:=I) (x:=x)
    (by rw [e]; simpa using r.ne_zero)
  exact s.mem_closed isClosed_closure (subset_closure n)

omit [Smooth X.scheme.hom] in
lemma Level.blow [Smooth Y.scheme.hom] (h : Level n X) (g : IsBlow I u) :
    Level n Y := by
  obtain ⟨_,j,_,e⟩ := exists_op I.closed.isOpen_compl
  obtain ⟨l,s⟩ := g.away (v:=j) ((I.unit _).mpr (fun _ => e.subset (Set.mem_range_self _)))
  have := op_pb s
  exact (h.restrict j).dense l (g.exc.dense.mono (fun y n =>
    (mem_pb s y).mpr (e.ge (mt (I.mem_pull u y).mpr n))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
