module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Variance

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

variable {k R S : Type} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] {I J : Ideal R} {r : ℕ}

open IsLocalRing

/-- Certifies rank ≥ r of the equations. -/
structure Grid (k : Type) [Field k] [Algebra k R] (r : ℕ) (I : Ideal R) where
  f : Fin r → R
  mem : ∀ i, f i ∈ I
  d : Fin r → VF k R
  eq : IdMatrix f d

namespace Grid

variable (a b : Grid k r I)

def panel := Ideal.span (Set.range a.f)

lemma sub : a.panel ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr a.mem)

lemma par : Par k a.f := (par_iff _).mpr ⟨_,a.eq⟩

def K : Ideal R where
  carrier := {x | x ∈ I ∧ ∀ i, a.d i x ∈ I}
  zero_mem' := by simp
  add_mem' hx hy := ⟨add_mem hx.1 hy.1,fun i => by rw [map_add]; exact add_mem (hx.2 i) (hy.2 i)⟩
  smul_mem' c _ hx := ⟨Ideal.mul_mem_left _ c hx.1,fun i => by
    rw [smul_eq_mul,Along.mul]
    exact add_mem (Ideal.mul_mem_left _ _ (hx.2 i)) (Ideal.mul_mem_right _ _ hx.1)⟩

lemma k_sub : a.K ≤ I := fun _ h => h.1

def H := I ⊔ delta k a.K

/-- Residual ideal. Independent of grid, behaves in codimension r
as quadratic, and has independent linear part where the rank increases. -/
def residual := a.K ⊔ I * a.H

lemma le : a.residual ≤ I := sup_le a.k_sub _root_.Ideal.mul_le_left

lemma high : I ≤ a.H := le_sup_left

lemma delta_sub : Resolve.delta k a.residual ≤ a.H := by
  refine delta_le (a.le.trans a.high) (fun d x hx => ?_)
  obtain ⟨u,h,v,g,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  refine add_mem ((show Resolve.delta k a.K ≤ a.H from le_sup_right) (delta_mem d h)) ?_
  simpa using d.low (n:=1)
    (show v ∈ a.H^(1+1) by rw [sq]; exact Ideal.mul_mono a.high le_rfl g)

private def lift (c : Fin r → R) := ∑ i, a.f i * c i

private lemma lift_panel (c) : a.lift c ∈ a.panel :=
  sum_mem (fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩))

private lemma dlift (c) (i) : a.d i (a.lift c) - c i ∈ I := by
  simp [lift,Along.mul,a.eq _ _, Finset.sum_add_distrib]
  exact sum_mem (fun i _ => Ideal.mul_mem_right _ _ (a.mem i))

private lemma split {x} (hx : x ∈ I) :
    x - a.lift (fun i => a.d i x) ∈ a.K :=
  ⟨sub_mem hx (a.sub (a.lift_panel _)),fun i => by rw [map_sub]; rw [← neg_sub]; exact neg_mem (a.dlift _ i)⟩

lemma of_response {x} (hx : x ∈ I) (d : ∀ i, a.d i x ∈ a.H) :
    x ∈ a.residual :=
  Submodule.mem_sup.mpr ⟨_,a.split hx,_,sum_mem
    (fun i _ => Ideal.mul_mem_mul (a.mem i) (d i)), sub_add_cancel ..⟩

private def rows (h : I ≤ J) : I →ₗ[R] (Fin r → R ⧸ J) where
  toFun x i := Ideal.Quotient.mk _ (a.d i x)
  map_add' x y := by ext; simp
  map_smul' z x := by
    ext
    simp [Along.mul,Ideal.Quotient.eq_zero_iff_mem.mpr (h x.property)]
    rfl

private lemma sur (h : I ≤ J) : Function.Surjective (a.rows h) := by
  intro y
  choose c hc using fun i => Ideal.Quotient.mk_surjective (y i)
  exact ⟨⟨_,a.sub (a.lift_panel c)⟩,funext fun i =>
    (Ideal.Quotient.eq.mpr (h (a.dlift c i))).trans (hc i)⟩

private lemma ker (h : I ≤ J) (x : I) :
    x ∈ LinearMap.ker (a.rows h) ↔ ∀ i, a.d i x ∈ J :=
  LinearMap.mem_ker.trans (funext_iff.trans (forall_congr' fun _ => Ideal.Quotient.eq_zero_iff_mem))

private lemma reverse {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module.Finite R N]
    (f g : M →ₗ[R] N) (s : Function.Surjective g)
    (l : f.ker ≤ g.ker) : g.ker ≤ f.ker := by
  have i := OrzechProperty.injective_of_surjective_of_injective
    (f.ker.liftQ f le_rfl) (f.ker.liftQ g l)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    (fun y => by obtain ⟨x,rfl⟩ := s y; exact ⟨Submodule.Quotient.mk x,rfl⟩)
  exact fun _ hx => (Submodule.Quotient.mk_eq_zero _).mp
    (i (by rw [map_zero]; exact LinearMap.mem_ker.mp hx))

private lemma compare : b.residual ≤ a.residual := by
  have k := reverse (a.rows a.high) (b.rows a.high) (b.sur _)
    (fun x hx => (b.ker _ _).mpr fun i => a.delta_sub
      (delta_mem _ (a.of_response x.2 ((a.ker _ _).mp hx))))
  have l : b.K ≤ a.residual := fun x hx =>
    a.of_response hx.1 ((a.ker _ ⟨x,hx.1⟩).mp
      (k ((b.ker _ _).mpr (fun i => a.high (hx.2 i)))))
  have g : b.H ≤ a.H := sup_le a.high ((delta_mono l).trans a.delta_sub)
  exact sup_le l ((Ideal.mul_mono le_rfl g).trans le_sup_right)

lemma residual_eq : a.residual = b.residual := le_antisymm (b.compare a) (a.compare b)

lemma full (e : a.panel = I) : delta k a.residual ≤ I := by
  let u := ∑ i, a.f i • a.d i
  have h : Euler I u :=
    Euler.of_span _ e (fun x => by
      simp only [u, Along.sum_apply,Along.smul_apply]
      exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (a.mem i))
      (by rintro _ ⟨i,rfl⟩; simp [u,a.eq _ _])
  have le : a.K ≤ I^(1+1) := by
    intro x hx
    refine sub_add_cancel x (u x) ▸ add_mem (h.eqn hx.1) ?_
    simp only [u, Along.sum_apply,Along.smul_apply]
    rw [sq]
    exact sum_mem fun i _ => Ideal.mul_mem_mul (a.mem i) (hx.2 i)
  exact a.delta_sub.trans (sup_le le_rfl (by simpa using delta_low (k:=k) le))

lemma spans [IsLocalRing R] [Fine k R]
    (ne : I ≠ ⊤) (c : Clean k I) (l : delta k a.residual ≠ ⊤) :
    a.panel = I := by
  have := noeth k (R:=R)
  obtain ⟨u,h⟩ := c
  obtain ⟨t⟩ : Nonempty (Table k R) := Table.nonempty
  have le := le_maximalIdeal l
  have low : a.K ≤ maximalIdeal R * I := by
    intro x hx
    rw [← sub_add_cancel x (u x)]
    refine add_mem (?_ : x-u x ∈ _) ?_
    · exact (show I^2 ≤ _ by rw [sq]; exact Ideal.mul_mono (le_maximalIdeal ne) le_rfl)
        (h.eqn hx.1)
    · rw [← t.repr u x,mul_comm (maximalIdeal _)]
      exact sum_mem fun i _ =>
        Ideal.mul_mem_mul (h.mem _) (le (delta_mem _ ((show a.K ≤ a.residual from le_sup_left) hx)))
  refine le_antisymm a.sub (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge (fun x hx => Submodule.mem_sup.mpr ?_))
  exact ⟨_,a.lift_panel _,_, low (a.split hx), add_sub_cancel ..⟩

def live := I ⊔ col a.panel I

section

variable [CharZero k] [IsLocalRing R] [Fine k R]

private lemma prime (c : Clean k I) (ne : I ≠ ⊤) : I.IsPrime := by
  have := (Ideal.Quotient.nontrivial_iff ..).mpr ne
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have s := Ideal.Quotient.mkₐ_surjective k I
  have := (clean_ker_iff s).mp (show Clean k (RingHom.ker (Ideal.Quotient.mk I)) by rwa [Ideal.mk_ker])
  have := Algebra.EssFiniteType.of_surjective _ s
  have : Fine k (R ⧸ I) := ⟨⟩
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (domain k)

open scoped Classical in
lemma live_eq (n : I ≠ ⊤) :
    a.live = if a.panel = I then ⊤ else I := by
  rw [live]
  split
  next h => rw [col_top.mpr h.ge,sup_top_eq]
  next h =>
    have p := prime a.par.clean (ne_top_of_le_ne_top n a.sub)
    rw [sup_eq_left]
    intro x hx
    refine a.sub (by_contra fun g => h (le_antisymm a.sub fun y hy => ?_))
    exact (p.mem_or_mem (mem_col.mp hx y hy)).resolve_left g

omit [CharZero k] in
private lemma panel_full (n : I ≠ ⊤) (e : a.panel = I) : b.panel = I :=
  b.spans n (e ▸ a.par.clean)
    (by rw [b.residual_eq a]; exact ne_top_of_le_ne_top n (a.full e))

lemma live_unique (n : I ≠ ⊤) : a.live = b.live := by
  rw [a.live_eq n,b.live_eq n]
  exact if_congr ⟨a.panel_full b n,b.panel_full a n⟩ rfl rfl

end

lemma square : I*I ≤ a.K := by
  intro x hx
  refine ⟨_root_.Ideal.mul_le_left hx,fun i => ?_⟩
  simpa using (a.d i).low (n:=1) (show x ∈ I^(1+1) by rw [sq]; exact hx)

lemma residual_unit (e : I = ⊤) : a.residual = ⊤ :=
  top_unique (le_trans (by rw [e]; simp) (a.square.trans le_sup_left))

private lemma K_map {p : R →ₐ[k] S} (h : Loc p) (b : Grid k r (I.map p))
    (g : ∀ i x, b.d i (p x) = p (a.d i x)) : a.K.map p = b.K := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (fun x hx =>
    ⟨Ideal.mem_map_of_mem p hx.1,fun i => by rw [g]; exact Ideal.mem_map_of_mem p (hx.2 i)⟩))
    (fun y hy => ?_)
  obtain ⟨c,u,x,m,e⟩ := h.frac hy.1
  have m' : p x ∈ b.K := e ▸ Ideal.mul_mem_right _ _ hy

  rw [← Ideal.mul_unit_mem_iff_mem _ u,e,
    ← sub_add_cancel x (a.lift (fun i => a.d i x)),map_add]
  refine add_mem (Ideal.mem_map_of_mem p (a.split m)) (Ideal.map_mono a.square ?_)
  rw [Ideal.map_mul,lift,map_sum]
  exact sum_mem fun i _ => by
    rw [map_mul, ← g]; exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem p (a.mem i)) (m'.2 i)

lemma map [Fine k R] {p : R →ₐ[k] S} (h : Loc p)
    {J : Ideal S} (e : I.map p = J) :
    ∃ b : Grid k r J, a.live.map p = b.live ∧ a.residual.map p = b.residual := by
  subst J
  choose d g using fun i => h.field (a.d i)
  let b : Grid k r (I.map p) :=
    ⟨p ∘ a.f, fun i => Ideal.mem_map_of_mem p (a.mem i), d,
      fun i j => by rw [Function.comp_apply,g,a.eq]; split <;> simp⟩
  have l : a.panel.map p = b.panel := by rw [panel,Ideal.map_span, ← Set.range_comp]; rfl
  refine ⟨b, ?_,?_⟩
  · have := noeth k (R:=R)
    rw [live,live,Ideal.map_sup, ← l]
    let := p.toAlgebra
    obtain ⟨M,_⟩ := h
    exact congrArg (_ ⊔ ·) (map_col_localization M (IsNoetherian.noetherian _))
  · simp only [residual,H,Ideal.map_sup,Ideal.map_mul,h.delta_map,a.K_map h b g]

private lemma find_gain [IsLocalRing S]
    {p : R →ₐ[k] S} {e} (c : Carries p e)
    {U V : Ideal S} (u : Transforms p e 1 I U)
    (v : Transforms p e 2 a.residual V)
    (n : U ≠ ⊤) (low : ¬ V ≤ maximalIdeal S ^ 2) :
    ∃ x ∈ a.K, ∃ z ∈ V, z * e^2 = p x ∧ z ∉ maximalIdeal S ^ 2 := by
  let m := maximalIdeal S
  by_contra! h
  have l : a.K.map p ≤ m^2 * Ideal.span {e^2} := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    obtain ⟨z,m,g⟩ := v.of ((show a.K ≤ a.residual from le_sup_left) hx)
    exact Ideal.mem_comap.mpr (Ideal.mem_mul_span_singleton.mpr ⟨_,h _ hx _ m g,g⟩)
  have i : I.map p ≤ m * Ideal.span {e} :=
    u.le.trans (Ideal.mul_mono (le_maximalIdeal n) (by rw [pow_one]))
  have j : a.H.map p ≤ m * Ideal.span {e} := by
    rw [H,Ideal.map_sup]
    refine sup_le i ((c.delta_le (n:=1) l).trans (Ideal.mul_mono ?_ (by rw [pow_one])))
    simpa using delta_low (k:=k) (n:=1) (I:=m) le_rfl
  have cart : Cart (Ideal.span {e^2}) := ⟨_,rfl,c.reg.pow 2⟩
  apply low
  rw [← cart.cancel,← v, residual,Ideal.map_sup,Ideal.map_mul]
  refine sup_le l ((Ideal.mul_mono i j).trans ?_)
  rw [← sq,mul_pow, Ideal.span_singleton_pow]

/-- The rank gain. If after transformation the residual has order 1,
then adding those transformed residual equations raises the rank. -/
lemma gain [CharZero k] [IsLocalRing S] [Fine k S]
    {p : R →ₐ[k] S} {e} (c : Carries p e)
    {U V : Ideal S} (u : Transforms p e 1 I U)
    (v : Transforms p e 2 a.residual V)
    (n : U ⊔ V ≠ ⊤) (low : ¬ V ≤ maximalIdeal S ^ 2) :
    Nonempty (Grid k (r+1) (U ⊔ V)) := by
  have um := (show U ≤ _ from le_sup_left).trans (le_maximalIdeal n)
  have vm := (show V ≤ _ from le_sup_right).trans (le_maximalIdeal n)
  obtain ⟨x,hx,z,hz,g,h⟩ := a.find_gain c u v
    (ne_top_of_le_ne_top n le_sup_left) low
  choose y m w using fun j => u.of (a.mem j)
  let f : Fin (r+1) → S := Fin.cases z y
  suffices hp : Par k f by
    obtain ⟨_,e⟩ := (par_iff _).mp hp
    exact ⟨⟨f,Fin.cases (by simpa [f] using Submodule.mem_sup_right hz)
      (fun j => by simp only [f,Fin.cases_succ]; exact Submodule.mem_sup_left (m j)),_,e⟩⟩
  refine par_of_pivots fun t ne => ?_
  by_cases b : ∃ i : Fin r, i.succ ∈ t
  · obtain ⟨i,hi⟩ := b
    obtain ⟨d,q⟩ := c.lift (a.d i)

    have eq (j : Fin r) : d (f j.succ) ∈ maximalIdeal S ↔ j ≠ i := by
      obtain ⟨s,e⟩ := q.deriv c.reg (n:=0) (w j)
      rw [pow_zero,mul_one,a.eq] at e
      simp only [f,Fin.cases_succ]
      rw [← Submodule.add_mem_iff_left _ (Ideal.mul_mem_right s _ (um (m j))),e]
      split
      · subst j; simp [Ideal.IsPrime.one_notMem]
      · simp_all only [map_zero,zero_mem,ne_eq,eq_comm,not_false_eq_true]
    refine ⟨_,hi,d,mt (eq i).mp (by simp),fun l => ?_⟩
    cases l using Fin.cases with
    | succ j => exact fun _ n => (eq j).mpr (mt (congrArg _) n)
    | zero =>
      intro _ _
      simp only [f,Fin.cases_zero]
      obtain ⟨s,j⟩ := q.deriv c.reg (n:=1) g
      rw [← Submodule.add_mem_iff_left _ (Ideal.mul_mem_right s _ (vm hz))]
      apply um
      rw [u.span c.reg]
      exact Ideal.subset_span ⟨_,hx.2 i,j⟩
  · have eq i (m : i ∈ t) : i = 0 := by
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (b ⟨j,m⟩).elim
    obtain ⟨i,m⟩ := ne
    obtain rfl := eq i m
    obtain ⟨d,n⟩ := detect k (a:=0) (by simpa using vm hz) h
    exact ⟨_,m,d,by simpa [f] using n,fun j g n => (n (eq j g)).elim⟩

end Grid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
