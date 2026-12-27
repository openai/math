module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Spreading

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {X Y : Sch k}

/-- Working stage, typeclass for convenience. -/
class Nice (X : Sch k) : Prop where
  smooth : Smooth X.scheme.hom
  qp : QProj X

attribute [scoped instance] Nice.smooth

scoped instance [Nice X] : QuasiCompact X.scheme.hom := qp_qc Nice.qp

scoped instance [Nice X] : IsSeparated X.scheme.hom := Nice.qp.separated

scoped instance [Nice X] : AlgebraicGeometry.IsNoetherian X.scheme.left := by
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  exact ⟨⟩

lemma Nice.op [Nice X] (u : Y ⟶ X) [Op u] : Nice Y :=
  ⟨by rw [← Over.w u.scheme]; infer_instance, Nice.qp.of_immersion u⟩

lemma Nice.cut [Nice X] {I : Idl X} (h : I.Neat) :
    ∃ (Y : Sch k) (_ : Nice Y) (u : Y ⟶ X), Defines I u := by
  obtain ⟨Y,u,d⟩ := I.zero Nice.qp
  have := d.closed
  exact ⟨Y,⟨d.smooth.mpr h, Nice.qp.of_immersion u⟩,u,d⟩

namespace Idl

variable {I J : Idl X} {x : X.scheme.left} {n : ℕ}

/-- Order at point (in smooth case). -/
def ord (I : Idl X) (x) := vord _ (I.st x)

/-- Cosupport when marked with n. -/
def bad (I : Idl X) (n : ℕ) : Set X.scheme.left := {x | n ≤ I.ord x}

lemma ord_anti (h : I ≤ J) (x) : J.ord x ≤ I.ord x := vord_anti (h x)

lemma ord_zero : I.ord x = 0 ↔ x ∉ I.V := by rw [ord,vord_zero,not_mem]

lemma ord_pos : 1 ≤ I.ord x ↔ x ∈ I.V := by
  rw [← not_iff_not, ← ord_zero]
  cases I.ord x with
  | top => simp
  | coe n => cases n <;> simp

@[simp] lemma ord_sup (I J : Idl X) (x) : (I ⊔ J).ord x = min (I.ord x) (J.ord x) := vord_sup

@[simp] lemma ord_bot (x) : (⊥ : Idl X).ord x = ⊤ :=
  top_unique (en_le fun _ _ => le_vord.mpr bot_le)

@[simp] lemma ord_unit (x) : (⊤ : Idl X).ord x = 0 := vord_zero.mpr rfl

lemma ord_bound : I.ord x ≤ n ↔ x ∉ I.bad (n+1) := en_small

lemma mem_bad : x ∈ I.bad n ↔ n ≤ I.ord x := Iff.rfl

lemma bad_zero (I : Idl X) : I.bad 0 = Set.univ := by ext; simp [mem_bad]

lemma bad_one (I : Idl X) : I.bad 1 = I.V := Set.ext fun _ => ord_pos

lemma bad_anti (h : I ≤ J) : J.bad n ⊆ I.bad n :=
  fun x z => le_trans z (ord_anti h x)

lemma bad_lower {m} (h : m ≤ n) : I.bad n ⊆ I.bad m :=
  fun _ z => le_trans (Nat.cast_le (α:=ℕ∞) |>.mpr h) z

lemma bad_bot : (⊥ : Idl X).bad n = Set.univ := by ext; simp [mem_bad]

lemma bad_sup (I J : Idl X) (n : ℕ) : (I ⊔ J).bad n = I.bad n ∩ J.bad n := by
  ext; simp [mem_bad]

lemma mem_bad_iSup {ι : Sort*} (f : ι → Idl X) :
    x ∈ (⨆ i, f i).bad n ↔ ∀ i, x ∈ (f i).bad n := by
  simp [mem_bad,ord,le_vord]

lemma ord_pull_le (I : Idl X) (u : Y ⟶ X) (y) :
    I.ord (im u y) ≤ (I.pull u).ord y := by
  rw [ord,ord,st_pull I u rfl]
  have : IsLocalHom (sm u (q:=y) rfl).toRingHom := ⟨(inferInstance : IsLocalHom (sm u rfl)).1⟩
  exact vord_map_le _

lemma bad_pull (I : Idl X) (u : Y ⟶ X) {y} (m : im u y ∈ I.bad n) :
    y ∈ (I.pull u).bad n := le_trans m (ord_pull_le ..)

lemma ord_open (I : Idl X) (u : Y ⟶ X) [Op u] (y) :
    (I.pull u).ord y = I.ord (im u y) := by
  refine le_antisymm ?_ (ord_pull_le ..)
  rw [ord, ord, st_pull I u rfl]
  let e := AlgEquiv.ofBijective _ (sm_open u (q:=y) rfl)
  let q := e.symm.toAlgHom
  have b : Function.Bijective q := e.symm.bijective
  have := IsLocalHom.of_surjective q.toRingHom b.2
  refine (vord_map_le q.toRingHom).trans_eq (congrArg _ ?_)
  erw [Ideal.map_mapₐ _ q, show q.comp (sm u rfl) = .id _ _ from AlgHom.ext e.left_inv]
  exact Ideal.map_id _

lemma bad_open (I : Idl X) (u : Y ⟶ X) [Op u] (y) :
    y ∈ (I.pull u).bad n ↔ im u y ∈ I.bad n := by rw [mem_bad,mem_bad,ord_open]

lemma ord_top [Nice X] : I.ord x = ⊤ ↔ I.st x = ⊥ :=
  have := stalk_noeth x
  vord_top

attribute [local instance] ground

variable [Nice X]

lemma diff_exists (I : Idl X) : ∃ J : Idl X, ∀ x, J.st x = delta k (I.st x) := by
  refine Patch.realized (fun x => ?_) Nice.qp
  obtain ⟨c,m⟩ := X.exists_affChart x
  have := chart_fine c
  exact ⟨c,m,delta k (I.val c.pt), fun y n => ((loc_gr c n).delta_map _).trans
    (by rw [Idl.gr])⟩

def diff (I : Idl X) : Idl X := (diff_exists I).choose

lemma st_diff (I : Idl X) (x) : I.diff.st x = delta k (I.st x) := (diff_exists I).choose_spec x

lemma le_diff (I : Idl X) : I ≤ I.diff :=
  fun _ => by rw [st_diff]; exact le_delta

lemma diff_mono : Monotone (diff (X:=X)) := fun _ _ h x => by
  rw [st_diff,st_diff]
  exact delta_mono (h x)

lemma diff_iSup {ι : Sort*} (I : ι → Idl X) :
    (⨆ i, I i).diff = ⨆ i, (I i).diff := by
  refine le_antisymm (fun x => ?_) (iSup_le fun i => diff_mono (le_iSup _ i))
  rw [st_diff,st_iSup,st_iSup]
  simp only [st_diff]
  rw [Ideal.iSup_eq_span]
  refine delta_span_le ?_ ?_
  · intro y g
    obtain ⟨i,m⟩ := Set.mem_iUnion.mp g
    exact le_iSup (fun i => delta k ((I i).st x)) i (le_delta m)
  · intro d y g
    obtain ⟨i,m⟩ := Set.mem_iUnion.mp g
    exact le_iSup (fun i => delta k ((I i).st x)) i (delta_mem d m)

lemma diff_bot : (⊥ : Idl X).diff = ⊥ := by
  simpa [iSup_of_empty] using diff_iSup (fun i : Empty => (⊥ : Idl X))

lemma diff_pull_le [Nice Y] (u : Y ⟶ X) (I : Idl X) :
    (I.pull u).diff ≤ I.diff.pull u := fun y => by
  rw [st_diff, st_pull I u rfl, st_pull I.diff u rfl, st_diff]
  exact delta_map_le _

variable [CharZero k]

lemma bad_diff (h : 0 < n) (I : Idl X) : I.diff.bad n = I.bad (n+1) :=
  Set.ext fun _ => by rw [mem_bad,ord,st_diff,vord_delta _ h]; rfl

lemma bad_iter (h : 0 < n) (m : ℕ) (I : Idl X) :
    (diff^[m] I).bad n = I.bad (n+m) := by
  induction m generalizing I with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply,ih,bad_diff (by omega),Nat.add_assoc]

lemma closed_bad (I : Idl X) (n : ℕ) : IsClosed (I.bad n) := by
  cases n with
  | zero => rw [bad_zero]; exact isClosed_univ
  | succ n =>
    rw [Nat.add_comm, ← bad_iter Nat.one_pos,bad_one]
    exact closed _

@[simp] lemma ord_mul (I J : Idl X) (x) : (I*J).ord x = I.ord x + J.ord x :=
  vord_mul k _ _

lemma ord_pow (I : Idl X) (x) (m : ℕ) : (I^m).ord x = m • I.ord x :=
  vord_pow k _ _

lemma bad_pow (I : Idl X) {m : ℕ} (h : 0 < m) (n : ℕ) :
    (I^m).bad (m*n) = I.bad n := by
  ext x
  rw [mem_bad,mem_bad,ord_pow,nsmul_eq_mul]
  cases I.ord x with
  | top => simp [ENat.mul_top, h.ne']
  | coe k =>
    rw [← _root_.ENat.natCast_mul, _root_.ENat.natCast_le_natCast,_root_.ENat.natCast_le_natCast]
    exact Nat.mul_le_mul_left_iff h

lemma Neat.le (h : J.Neat) (m : J.V ⊆ I.V) : I ≤ J := by
  obtain ⟨Y,_,u,d⟩ := Nice.cut h
  exact (d.le _).mpr (of_V _ (fun y => (I.mem_pull u y).mpr (m (d.mem y))))

lemma Neat.power (h : J.Neat) (m : J.V ⊆ I.bad n) : I ≤ J^n := by
  induction n generalizing I with
  | zero => rw [pow_zero,one_eq]; exact le_top
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | p
    · rw [bad_one] at m
      rw [pow_one]
      exact h.le m
    rw [← bad_diff p] at m
    intro x
    exact ((h x).delta_high p).mp (by rw [← st_diff]; exact ih m x)

open Filter Topology

lemma bounded (I : Idl X) : ∃ n : ℕ, ∀ x, I.ord x ≤ n ∨ I.ord x = ⊤ := by
  refine uniform _ (fun x => ?_) ?_
  · cases e : I.ord x with
    | top =>
      refine ⟨0,?_⟩
      filter_upwards [nhds (I:=I) (J:=⊥) (ord_top.mp e).le] with y h
      exact Or.inr (ord_top.mpr (bot_unique h))
    | coe n =>
      refine ⟨n,?_⟩
      filter_upwards [(closed_bad I _).isOpen_compl.mem_nhds (ord_bound.mp e.le)] with y h
      exact Or.inl (ord_bound.mpr h)
  · exact fun i j => ⟨max i j,fun _ => Or.rec
      (Or.imp_left (fun h => h.trans (_root_.ENat.natCast_le_natCast.mpr (le_max_left _ _))))
      (Or.imp_left (fun h => h.trans (_root_.ENat.natCast_le_natCast.mpr (le_max_right _ _))))⟩

lemma infinity (I : Idl X) :
    ∃ J : Idl X, (∀ x ∈ J.V, J.st x = ⊥) ∧ ∀ x, x ∈ J.V ↔ I.ord x = ⊤ := by
  obtain ⟨n,h⟩ := bounded I
  have e (x) : x ∈ (diff^[n] I).V ↔ I.ord x = ⊤ := by
    rw [← bad_one,bad_iter Nat.one_pos,Nat.add_comm]
    rcases h x with a|a
    · exact iff_of_false (ord_bound.mp a) (ne_top_of_le_ne_top (by simp) a)
    · rw [mem_bad,a]; simp

  refine ⟨_,fun x m => ord_top.mp ?_,e⟩
  replace m := (e x).mp m
  refine top_unique (en_le fun r _ => ?_)
  rcases r.eq_zero_or_pos with rfl|p
  · simp
  rw [← mem_bad,bad_iter p,mem_bad,m]
  exact le_top

end Idl

section

open IsLocalRing

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T]
    {p : R →ₐ[k] S} {e : S} {I : Ideal R} {J : Ideal S}

lemma Carries.delta_le (c : Carries p e) {n : ℕ}
    (le : I.map p ≤ J * Ideal.span {e^(n+1)}) :
    (delta k I).map p ≤ delta k J * Ideal.span {e^n} := by
  refine Ideal.map_le_iff_le_comap.mpr (Resolve.delta_le ?_ (fun d x hx => ?_))
  · refine Ideal.map_le_iff_le_comap.mp (le.trans (Ideal.mul_mono le_delta ?_))
    exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by omega))
  · obtain ⟨w,g⟩ := c.lift d
    obtain ⟨y,hy,a⟩ := Ideal.mem_mul_span_singleton.mp (le (Ideal.mem_map_of_mem _ hx))
    obtain ⟨u,b⟩ := g.deriv c.reg a
    exact Ideal.mem_comap.mpr (Ideal.mem_mul_span_singleton.mpr
      ⟨_,add_mem (delta_mem w hy) (le_delta (Ideal.mul_mem_right u _ hy)),b⟩)

variable [CharZero k] [IsLocalRing R] [IsLocalRing S] [IsLocalHom p]

lemma Carries.high [Fine k R] (c : Carries p e) (n : ℕ)
    (le : I.map p ≤ maximalIdeal S ^ (n+1) * Ideal.span {e^n}) :
    I ≤ maximalIdeal R ^ (n+1) := by
  induction n generalizing I with
  | zero =>
    simp only [zero_add,pow_one] at le ⊢
    exact fun x hx => (map_mem_max p).mp
      (_root_.Ideal.mul_le_left (le (Ideal.mem_map_of_mem _ hx)))
  | succ n ih =>
    exact ((clean_max k).delta_high (Nat.succ_pos _)).mp
      (ih ((c.delta_le le).trans (Ideal.mul_mono (delta_low le_rfl) le_rfl)))

lemma Carries.compare [Fine k R] (c : Carries p e) {n : ℕ}
    (le : I.map p ≤ J * Ideal.span {e^n})
    (m : ℕ) (b : m ≤ n+1) (h : m ≤ vord S J) : m ≤ vord R I := by
  cases m with
  | zero => simp
  | succ m =>
    exact le_vord.mpr (c.high m (le.trans (Ideal.mul_mono (le_vord.mp h)
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by omega))))))

variable {H : Ideal R} {G : Ideal S}

/-- On the transform of a contact hypersurface, cosupport of a
differential system can be tested by restriction. -/
lemma Carries.coeff [Fine k R] [IsLocalRing T] (c : Carries p e)
    (a : Transforms p e 1 H G)
    (q : S →ₐ[k] T) (sur : Function.Surjective q) (ker : RingHom.ker q = G)
    (pr : Principal H) (low : vord R H ≤ 1)
    (I : ℕ → Ideal R) (J : ℕ → Ideal S) (t : ∀ n, Transforms p e n (I n) (J n))
    (diff : ∀ n, delta k (I (n+1)) ≤ I n)
    (bad : ∀ n, n ≤ vord T ((J n).map q)) (n : ℕ) :
    n ≤ vord S (J n) := by
  have ne : G ≠ ⊤ := ker ▸ RingHom.ker_ne_top _
  obtain ⟨d,f⟩ := (low_iff (k:=k) (a.proper ne)).mp low
  obtain ⟨w,l⟩ := c.lift d
  obtain ⟨b,m⟩ := a.principal c.reg pr
  have hb : b ∈ maximalIdeal S := le_maximalIdeal ne (m.ge (Ideal.mem_span_singleton_self _))
  have unit : IsUnit (w b) :=
    notMem_maximalIdeal.mp (mt ((Blind.gen ne m).symm.trans (l.blind c.reg a ne)).mp f)
  have g (i) : J i ≤ Ideal.span {b} ⊔ maximalIdeal S ^ i := by
    have map : (maximalIdeal S).map q = _ := map_maximalIdeal_of_surjective q.toRingHom sur
    specialize bad i
    rw [le_vord,← map, ← Ideal.map_pow, Ideal.map_le_iff_le_comap,
      Ideal.comap_map_of_surjective _ sur] at bad
    rw [← m,← ker,sup_comm]
    exact bad

  rw [le_vord]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(t (n+1)).span c.reg, Ideal.span_le]
    rintro y ⟨x,hx,j⟩
    obtain ⟨u,r⟩ := l.deriv c.reg j
    have yd : w y + y * u ∈ J n := by
      rw [(t n).span c.reg]
      exact Ideal.subset_span ⟨_,diff n (delta_mem d hx),r⟩
    have hy : y ∈ J (n+1) := by
      rw [(t (n+1)).span c.reg]
      exact Ideal.subset_span ⟨x,hx,j⟩
    exact high_of_derivative w hb unit (a:=-u) (g _ hy)
      (by rw [neg_mul,sub_neg_eq_add,mul_comm]; exact ih yd)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
