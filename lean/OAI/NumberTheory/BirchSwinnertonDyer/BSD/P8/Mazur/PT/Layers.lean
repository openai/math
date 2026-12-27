module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Duet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Finite

/-!
# Coefficient towers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT

/-! ## Towers of coefficients -/

section

open Common Common.CRep _root_.CategoryTheory CategoryTheory Function Filter

/-! ## Exhaustive ascending tower -/

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]

structure Ladder (X : CRep R G) where
  obj : ℕ → CRep R G
  f (n) : obj n ⟶ X
  inj (n) : Injective (f n)
  cover (x : X) : ∀ᶠ n in atTop, ∃ y, f n y = x
  t (n) : obj n ⟶ obj (n+1)
  step (n x) : f (n+1) (t n x) = f n x

namespace Ladder

variable {X : CRep R G} (s : Ladder X)

abbrev res {H : Type} [Group H] [TopologicalSpace H] (φ : H →ₜ* G) :
    Ladder (X.res φ) where
  obj n := (s.obj n).res φ
  f n := (s.f n).res φ
  inj := s.inj
  cover := s.cover
  t n := (s.t n).res φ
  step := s.step

lemma step_Z (n : ℕ) (z : (s.obj n).Z1) :
    (s.f (n+1)).Z1 ((s.t n).Z1 z) = (s.f n).Z1 z :=
  Z1.ext fun _ => s.step n _

lemma step_H (n : ℕ) (x : (s.obj n).H1) :
    (s.f (n+1)).H1 ((s.t n).H1 x) = (s.f n).H1 x := by
  cases x; rw [Hom.H1_mk, Hom.H1_mk, Hom.H1_mk, step_Z]

lemma inj_Z (n : ℕ) : Injective (s.f n).Z1 :=
  fun _ _ h => Z1.ext fun g => s.inj n (DFunLike.congr_fun h g)

variable [DiscreteTopology X]

lemma lift_Z (z : X.Z1) (n) (hn : ∀ g, ∃ w, s.f n w = z g) :
    ∃ w, (s.f n).Z1 w = z := by
  let r := invFun (s.f n)
  have hr (g) : s.f n (r (z g)) = z g := invFun_eq (hn _)
  refine ⟨Z1.mk (r ∘ z) (continuous_of_discreteTopology.comp z.continuous) ?_, Z1.ext hr⟩
  intro g h
  apply s.inj n
  simp only [Function.comp_apply, map_add, Hom.comm, hr]
  exact z.mul ..

variable [CompactSpace G]

lemma cover_Z (z : X.Z1) : ∀ᶠ n in atTop, ∃ w, (s.f n).Z1 w = z := by
  have hz := (isCompact_range z.continuous).finite_of_discrete
  filter_upwards [hz.eventually_all.mpr (fun x _ => s.cover x)] with n hn
  exact s.lift_Z z n fun g => hn _ (Set.mem_range_self _)

lemma cover_H (x : X.H1) : ∃ n y, (s.f n).H1 y = x := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective x
  obtain ⟨n, w, rfl⟩ := (s.cover_Z z).exists
  exact ⟨n, H1.mk w, rfl⟩

/-- Dual of the direct limit description on H¹. -/
lemma limit : IsTowerLimit
    (fun n => QModZ.dual (s.t n).H1.toAddMonoidHom)
    (fun n => QModZ.dual (s.f n).H1.toAddMonoidHom) where
  comm n χ := DFunLike.ext _ _ fun x => congrArg χ (s.step_H n x)
  ext h := by
    ext x
    obtain ⟨n, y, rfl⟩ := s.cover_H x
    exact DFunLike.congr_fun (h n) y
  exists_lift χ hχ := by
    let P (z : X.Z1) (u : QModZ) :=
      ∀ᶠ n in atTop, ∃ w, (s.f n).Z1 w = z ∧ χ n (H1.mk w) = u
    have image n (w : (s.obj n).Z1) : P ((s.f n).Z1 w) (χ n (H1.mk w)) := by
      filter_upwards [eventually_ge_atTop n] with m h
      induction m, h using Nat.le_induction with
      | base => exact ⟨w, rfl, rfl⟩
      | succ m _ ih =>
        obtain ⟨v, e, h⟩ := ih
        refine ⟨(s.t m).Z1 v, (s.step_Z ..).trans e, ?_⟩
        exact (DFunLike.congr_fun (hχ m) (H1.mk v)).trans h
    have ex z : ∃ u, P z u := by
      obtain ⟨n, w, rfl⟩ := (s.cover_Z z).exists
      exact ⟨_, image n w⟩
    choose a ha using ex
    have ha' z u (hu : P z u) : a z = u := by
      obtain ⟨n, ⟨w,e,h⟩, v, e', h'⟩ := ((ha z).and hu).exists
      rw [← h, ← h', s.inj_Z n (e.trans e'.symm)]
    let b : X.Z1 →+ QModZ :=
      AddMonoidHom.mk' a (fun z z' => ha' _ _ (by
        filter_upwards [ha z, ha z'] with n hw hw'
        obtain ⟨w,e,h⟩ := hw
        obtain ⟨w',e',h'⟩ := hw'
        exact ⟨w+w', by rw [map_add,e,e'], by rw [map_add,map_add,h,h']⟩))
    have hb n (w : (s.obj n).Z1) : b ((s.f n).Z1 w) = χ n (H1.mk w) :=
      ha' _ _ (image n w)
    obtain ⟨c,hc⟩ := QModZ.factor H1.mk.toAddMonoidHom b (by
      intro z hz
      obtain ⟨x,rfl⟩ := (H1.mk_eq_zero_iff z).mp hz
      obtain ⟨n,y,rfl⟩ := (s.cover x).exists
      rw [AddMonoidHom.mem_ker, ← Hom.Z1_coboundary, hb, H1.mk_coboundary, map_zero])
    refine ⟨c, fun n => ?_⟩
    ext x
    obtain ⟨z,rfl⟩ := H1.mk_surjective x
    exact (DFunLike.congr_fun hc _).trans (hb n z)

end Ladder

/-! ## Inverse towers -/

abbrev forgetSpool {X : CRep R G} (s : X.Spool) : X.ab.Spool where
  obj n := (s.obj n).ab
  finite := s.finite
  disc := s.disc
  f n := (s.f n).ab
  onto := s.onto
  sep := s.sep
  t n := (s.t n).ab
  step := s.step

-- Adapted from the argument for plusLimit' ([Spool](../../../Spool.lean)).
open CochainComplex.mappingFiber in
lemma compact_limit {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {X : CRep R (GalS K S)} (s : X.Spool) [CompactSpace X]
    (r : Ref K) (i : ℤ) (hf : ∀ n, Finite ((s.obj n).Hc r (i - 1))) :
    IsTowerLimit (fun n => (s.t n).Hc r i) (fun n => (s.f n).Hc r i) := by
  have aux j : IsTowerLimit
      (fun n => ((s.t n).localCochains r).f j)
      (fun n => ((s.f n).localCochains r).f j) :=
    IsTowerLimit.pi
      (X := fun (v : SPlace K S) n => ((s.obj n).loc r v).cochains.X j)
      (A := fun v => (X.loc r v).cochains.X j)
      (t := fun v n => ((s.t n).loc r v).cochains.f j)
      (f := fun v n => ((s.f n).loc r v).cochains.f j)
      (fun v => (s.res (GalS.loc S r v)).cochainLimit j)
  refine @tower_homology _ _ (fun n => (s.obj n).compact r)
    (fun n => (s.t n).compact r) (X.compact r) (fun n => (s.f n).compact r) ?_ ?_ i hf
  · intro j
    have h : j - 1 + 1 = j := sub_add_cancel _ _
    refine ((s.cochainLimit j).prod (aux (j - 1))).of_equiv
      (termEquiv (X.locMap r) _ _ h).toEquiv
      (fun n => (termEquiv ((s.obj n).locMap r) _ _ h).toEquiv) ?_ ?_
    · intro n x
      have z := locMap_naturality r (s.f n)
      exact Prod.ext (fst_map_f (h := z) ..) (snd_map_f (h := z) ..)
    · intro n x
      have z := locMap_naturality r (s.t n)
      exact Prod.ext (fst_map_f (h := z) ..) (snd_map_f (h := z) ..)
  · intro n j
    have := s.disc
    exact ((((s.t n).strictSES_ker (s.surj_t n)).compact r).f j).surj

section

variable {A B : Type} {X Y : ℕ → Type}

/-- A uniform finite bound on the cardinalities persists at the limit. -/
lemma finite_limit {t : ∀ n, X (n+1) → X n} {f : ∀ n, A → X n}
    (h : IsTowerLimit t f) [∀ n, Finite (X n)] (N : ℕ)
    (b : ∀ n, Nat.card (X n) ≤ N) : Finite A ∧ Nat.card A ≤ N := by
  have bound {B : Type} [Finite B] (e : B ↪ A) : Nat.card B ≤ N := by
    have last (i j) : ∀ᶠ n in atTop, f n (e i) = f n (e j) → i = j := by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ => hij
      obtain ⟨k, hk⟩ := not_forall.mp (mt h.ext (e.injective.ne hij))
      filter_upwards [eventually_ge_atTop k] with n hn'
      induction n, hn' using Nat.le_induction with
      | base => exact fun h => (hk h).elim
      | succ n _ ih =>
        intro h'
        apply ih
        rw [← h.comm, h', h.comm]
    obtain ⟨n, hn⟩ := (eventually_all.mpr fun i => eventually_all.mpr (last i)).exists
    exact (Nat.card_le_card_of_injective (fun i => f n (e i)) hn).trans (b n)
  have : Finite A := by
    by_contra! hn
    have := bound (B := Fin (N+1)) ((Fin.valEmbedding ..).trans (Infinite.natEmbedding _))
    simp at this
  exact ⟨this,bound (Function.Embedding.refl _)⟩

variable [AddCommGroup A] [AddCommGroup B] [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]

lemma limit_equiv {t : ∀ n, X (n+1) → X n} {s : ∀ n, Y (n+1) → Y n}
    (f : ∀ n, A →+ X n) (g : ∀ n, B →+ Y n)
    (hf : IsTowerLimit t (fun n => f n)) (hg : IsTowerLimit s (fun n => g n))
    (e : ∀ n, X n ≃+ Y n) (he : ∀ n x, s n (e (n+1) x) = e n (t n x)) :
    ∃ i : A ≃+ B, ∀ n x, g n (i x) = e n (f n x) := by
  choose k hk using (fun x => hg.exists_lift (fun n => e n (f n x))
    (fun n => by rw [he, hf.comm]))
  let j : A →+ B := AddMonoidHom.mk' k fun x y => hg.ext fun n => by
    rw [map_add, hk, hk, hk, map_add, map_add]
  refine ⟨AddEquiv.ofBijective j ⟨?_,?_⟩, fun n x => hk x n⟩
  · intro x y h
    change k x = k y at h
    exact hf.ext fun n => (e n).injective (by rw [← hk, ← hk, h])
  · intro y
    obtain ⟨x,hx⟩ := hf.exists_lift (fun n => (e n).symm (g n y)) (fun n => by
      apply (e n).injective; rw [← he]; simp only [AddEquiv.apply_symm_apply, hg.comm])
    exact ⟨x,hg.ext fun n => (hk x n).trans (by rw [hx, AddEquiv.apply_symm_apply])⟩

end

end

/-! ## Compatible towers dual at finite level -/

section

open Common Common.CRep _root_.CategoryTheory CategoryTheory Function P6.Length Filter IsLocalRing
open Nat (Primes)
open scoped P6.Patch
open P6.Patch (Tight)

variable {S : Finset Primes} {p : Primes}
variable {R : Type} [CommRing R] [TopologicalSpace R] [Tight R]
variable {M D : CRep R (GalS ℚ S)}

namespace Layer

variable (D)

/-- Discrete tower layers. -/
def small (n : ℕ) : Submodule R D where
  carrier := {x | ∀ r ∈ maximalIdeal R ^ n, r • x = 0}
  add_mem' hx hy r hr := by rw [smul_add,hx r hr,hy r hr,zero_add]
  zero_mem' _ _ := smul_zero _
  smul_mem' a _ hx r hr := by rw [smul_comm, hx r hr, smul_zero]

lemma mono : Monotone (small D) :=
  fun _ _ h _ hx _ hr => hx _ (Ideal.pow_le_pow_right h hr)

lemma stable (n) : D.Stable (small D n) :=
  fun _ _ hx r hr => by rw [← map_smul,hx r hr,map_zero]

variable [DiscreteTopology D] [ContinuousSMul R D]

def ladder : Ladder D where
  obj n := D.subrep _ (stable D n)
  f n := subtype _ _
  inj _ := Subtype.val_injective
  t n := liftSub _ _ (subtype _ _) (fun x => mono D (Nat.le_succ n) x.prop)
  step _ _ := rfl
  cover x := by
    have h : {r : R | r • x = 0} ∈ nhds 0 :=
      ((isOpen_discrete ({0} : Set D)).preimage
        (continuous_id.smul (continuous_const (y := x)))).mem_nhds (zero_smul R x)
    obtain ⟨n,_,hn⟩ := (Tight.basis R).mem_iff.mp h
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ⟨⟨x, mono D hm (fun _ hr => hn hr)⟩, rfl⟩

end Layer

variable [Algebra ℤ_[p] R]

/-- Finite levels for use in duality. -/
structure Rows (d : Duet p M D) where
  s : M.Spool
  l : Ladder D
  small (n x) : l.f n x ∈ Layer.small D n
  all (n x) : x ∈ Layer.small D n → ∃ y, l.f n y = x
  disc n : DiscreteTopology (l.obj n)
  pair n : l.obj n →+ s.obj n →+ QModZ
  reduce (n x y) : pair n x (s.f n y) = d.pair (l.f n x) y
  bij (n) : Bijective (pair n)
  push (f : M ⟶ M) (n) : ∃ g : s.obj n ⟶ s.obj n, ∀ y, s.f n (f y) = g (s.f n y)
  pull (f : D ⟶ D) (n) : ∃ g : l.obj n ⟶ l.obj n, ∀ x, f (l.f n x) = l.f n (g x)

namespace Layer

variable [Module.Finite R M] [IsModuleTopology R M]

omit [Module.Finite R M] [IsModuleTopology R M] in
lemma desc_zero {Y : Type} [AddCommGroup Y] (n) (χ : M →+ Y)
    (h : ∀ r ∈ maximalIdeal R ^ n, ∀ y : M, χ (r • y) = 0)
    (y : M) (hy : y ∈ Tight.layer R M n) : χ y = 0 :=
  Submodule.smul_induction_on hy (fun _ hr _ _ => h _ hr _) (fun _ _ h k => by rw [map_add,h,k,add_zero])

lemma killed (n) (r) (hr : r ∈ maximalIdeal R ^ n) (y : M) :
    M.layerSpool.f n (r • y) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr trivial)

lemma dual (d : Duet p M D) (n) :
    ∃ P : (D.subrep _ (stable D n)) →+ (M.layerSpool.obj n) →+ QModZ,
      (∀ x y, P x (M.layerSpool.f n y) = d.pair x.1 y) ∧ Bijective P := by
  let A := D.subrep _ (stable D n)
  let f := M.layerSpool.f n
  choose χ hχ using (fun x : A => QModZ.factor f.hom.toAddMonoidHom (d.pair x.1) (by
    intro y hy
    exact desc_zero n (d.pair x.1)
      (fun _ hr _ => by rw [← d.balanced, x.2 _ hr, map_zero]; rfl)
      _ ((Submodule.Quotient.mk_eq_zero _).mp hy)))
  have h x y : χ x (f y) = d.pair x.1 y := DFunLike.congr_fun (hχ x) y
  let P := AddMonoidHom.mk' χ (fun x x' => DFunLike.ext _ _ fun z => by
    obtain ⟨y,rfl⟩ := (show Surjective f from M.layerSpool.onto n) z
    rw [h, AddMonoidHom.add_apply, h, h]
    exact DFunLike.congr_fun (d.pair.map_add x.1 x'.1) y)
  refine ⟨P,h,?_,?_⟩
  · intro x x' hx
    change χ x = χ x' at hx
    exact Subtype.ext (d.left (by rw [← hχ, ← hχ, hx]))
  · intro ℓ
    have := M.layerSpool.disc n
    obtain ⟨x,hx⟩ := d.onto (ℓ.comp f.hom.toAddMonoidHom)
      (((IsLocallyConstant.iff_continuous _).mpr f.cont).comp ℓ)
    have hx' y : d.pair x y = ℓ (M.layerSpool.f n y) := DFunLike.congr_fun hx y
    have hx'' : x ∈ small D n := fun r hr =>
      d.left (DFunLike.ext _ _ fun y => by rw [d.balanced, hx', killed n r hr, map_zero,map_zero]; rfl)
    refine ⟨⟨x,hx''⟩, DFunLike.ext _ _ fun z => ?_⟩
    obtain ⟨y,rfl⟩ := M.layerSpool.onto n z
    exact (h _ _).trans (hx' _)

end Layer

lemma rows (d : Duet p M D) : Nonempty (Rows d) := by
  have := d.finite
  have := d.topology
  have := d.disc
  have := d.smooth
  choose P hP h using Layer.dual d
  exact ⟨{
    s := M.layerSpool
    l := Layer.ladder D
    small := fun _ x => x.2
    all := fun _ x hx => ⟨⟨x,hx⟩,rfl⟩
    disc := fun n => inferInstanceAs (DiscreteTopology (Layer.small D n))
    pair := P
    reduce := hP
    bij := h
    push := fun f n =>
      let u := f ≫ M.layerSpool.f n
      ⟨liftQ _ _ u (fun y hy =>
        Layer.desc_zero n u.hom.toAddMonoidHom (fun r hr y => by
          change M.layerSpool.f n (f (r • y)) = 0
          rw [map_smul, Layer.killed n r hr]) y hy), fun _ => rfl⟩
    pull := fun f n =>
      ⟨liftSub _ _ ((Layer.ladder D).f n ≫ f)
        (fun x r hr => by change r • f x.1 = 0; rw [← map_smul, x.2 r hr, map_zero]),
        fun _ => rfl⟩
  }⟩

namespace Rows

variable {d : Duet p M D} (w : Rows d)

lemma finite (n : ℕ) : Finite (w.l.obj n) := by
  have := w.s.finite n
  exact Finite.of_injective _ (w.bij n).1

lemma right (n) (y : w.s.obj n) (h : ∀ x, w.pair n x y = 0) : y = 0 := by
  apply QModZ.eq_zero
  rintro χ
  obtain ⟨x,rfl⟩ := (w.bij n).2 χ
  exact h x

lemma killed (n) : KilledBy (p.val ^ n) (w.l.obj n) := by
  intro x
  apply w.l.inj n
  rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
  exact w.small n x _ (Ideal.pow_mem_pow (Tight.prime_mem R p.val) n)

lemma admissible_l (hp : p ∈ S) (n) : Admissible S (w.l.obj n) :=
  have := w.finite n
  adm_tight hp _

lemma admissible_s (hp : p ∈ S) (n) : Admissible S (w.s.obj n) :=
  have := w.s.finite n
  adm_tight hp _

lemma compatible (n x y) :
    w.pair n x (w.s.t n y) = w.pair (n+1) (w.l.t n x) y := by
  obtain ⟨z,rfl⟩ := w.s.onto (n+1) y
  rw [w.s.step, w.reduce, w.reduce, w.l.step]

include w in
lemma fg_coeff : Module.Finite R (CharacterModule D) := by
  have := d.finite
  have := d.topology
  have := Tight.compact_module R M
  let f : M →ₗ[R] CharacterModule D :=
    { toFun := fun y => (AddMonoidHom.eval y).comp d.pair
      map_add' := fun y z => CharacterModule.ext _ fun x => map_add (d.pair x) y z
      map_smul' := fun r y => CharacterModule.ext _ fun x => (d.balanced r x y).symm }
  apply Module.Finite.of_surjective f
  intro χ
  have ex (n) : ∃ y, ∀ x, w.pair n x y = χ (w.l.f n x) := by
    have := w.s.finite n
    obtain ⟨g,hg⟩ := QModZ.dual_surjective _ (w.bij n).1
      (QModZ.dual (w.l.f n).hom.toAddMonoidHom χ)
    obtain ⟨y,rfl⟩ := (QModZ.eval_bijective _).2 g
    exact ⟨y, DFunLike.congr_fun hg⟩
  choose y hy using ex
  obtain ⟨z,hz⟩ := w.s.limit.exists_lift y (fun n =>
    sub_eq_zero.mp (w.right n _ (fun x => by
      rw [map_sub,w.compatible,hy,hy,w.l.step,sub_self])))
  refine ⟨z,CharacterModule.ext _ fun x => ?_⟩
  obtain ⟨n,t,rfl⟩ := (w.l.cover x).exists
  change d.pair _ z = _
  rw [← w.reduce, hz, hy]

end Rows

section

variable {ι : Type} [Finite ι] {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]

omit [TopologicalSpace R] [Tight R] in
lemma single_injective [DecidableEq ι] :
    Injective (LinearMap.pi fun i => CharacterModule.dual (LinearMap.single R X i)) := by
  cases nonempty_fintype ι
  intro f g h
  ext x
  rw [← Finset.univ_sum_single x, map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (congrFun h i) (x i)

lemma finite_pi_dual [∀ i, Module.Finite R (CharacterModule (X i))] :
    Module.Finite R (CharacterModule ((i : ι) → X i)) := by
  classical
  exact Module.Finite.of_injective _ single_injective

end

lemma fg_proof (d : Duet p M D) (hp : p ∈ S) :
    Module.Finite R (CharacterModule D.H1) := by
  obtain ⟨w⟩ := rows d
  have := d.disc
  have := w.disc 1
  have := w.finite 1
  have := finite_H1_global _ (w.admissible_l hp 1)
  have := finite_Z1 (w.l.obj 1)
  have hex (z : (w.l.obj 1).Z1) : ∃ g, z g = 0 → z = 0 := by
    by_contra! h
    exact (h 1).2 (Z1.ext fun g => (h g).1)
  choose σ hσ using hex
  let F : D.Z1 →ₗ[R] ((w.l.obj 1).Z1 → D) := LinearMap.pi (fun z => Z1.eval (σ z))
  have soc (z : D.Z1) (hz : F z = 0)
      (hs : ∀ g, z g ∈ Layer.small D 1) : z = 0 := by
    obtain ⟨x,rfl⟩ := w.l.lift_Z z 1 (fun g => w.all _ _ (hs g))
    have : x = 0 := hσ x (w.l.inj 1 (by rw [map_zero]; exact congrFun hz x))
    rw [this,map_zero]
  have all (n : ℕ) (z : D.Z1) (hz : F z = 0)
      (hs : ∀ g, z g ∈ Layer.small D n) : z = 0 := by
    induction n generalizing z with
    | zero => exact soc z hz (fun g => Layer.mono D (by decide) (hs g))
    | succ n ih =>
      refine soc z hz (fun g r hr => ?_)
      rw [pow_one] at hr
      have h : r • z = 0 := ih _ (by rw [map_smul,hz,smul_zero])
        (fun g a ha => by
          rw [Z1.smul_apply, ← mul_smul]
          exact hs g _ (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hr))
      exact DFunLike.congr_fun h g
  have hi : Injective F := (injective_iff_map_eq_zero _).mpr fun z hz => by
    obtain ⟨n,x,rfl⟩ := (w.l.cover_Z z).exists
    exact all n _ hz (fun g => w.small n _)
  have := w.fg_coeff
  have : Module.Finite R (CharacterModule ((w.l.obj 1).Z1 → D)) := finite_pi_dual
  have := Module.Finite.of_surjective _ (CharacterModule.dual_surjective_of_injective _ hi)
  exact Module.Finite.of_injective _ (CharacterModule.dual_injective_of_surjective _
    H1.mk_surjective)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT
