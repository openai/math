module

public import OAI.NumberTheory.Langlands.AG.Dormant.Hearth
public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Moon
public import OAI.NumberTheory.Langlands.AG.GD.ThinsAPI
import OAI.NumberTheory.Langlands.AG.Dormant.Mill.Cyclic
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.IsBC.LiftEquiv
import OAI.NumberTheory.Langlands.AG.EStamp.StampPow
import OAI.NumberTheory.Langlands.AG.FpqcDesc
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.VanishIdeal
import OAI.NumberTheory.Langlands.AG.QC.TensorExact

namespace OAI.NumberTheory.Langlands.AG.Dormant.Mill

open Space _root_.CategoryTheory

set_option autoImplicit false

variable {k : Type} [Field k]

/-!
## Generation, and flying in the generated case
-/

section Generation

section

variable {X : Space k} {G : GD X}
  {P M N : EQC G} {n : ℕ} {A : CommAlgCat.{0} k}

/-- n maps jointly surjective over the entire base. -/
private def Gen (P M : EQC G) (n : ℕ) :=
  ∃ f : Fin n → (P ⟶ M),
    ∀ ⦃A⦄ (x : X A), Function.Surjective
      (fun v : Fin n → P.val.obj x => ∑ i, atApp (f i) x (v i))

private theorem Gen.pull {Y} {H : GD Y} {a : Y ⟶ X} (u : GD.Map H G a)
    (h : Gen P M n) : Gen ((EQC.pull u).obj P) ((EQC.pull u).obj M) n :=
  let ⟨f, h⟩ := h
  ⟨fun i => (EQC.pull u).map (f i), fun _ x => h (a.app x)⟩

private theorem Gen.image (h : Gen P M n) {p : M ⟶ N} (hp : Onto p) : Gen P N n := by
  obtain ⟨f, h⟩ := h
  refine ⟨fun i => f i ≫ p, fun _ x v => ?_⟩
  obtain ⟨w, rfl⟩ := hp x v
  obtain ⟨u, rfl⟩ := h x w
  refine ⟨u, ?_⟩
  exact (map_sum (atApp p x) _ _).symm

private theorem Gen.source (h : Gen P M n) (e : P ≅ N) : Gen N M n := by
  obtain ⟨f, h⟩ := h
  refine ⟨fun i => e.inv ≫ f i, fun _ x v => ?_⟩
  obtain ⟨w, rfl⟩ := h x v
  choose u hu using fun i => (app_bij x e.symm).2 (w i)
  exact ⟨u, Finset.sum_congr rfl fun i _ => congrArg (atApp (f i) x) (hu i)⟩

private theorem of_spans (h : M.Spans n) : Gen (EQC.unit G) M n := by
  obtain ⟨f, h⟩ := h
  refine ⟨f, fun A x v => ?_⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
    ((h x).ge (Submodule.mem_top (x := v)))
  exact ⟨fun i => c i • (show ((EQC.unit G).val.obj x) from (1 : A)),
    (Finset.sum_congr rfl fun i _ => map_smul (atApp (f i) x) (c i) (1 : A)).trans e⟩

open scoped TensorProduct

private theorem Gen.tensor (h : Gen P M n) (N : EQC G) :
    Gen (P.tensor N) (M.tensor N) n := by
  obtain ⟨f, h⟩ := h
  refine ⟨fun i => EQC.tensorHom (f i) (𝟙 _), fun A x t => ?_⟩
  induction t using QC.tensor_induction with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add _ _ a b =>
    obtain ⟨u, rfl⟩ := a
    obtain ⟨v, rfl⟩ := b
    exact ⟨fun i => u i + v i, by simp [Finset.sum_add_distrib]⟩
  | tmul v w =>
    obtain ⟨u, rfl⟩ := h x v
    exact ⟨fun i => u i ⊗ₜ[A] w, (TensorProduct.sum_tmul _ _ _).symm⟩

private theorem gen_from_spans {L : ELine G} (h : (M.tensor L.sheaf).Spans n) :
    Gen L.dual.sheaf M n := by
  have g := ((of_spans h).tensor L.dual.sheaf).source (EQC.tensorLid _)
  exact g.image (Onto.iso (EQC.tensorAssoc _ _ _ ≪≫
    EQC.tensorIso (Iso.refl _) (EQC.tensorComm _ _ ≪≫ L.evalIso) ≪≫
    EQC.tensorRid _))

private theorem vanish (h : Gen P M 0) : Van M := by
  obtain ⟨f, h⟩ := h
  exact fun _ x => (h x).subsingleton

end

variable [ChartedAPI k] [CladAPI k] {C : Clock k}

/-- Fly by peeling measured generators successively. Either the module to
start with must already be supported on a thin set, or else the clock must
be strict, so every cyclic piece encounters the thin/full dichotomy. -/
private theorem generated [Kindle C] {n : ℕ} {i : C.I} {M : i.sheaves} {L : ELine i.room.gd}
    (m : Coat i.room M) (a : Seen i.atAge L) (gen : Gen L.sheaf M n)
    (t : i.room.Thin (supp M) ∨ ∀ j : C.I, Strict j.atAge) :
    FlyNext i M := by
  induction n generalizing M with
  | zero => exact Next.now (Flies.van (vanish gen))
  | succ n ih =>
    obtain ⟨f, h⟩ := gen
    obtain ⟨N, g, z⟩ := quotient (f 0)
    have mn := m.quotient (finite_line L) z
    have gen' : Gen L.sheaf N n :=
      ⟨fun i => f i.succ ≫ g, fun _ x => peel_surj (fun i => atApp (f i) x)
        (atApp g x) (h x) (z.exact x) (z.onto x)⟩
    refine fly_step m z (ih mn gen' (t.imp_left fun d => d.mono (supp_onto z.onto))) ?_
    intro j u K d p c s _ _ hp
    refine cyclic hp (a.pull u.toRise) c ?_
    rcases t with t|t
    · right
      exact (t.pull u.toArrow).mono (s.trans (supp_pull u.gd M).le)
    · exact dichotomy (t j) c

omit [CladAPI k] in
private theorem global_spans {X : Pane k} {M : EQC X.gd} {n : ℕ} (d : X.Full)
    (h : ((EQC.pull X.red).obj M).Spans n) : M.Spans n := by
  let g := (X.space.red X.cap).lift (𝟙 X.space)
    (fun x => map_mem_red _ (fun _ _ => d trivial) (X.floor.chart.reduced x))
  exact h.pull ((GD.refl X.gd).lift g (f := (X.space.red X.cap).ι) rfl)

variable [Fuel C]

attribute [local instance] Fuel.kindle

private theorem fat_fly (f : Fat C) {i : C.I} {M} (m : Coat i.room M)
    (t : i.room.Thin (supp M) ∨ ∀ j : C.I, Strict j.atAge) : FlyNext i M := by
  refine Next.then (Fuel.heat i M (finite m)) ?_
  rintro j u ⟨L, a, n, h⟩
  have g := gen_from_spans (global_spans (f j) h)
  exact generated (m.pull u.toArrow) a.dual g
    (t.imp_left fun d => (d.pull u.toArrow).mono (supp_pull u.gd M).le)

public theorem fat_strict (f : Fat C) (s : ∀ i : C.I, Strict i.atAge) : Forge C :=
  ⟨fun _ _ m => fat_fly f m (.inr s)⟩

omit [CladAPI k] [ChartedAPI k] in
private theorem full_support {X : Room k} {M} (m : Coat X M) {s} (t : X.Thin s)
    (h : ∀ (K : Type) [Field K] [Algebra k K] (x : X.space (CommAlgCat.of k K)),
      point x ⊥ ∉ s → Nontrivial (M.val.obj x)) :
    supp M = Set.univ := by
  obtain ⟨d, hd, sd⟩ := t
  have sb : dᶜ ⊆ supp M := fun x => Pt.inductionField x fun K _ _ y hy =>
    (QC.smallSupport_field _ y).mpr (h K y (Set.compl_subset_compl.mpr sd hy))
  exact (supp_closed m).closure_eq.symm.trans ((X.thin hd).mono sb).closure_eq

private theorem splash_aux (fat : Fat C) {i : C.I} {M} (m : Coat i.room M)
    {s} (t : i.room.Thin s) {n} {L : Fin n → ELine i.room.gd} (a : ∀ j, Seen i.atAge (L j))
    (f : ∀ j, (L j).sheaf ⟶ M)
    (h : ∀ (K : Type) [Field K] [Algebra k K] (x : i.room.space (CommAlgCat.of k K)),
      point x ⊥ ∉ s →
      Function.Bijective (fun v : ∀ j, (L j).sheaf.val.obj x => ∑ j, atApp (f j) x (v j))) :
    FlyNext i M := by
  induction n generalizing M with
  | zero =>
    refine fat_fly fat m (.inl (t.mono ?_))
    exact fun x => Pt.inductionField x fun K _ _ y hy => by
      by_contra z
      exact not_subsingleton_iff_nontrivial.mpr ((QC.smallSupport_field _ y).mp hy)
        (h K y z).2.subsingleton
  | succ n ih =>
    obtain ⟨N, g, z⟩ := quotient (f 0)
    have mn := m.quotient (finite_line (L 0)) z
    have q : FlyNext i N := ih mn (fun j => a j.succ) (fun j => f j.succ ≫ g)
      fun K _ _ x hx =>
        ⟨peel_inj _ (atApp g x) (h K x hx).1 (z.exact x),
          peel_surj _ (atApp g x) (h K x hx).2 (z.exact x) (z.onto x)⟩
    refine fly_step m z q ?_
    intro j u Q d p c _ _ e hp
    refine cyclic hp ((a 0).pull u.toRise) c (.inl (full_support c (t.pull u.toArrow) ?_))
    intro K _ _ x hx
    have inj : Function.Injective (atApp (p ≫ d) x) := by
      rw [e]
      have y := h K (u.f.app x) (by rwa [← ptMap_point])
      exact peel_first_inj _ y.1
    have ip : Function.Injective (atApp p x) := Function.Injective.of_comp
      (f := (atApp d x)) inj
    have : Nontrivial ((u.pull.obj (L 0).sheaf).val.obj x) :=
      nontrivial_line ((L 0).pull u.gd) x
    exact ip.nontrivial

public theorem fat_flight (fat : Fat C) : Flight C := by
  constructor
  rintro i M m ⟨s, t, n, L, a, f, h⟩
  exact splash_aux fat m t a f (fun K _ _ x => h (Field.toIsField K) x ⊥)

end Generation

/-!
## Generators on an invariant cut suffice for modules killed by its ideal.
-/

section GenerationCut

private theorem inject {R S M N : Type} [CommRing R] [CommRing S] {σ : R →+* S}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {f : M →ₛₗ[σ] N} (bc : IsBC f) (h : Function.Surjective σ)
    (b : RingHom.ker σ ≤ Module.annihilator R M) :
    Function.Injective f := by
  let rho : R →+* Module.End R M := Module.toModuleEnd R M
  obtain ⟨g, hg⟩ : ∃ g : S →+* Module.End R M, g.comp σ = rho := by
    have hb : RingHom.ker σ ≤ RingHom.ker rho :=
      fun _ ha => RingHom.mem_ker.mpr (LinearMap.ext (Module.mem_annihilator.mp (b ha)))
    exact ⟨_, σ.liftOfSurjective_comp h ⟨rho, hb⟩⟩
  let := Module.compHom M g
  have sc (a : R) (v : M) : a • v = σ a • v :=
    congrArg (fun r : R →+* Module.End R M => r a v) hg.symm
  let e : M →ₛₗ[σ] M := ⟨⟨id, fun _ _ => rfl⟩, sc⟩
  exact Function.LeftInverse.injective (g := bc.lift e) (bc.lift_apply e)

variable {X : Space k} {G : GD X} {I : QIdeal X}
  {P M : EQC G} {A : CommAlgCat.{0} k}

private abbrev cutPull (G : GD X) (I : QIdeal X) := EQC.pull (G.restrictMap I.zeros.ι)

private def Lives (M : EQC G) (I : QIdeal X) :=
  ∀ ⦃A⦄ (x : X A), I.val x ≤ Module.annihilator A (M.val.obj x)

private theorem test (b : Lives M I) (x : X A) :
    ∃ B, ∃ φ : A ⟶ B, ∃ y : I.zeros.space B, ∃ h : X.map φ x = y.val,
      Function.Surjective φ ∧ Function.Bijective (M.val.map φ h) ∧
      ∀ {C} (ψ : A ⟶ C), I.zeros.mem (X.map ψ x) → ∃ g, φ ≫ g = ψ := by
  have mem {C} (ψ : A ⟶ C) : I.zeros.mem (X.map ψ x) ↔ I.val x ≤ RingHom.ker ψ.hom := by
    rw [QIdeal.mem_zeros, I.naturality, ideal_map_bot_iff]
  obtain ⟨B, φ, o, e⟩ := exists_quotient (I.val x)
  have bc := M.val.isBC φ (rfl : X.map φ x = _)
  refine ⟨B, φ, ⟨_, (mem φ).mpr e.ge⟩, rfl, o,
    ⟨inject bc o (e.le.trans (b x)), bc.surjective_of_ringHom o⟩, ?_⟩
  exact fun ψ c => (ker_le_iff_factor o ψ).mp (e.le.trans ((mem ψ).mp c))

private abbrev CutHom (I : QIdeal X) (P M : EQC G) :=
  (cutPull G I).obj P ⟶ (cutPull G I).obj M

private noncomputable def evalCut (f : CutHom I P M) (y : I.zeros.space A) :
    P.val.obj y.val →ₗ[A] M.val.obj y.val := atApp f y

private def Comm (f : CutHom I P M) (x : X A) (w : P.val.obj x → M.val.obj x) :=
  ∀ {B} (φ : A ⟶ B) (y : I.zeros.space B) (h : X.map φ x = y.val) (v),
    M.val.map φ h (w v) = evalCut f y (P.val.map φ h v)

private theorem local_map (b : Lives M I) (f : CutHom I P M) (x : X A) :
    ∃ w : P.val.obj x →ₗ[A] M.val.obj x, Comm f x w := by
  obtain ⟨B, φ, y, h, _, e, lift⟩ := test b x
  choose w eqn using fun v => e.2 (evalCut f y (P.val.map φ h v))
  have add (u v) : w (u + v) = w u + w v := by
    apply e.1
    rw [M.val.map_add', eqn, eqn, eqn, P.val.map_add', map_add]
  have sc (r : A) (v) : w (r • v) = r • w v := by
    apply e.1
    rw [M.val.map_smul', eqn, eqn, P.val.map_smul', map_smul]
  refine ⟨⟨⟨w, add⟩, sc⟩, ?_⟩
  intro C ψ z c v
  obtain ⟨g, rfl⟩ := lift ψ (c.symm ▸ z.property)
  have h' : X.map g y.val = z.val := by rwa [← h, ← X.map_comp]
  have hy : I.zeros.space.map g y = z := Subtype.ext h'
  change M.val.map _ _ (w v) = _
  rw [← M.val.map_map φ g h h', eqn, ← P.val.map_map φ g h h']
  exact (f.hom.naturality g hy _).symm

private theorem extend (keep : G.KeepsIdeal I) (b : Lives M I) (f : CutHom I P M) :
    ∃ g : P ⟶ M, ∀ {A} (x : X A), Comm f x (atApp g x) := by
  choose w c using fun {A} (x : X A) => local_map b f x
  have nat {A B} {x : X A} {y : X B} (φ) (h : X.map φ x = y) (v) :
      w y (P.val.map φ h v) = M.val.map φ h (w x v) := by
    obtain ⟨D, ψ, z, k, _, e, _⟩ := test b y
    apply e.1
    rw [c y ψ z k, P.val.map_map, M.val.map_map]
    exact (c x _ z _ v).symm
  refine ⟨⟨QC.Hom.mk' w nat, ?_⟩, c⟩
  intro A x y a h v
  obtain ⟨D, φ, z, k, _, e, _⟩ := test b y
  have r := k ▸ h.map φ
  have eq := keep.val (G.arr.map φ a)
  rw [r.src, r.tgt] at eq
  let t : I.zeros.space D := ⟨_, eq.trans z.property⟩
  have l : X.map φ x = t.val := rfl
  have rr : (G.restrict I.zeros.ι).Edge ⟨t, z, _, r⟩ t z := ⟨rfl, rfl⟩
  change w y _ = M.act h (w x v)
  apply e.1
  rw [c y φ z k, M.map_act φ h r l k rfl, P.map_act φ h r l k rfl, c x φ t l]
  exact f.app_act rr _

private theorem gen_on_cut (keep : G.KeepsIdeal I)
    (b : ∀ ⦃A⦄ (x : X A), I.val x ≤ Module.annihilator A (M.val.obj x))
    {n} (gen : Gen ((cutPull G I).obj P) ((cutPull G I).obj M) n) :
    Gen P M n := by
  obtain ⟨f, h⟩ := gen
  choose g c using fun i => extend keep b (f i)
  refine ⟨g, fun A x v => ?_⟩
  obtain ⟨D, φ, z, k, o, e, _⟩ := test b x
  obtain ⟨u, hu⟩ := h z (M.val.map φ k v)
  choose u' had using fun i => (P.val.isBC φ k).surjective_of_ringHom o (u i)
  refine ⟨u', e.1 ?_⟩
  change M.val.mapL φ k (∑ i, atApp (g i) x (u' i)) = _
  rw [map_sum]
  refine Eq.trans (b := ∑ i, evalCut (f i) z (u i)) (Finset.sum_congr rfl ?_) hu
  exact fun i _ => (c i x φ z k _).trans (congrArg _ (had i))

end GenerationCut

/-!
## Uniform nilpotence on support, and a decrement lemma
-/

section Nil

section

variable {X : Space k} {G : GD X} {s : EStamp G}
  {K M N : EQC G} {A : CommAlgCat.{0} k} {I : QIdeal X}

private def Killed (I : QIdeal X) (M : EQC G) :=
  ∀ ⦃A⦄ (x : X A), I.val x ≤ Module.annihilator A (M.val.obj x)

private theorem Killed.pull {Y} {H : GD Y} {a : Y ⟶ X} (u : GD.Map H G a) (h : Killed I M) :
    Killed (I.pull a) ((EQC.pull u).obj M) := fun _ x => h (a.app x)

private theorem Killed.van (h : Killed 1 M) : Van M := by
  intro A x
  have f : (1 : A) ∈ Module.annihilator A (M.val.obj x) :=
    h x trivial
  rw [Module.mem_annihilator] at f
  simp only [one_smul] at f
  exact ⟨fun v w => (f v).trans (f w).symm⟩

private theorem point (x : X A) :
    (∀ v, atApp (times s M) x v = 0) ↔
      s.ideal.val x ≤ Module.annihilator A (M.val.obj x) := by
  constructor
  · rintro h _ ⟨w, rfl⟩
    exact Module.mem_annihilator.mpr fun v => (times_tmul _ _ v w).symm.trans (h _)
  · intro h t
    induction t using QC.tensor_induction with
    | zero => exact map_zero _
    | tmul v w => exact Module.mem_annihilator.mp (h ⟨w, rfl⟩) v
    | add _ _ a b => rw [map_add, a, b, add_zero]

private theorem killed (h : times s M = 0) : Killed s.ideal M :=
  fun _ x => (point x).mp (by rw [h]; exact fun _ => rfl)

private theorem point_power (m : M.val.IsFinite) (c : supp M ⊆ s.supp) (x : X A) :
    ∃ n : ℕ, s.ideal.val x ^ n ≤ Module.annihilator A (M.val.obj x) := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (s.stamp.fg x)
  rw [← PrimeSpectrum.zeroLocus_subset_zeroLocus_iff]
  have := m x
  rw [← Module.support_eq_zeroLocus, ← m.smallSupport]
  exact fun _ h => not_not.mp (c h)

private theorem exists_killed [Sleep.AtlasInput k] [ChartedAPI k] [ChartedExtra k]
    (chart : Charted X) (m : M.val.IsFinite) (c : supp M ⊆ s.supp) :
    ∃ n : ℕ, Killed (s.ideal ^ n) M := by
  obtain ⟨A, x, hx⟩ := Sleep.moon chart
  obtain ⟨n, hn⟩ := point_power m c ((ofPoint x).app (𝟙 A))
  refine ⟨n, ?_⟩
  rw [← EStamp.pow_ideal]
  rw [← QIdeal.val_pow, ← EStamp.pow_ideal] at hn
  exact killed (EQC.hom_ext (hx.surj.joint.qc_ext
    (fun _ => QC.spec_hom_ext ((point _).mpr hn))))

/-- Cokernel of multiplication by a stamp lives on the cut. -/
private theorem cut_bound {q : M ⟶ N} (z : Last (times s M) q) (x : X A) :
    s.ideal.val x ≤ Module.annihilator A (N.val.obj x) := by
  rintro _ ⟨w, rfl⟩
  refine Module.mem_annihilator.mpr fun y => ?_
  obtain ⟨v, rfl⟩ := z.onto x y
  refine (map_smul (atApp q x) (atApp s.e x w : A) v).symm.trans ?_
  rw [← times_tmul _ _ v w]
  exact (z.exact x _).mpr ⟨TensorProduct.tmul A v w, rfl⟩

private theorem kills_times (h : Killed (I * s.ideal) M) (x : X A) (a : A)
    (ha : a ∈ I.val x) (t) : a • atApp (times s M) x t = 0 := by
  induction t using QC.tensor_induction with
  | zero => simp
  | tmul v w =>
    rw [times_tmul, smul_smul]
    exact Module.mem_annihilator.mp (h x (Ideal.mul_mem_mul ha ⟨w, rfl⟩)) v
  | add _ _ i j => rw [map_add, smul_add, i, j, add_zero]

end

/-- On the kernel of the projection to the cut, can remove the stamp. -/
private theorem decrement [CladAPI k] {X : Room k} {s : EStamp X.gd} {K M N : EQC X.gd}
    {I} (h : Killed (I * s.ideal) M) (l : ∃ r : EStamp X.gd, I = r.ideal)
    {d : K ⟶ M} {q : M ⟶ N}
    (z : Last (times s M) q) (e : Short d q) :
    Killed I K := by
  obtain ⟨_,rfl⟩ := l
  refine killed (X.tailor.eq_of_flat _ _ fun A x b => (point x).mpr fun a ha =>
    Module.mem_annihilator.mpr fun v => e.inj x b ?_)
  obtain ⟨t, r⟩ := (z.atExact x _).mp ((e.toLast.atExact x _).mpr ⟨v, rfl⟩)
  change atApp d x (a • v) = atApp d x 0
  rw [map_zero, map_smul, ← r]
  exact kills_times h x a ha t

end Nil

/-!
## Forging in the slim case
-/

section Slim

section

variable {X Y : Space k} {G : GD X} {H : GD Y} {I : QIdeal X} {P M : EQC G}

private def OnCut (I : QIdeal X) (P M : EQC G) :=
  ∃ n, Gen ((cutPull G I).obj P) ((cutPull G I).obj M) n

private theorem OnCut.pull {a : Y ⟶ X} (u : GD.Map H G a) (h : OnCut I P M) :
    OnCut (I.pull a) ((EQC.pull u).obj P) ((EQC.pull u).obj M) := by
  obtain ⟨n, h⟩ := h
  let Z := (I.pull a).zeros
  let g := I.zeros.lift (Z.ι ≫ a) (fun x => x.property)
  exact ⟨n, h.pull (((H.restrictMap Z.ι).trans u).lift g (f := I.zeros.ι) rfl)⟩

private theorem OnCut.tensor (h : OnCut I P M) (N : EQC G) :
    OnCut I (P.tensor N) (M.tensor N) :=
  let ⟨n, h⟩ := h
  ⟨n, h.tensor ((cutPull G I).obj N)⟩

private theorem OnCut.image (h : OnCut I P M) {N : EQC G} {p : M ⟶ N} (hp : Onto p) :
    OnCut I P N :=
  let ⟨n, h⟩ := h
  ⟨n, h.image (hp.pull (G.restrictMap I.zeros.ι))⟩

end

/-- List (encoded by a depth derivation) of generating cuts for M.
Each cut comes with its own generating line. Keep track of the product
ideal, for targeting the support and decrementing towards annihilation. -/
private inductive Stage (X : Pane k) (M : EQC X.gd) : ℕ → QIdeal X.space → Prop where
  | nil : Stage X M 0 1
  | cons {s : EStamp X.gd} (c : Seen X s.L) {L} (a : Seen X L)
      (g : OnCut s.ideal L.sheaf M) {n I} : Stage X M n I → Stage X M (n+1) (I * s.ideal)

private def Stages (X : Pane k) (M : EQC X.gd) (I : QIdeal X.space) := ∃ n, Stage X M n I

section

variable {X Y : Pane k} {M : EQC X.gd} {n : ℕ} {I J : QIdeal X.space}

private theorem Stage.pull (h : Stage X M n I) (u : Rise X Y) :
    Stage Y (u.pull.obj M) n (I.pull u.f) := by
  induction h with
  | nil => exact .nil
  | @cons s c _ a g _ _ _ ih =>
    rw [QIdeal.pull_mul]
    exact .cons (s := s.pull u.gd) (c.pull u) (a.pull u) (g.pull u.gd) ih

private theorem Stage.tensor (h : Stage X M n I) {P} (b : Seen X P) :
    Stage X (M.tensor P.sheaf) n I := by
  induction h with
  | nil => exact .nil
  | cons c a g _ ih => exact .cons c (a.mul b) (g.tensor _) ih

private theorem Stage.image (h : Stage X M n I) {N : EQC X.gd} {p : M ⟶ N} (hp : Onto p) :
    Stage X N n I := by
  induction h with
  | nil => exact .nil
  | cons c a g _ ih => exact .cons c a (g.image hp) ih

private theorem Stage.stamp (h : Stage X M n I) : ∃ s : EStamp X.gd, I = s.ideal := by
  induction h with
  | nil => exact ⟨.one _, EStamp.one_ideal.symm⟩
  | @cons s _ _ _ _ _ _ _ ih =>
    obtain ⟨t,rfl⟩ := ih
    exact ⟨t.mul s, (t.mul_ideal s).symm⟩

private theorem Stages.one : Stages X M 1 := ⟨0, .nil⟩

private theorem Stages.mul (h : Stages X M I) (k : Stages X M J) :
    Stages X M (I * J) := by
  obtain ⟨_, d⟩ := k
  induction d with
  | nil => rw [mul_one]; exact h
  | cons c a g _ ih =>
    obtain ⟨_, d⟩ := ih
    rw [← mul_assoc]
    exact ⟨_, .cons c a g d⟩

private theorem Stages.pow (h : Stages X M I) (n : ℕ) : Stages X M (I ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ _ ih => rw [pow_succ]; exact ih.mul h

end

variable [ChartedAPI k] [CladAPI k] {C : Clock k} [Hearth C]

private theorem slim_stages (slim : Slim C) {i : C.I} {M : i.sheaves} {n : ℕ} {I}
    (m : Coat i.room M) (d : Stage i.atAge M n I) (h : Killed I M) : FlyNext i M := by
  induction n generalizing i with
  | zero =>
    cases d
    exact Next.now (Flies.van h.van)
  | succ n ih =>
    cases d with
    | @cons s c _ a g _ J d =>
      obtain ⟨N, q, z⟩ := quotient (times s M)
      have mn := m.quotient ((finite m).tensor (finite_line s.L)) z
      have keep : i.room.gd.KeepsIdeal s.ideal := GD.keeps_image s.e
      obtain ⟨_, gn⟩ := g.image z.onto
      have fq := generated mn a (gen_on_cut keep (fun _ => cut_bound z) gn)
        (.inl ((slim i).mono (supp_sub mn)))
      refine fly_step m z fq ?_
      intro j u K b p k _ e _ hp
      have d' := ((d.tensor c).pull u.toRise).image hp
      refine ih k d' (decrement (s := s.pull u.gd) ?_ d'.stamp (z.pull u.gd) e)
      have hk := h.pull u.gd
      rw [QIdeal.pull_mul] at hk
      exact hk

variable [GD.ThinsAPI k]

omit [ChartedAPI k] [CladAPI k] in
private theorem stages_of_stoke (slim : Slim C) {i : C.I} {M : i.sheaves} (m : Coat i.room M)
    {s} (b : Stoke i.atAge M s) (d : s ⊆ i.room.cap) {j} (u : Tick i j) :
    Next j (fun l v => ∃ I, Stages l.atAge ((u.follow v).pull.obj M) I ∧
      I.vanishing = ptMap (u.follow v).f ⁻¹' s) := by
  induction b generalizing j with
  | empty =>
    refine Next.now ⟨1, .one, compl_injective ?_⟩
    rw [Set.preimage_empty, Set.compl_empty]
    exact QIdeal.good_top
  | @part s r e L a n h =>
    obtain ⟨I, keep, fg, vs, g⟩ := i.room.floor.thins r e _
      ((finite m).tensor (finite_line L)) _ h
    have c : OnCut I L.dual.sheaf M :=
      ⟨n, gen_from_spans (L := L.pull (i.room.gd.restrictMap I.zeros.ι)) g⟩
    have sub : (I.pull u.f).vanishing ⊆ j.room.cap := by
      rw [QIdeal.vanishing_pull, vs]
      exact (Set.preimage_mono d).trans u.cap
    refine (Kindle.principal j _ (fg.pull _) (keep.map u.gd) sub ((slim j).mono sub)).map ?_
    rintro l v ⟨t, cut, eq⟩
    change t.ideal = I.pull (u.follow v).f at eq
    refine ⟨1 * t.ideal, ⟨_, .cons cut.seen (a.dual.pull (u.follow v).toRise) ?_ .nil⟩, ?_⟩
    · rw [eq]; exact c.pull (u.follow v).gd
    · rw [one_mul, eq, QIdeal.vanishing_pull, vs]
  | @union s t _ _ ih jh =>
    refine (ih (Set.subset_union_left.trans d) u).then ?_
    rintro l v ⟨I, ⟨_, ci⟩, vi⟩
    refine (jh (Set.subset_union_right.trans d) (u.follow v)).map ?_
    rintro r w ⟨J, cj, vj⟩
    let e := (u.follow v).follow w
    have vw : (I.pull w.f).vanishing = ptMap e.f ⁻¹' s := by
      rw [QIdeal.vanishing_pull, vi, ← Set.preimage_comp, ← ptMap_comp']
      rfl
    refine ⟨_, Stages.mul (I := I.pull w.f) ⟨_, ci.pull w.toRise⟩ cj, ?_⟩
    change _ = ptMap e.f ⁻¹' _
    rw [Set.preimage_union, ← vw, ← vj]
    apply compl_injective
    rw [Set.compl_union]
    exact QIdeal.good_mul _ _

variable [Sleep.AtlasInput k] [ChartedExtra k]

private theorem slim_stoke (slim : Slim C) {i : C.I} {M : i.sheaves} (m : Coat i.room M)
    (b : Stoke i.atAge M i.room.cap) : FlyNext i M := by
  refine (stages_of_stoke slim m b Set.Subset.rfl (.refl i)).then ?_
  rintro j u ⟨I, c, v⟩
  obtain ⟨s,rfl⟩ := c.choose_spec.stamp
  have d := m.pull u.toArrow
  have sub : supp (u.pull.obj M) ⊆ s.supp := by
    rw [show s.supp = s.ideal.vanishing from compl_compl _, v]
    exact (supp_pull u.gd M).le.trans (Set.preimage_mono (supp_sub m))
  obtain ⟨n, h⟩ := exists_killed j.room.floor.chart (finite d) sub
  obtain ⟨_, a⟩ := c.pow n
  exact slim_stages slim d a h

public theorem slim_forge (slim : Slim C) : Forge C :=
  ⟨fun i M m => Next.then (Hearth.stoke i M (finite m))
    fun _ u h => slim_stoke slim (m.pull u.toArrow) h⟩

end Slim

end OAI.NumberTheory.Langlands.AG.Dormant.Mill
