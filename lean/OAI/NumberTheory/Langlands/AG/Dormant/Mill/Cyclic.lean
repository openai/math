module

public import OAI.NumberTheory.Langlands.AG.Dormant.Butterfly
public import OAI.NumberTheory.Langlands.AG.Dormant.Hearth
public import OAI.NumberTheory.Langlands.AG.QC.SmallSupport
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Held
import OAI.NumberTheory.Langlands.AG.VanishIdeal
import OAI.NumberTheory.Langlands.IsBC.Ker
import Mathlib.RingTheory.PicardGroup

namespace OAI.NumberTheory.Langlands.AG.Dormant.Mill

/-!
## Submodules in a line

For the cyclic steps of the Engine.
-/

section LineModule

open TensorProduct

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [Module.Invertible R L]

private lemma exchange (f : Module.Dual R L) (x y : L) : f x • y = f y • x := by
  have h : x ⊗ₜ[R] y = y ⊗ₜ[R] x := Module.Invertible.tmul_comm
  simpa using congrArg (fun z => TensorProduct.lid R L (f.rTensor L z)) h

private lemma one_induct (P : R → Prop) (zero : P 0)
    (gen : ∀ (f : Module.Dual R L) (x : L), P (f x))
    (add : ∀ a b, P a → P b → P (a + b)) : P 1 := by
  rw [← zero_add (1 : R)]
  apply add 0 1 zero
  obtain ⟨z, e⟩ := (Module.Invertible.bijective (R := R) (M := L)).2 1
  rw [← e]
  clear e
  induction z with
  | tmul x y => simpa using gen x y
  | add _ _ hx hy => simpa using add _ _ hx hy

private lemma line_smul_colon (N : Submodule R L) :
    (N.colon Set.univ) • (⊤ : Submodule R L) = N := by
  refine le_antisymm (Submodule.smul_le.mpr fun r hr => Submodule.mem_colon.mp hr) ?_
  intro x hx
  rw [← one_smul R x]
  apply one_induct (L := L) (fun r => r • x ∈ (N.colon Set.univ) • (⊤ : Submodule R L))
  · simp
  · intro f y
    rw [exchange]
    refine Submodule.smul_mem_smul (Submodule.mem_colon.mpr fun z _ => ?_) trivial
    rw [exchange]
    exact N.smul_mem _ hx
  · intro a b ha hb
    rw [add_smul]
    exact Submodule.add_mem _ ha hb

variable (L)

private lemma line_colon_smul (I : Ideal R) :
    (I • (⊤ : Submodule R L)).colon Set.univ = I := by
  refine le_antisymm ?_ fun _ hr =>
    Submodule.mem_colon.mpr fun x _ => Submodule.smul_mem_smul hr (Submodule.mem_top)
  intro a ha
  rw [← mul_one a]
  apply one_induct (L := L) (fun r => a * r ∈ I)
  · simp
  · intro f y
    rw [← smul_eq_mul, ← map_smul]
    refine Submodule.smul_induction_on (p := fun x => f x ∈ I)
      (Submodule.mem_colon.mp ha y trivial) ?_ ?_
    · intro r hr z _
      rw [map_smul, smul_eq_mul]
      exact I.mul_mem_right _ hr
    · intro x y hx hy
      rw [map_add]
      exact I.add_mem hx hy
  · intro x y hx hy
    rw [mul_add]
    exact I.add_mem hx hy

private def line_iso : Submodule R L ≃o Ideal R where
  toFun N := N.colon Set.univ
  invFun I := I • (⊤ : Submodule R L)
  left_inv := line_smul_colon
  right_inv := line_colon_smul L
  map_rel_iff' := by
    intro N N'
    change N.colon Set.univ ≤ N'.colon Set.univ ↔ _
    constructor
    · intro h
      rw [← line_smul_colon N, ← line_smul_colon N']
      exact Submodule.smul_mono h le_rfl
    · exact fun h _ ha => Submodule.mem_colon.mpr fun x hx => h (Submodule.mem_colon.mp ha x hx)

private lemma compact_map {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) {x} (hx : IsCompactElement x) :
    IsCompactElement (e x) := by
  rw [isCompactElement_iff_exists_le_iSup_of_le_iSup]
  intro ι f h
  rw [← e.le_symm_apply, map_iSup] at h
  obtain ⟨s, hs⟩ := IsCompactElement.exists_finset_of_le_iSup hx _ h
  exact ⟨s, e.le_symm_apply.mp (by simpa only [Finset.sup_eq_iSup, map_iSup] using hs)⟩

variable {L}

private lemma line_colon_fg {N : Submodule R L} (h : N.FG) :
    (N.colon Set.univ).FG :=
  (Submodule.fg_iff_compact _).mpr
    (compact_map (line_iso L) ((Submodule.fg_iff_compact _).mp h))

variable {M : Type*} [AddCommGroup M] [Module R M] (p : L →ₗ[R] M)

omit [Module.Invertible R L] in
private lemma colon_eq (hp : Function.Surjective p) :
    p.ker.colon Set.univ = Module.annihilator R M := by
  ext r
  simp only [Submodule.mem_colon, Set.mem_univ, true_implies, LinearMap.mem_ker,
    map_smul, Module.mem_annihilator]
  symm
  exact hp.forall

private lemma line_ann_smul (hp : Function.Surjective p) :
    Module.annihilator R M • (⊤ : Submodule R L) = p.ker :=
  colon_eq p hp ▸ line_smul_colon _

private lemma line_ann_fg [Module.FinitePresentation R M] (hp : Function.Surjective p) :
    (Module.annihilator R M).FG :=
  colon_eq p hp ▸ line_colon_fg (Module.FinitePresentation.fg_ker p hp)

private lemma line_ann_eq_iff (hp : Function.Surjective p) (I : Ideal R) :
    Module.annihilator R M = I ↔ I • (⊤ : Submodule R L) = p.ker := by
  constructor
  · rintro rfl
    exact line_ann_smul p hp
  · intro h
    rw [← colon_eq p hp, ← h, line_colon_smul]

section peel

variable {n : ℕ} {L : Fin (n + 1) → Type*} {M N : Type*}
  [∀ i, AddCommGroup (L i)] [AddCommGroup M] [AddCommGroup N]
  [∀ i, Module R (L i)] [Module R M] [Module R N]
  (f : ∀ i, L i →ₗ[R] M) (g : M →ₗ[R] N)

public lemma peel_surj
    (h : Function.Surjective (fun v : ∀ i, L i => ∑ i, f i (v i)))
    (e : Function.Exact (f 0) g) (o : Function.Surjective g) :
    Function.Surjective (fun v : ∀ i : Fin n, L i.succ => ∑ i, g (f i.succ (v i))) := by
  rintro x
  obtain ⟨y, rfl⟩ := o x
  obtain ⟨v, rfl⟩ := h y
  refine ⟨fun i => v i.succ, ?_⟩
  dsimp only
  rw [Fin.sum_univ_succ, map_add, map_sum, (e _).mpr (Set.mem_range_self _), zero_add]

public lemma peel_first_inj
    (h : Function.Injective (fun v : ∀ i, L i => ∑ i, f i (v i))) :
    Function.Injective (f 0) := by
  intro x y e
  have r : Fin.cons x (fun _ => 0) = (Fin.cons y (fun _ => 0) : ∀ i, L i) := by
    apply h
    simp [Fin.sum_univ_succ, e]
  simpa using congrFun r 0

public lemma peel_inj
    (h : Function.Injective (fun v : ∀ i, L i => ∑ i, f i (v i)))
    (e : Function.Exact (f 0) g) :
    Function.Injective (fun v : ∀ i : Fin n, L i.succ => ∑ i, g (f i.succ (v i))) := by
  intro x y eq
  obtain ⟨a, ha⟩ := (e (∑ i, f i.succ (x i) - ∑ i, f i.succ (y i))).mp (by
    rw [map_sub, map_sum, map_sum, sub_eq_zero]; exact eq)
  have r : (Fin.cons (0 : L 0) x : ∀ i, L i) = Fin.cons a y := by
    apply h
    simp [Fin.sum_univ_succ, ha]
  funext i
  simpa using congrFun r i.succ

end peel

section
variable {R' L' M' : Type*} [CommRing R'] [AddCommGroup L'] [Module R' L']
  [AddCommGroup M'] [Module R' M']

omit [Module.Invertible R L] in
private lemma image_smul {σ : R →+* R'} (f : L →ₛₗ[σ] L') (I : Ideal R) :
    Submodule.span R' (f '' (I • (⊤ : Submodule R L) : Submodule R L)) =
      I.map σ • Submodule.span R' (Set.range f) := by
  rw [Ideal.map, Submodule.span_smul_span]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨x, hx, rfl⟩
    let T := Submodule.span R' (Set.image2 (· • ·) (σ '' I) (Set.range f))
    refine Submodule.smul_induction_on (p := fun x => f x ∈ T) hx ?_ ?_
    · intro a ha x _
      rw [f.map_smulₛₗ]
      exact Submodule.subset_span ⟨_, ⟨_, ha, rfl⟩, _, ⟨x, rfl⟩, rfl⟩
    · intro x y hx hy
      rw [map_add]
      exact T.add_mem hx hy
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨x, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a • x, Submodule.smul_mem_smul ha Submodule.mem_top,
      f.map_smulₛₗ _ _⟩

private lemma line_ann_map [Module.Invertible R' L'] {σ : R →+* R'}
    (p' : L' →ₗ[R'] M') (f : L →ₛₗ[σ] L')
    (hp : Function.Surjective p) (hp' : Function.Surjective p')
    (hf : Submodule.span R' (Set.range f) = ⊤)
    (h : Submodule.span R' (f '' p.ker) = p'.ker) :
    (Module.annihilator R M).map σ = Module.annihilator R' M' := by
  rw [← line_ann_smul p hp, image_smul, hf] at h
  exact ((line_ann_eq_iff p' hp' _).mpr h).symm
end

private lemma line_bijective_of_ann (hp : Function.Surjective p)
    (h : Module.annihilator R M = ⊥) : Function.Bijective p := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, hp⟩
  rw [← line_ann_smul p hp, h]
  simp

end LineModule

open Space _root_.CategoryTheory

set_option autoImplicit false

variable {k : Type} [Field k]

/-!
## The annihilator is an equivariant qc ideal for a quotient of a line.
-/

section LineAnnihilator

open scoped TensorProduct

variable {X : Space k} {G : GD X} {A : CommAlgCat.{0} k}
  {M : EQC G} {L : ELine G} {p : L.sheaf ⟶ M}

private theorem line_invertible (L : ELine G) (x : X A) :
    Module.Invertible A (L.sheaf.val.obj x) :=
  .right (LinearEquiv.ofBijective (atApp L.evalIso.hom x) (app_bij x L.evalIso) :
    L.dual.sheaf.val.obj x ⊗[A] L.sheaf.val.obj x ≃ₗ[A] A)

@[expose] public def ann (h : Onto p) : QIdeal X where
  val {A} x := Module.annihilator A (M.val.obj x)
  naturality {A B} φ x := by
    let y := X.map φ x
    have := line_invertible L x
    have := line_invertible L y
    have bc := L.sheaf.val.isBC φ (rfl : X.map φ x = y)
    exact (line_ann_map (atApp p x) (atApp p y) (L.sheaf.val.mapL φ rfl)
      (h x) (h y)
      (by rw [← Set.image_univ]; exact bc.spanMap_top)
      (bc.spanMap_ker (M.val.isBC φ rfl) (p.hom.naturality φ rfl) (h x))).symm

private theorem ann_fg (h : Onto p) (m : M.val.IsFP) : (ann h).FG := by
  intro A x
  have := line_invertible L x
  have := m x
  exact line_ann_fg (atApp p x) (h x)

private theorem ann_kept (h : Onto p) : G.KeepsIdeal (ann h) := by
  refine QIdeal.ext fun {A} a => ?_
  have r : G.Edge a (G.src.app a) (G.tgt.app a) := ⟨rfl, rfl⟩
  exact (M.actEquiv r).annihilator_eq

private theorem ann_vanishing (h : Onto p) (m : M.val.IsFinite) :
    (ann h).vanishing = M.val.smallSupport := by
  refine Set.ext fun x => Pt.inductionOn x fun A y q => ?_
  have := m y
  rw [QIdeal.mem_vanishing, ← Set.mem_preimage, m.smallSupport, Module.support_eq_zeroLocus]
  exact Iff.rfl

public theorem bijective_zero (h : Onto p) (e : ann h = ⊥) (x : X A) :
    Function.Bijective (atApp p x) := by
  have := line_invertible L x
  exact line_bijective_of_ann _ (h x) (congrArg (·.val x) e)

public theorem times_tmul (s : EStamp G) (x : X A)
    (v : M.val.obj x) (w : s.L.sheaf.val.obj x) :
    atApp (times s M) x (v ⊗ₜ[A] w) = (atApp s.e x w : A) • v := rfl

private theorem times_range (s : EStamp G) (M : EQC G) (x : X A) :
    (atApp (times s M) x).range =
      s.ideal.val x • (⊤ : Submodule A (M.val.obj x)) := by
  refine le_antisymm ?_ (Submodule.smul_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩
    induction v using QC.tensor_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | tmul t w =>
      exact Submodule.smul_mem_smul (show atApp s.e x w ∈ s.ideal.val x from ⟨w, rfl⟩)
        (show t ∈ (⊤ : Submodule A _) from trivial)
  · rintro _ ⟨w, rfl⟩ t _
    exact ⟨_, times_tmul s x t w⟩

private theorem point_slice (h : Onto p) (s : EStamp G) (x : X A) :
    Function.Exact (atApp (times s L.sheaf) x) (atApp p x) ↔
      (ann h).val x = s.ideal.val x := by
  have := line_invertible L x
  rw [LinearMap.exact_iff, times_range, eq_comm]
  exact (line_ann_eq_iff _ (h x) _).symm

public theorem slice_iff (h : Onto p) (s : EStamp G) :
    Last (times s L.sheaf) p ↔ ann h = s.ideal :=
  ⟨fun e => QIdeal.ext (fun x => (point_slice h s x).mp (e.exact x)),
   fun e => ⟨fun _ x => (point_slice h s x).mpr (congrArg (·.val x) e), h⟩⟩

public theorem slice_ann {s : EStamp G} (c : Slice M L s) (x : X A) :
    Module.annihilator A (M.val.obj x) = s.ideal.val x :=
  let ⟨_, l⟩ := c
  (point_slice l.onto s x).mp (l.exact x)

end LineAnnihilator

/-!
## Support bookkeeping and testing isos
-/

section SmallSupport

section
variable {X : Space k} {G : GD X} {M N : EQC G}

private theorem isIso_last {A : EQC G} {p : M ⟶ N} (e : Last (0 : A ⟶ M) p) :
    IsIso p := by
  obtain ⟨q, h⟩ := e.descend (u := 𝟙 _) (by simp)
  exact ⟨q, h, e.onto.cancel (by rw [← Category.assoc, h]; simp)⟩

private theorem point_zero {A} (x : X A) (p : M ⟶ N)
    (h : Function.Bijective (atApp p x)) :
    Function.Exact ((0 : M ⟶ M).hom.app x) (p.hom.app x) := by
  intro v
  change atApp p x v = 0 ↔ v ∈ Set.range (fun _ => (0 : M.val.obj x))
  rw [← map_zero (atApp p x), h.1.eq_iff]
  simp

public theorem isIso_points (p : M ⟶ N)
    (h : ∀ ⦃A⦄ (x : X A), Function.Bijective (atApp p x)) :
    IsIso p :=
  isIso_last ⟨fun _ x => point_zero x p (h x), fun _ x => (h x).2⟩

public abbrev supp (M : EQC G) := M.val.smallSupport

public theorem supp_pull {Y} {H : GD Y} {a : Y ⟶ X} (u : GD.Map H G a) (M : EQC G) :
    supp ((EQC.pull u).obj M) = ptMap a ⁻¹' supp M := QC.smallSupport_pull a M.val

private theorem supp_stable (M : EQC G) : G.Stable (supp M) := by
  intro x
  refine Pt.inductionField x fun K _ _ a => ?_
  rw [ptMap_point, ptMap_point, supp, QC.smallSupport_field, QC.smallSupport_field]
  have r : G.Edge a (G.src.app a) (G.tgt.app a) := ⟨rfl, rfl⟩
  exact (M.actEquiv r).toEquiv.nontrivial_congr

public theorem supp_onto {p : M ⟶ N} (h : Onto p) : supp N ⊆ supp M :=
  Sleep.held_iff.mp ((Sleep.held_iff.mpr (Set.Subset.refl _)).quotient h)

public theorem finite_line (L : ELine G) : L.sheaf.val.IsFinite := by
  intro A x
  have := line_invertible L x
  infer_instance

public theorem nontrivial_line (L : ELine G) {A} (x : X A) [Nontrivial A] :
    Nontrivial (L.sheaf.val.obj x) := by
  have := line_invertible L x
  refine not_subsingleton_iff_nontrivial.mp fun _ =>
    (zero_ne_one' A) (eq_of_smul_eq_smul fun _ : L.sheaf.val.obj x => Subsingleton.elim _ _)

public theorem supp_line (L : ELine G) : supp L.sheaf = Set.univ := by
  refine Set.eq_univ_of_forall (fun x => Pt.inductionField x fun K _ _ y => ?_)
  rw [supp, QC.smallSupport_field]
  exact nontrivial_line L y

end

variable {X : Room k} {L M N : EQC X.gd}

public theorem finite (m : Coat X M) : M.val.IsFinite := by
  intro A x
  have := m.fp x
  infer_instance

public theorem supp_closed (m : Coat X M) : IsClosed (supp M) :=
  (finite m).isClosed_smallSupport

public theorem supp_sub (m : Coat X M) : supp M ⊆ X.cap := Sleep.held_iff.mp m.held

variable [CladAPI k]

public theorem isIso_flat (p : M ⟶ N)
    (h : ∀ ⦃A⦄ (x : X.space A), Flat (ofPoint x) → Function.Bijective (atApp p x)) :
    IsIso p :=
  isIso_last (X.tailor.last_of_flat _ _ fun _ x a => ⟨point_zero x p (h x a), (h x a).2⟩)

/-- Kernel support. Apply the tailor kernel lemma with cap narrowed to support. -/
public theorem supp_short {f : L ⟶ M} {g : M ⟶ N}
    (e : Short f g) (m : Coat X M) (n : Clad X N) : supp L ⊆ supp M := by
  let Y : Room k := { X with cap := supp M, closed := supp_closed m, stable := supp_stable M }
  have m' : Coat Y M := ⟨m.fp, Sleep.held_iff.mpr (Set.Subset.refl _)⟩
  have n' : Clad Y N := ⟨⟨n.fp, m'.held.quotient e.onto⟩, n.len, n.clear⟩
  exact supp_sub (Y.tailor.kernel_coat e m' n')

end SmallSupport

/-!
## Cyclic modules fly
-/

section Cyclic

/-- Dichotomy on support in a strict pane. -/
public theorem dichotomy {X : Pane k} {M} (s : Strict X) (m : Coat X.toRoom M) :
    supp M = Set.univ ∨ X.Thin (supp M) :=
  or_iff_not_imp_left.mpr (s.thin (supp_closed m) (supp_stable M))

private theorem full_of_support {X : Room k} {M} (m : Coat X M) (e : supp M = Set.univ) :
    X.Full := (Set.Subset.refl _).trans (e ▸ supp_sub m)

/-- With full support the presentation is itself an iso. -/
public theorem isIso_full [ChartedAPI k] {X : Room k}
    {L : ELine X.gd} {M} {p : L.sheaf ⟶ M}
    (h : Onto p) (m : Coat X M) (e : supp M = Set.univ) : IsIso p := by
  have v : (ann h).vanishing = Set.univ := (ann_vanishing h (finite m)).trans e
  have z := QIdeal.bot_vanishing (I := ann h) X.floor.chart.reduced (fun _ => by rw [v]; trivial)
  exact isIso_points p (fun _ x => bijective_zero h z x)

variable {C : Clock k} [Kindle C] {i : C.I}
  {M : i.sheaves} {L : ELine i.room.gd} {p : L.sheaf ⟶ M}

/-- With thin support we get a slice after moving ahead. -/
public theorem cyclic_thin (h : Onto p) (m : Coat i.room M) (t : i.room.Thin (supp M)) :
    Next i (fun j u => ∃ s, Cut j.atAge s ∧
      Last (times s (L.pull u.gd).sheaf) (u.pull.map p)) := by
  have v : (ann h).vanishing = supp M := ann_vanishing h (finite m)
  refine Next.map (Kindle.principal i (ann h) (ann_fg h m.fp) (ann_kept h)
    (v.symm ▸ supp_sub m) (v.symm ▸ t)) ?_
  rintro j u ⟨s, c, e⟩
  exact ⟨s, c, (slice_iff (L := L.pull u.gd) (h.pull u.gd) s).mpr (by rw [e]; rfl)⟩

public theorem cyclic [ChartedAPI k] (h : Onto p) (a : Seen i.atAge L)
    (m : Coat i.room M) (t : supp M = Set.univ ∨ i.room.Thin (supp M)) :
    FlyNext i M := by
  rcases t with t | t
  · have := isIso_full h m t
    exact Next.now ⟨_, .band (.line (full_of_support m t) a (asIso p).symm)⟩
  · refine Next.map (cyclic_thin h m t) ?_
    rintro j u ⟨s, c, e⟩
    exact ⟨_, .band (.slice c (a.pull u.toRise) ⟨_, e⟩)⟩

omit [Kindle C] in
/-- Peel: if the quotient flies later, reduce to treating the image of the
first map. Importantly, take this image only after making the quotient fly. -/
public theorem fly_step [CladAPI k] {A B : i.sheaves} {f : A ⟶ M} {g : M ⟶ B}
    (m : Coat i.room M) (z : Last f g) (q : FlyNext i B)
    (step : ∀ j (u : Tick i j) (K : j.sheaves) (d : K ⟶ u.pull.obj M)
      (p : u.pull.obj A ⟶ K),
      Coat j.room K → supp K ⊆ supp (u.pull.obj M) → Short d (u.pull.map g) →
      p ≫ d = u.pull.map f → Onto p → FlyNext j K) :
    FlyNext i M := by
  refine Next.then q ?_
  intro j u b
  have z' := z.pull u.gd
  obtain ⟨K, d, e⟩ := j.room.tailor.mkKer z'.onto
  obtain ⟨p, h, hp⟩ := emerge z' e
  have m' := m.pull u.toArrow
  have c := j.room.tailor.kernel_coat e m' b.clad
  refine Next.map (step j u K d p c (supp_short e m' b.clad) e h hp) ?_
  intro l v a
  exact Flies.pair (e.pull v.toArrow b.clad) a (b.pull v.toRise)

end Cyclic

end OAI.NumberTheory.Langlands.AG.Dormant.Mill
