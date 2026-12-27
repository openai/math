module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.TruncH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.Bundles

/-!
# Relative cocycles and coboundaries by kernels

Helper for erasing arguments. Elemental forms of the usual LES chases.
We want to kill relative classes; typically the map `f` is restriction
to a stalk or fiber, surjective already at cochain level.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

namespace BSD.Plate.Artin

open Function

variable {A B A' B' C D : DG}

def RelCycle (f : A.Hom B) (a : A) : Prop :=
  A.Cycle a ∧ f a = 0

def RelBoundary (f : A.Hom B) (a : A) : Prop :=
  ∃ x, A.d x = a ∧ f x = 0

variable {f : A.Hom B} {a : A} {f' : A'.Hom B'}

lemma RelCycle.map (ha : RelCycle f a)
    (u : A.Hom A') (v : B.Hom B') (sq : ∀ x, f' (u x) = v (f x)) :
    RelCycle f' (u a) :=
  ⟨u.cycle ha.1, by rw [sq,ha.2,map_zero]⟩

lemma RelBoundary.boundary : RelBoundary f a → A.Boundary a :=
  fun ⟨x,hx,_⟩ => ⟨x,hx⟩

lemma RelBoundary.map (ha : RelBoundary f a)
    (u : A.Hom A') (v : B.Hom B') (sq : ∀ x, f' (u x) = v (f x)) :
    RelBoundary f' (u a) := by
  obtain ⟨x,rfl,hx⟩ := ha
  exact ⟨u x,u.d_apply₀ x,by rw [sq,hx,map_zero]⟩

lemma RelBoundary.add {b : A} : RelBoundary f a → RelBoundary f b → RelBoundary f (a+b) := by
  rintro ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
  exact ⟨x+y,map_add _ _ _,by simp [hx,hy]⟩

lemma RelBoundary.of_error {b : A} (hb : RelBoundary f b) (h : RelBoundary f (a-b)) :
    RelBoundary f a := by simpa using h.add hb

/-- Tighten `f x = 0` modulo boundaries. -/
private lemma correct (hf : Surjective f) (x : A) (hx : B.Boundary (f x)) :
    ∃ z, f (x - A.d z) = 0 := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨z,rfl⟩ := hf y
  exact ⟨z,by rw [map_sub,← f.d_apply₀,hy,sub_self]⟩

lemma RelBoundary.from_primitive (hf : Surjective f)
    (x : A) (e : A.d x = a) (hx : B.Boundary (f x)) : RelBoundary f a := by
  obtain ⟨z,hz⟩ := correct hf x hx
  exact ⟨_,by simp [e],hz⟩

lemma RelBoundary.from_absolute (hf : Surjective f) (hs : Surjective f.H)
    (h : f a = 0) (ha : A.Boundary a) : RelBoundary f a := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨z,hz,hz'⟩ := f.H_surjective_iff.mp hs (f x) (by simp [DG.Cycle,h])
  apply from_primitive hf (x-z) (by simp [hz.eq])
  rwa [map_sub]

lemma relCycle_exists (hf : Surjective f) {a : A.H} (ha : f.H a = 0) :
    ∃ (x : A) (hx : RelCycle f x), A.cl x hx.1 = a := by
  obtain ⟨x,hx,rfl⟩ := A.exists_cl a
  rw [DG.Hom.H_cl, DG.cl_eq_zero] at ha
  obtain ⟨z,hz⟩ := correct hf x ha
  refine ⟨_,⟨hx.sub (A.cycle_d _),hz⟩,?_⟩
  rw [DG.cl_sub hx (A.cycle_d _),DG.cl_d,sub_zero]

private lemma fill {u : A.Hom A'} (hu : u.QI) (ha : A.Cycle a)
    (y : A') (hy : A'.d y = u a) :
    ∃ x, A.d x = a ∧ A'.Boundary (y - u x) := by
  obtain ⟨x,hx⟩ := u.H_injective_iff.mp hu.1 _ ha ⟨y,hy⟩
  obtain ⟨z,hz,hz'⟩ := u.H_surjective_iff.mp hu.2 (y - u x)
    (by simp [DG.Cycle,hx,hy])
  refine ⟨x+z,by simp [hx,hz.eq],?_⟩
  rwa [map_add,← sub_sub]

/-- Map of kernel complexes induces injection on relative classes. -/
lemma RelBoundary.reflect (ha : RelCycle f a) (hf : Surjective f)
    (u : A.Hom A') (v : B.Hom B') (sq : ∀ x, f' (u x) = v (f x))
    (hu : u.QI) (hv : v.QI)
    (h : RelBoundary f' (u a)) :
    RelBoundary f a := by

  obtain ⟨y,hy,hy0⟩ := h
  obtain ⟨x,rfl,hx⟩ := fill hu ha.1 y hy
  refine from_primitive hf x rfl (v.H_injective_iff.mp hv.1 _
    (by simp [DG.Cycle,ha.2]) ?_)
  simpa [hy0,sq] using f'.boundary hx

/-- And surjection. -/
lemma RelCycle.lift {a' : A'} (ha : RelCycle f' a')
    (hf : Surjective f) (hf' : Surjective f')
    (u : A.Hom A') (v : B.Hom B') (sq : ∀ x, f' (u x) = v (f x))
    (hu : u.QI) (hv : v.QI) :
    ∃ a, RelCycle f a ∧ RelBoundary f' (a' - u a) := by
  obtain ⟨x,hx,y,hy⟩ := u.H_surjective_iff.mp hu.2 _ ha.1
  obtain ⟨b,hb,hb'⟩ := fill hv (f.cycle hx) (-f' y) (by simp [hy,ha.2,sq])
  obtain ⟨z,rfl⟩ := hf b
  refine ⟨x - A.d z,
    ⟨hx.sub (A.cycle_d _),by rw [map_sub,← f.d_apply₀,hb,sub_self]⟩,
    RelBoundary.from_primitive hf' (y + u z)
      (by rw [map_add,hy,u.d_apply₀,map_sub,sub_sub_eq_add_sub,sub_add_eq_add_sub]) ?_⟩
  rw [map_add,sq]
  simpa [add_comm] using hb'.neg

/-- Two SES and vertical surjections (inducing a SES of kernels).
A relative class in the middle is from left if it vanishes at right. -/
lemma RelCycle.exact (ha : RelCycle f a)
    {g : C.Hom D} (hg : Surjective g)
    (i : C.Hom A) (j : D.Hom B) (p : A.Hom A') (q : B.Hom B')
    (sq₁ : ∀ x, f (i x) = j (g x)) (sq₂ : ∀ x, f' (p x) = q (f x))
    (hi : Injective i) (hj : Injective j) (hp : Surjective p)
    (h₁ : ∀ x, p x = 0 ↔ ∃ y, i y = x) (h₂ : ∀ x, q x = 0 ↔ ∃ y, j y = x)
    (h : RelBoundary f' (p a)) :
    ∃ c, RelCycle g c ∧ RelBoundary f (a - i c) := by
  obtain ⟨y,hy,hy0⟩ := h
  have : ∃ x, p x = y ∧ f x = 0 := by
    obtain ⟨w,rfl⟩ := hp y
    obtain ⟨d,hd⟩ := (h₂ (f w)).mp (by rw [← sq₂, hy0])
    obtain ⟨z,rfl⟩ := hg d
    exact ⟨w - i z,
      by rw [map_sub,(h₁ _).mpr ⟨z,rfl⟩,sub_zero],
      by rw [map_sub,sq₁,hd,sub_self]⟩
  obtain ⟨x,rfl,hx⟩ := this
  obtain ⟨c,hc⟩ := (h₁ (a - A.d x)).mp (by rw [map_sub, ← p.d_apply₀, hy, sub_self])

  refine ⟨c, ⟨hi ?_,hj ?_⟩, x, by simp [hc], hx⟩
  · rw [map_zero,← i.d_apply₀, hc, map_sub, A.d_d, ha.1.eq, sub_self]
  · rw [map_zero,← sq₁,hc,map_sub,ha.2,← f.d_apply₀,hx,map_zero,sub_self]

end BSD.Plate.Artin
end

/-!
# Removing one peak degree
Algebra for induction proving sheaf effacement in finite amplitude.
We have a fixed DG type `D`, usually graded finite, and
trivializations `m` identifying stalk cohomology with all degrees of `D`
up to some top bound `d`. Replace a complex by its canonical truncation
and project to `D`'s degree-`d` part. This map is surjective and
its kernel inherits the situation for one smaller bound.
-/

@[expose] public section
noncomputable section

namespace BSD.Plate.Artin

open DG Function

variable {A D : DG}

structure Peak (d : ℤ) (m : A.H.Hom D) : Prop where
  le : A.H.LE d
  inj : Injective m
  hits {i : ℤ} {x} : i ≤ d → D.Deg i x → x ∈ Set.range m

variable {d : ℤ} {m : A.H.Hom D}

lemma Peak.of_bijective (hl : D.LE d) (hb : Bijective m) : Peak d m :=
  ⟨hl.of_injective m hb.1,hb.1,fun _ _ => hb.2 _⟩

lemma Peak.acyclic (h : Peak d m) {i} (hl : D.GE i) (hi : d < i) : A.Acyclic := by
  rw [acyclic_iff_vanishes]
  intro j
  rcases lt_or_ge d j with hj | hj
  · exact h.le hj
  · exact hl.of_injective m h.inj (hj.trans_lt hi)

def peakMap (d : ℤ) (m : A.H.Hom D) :
    (A.tau d).dg.Hom (single (D.slice d) d) :=
  (A.H.toSingle d ((D.sliceProj d).comp m.toAddMonoidHom)
    (by intro x; ext; change D.part d (m (A.H.part d x)) = D.part d (m x); rw [← m.part_apply₀]; simp)
    (by simp)).comp (A.tauProj d)

lemma peakMap_apply (d m) (x : (A.tau d).dg) :
    (peakMap d m x).val = (m : A.H.Hom D) (A.cl _ (cycle_part_of_tau x.property)) :=
  (m.deg₀ (A.deg_tauProj d x)).eq

namespace Peak

lemma lift_cycle (h : Peak d m) {i : ℤ} {y} (hi : i ≤ d) (dy : D.Deg i y) :
    ∃ (x : (A.tau d).dg) (_ : A.Deg i x) (cx : A.Cycle x), m (A.cl x cx) = y := by
  obtain ⟨z,dz,rfl⟩ := m.lift_deg dy (h.hits hi dy)
  obtain ⟨x,cx,dx,rfl⟩ := dz.exists_cl
  refine ⟨⟨x,dx.mem_tau (by simpa using hi) cx⟩,?_,cx,rfl⟩
  simpa using dx

lemma surj (h : Peak d m) : Surjective (peakMap d m) := by
  intro y
  obtain ⟨x,dx,cx,e⟩ := h.lift_cycle le_rfl (mem_slice.mp y.property)
  exact ⟨x,Subtype.ext ((peakMap_apply ..).trans ((congrArg m (cl_congr dx.eq)).trans e))⟩

lemma step (h : Peak d m) :
    Peak (d-1) (m.comp (((A.tau d).ι.comp (peakMap d m).ker.ι).H)) := by
  let s := (peakMap d m).ker
  let μ := m.comp (((A.tau d).ι.comp s.ι).H)
  have eq (x : s.dg) (cx : s.dg.Cycle x) :
      μ (s.dg.cl x cx) = m (A.cl x.val.val
        (Sub.dg_cycle.mp (Sub.dg_cycle.mp cx))) := by
    rw [show μ = _ from rfl, DG.Hom.comp_apply, DG.Hom.H_cl]
    rfl
  have le := (s.le (A.le_tau_dg d)).H
  have low {i x} (hi : i < d) (dx : (A.tau d).dg.Deg i x) : x ∈ s :=
    (single_single _ d).ge hi ((peakMap d m).deg₀ dx)
  have inj : Injective μ := by
    dsimp only [μ]
    rw [DG.Hom.H_comp]
    apply h.inj.comp
    apply (A.injective_tau_ι_H d).comp
    apply DG.Hom.injective_of_deg
    intro j a da e
    by_cases hj : d < j
    · exact le hj da
    · exact Sub.ι_H_ker_of_deg (fun _ db _ => low (by omega) db) da e
  refine ⟨?_,inj,?_⟩
  · intro j hj a da
    change s.dg.H.Deg j a at da
    by_cases hd : d < j
    · exact le hd da
    obtain rfl : d = j := by omega
    obtain ⟨x,cx,dx,rfl⟩ := da.exists_cl
    apply inj
    rw [map_zero,eq]
    have e : peakMap d m x.val = 0 := x.property
    have e' := congrArg (·.val) e
    rw [peakMap_apply] at e'

    exact ((congrArg m (cl_congr (Sub.dg_deg.mp (Sub.dg_deg.mp dx)).eq)).symm.trans e')
  · intro i y hi dy
    obtain ⟨x,dx,cx,e⟩ := h.lift_cycle (by omega) dy
    let z : s.dg := ⟨x,low (by omega) (Sub.dg_deg.mpr dx)⟩
    exact ⟨s.dg.cl z (Sub.dg_cycle.mpr (Sub.dg_cycle.mpr cx)),(eq _ _).trans e⟩

end Peak

lemma finite_bounds (D : DG) [Finite D] : ∃ i j, D.GE i ∧ D.LE j := by
  have hs := Set.finite_iUnion D.finite_part
  obtain ⟨i,hi⟩ := hs.bddBelow
  obtain ⟨j,hj⟩ := hs.bddAbove
  exact ⟨i,j,
    fun _ h x dx => by
      by_contra hx
      exact h.not_ge (hi (Set.mem_iUnion.mpr ⟨x,dx.eq.trans_ne hx⟩)),
    fun _ h x dx => by
      by_contra hx
      exact h.not_ge (hj (Set.mem_iUnion.mpr ⟨x,dx.eq.trans_ne hx⟩))⟩

end BSD.Plate.Artin
end
end

/-!
# Trivializing finite local systems

Frame cover, DG variant. A helper for Artin erasure in the sheaf
argument. We only need given certain test sections on a family of DGs.
-/

public section
noncomputable section

namespace BSD.Plate.Artin

open Set Function Filter _root_.Topology Topology TopologicalSpace

variable {X : Type} [TopologicalSpace X]

/-- A finite DG family locally trivialized against enough tests.

The tests will be classes of sections of a sheaf, defined where they
are cycles. -/
structure FlatFamily (F : X → DG) (good : ∀ (_ : X), (∀ x, F x) → Prop) : Prop where
  fin : ∀ x, Finite (F x)
  opened (s) : IsOpen {x | good x s}
  through (x) (m : F x) : ∃ s, good x s ∧ s x = m
  chart (x) : ∃ (U : Set X) (D : DG) (e : ∀ x, (F x).Hom D),
    x ∈ U ∧ IsOpen U ∧ (∀ x ∈ U, Bijective (e x)) ∧
    ∀ x ∈ U, ∀ s, good x s → ∀ᶠ y in 𝓝 x, e y (s y) = e x (s x)

namespace FlatFamily

private structure Total (F : X → DG) (_good : ∀ (_ : X), (∀ x, F x) → Prop) (E : DG) where
  proj : X
  e : (F proj).Hom E
  bij : Bijective e

variable {F : X → DG} {good : ∀ (_ : X), (∀ x, F x) → Prop}
  {E : DG}

namespace Total

local notation "T" => Total F good E

private inductive Gen : Set T → Prop
| base (U : Set X) : IsOpen U → Gen (proj ⁻¹' U)
| test (s : ∀ x, F x) (n : E) : Gen {t | good t.proj s ∧ t.e (s t.proj) = n}

private instance : TopologicalSpace T := generateFrom {U | Gen U}

private lemma continuous_proj : Continuous (proj : T → X) :=
  continuous_def.mpr fun _ h => .basic _ (.base _ h)

private lemma test (t : T) (s) (h : good t.proj s) :
    ∀ᶠ u in 𝓝 t, u.e (s u.proj) = t.e (s t.proj) :=
  (show IsOpen {u : T | good u.proj s ∧ u.e (s u.proj) = t.e (s t.proj)}
    from .basic _ (.test _ _)).eventually_mem ⟨h,rfl⟩ |>.mono fun _ => And.right

private lemma finite_fiber (h : FlatFamily F good) [Finite E] (x : X) :
    ((proj : T → X) ⁻¹' {x}).Finite := by
  have := h.fin x
  have : Finite ((F x).Hom E) := Finite.of_injective _ DFunLike.coe_injective
  exact (Set.finite_range (fun e : {e : (F x).Hom E // Bijective e} =>
      (⟨x,e.val,e.2⟩ : T))).subset (by
    rintro ⟨y,e,b⟩ hy
    obtain rfl : y = x := hy
    exact ⟨⟨e,b⟩,rfl⟩)

private lemma covering (h : FlatFamily F good) :
    IsCoveringMap (proj : T → X) := by
  intro x
  obtain ⟨U,D,i,hx,hu,b,hi⟩ := h.chart x
  have := h.fin x
  have : Finite D := Finite.of_surjective _ (b x hx).2
  let V := (proj : T → X) ⁻¹' U
  let L := {e : D.Hom E // Bijective e}
  let : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  let mk (p : U × L) : V :=
    ⟨⟨p.1, p.2.val.comp (i _), p.2.property.comp (b _ p.1.property)⟩,p.1.property⟩

  let p1 (t : V) : U := ⟨t.val.proj,t.property⟩
  let lt (t : V) : L := ⟨t.val.e.comp ((i t.val.proj).inverse₀ (b _ t.property)),
    t.val.bij.comp ((i _).bijective_inverse _)⟩
  have read (t : V) (m : F t.val.proj) : (lt t).val (i _ m) = t.val.e m := by
    simp [lt]
  have li (t : V) : mk (p1 t, lt t) = t := by
    rcases t with ⟨⟨y,e,eb⟩,hy⟩
    refine Subtype.ext (?_ : Total.mk y _ _ = _)
    congr 1
    ext m
    exact read ⟨⟨y,e,eb⟩,hy⟩ m
  have ri (p : U × L) : (p1 (mk p), lt (mk p)) = p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    ext d
    obtain ⟨m,rfl⟩ := (b _ p.1.property).2 d
    exact read (mk p) m
  have cp : Continuous p1 :=
    (continuous_proj.comp continuous_subtype_val).subtype_mk _
  have cb : Continuous lt := by
    rw [continuous_iff_continuousAt]
    intro t
    have cl (d : D) : ∀ᶠ t' in 𝓝 t, (lt t').val d = (lt t).val d := by
      obtain ⟨m,rfl⟩ := (b _ t.property).2 d
      obtain ⟨s,hs,rfl⟩ := h.through _ m
      rw [read]
      have c : Continuous (fun t : V => t.val.proj) := continuous_proj.comp continuous_subtype_val
      filter_upwards [c.continuousAt.eventually (hi _ t.property s hs),
        continuous_subtype_val.continuousAt.eventually (test _ s hs)] with t' h' ht'
      rw [← h', read]
      exact ht'

    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.mpr cl] with t' ht'
    exact Subtype.ext (DFunLike.ext _ _ ht').symm
  have cm : Continuous mk := by
    rw [continuous_induced_rng]
    apply continuous_generateFrom_iff.mpr
    rintro _ (⟨_,ho⟩|⟨s,n⟩)
    · exact ho.preimage (continuous_subtype_val.comp continuous_fst)
    · suffices IsOpen {p : U × L | good p.1 s ∧ p.2.val (i _ (s p.1)) = n} from this
      apply isOpen_iff_mem_nhds.mpr
      rintro p ⟨hs,rfl⟩
      have ct : ContinuousAt (fun p : U × L => p.1.val) p :=
        (continuous_subtype_val.comp continuous_fst).continuousAt
      have cl : ∀ᶠ q in 𝓝 p, q.2 = p.2 :=
        continuous_snd.continuousAt.eventually ((isOpen_discrete {p.2}).eventually_mem rfl)
      filter_upwards [ct.eventually ((h.opened s).eventually_mem hs),
        ct.eventually (hi _ p.1.property _ hs),cl] with q hq e e'
      exact ⟨hq,congrArg₂ (fun (l : L) d => l.val d) e' e⟩
  have : IsEvenlyCovered (proj : T → X) x L :=
    ⟨‹_›,U,hx,hu,hu.preimage continuous_proj,
      ⟨⟨_,mk,li,ri⟩,cp.prodMk cb,cm⟩, fun _ => rfl⟩
  exact this.to_isEvenlyCovered_preimage

end Total
/-- Trivialize on a pointed finite cover. -/
lemma trivialize (h : FlatFamily F good) (x : X) :
    ∃ (T : Type) (_ : TopologicalSpace T) (p : T → X) (e : ∀ t, (F (p t)).Hom (F x)),
    IsFiniteCover p ∧ x ∈ range p ∧ (∀ t, Bijective (e t)) ∧
    ∀ t s, good (p t) s → ∀ᶠ u in 𝓝 t, e u (s (p u)) = e t (s (p t)) := by
  have := h.fin x
  exact ⟨Total F good (F x), _, Total.proj, Total.e,
    ⟨Total.covering h, Total.finite_fiber h⟩,
    ⟨⟨x,(F x).id,bijective_id⟩,rfl⟩, Total.bij, Total.test⟩

end FlatFamily
end BSD.Plate.Artin

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
