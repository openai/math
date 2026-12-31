module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Smooth algebra in the zoom calculus

We develop the width and smooth algebra, including composition on
suitable `KModel` domains, and verify that ordinary shapes, spheres and
products are such models.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## Models -/

theorem KModel.compactZ_Icc (l r : K) : CompactZ (Set.Icc l r) :=
  let ⟨_, h, g⟩ := rep_Icc l r
  ⟨_, fun {_} => h _, fun {a} ha => (g a ha).imp fun _ H => H.symm⟩

theorem compactZ_ksph (n : ℕ) : CompactZ (Set.univ : Set (KSph n)) :=
  ⟨Set.univ, fun {x} _ => ⟨_, Set.mem_univ _, KSph.reads_of x⟩,
    fun {a} _ => ⟨_, .of_forall (Set.mem_univ _), .rep a⟩⟩

namespace KModel

theorem has_dist (A : Type) {R : Type} [Reps A R] [KClose A] [KModel A] :
    ∃ d : A × A → K, Lifts d ∧ (∀ x y, d (x, y) = 0 ↔ x = y) ∧
      ∀ p x y, Price p (d (x, y)) ↔ kClose p x y :=
  dist

theorem has_crop {A R : Type} [Reps A R] [KClose A] [m : KModel A] {s : Set A}
    (p : ℝ) (h : CompactZ s) : ∃ t, CompactZ t ∧ kThick p s ⊆ t :=
  m.crop p s h

variable {A B R S : Type} [Reps A R] [Reps B S]

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [GenericTheory]

theorem price_crop (p : ℝ) :
    ∃ s, CompactZ s ∧ ∀ x : A, Price p x → x ∈ s := by
  obtain ⟨q, hq⟩ := exists_lt p
  have c := CompactZ.pi (ι := Cart.Index A) (fun _ => compactZ_Icc (-mon q) (mon q))
  refine ⟨_, c.image (LiftsOn.id.linear (Cart.coord (A := A)).symm.toLinearMap), ?_⟩
  intro x hx
  refine ⟨Cart.coord x, fun i => ?_, Cart.coord.symm_apply_apply x⟩
  exact abs_le.mp (((Cart.price_iff.mp hx i).high hq).abs_lt_mon.le)

instance (priority := 10) : KModel A where
  dist :=
    ⟨fun p => Cart.size (p.1 - p.2),
      (LiftsOn.id.fst.sub LiftsOn.id.snd).post Cart.lifts_size,
      fun _ _ => Cart.size_eq_zero.trans sub_eq_zero,
      fun _ _ _ => Cart.price_size⟩
  crop p s h := by
    obtain ⟨q, g⟩ := h.exists_price
    obtain ⟨t, c, k⟩ := price_crop (A := A) (min p q)
    refine ⟨_, c, fun x hx => k _ ?_⟩
    obtain ⟨y, hy, b⟩ := hx
    change High p (x - y) at b
    exact sub_add_cancel x y ▸ (b.price.mono (min_le_left ..)).add
      ((g _ hy).mono (min_le_right ..))

end

instance [GenericTheory] (n : ℕ) : KModel (KSph n) where
  dist := by
    obtain ⟨d, l, e, h⟩ := has_dist (Fin (n+1) → K)
    have v : Lifts (fun x : KSph n => x.val) :=
      ⟨fun q => q.val, fun _ _ _ hx => hx.ksph_val⟩
    exact ⟨fun p => d (p.1.val, p.2.val),
      ((LiftsOn.id.fst.post v).pair (LiftsOn.id.snd.post v)).post l,
      fun _ _ => (e ..).trans Subtype.val_injective.eq_iff,
      fun _ _ _ => h ..⟩
  crop _ _ _ := ⟨_, compactZ_ksph n, Set.subset_univ _⟩

variable [KClose A] [KClose B] [KModel A] [KModel B] [GenericTheory]

instance : KModel (A × B) where
  dist := by
    obtain ⟨d, l, e, h⟩ := has_dist A
    obtain ⟨d', l', e', h'⟩ := has_dist B
    refine ⟨fun x => Cart.size (d (x.1.1, x.2.1), d' (x.1.2, x.2.2)),
      (((LiftsOn.id.fst.fst.pair LiftsOn.id.snd.fst).post l).pair
       ((LiftsOn.id.fst.snd.pair LiftsOn.id.snd.snd).post l')).post Cart.lifts_size, ?_, ?_⟩
    · intro x y
      exact Cart.size_eq_zero.trans (Prod.ext_iff.trans
        ((and_congr (e ..) (e' ..)).trans Prod.ext_iff.symm))
    · exact fun _ _ _ => Cart.price_size.trans (and_congr (h ..) (h' ..))
  crop p _ h := by
    obtain ⟨_, c, g⟩ := has_crop p h.fst
    obtain ⟨_, c', g'⟩ := has_crop p h.snd
    refine ⟨_, c.prod c', ?_⟩
    rintro x ⟨y, hy, b⟩
    obtain ⟨b, b'⟩ := mem_kBall_prod.mp b
    exact ⟨g ⟨_, ⟨_, hy, rfl⟩, b⟩, g' ⟨_, ⟨_, hy, rfl⟩, b'⟩⟩

variable {s : Set A}

theorem sandwich {p r : ℝ} (h : CompactZ s) (hr : p < r) :
    ∃ t, CompactZ t ∧ kThick r s ⊆ t ∧ t ⊆ kThick p s := by
  obtain ⟨d, l, _, e⟩ := has_dist A
  obtain ⟨u, c, b⟩ := has_crop r h
  obtain ⟨_, c', m, n⟩ := (c.prod h).sandwich (l.abs.restrict _) (mon r)
  refine ⟨_, c'.fst, ?_, ?_⟩
  · intro x hx
    have ux := b hx
    obtain ⟨y, hy, q, hq, h'⟩ := hx
    exact ⟨(x,y), m ⟨⟨ux, hy⟩, (((e ..).mpr h').high hq).abs_lt_mon⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨_, h'⟩, p'⟩ := n hx
    exact ⟨_, h', r, hr, (e ..).mp (.of_mon p')⟩

theorem uniform {f : A → B} (h : CompactZ s) (l : LiftsOn f s) (p : ℝ) :
    ∃ r, ∀ x ∈ s, ∀ y ∈ s, kClose r x y → kClose p (f x) (f y) := by
  obtain ⟨d, m, e, g⟩ := has_dist A
  obtain ⟨d', m', e', g'⟩ := has_dist B
  have l' : LiftsOn (fun x : A × A => d' (f x.1, f x.2)) (s ×ˢ s) :=
    ((l.comp LiftsOn.id.fst fun _ hx => hx.1).pair
      (l.comp LiftsOn.id.snd fun _ hx => hx.2)).post m'
  obtain ⟨r, k⟩ := (h.prod h).price_imp_price (m.restrict _) l'
    (fun _ _ e0 => (e' ..).mpr (congrArg f ((e ..).mp e0))) p
  exact ⟨r, fun x hx y hy h0 => (g' ..).mp (k (x,y) ⟨hx, hy⟩ ((g ..).mpr h0))⟩

theorem mapsTo_ball {f : A → B} {r : ℝ} (h : CompactZ s) (l : LiftsOn f (kThick r s))
    (p : ℝ) :
    ∃ q ≥ r, ∀ x ∈ s, Set.MapsTo f (kBall q x) (kBall p (f x)) := by
  obtain ⟨r', hr⟩ := exists_gt r
  obtain ⟨p', hp⟩ := exists_gt p
  obtain ⟨_, c, m, n⟩ := sandwich h hr
  obtain ⟨q, k⟩ := uniform c (l.mono n) p'
  refine ⟨max r' q, hr.le.trans (le_max_left ..), fun x hx y hy => ?_⟩
  refine ⟨p', hp, k _ (m ⟨_, hx, kBall_anti (le_max_left ..) hy⟩)
    _ (m (subset_kThick hx)) ?_⟩
  obtain ⟨_, hq, b⟩ := hy
  exact KClose.mono b ((le_max_right ..).trans hq.le)

end KModel

variable {A B C R S T : Type} [Reps A R] [Reps B S] [Reps C T]
variable [Arcs A] [Arcs B] [Arcs C] [KClose A] {r : ℝ} {s : Set A}

theorem SmoothZ.comp [KClose B] [KModel A] [KModel B] [GenericTheory]
    {f : A → B} {g : B → C} {t : Set B} (hg : SmoothZ g t) (hf : SmoothZ f s)
    (hs : CompactZ s) (m : Set.MapsTo f s t) :
    SmoothZ (fun x => g (f x)) s := by
  obtain ⟨r, hf⟩ := hf
  obtain ⟨p, hg⟩ := hg
  obtain ⟨_, h, k⟩ := KModel.mapsTo_ball hs hf.lifts p
  exact ⟨_, hg.comp (hf.weaken h) m k⟩

/-! ## General combinators -/

theorem RegularZ.post {f : A → B} {g : B → C} (h : RegularZ r f s)
    (l : Lifts g) (a : Hol g Set.univ) : RegularZ r (fun x => g (f x)) s :=
  ⟨h.lifts.post l, fun _ hx => a.comp_univ (h.hol _ hx)⟩

namespace SmoothZ
open Filter

theorem eventually {f : A → B} (h : SmoothZ f s) :
    ∀ᶠ r in atTop, RegularZ r f s :=
  let ⟨r, h⟩ := h
  (eventually_ge_atTop r).mono fun _ => h.weaken

theorem of_eventually {f : A → B} (h : ∀ᶠ r in atTop, RegularZ r f s) :
    SmoothZ f s :=
  h.exists

theorem exists_regularZ_ge {f : A → B} (h : SmoothZ f s) (r : ℝ) :
    ∃ p ≥ r, RegularZ p f s :=
  ((eventually_ge_atTop r).and h.eventually).exists

theorem const (b : B) : SmoothZ (fun _ => b) s := ⟨0, .const _⟩

theorem id' : SmoothZ (fun x => x) s := ⟨0, .id'⟩

theorem congr {f g : A → B} (h : SmoothZ f s) (e : Set.EqOn f g (kThick r s)) :
    SmoothZ g s :=
  let ⟨_, hp, k⟩ := h.exists_regularZ_ge r
  ⟨_, k.congr (e.mono (kThick_anti hp))⟩

theorem map {f : A → B} {g : A → C} (h : SmoothZ f s)
    (k : ∀ r, RegularZ r f s → RegularZ r g s) : SmoothZ g s :=
  let ⟨_, h⟩ := h
  ⟨_, k _ h⟩

theorem map₂ {D U : Type} [Reps D U] [Arcs D]
    {f : A → B} {g : A → C} {f' : A → D} (h : SmoothZ f s) (k : SmoothZ g s)
    (e : ∀ r, RegularZ r f s → RegularZ r g s → RegularZ r f' s) :
    SmoothZ f' s :=
  let ⟨_, hr, kr⟩ := (h.eventually.and k.eventually).exists
  ⟨_, e _ hr kr⟩

theorem post {f : A → B} {g : B → C} (h : SmoothZ f s)
    (l : Lifts g) (a : Hol g Set.univ) : SmoothZ (fun x => g (f x)) s :=
  h.map fun _ hr => hr.post l a

theorem pair {f : A → B} {g : A → C} (h : SmoothZ f s) (k : SmoothZ g s) :
    SmoothZ (fun x => (f x, g x)) s :=
  h.map₂ k fun _ => RegularZ.pair

theorem fst {f : A → B × C} (h : SmoothZ f s) : SmoothZ (fun x => (f x).1) s :=
  h.map fun _ => RegularZ.fst

theorem snd {f : A → B × C} (h : SmoothZ f s) : SmoothZ (fun x => (f x).2) s :=
  h.map fun _ => RegularZ.snd

end SmoothZ

section
variable {ι : Type} {D U : ι → Type} [∀ i, Reps (D i) (U i)] [∀ i, Arcs (D i)]
variable {f : A → ∀ i, D i}

theorem RegularZ.apply (h : RegularZ r f s) (i : ι) :
    RegularZ r (fun x => f x i) s :=
  ⟨h.lifts.apply i, fun _ hx => (h.hol _ hx).apply i⟩

theorem SmoothZ.apply (h : SmoothZ f s) (i : ι) :
    SmoothZ (fun x => f x i) s :=
  h.map fun _ hr => hr.apply i

theorem RegularZ.pi (h : ∀ i, RegularZ r (fun x => f x i) s) :
    RegularZ r f s :=
  ⟨.pi (fun i => (h i).lifts), fun _ hx _ a m i => (h i).hol _ hx a m⟩

theorem SmoothZ.pi [Finite ι] (h : ∀ i, SmoothZ (fun x => f x i) s) : SmoothZ f s :=
  of_eventually ((Filter.eventually_all.mpr fun i => (h i).eventually).mono fun _ => RegularZ.pi)

variable {m n : Type} {g : A → Matrix m n B}

theorem RegularZ.entry (h : RegularZ r g s) (i : m) (j : n) :
    RegularZ r (fun x => g x i j) s :=
  (RegularZ.apply (f := fun x i j => g x i j) h i).apply j

theorem SmoothZ.entry (h : SmoothZ g s) (i : m) (j : n) :
    SmoothZ (fun x => g x i j) s :=
  h.map fun _ hr => hr.entry i j

theorem RegularZ.matrix (h : ∀ i j, RegularZ r (fun x => g x i j) s) :
    RegularZ r g s :=
  RegularZ.pi (f := fun x i j => g x i j) (fun i => .pi (h i))

theorem SmoothZ.matrix [Finite m] [Finite n] (h : ∀ i j, SmoothZ (fun x => g x i j) s) :
    SmoothZ g s :=
  SmoothZ.pi (f := fun x i j => g x i j) (fun i => .pi (h i))

end

section
variable [KClose B] {f : A × B → C} {u : Set (A × B)} {t : Set B} {a : A} {b : B}

theorem RegularZ.left (h : RegularZ r f u) (m : ∀ x ∈ s, (x,b) ∈ u) :
    RegularZ r (fun x => f (x,b)) s :=
  h.comp (.pair .id' (.const _)) (fun _ => m _) fun _ _ _ hx =>
    mem_kBall_prod.mpr ⟨hx, mem_kBall⟩

theorem SmoothZ.left (h : SmoothZ f u) (m : ∀ x ∈ s, (x,b) ∈ u) :
    SmoothZ (fun x => f (x,b)) s :=
  let ⟨_, h⟩ := h
  ⟨_, h.left m⟩

theorem RegularZ.right (h : RegularZ r f u) (m : ∀ x ∈ t, (a,x) ∈ u) :
    RegularZ r (fun x => f (a,x)) t :=
  h.comp (.pair (.const _) .id') (fun _ => m _) fun _ _ _ hx =>
    mem_kBall_prod.mpr ⟨mem_kBall, hx⟩

theorem SmoothZ.right (h : SmoothZ f u) (m : ∀ x ∈ t, (a,x) ∈ u) :
    SmoothZ (fun x => f (a,x)) t :=
  let ⟨_, h⟩ := h
  ⟨_, h.right m⟩

theorem RegularZ.pre_fst {g : A → C} (h : RegularZ r g s)
    (m : Set.MapsTo Prod.fst u s) :
    RegularZ r (fun x => g x.1) u :=
  h.comp (.fst .id') m fun _ _ _ hx => (mem_kBall_prod.mp hx).1

theorem SmoothZ.pre_fst {g : A → C} (h : SmoothZ g s) (m : Set.MapsTo Prod.fst u s) :
    SmoothZ (fun x => g x.1) u :=
  let ⟨_, h⟩ := h
  ⟨_, h.pre_fst m⟩

theorem RegularZ.pre_snd {g : B → C} (h : RegularZ r g t)
    (m : Set.MapsTo Prod.snd u t) :
    RegularZ r (fun x => g x.2) u :=
  h.comp (.snd .id') m fun _ _ _ hx => (mem_kBall_prod.mp hx).2

theorem SmoothZ.pre_snd {g : B → C} (h : SmoothZ g t) (m : Set.MapsTo Prod.snd u t) :
    SmoothZ (fun x => g x.2) u :=
  let ⟨_, h⟩ := h
  ⟨_, h.pre_snd m⟩

end

/-! ## Linear algebra on Cartesian shapes -/

section
variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {f g : A → B}

theorem RegularZ.add (h : RegularZ r f s) (k : RegularZ r g s) :
    RegularZ r (fun x => f x + g x) s :=
  ⟨h.lifts.add k.lifts, fun _ hx => (h.hol _ hx).add (k.hol _ hx)⟩

theorem SmoothZ.add (h : SmoothZ f s) (k : SmoothZ g s) :
    SmoothZ (fun x => f x + g x) s :=
  h.map₂ k fun _ => RegularZ.add

theorem RegularZ.neg (h : RegularZ r f s) :
    RegularZ r (fun x => -f x) s :=
  ⟨h.lifts.neg, fun _ hx => (h.hol _ hx).neg⟩

theorem SmoothZ.neg (h : SmoothZ f s) :
    SmoothZ (fun x => -f x) s :=
  h.map fun _ => RegularZ.neg

theorem RegularZ.sub (h : RegularZ r f s) (k : RegularZ r g s) :
    RegularZ r (fun x => f x - g x) s :=
  ⟨h.lifts.sub k.lifts, fun _ hx => (h.hol _ hx).sub (k.hol _ hx)⟩

theorem SmoothZ.sub (h : SmoothZ f s) (k : SmoothZ g s) :
    SmoothZ (fun x => f x - g x) s :=
  h.map₂ k fun _ => RegularZ.sub

theorem RegularZ.smul {f : A → K} (h : RegularZ r f s) (k : RegularZ r g s) :
    RegularZ r (fun x => f x • g x) s :=
  ⟨h.lifts.smul k.lifts, fun _ hx => (h.hol _ hx).smul (k.hol _ hx)⟩

theorem SmoothZ.smul {f : A → K} (h : SmoothZ f s) (k : SmoothZ g s) :
    SmoothZ (fun x => f x • g x) s :=
  h.map₂ k fun _ => RegularZ.smul

theorem RegularZ.sum {ι : Type*} {t : Finset ι} {f : A → ι → B}
    (h : ∀ i ∈ t, RegularZ r (fun x => f x i) s) :
    RegularZ r (fun x => ∑ i ∈ t, f x i) s :=
  ⟨.sum (fun _ hi => (h _ hi).lifts), fun _ hx => .sum fun _ hi => (h _ hi).hol _ hx⟩

theorem SmoothZ.sum {ι : Type*} {t : Finset ι} {f : A → ι → B}
    (h : ∀ i ∈ t, SmoothZ (fun x => f x i) s) :
    SmoothZ (fun x => ∑ i ∈ t, f x i) s :=
  of_eventually (((Filter.eventually_all_finset t).mpr fun _ hi => (h _ hi).eventually).mono
    fun _ => RegularZ.sum)

variable [AddCommGroup C] [Module K C] [Prices C] [Cart C]
variable [AddCommGroup T] [Module ℝ T] [RepsCart C T]

theorem RegularZ.linear (h : RegularZ r f s) (L : B →ₗ[K] C) :
    RegularZ r (fun x => L (f x)) s :=
  ⟨h.lifts.linear L, fun _ hx => (h.hol _ hx).linear L⟩

theorem SmoothZ.linear (h : SmoothZ f s) (L : B →ₗ[K] C) :
    SmoothZ (fun x => L (f x)) s :=
  h.map fun _ hr => hr.linear L

theorem RegularZ.coord (h : RegularZ r f s) :
    RegularZ r (fun x => Cart.coord (f x)) s :=
  h.linear Cart.coord.toLinearMap

theorem SmoothZ.coord (h : SmoothZ f s) :
    SmoothZ (fun x => Cart.coord (f x)) s :=
  h.map fun _ => RegularZ.coord

theorem regularZ_coord_iff :
    RegularZ r f s ↔ ∀ i, RegularZ r (fun x => Cart.coord (f x) i) s :=
  ⟨fun h => h.coord.apply, fun h =>
    (RegularZ.linear (.pi h) Cart.coord.symm.toLinearMap).congr
      fun _ _ => Cart.coord.symm_apply_apply _⟩

theorem smoothZ_coord_iff :
    SmoothZ f s ↔ ∀ i, SmoothZ (fun x => Cart.coord (f x) i) s :=
  ⟨fun h => h.coord.apply, fun h =>
    SmoothZ.of_eventually ((Filter.eventually_all.mpr fun i => (h i).eventually).mono
      fun _ => regularZ_coord_iff.mpr)⟩

theorem RegularZ.linear_fam (h : RegularZ r f s) (L : A → B →ₗ[K] C)
    (hL : ∀ b, RegularZ r (fun x => L x b) s) :
    RegularZ r (fun x => L x (f x)) s := by
  let := Fintype.ofFinite (Cart.Index B)
  have e : (fun x => L x (f x)) =
      (fun x => ∑ i, Cart.coord (f x) i • L x (Cart.unit i)) := by
    simp only [← map_smul, ← map_sum, Cart.sum_coord]
  rw [e]
  exact .sum fun i _ => (h.coord.apply i).smul (hL _)

theorem SmoothZ.linear_fam (h : SmoothZ f s) (L : A → B →ₗ[K] C)
    (hL : ∀ b, SmoothZ (fun x => L x b) s) :
    SmoothZ (fun x => L x (f x)) s := by
  let := Fintype.ofFinite (Cart.Index B)
  have e : (fun x => L x (f x)) =
      (fun x => ∑ i, Cart.coord (f x) i • L x (Cart.unit i)) := by
    simp only [← map_smul, ← map_sum, Cart.sum_coord]
  rw [e]
  exact .sum fun i _ => (h.coord.apply i).smul (hL _)

variable {D U : Type} [Reps D U] [Arcs D]
variable [AddCommGroup D] [Module K D] [Prices D] [Cart D]
variable [AddCommGroup U] [Module ℝ U] [RepsCart D U]
variable {w : A → D}

theorem RegularZ.bilinear (h : RegularZ r f s) (k : RegularZ r w s)
    (L : B →ₗ[K] D →ₗ[K] C) :
    RegularZ r (fun x => L (f x) (w x)) s :=
  k.linear_fam (fun x => L (f x)) fun d => h.linear (L.flip d)

theorem SmoothZ.bilinear (h : SmoothZ f s) (k : SmoothZ w s)
    (L : B →ₗ[K] D →ₗ[K] C) :
    SmoothZ (fun x => L (f x) (w x)) s :=
  h.map₂ k fun _ hr kr => hr.bilinear kr L

end

/-! ## Ring operations -/

section
variable [Ring B] [Module K B] [Prices B] [Cart B]
variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {f : A → B}

section
variable [AddCommGroup C] [Module K C] [Prices C] [Cart C]
variable [AddCommGroup T] [Module ℝ T] [RepsCart C T]
variable [Module B C] [IsScalarTower K B C] [SMulCommClass K B C] {g : A → C}

theorem RegularZ.smul' (h : RegularZ r f s) (k : RegularZ r g s) :
    RegularZ r (fun x => f x • g x) s :=
  let L : B →ₗ[K] C →ₗ[K] C :=
    LinearMap.mk₂ K (· • ·) add_smul smul_assoc smul_add (fun _ _ _ => (smul_comm _ _ _).symm)
  h.bilinear k L

theorem SmoothZ.smul' (h : SmoothZ f s) (k : SmoothZ g s) :
    SmoothZ (fun x => f x • g x) s :=
  h.map₂ k fun _ => RegularZ.smul'

end

variable [IsScalarTower K B B] [SMulCommClass K B B] {g : A → B}

theorem RegularZ.mul (h : RegularZ r f s) (k : RegularZ r g s) :
    RegularZ r (fun x => f x * g x) s :=
  h.smul' k

theorem SmoothZ.mul (h : SmoothZ f s) (k : SmoothZ g s) :
    SmoothZ (fun x => f x * g x) s :=
  h.map₂ k fun _ => RegularZ.mul

theorem RegularZ.pow (h : RegularZ r f s) (n : ℕ) :
    RegularZ r (fun x => f x ^ n) s := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem SmoothZ.pow (h : SmoothZ f s) (n : ℕ) :
    SmoothZ (fun x => f x ^ n) s :=
  h.map fun _ hr => hr.pow n

end

section
variable [CommRing B] [Module K B] [Prices B] [Cart B]
variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [IsScalarTower K B B] [SMulCommClass K B B] {ι : Type*} {t : Finset ι} {f : A → ι → B}

theorem RegularZ.prod (h : ∀ i ∈ t, RegularZ r (fun x => f x i) s) :
    RegularZ r (fun x => ∏ i ∈ t, f x i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem SmoothZ.prod (h : ∀ i ∈ t, SmoothZ (fun x => f x i) s) :
    SmoothZ (fun x => ∏ i ∈ t, f x i) s :=
  of_eventually (((Filter.eventually_all_finset t).mpr fun _ hi => (h _ hi).eventually).mono
    fun _ => RegularZ.prod)

end

section

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem SmoothZ.exists_low [GenericTheory] {f : A → B}
    (h : SmoothZ f s) (hs : CompactZ s) (hn : ∀ x ∈ s, f x ≠ 0) :
    ∃ p, ∀ x ∈ s, Low p (f x) := by
  obtain ⟨p, g⟩ := hs.price_imp_price h.liftsOn (.const (1 : K))
    (fun _ hx he => (hn _ hx he).elim) 1
  exact ⟨p, fun _ hx he => not_le_of_gt zero_lt_one
    ((g _ hx he.price).le ExactPrice.one.low)⟩

end

section
variable [Field B] [Module K B] [Prices B] [Cart B]
variable [IsScalarTower K B B] [SMulCommClass K B B]
variable [PriceOne B] [PriceMul B] [PriceInv B] [Inv S] [RepsInv B S] [ArcTheory]
variable {f g : A → B} {p : ℝ}

theorem RegularZ.inv_of_ball (h : RegularZ r f s)
    (hp : ∀ x ∈ s, ∃ p, ∀ y ∈ kBall r x, ExactPrice p (f y)) :
    RegularZ r (fun x => (f x)⁻¹) s := by
  refine ⟨h.lifts.inv ?_, ?_⟩
  · rintro y ⟨x, hx, hy⟩
    obtain ⟨_, g⟩ := hp x hx
    exact (g _ hy).ne_zero
  · intro x hx
    obtain ⟨_, g⟩ := hp x hx
    exact (h.hol _ hx).inv g

theorem RegularZ.inv (h : RegularZ r f s) (hp : ∀ x ∈ kThick r s, ExactPrice p (f x)) :
    RegularZ r (fun x => (f x)⁻¹) s :=
  h.inv_of_ball fun _ hx => ⟨_, fun _ hy => hp _ ⟨_, hx, hy⟩⟩

theorem regularZ_inv_low (p : ℝ) :
    RegularZ p (fun x : B => x⁻¹) {x | Low p x} := by
  refine RegularZ.id'.inv_of_ball fun x (hx : Low p x) => ?_
  obtain ⟨q, h⟩ := exists_exact hx.ne_zero
  refine ⟨q, fun y (hy : High p (y - x)) => ?_⟩
  simpa only [add_sub_cancel] using h.add (hy.mono (h.price.le hx))

variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem RegularZ.div (h : RegularZ r f s) (k : RegularZ r g s)
    (hp : ∀ x ∈ kThick r s, ExactPrice p (g x)) :
    RegularZ r (fun x => f x / g x) s := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv hp)

variable [GenericTheory] [KModel A]

theorem SmoothZ.inv (h : SmoothZ f s) (hs : CompactZ s) (hn : ∀ x ∈ s, f x ≠ 0) :
    SmoothZ (fun x => (f x)⁻¹) s :=
  let ⟨p, hp⟩ := h.exists_low hs hn
  (regularZ_inv_low p).smoothZ.comp h hs fun _ => hp _

theorem SmoothZ.div (h : SmoothZ f s) (k : SmoothZ g s)
    (hs : CompactZ s) (hn : ∀ x ∈ s, g x ≠ 0) :
    SmoothZ (fun x => f x / g x) s := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv hs hn)

end

/-! ## Complex and elementary operations -/

section
variable {f : A → KC} {g : A → K}

theorem RegularZ.re (h : RegularZ r f s) :
    RegularZ r (fun x => (f x).re) s :=
  ⟨h.lifts.re, fun _ hx _ a m => (h.hol _ hx a m).re⟩

theorem SmoothZ.re (h : SmoothZ f s) :
    SmoothZ (fun x => (f x).re) s :=
  h.map fun _ => RegularZ.re

theorem RegularZ.im (h : RegularZ r f s) :
    RegularZ r (fun x => (f x).im) s :=
  ⟨h.lifts.im, fun _ hx _ a m => (h.hol _ hx a m).im⟩

theorem SmoothZ.im (h : SmoothZ f s) :
    SmoothZ (fun x => (f x).im) s :=
  h.map fun _ => RegularZ.im

theorem RegularZ.ofK {f : A → K} (h : RegularZ r f s) :
    RegularZ r (fun x => KC.ofK (f x)) s :=
  ⟨h.lifts.ofK, fun _ hx _ a m => (h.hol _ hx a m).ofK⟩

theorem SmoothZ.ofK {f : A → K} (h : SmoothZ f s) :
    SmoothZ (fun x => KC.ofK (f x)) s :=
  h.map fun _ => RegularZ.ofK

theorem RegularZ.mkKC {f : A → K} (h : RegularZ r f s) (k : RegularZ r g s) :
    RegularZ r (fun x => KC.mk (f x) (g x)) s :=
  ⟨h.lifts.mk k.lifts, fun _ hx _ a m => (h.hol _ hx a m).mk (k.hol _ hx a m)⟩

theorem SmoothZ.mkKC {f : A → K} (h : SmoothZ f s) (k : SmoothZ g s) :
    SmoothZ (fun x => KC.mk (f x) (g x)) s :=
  h.map₂ k fun _ => RegularZ.mkKC

open scoped ComplexConjugate

theorem RegularZ.«conj» (h : RegularZ r f s) :
    RegularZ r (fun x => conj (f x)) s :=
  (h.re.mkKC h.im.neg).congr fun _ _ => by
    apply KC.ext
    · simp only [KC.mk_re, KC.conj_re]
    · simp only [KC.mk_im, KC.conj_im]

theorem SmoothZ.«conj» (h : SmoothZ f s) :
    SmoothZ (fun x => conj (f x)) s :=
  h.map fun _ => RegularZ.«conj»

end

section
variable [ElemTheory]

theorem regularZ_sin : RegularZ 0 K.sin Set.univ :=
  ⟨LiftsOn.id.sin, fun _ _ => hol_sin _⟩

theorem regularZ_cos : RegularZ 0 K.cos Set.univ :=
  ⟨LiftsOn.id.cos, fun _ _ => hol_cos _⟩

theorem regularZ_phase : RegularZ 0 KC.phase Set.univ :=
  ⟨LiftsOn.id.phase, fun _ _ => hol_phase _⟩

theorem regularZ_wave : RegularZ 0 KC.wave Set.univ :=
  ⟨LiftsOn.id.wave, fun _ _ => hol_wave _⟩

theorem regularZ_flatGlue : RegularZ 0 K.flatGlue Set.univ :=
  ⟨LiftsOn.id.flatGlue, fun _ _ => hol_flatGlue _⟩

theorem regularZ_smoothTransition : RegularZ 0 K.smoothTransition Set.univ :=
  ⟨LiftsOn.id.smoothTransition, fun _ _ => hol_smoothTransition _⟩

theorem regularZ_sqrt (p : ℝ) : RegularZ p K.sqrt {x | Low p x} :=
  ⟨LiftsOn.id.sqrt, fun _ => hol_sqrt⟩

theorem regularZ_log (p : ℝ) : RegularZ p K.log {x | Low p x} := by
  refine ⟨LiftsOn.id.log ?_, fun _ => hol_log⟩
  rintro y ⟨x, hx, hy⟩
  simpa only [add_sub_cancel] using (Low.add hx hy).ne_zero

theorem regularZ_rlog (p : ℝ) : RegularZ p K.rlog {x | Low p x} :=
  ⟨LiftsOn.id.rlog, fun _ => hol_rlog⟩

theorem regularZ_norm (p : ℝ) : RegularZ p KC.abs {x | Low p x} :=
  ⟨LiftsOn.id.norm, fun _ => hol_norm⟩

theorem regularZ_exp : RegularZ 0 K.exp {x | ExpOK x} :=
  ⟨LiftsOn.id.exp (fun _ ⟨_, h, m⟩ => ExpOK.disc h m), fun _ => hol_exp⟩

theorem regularZ_cexp : RegularZ 0 KC.exp {x | ExpOK x.re} := by
  refine ⟨LiftsOn.id.cexp ?_, fun _ => hol_cexp⟩
  rintro y ⟨x, hx, hy⟩
  apply ExpOK.disc hx
  change High 0 (y.re - x.re)
  rw [← KC.sub_re]
  exact High.re hy

variable [GenericTheory] [KModel A] {f : A → K} {g : A → KC}

theorem SmoothZ.sin (h : SmoothZ f s) (hs : CompactZ s) :
    SmoothZ (fun x => K.sin (f x)) s :=
  regularZ_sin.smoothZ.comp h hs fun _ _ => Set.mem_univ _

theorem SmoothZ.cos (h : SmoothZ f s) (hs : CompactZ s) :
    SmoothZ (fun x => K.cos (f x)) s :=
  regularZ_cos.smoothZ.comp h hs fun _ _ => Set.mem_univ _

theorem SmoothZ.phase (h : SmoothZ f s) (hs : CompactZ s) :
    SmoothZ (fun x => KC.phase (f x)) s :=
  regularZ_phase.smoothZ.comp h hs fun _ _ => Set.mem_univ _

theorem SmoothZ.wave (h : SmoothZ f s) (hs : CompactZ s) :
    SmoothZ (fun x => KC.wave (f x)) s :=
  regularZ_wave.smoothZ.comp h hs fun _ _ => Set.mem_univ _

theorem SmoothZ.flatGlue (h : SmoothZ f s) (hs : CompactZ s) :
    SmoothZ (fun x => K.flatGlue (f x)) s :=
  regularZ_flatGlue.smoothZ.comp h hs fun _ _ => Set.mem_univ _

theorem SmoothZ.smoothTransition (h : SmoothZ f s) (hs : CompactZ s) :
    SmoothZ (fun x => K.smoothTransition (f x)) s :=
  regularZ_smoothTransition.smoothZ.comp h hs fun _ _ => Set.mem_univ _

theorem SmoothZ.sqrt (h : SmoothZ f s) (hs : CompactZ s) (hn : ∀ x ∈ s, f x ≠ 0) :
    SmoothZ (fun x => K.sqrt (f x)) s :=
  let ⟨p, hp⟩ := h.exists_low hs hn
  (regularZ_sqrt p).smoothZ.comp h hs fun _ => hp _

theorem SmoothZ.log (h : SmoothZ f s) (hs : CompactZ s) (hn : ∀ x ∈ s, f x ≠ 0) :
    SmoothZ (fun x => K.log (f x)) s :=
  let ⟨p, hp⟩ := h.exists_low hs hn
  (regularZ_log p).smoothZ.comp h hs fun _ => hp _

theorem SmoothZ.rlog (h : SmoothZ f s) (hs : CompactZ s) (hn : ∀ x ∈ s, f x ≠ 0) :
    SmoothZ (fun x => K.rlog (f x)) s :=
  let ⟨p, hp⟩ := h.exists_low hs hn
  (regularZ_rlog p).smoothZ.comp h hs fun _ => hp _

theorem SmoothZ.norm (h : SmoothZ g s) (hs : CompactZ s) (hn : ∀ x ∈ s, g x ≠ 0) :
    SmoothZ (fun x => KC.abs (g x)) s :=
  let ⟨p, hp⟩ := h.exists_low hs hn
  (regularZ_norm p).smoothZ.comp h hs fun _ => hp _

theorem SmoothZ.exp (h : SmoothZ f s) (hs : CompactZ s) (he : ∀ x ∈ s, ExpOK (f x)) :
    SmoothZ (fun x => K.exp (f x)) s :=
  regularZ_exp.smoothZ.comp h hs fun _ => he _

theorem SmoothZ.cexp (h : SmoothZ g s) (hs : CompactZ s) (he : ∀ x ∈ s, ExpOK (g x).re) :
    SmoothZ (fun x => KC.exp (g x)) s :=
  regularZ_cexp.smoothZ.comp h hs fun _ => he _

end

/-! ## Integration -/

section
variable [GenericTheory] [IntegrationTheory]
variable {X U : Type} [Reps X U] {μ : MeasureZ X}
variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem regularZ_integralZ [μ.Local] {f : A → X → B}
    (hl : LiftsOn (Function.uncurry f) (kThick r s ×ˢ μ.set))
    (ha : ∀ a ∈ s, ∀ x ∈ μ.set, Hol (fun y => f y x) (kBall r a))
    (hs : SupportFamilyZ f (kThick r s) μ.set) :
    RegularZ r (fun y => integralZ μ (f y)) s := by
  refine ⟨hl.integralZ hs, ?_⟩
  obtain ⟨_, c, m, h⟩ := hs
  intro a hsa y hy hb
  have mem : ∀ t ∈ delta, y t ∈ kThick r s :=
    fun _ ht => ⟨_, hsa, hb ht⟩
  exact arc_integralZ_local (fun _ hx => ha a hsa _ hx hy hb)
    (fun t ht => hl.comp ((LiftsOn.const (y t)).pair .id) fun _ hx => ⟨mem _ ht, hx⟩)
    c m (fun _ ht => h _ (mem _ ht))

theorem regularZ_integralZ_finite [μ.Finite] {f : A → X → B}
    (hl : LiftsOn (Function.uncurry f) (kThick r s ×ˢ μ.set))
    (ha : ∀ a ∈ s, ∀ x ∈ μ.set, Hol (fun y => f y x) (kBall r a)) :
    RegularZ r (fun y => integralZ μ (f y)) s :=
  regularZ_integralZ hl ha (.of_compact μ.compact_set ..)

variable [Arcs X] [KClose X] {f : A × X → B}

theorem RegularZ.integralZ [μ.Local] (h : RegularZ r f (s ×ˢ μ.set))
    (hs : SupportFamilyZ (Function.curry f) (kThick r s) μ.set) :
    RegularZ r (fun y => ∫ᶻ x, f (y,x) ∂μ) s :=
  regularZ_integralZ
    (h.lifts.mono (by rw [kThick_prod]; exact Set.prod_mono .rfl subset_kThick))
    (fun _ ha _ hx => (h.left (fun _ hy => ⟨hy, hx⟩)).hol _ ha) hs

theorem RegularZ.integralZ_finite [μ.Finite] (h : RegularZ r f (s ×ˢ μ.set)) :
    RegularZ r (fun y => ∫ᶻ x, f (y,x) ∂μ) s :=
  h.integralZ (.of_compact μ.compact_set ..)

theorem SmoothZ.integralZ [μ.Local] (h : SmoothZ f (s ×ˢ μ.set))
    (hs : SupportFamilyZ (Function.curry f) (kThick r s) μ.set) :
    SmoothZ (fun y => ∫ᶻ x, f (y,x) ∂μ) s :=
  let ⟨_, hr, h⟩ := h.exists_regularZ_ge r
  let ⟨_, c, m, h'⟩ := hs
  ⟨_, h.integralZ ⟨_, c, m, fun _ hx => h' _ (kThick_anti hr hx)⟩⟩

theorem SmoothZ.integralZ_finite [μ.Finite] (h : SmoothZ f (s ×ˢ μ.set)) :
    SmoothZ (fun y => ∫ᶻ x, f (y,x) ∂μ) s :=
  let ⟨_, h⟩ := h
  ⟨_, h.integralZ_finite⟩

end

/-! ## Uniform approximation -/

section
variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem RegularZ.limit {f : A → B}
    (h : ∀ p : ℝ, ∃ g : A → B, RegularZ r g s ∧ ∀ x ∈ kThick r s, Price p (g x - f x)) :
    RegularZ r f s := by
  refine ⟨.limit (fun p => ?_), ?_⟩
  · obtain ⟨g, hg, hp⟩ := h p
    exact ⟨g, hg.lifts, hp⟩
  · intro x hx a ha hm
    apply arc_of_approx
    intro q hq p
    obtain ⟨g, hg, hp⟩ := h p
    exact ⟨_, hg.hol x hx ha hm, fun _ ht =>
      (hp _ ⟨_, hx, hm (ht.high hq)⟩).sub_symm⟩

end

/-! ## Sphere values -/

section
variable {n : ℕ} {f : A → KSph n}

theorem KSph.val_ne_zero (x : KSph n) : x.val ≠ 0 := by
  intro e
  have k := x.2
  rw [e, dotProduct_zero] at k
  exact zero_ne_one k

omit [Arcs A] [KClose A] in
theorem ZoomCalc.LiftsOn.ksph_val (h : LiftsOn f s) :
    LiftsOn (fun x => (f x).val) s :=
  ⟨fun x => (h.model x).val, fun _ hx _ g => (h.models hx g).ksph_val⟩

omit [Arcs A] [KClose A] in
theorem liftsOn_ksph_iff :
    LiftsOn f s ↔ LiftsOn (fun x => (f x).val) s := by
  refine ⟨LiftsOn.ksph_val, ?_⟩
  rintro ⟨w, hw⟩
  refine ⟨fun x => sph.toSph (w x), fun x hx _ g => ?_⟩
  rw [← KSph.toSph_val_self (f x)]
  exact (hw hx g).toSph (KSph.val_ne_zero _)

theorem RegularZ.ksph_val (h : RegularZ r f s) :
    RegularZ r (fun x => (f x).val) s :=
  ⟨h.lifts.ksph_val, h.hol⟩

theorem regularZ_ksph_iff :
    RegularZ r f s ↔ RegularZ r (fun x => (f x).val) s :=
  ⟨RegularZ.ksph_val, fun h => ⟨liftsOn_ksph_iff.mpr h.lifts, h.hol⟩⟩

theorem SmoothZ.ksph_val (h : SmoothZ f s) :
    SmoothZ (fun x => (f x).val) s :=
  h.map fun _ => RegularZ.ksph_val

theorem smoothZ_ksph_iff :
    SmoothZ f s ↔ SmoothZ (fun x => (f x).val) s :=
  exists_congr fun _ => regularZ_ksph_iff

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
