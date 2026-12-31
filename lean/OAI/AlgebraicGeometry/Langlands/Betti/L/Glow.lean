module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.AnPlot
public import OAI.AlgebraicGeometry.Langlands.Betti.L.Seed
public import OAI.AlgebraicGeometry.Langlands.Betti.An.Alg
public import OAI.AlgebraicGeometry.Langlands.Betti.L.Spike

/-!
# Analytic data from line generators
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
variable {X Y : Over (spec ℂ)}
open Filter Topology

variable {d : ℕ}

namespace Lantern

lemma holo_scalar (s : (QC.unit X.left).Sec) : Holo (fun x : An X => (s.eval x.val : ℂ)) := by
  suffices h : ∀ {T : Type} [TopologicalSpace T] {p : T → An X} {R : An.Regular T} {x},
      An.FamilyAt R p x → R.atPt (fun z => s.eval (p z).val) x from
    ⟨An.continuous_of_family _ (fun e => h e), fun _ _ _ e => h e⟩
  rintro _ _ p R x ⟨A, y, v, h⟩
  apply R.congr (h.self_of_nhds.2 (s.eval y))
  exact h.mono fun _ w => s.naturality _ w.1

lemma gauge (t : Lantern X) (hx : IsScheme X.left) : Gauge t.p t.r where
  holo := An.holo _
  ne := t.r_ne _ _
  split := by
    intro y
    obtain ⟨U, g, hg, z, rfl⟩ :=
      local_split hx (f := t.π) t.M.locallyNonempty_frames.zarSurj y
    obtain ⟨q, -, hq, w⟩ := reverse ((An.localIso_open hg).isoAt (x := z))
    exact ⟨_, (An.holo g).holoAt.comp hq.holoAt, w⟩

variable {t : Lantern X}

def Bulb.beam (b : t.Bulb d) : Beam (An t.roof) d where
  z x i := t.co (b.s i) x
  holo i := holo_scalar (t.coordinate (b.s i))
  ne x h := (b.live x).elim fun i hi => hi (congrFun h i)

lemma Bulb.scale (b : t.Bulb d) {x y : An t.roof} (h : t.p x = t.p y) :
    b.beam.z x = t.r x y • b.beam.z y := funext fun _ => t.co_scale _ h

lemma Bulb.potential (b : t.Bulb d) : Potential t.p t.r (-b.beam.alpha) :=
  b.beam.potential fun _ _ => b.scale

lemma lift_open {f : Y ⟶ X} (hf : OpenImm f.left) {s : Set (An X)}
    (h : Set.range (An.map f) = s) :
    ∃ g : s → An Y, Holo g ∧ ∀ x, An.map f (g x) = x := by
  choose g hg using fun x : s => show x.val ∈ Set.range (An.map f) from h.symm ▸ x.property
  exact ⟨g, holo_iff.mpr (fun _ => (An.holoAt_open hf).mp
    (holo_val.holoAt.congr (Eventually.of_forall fun x => (hg x).symm))), hg⟩

lemma light (v : t.Shade) {f : Y ⟶ X} (hf : OpenImm f.left) {s : Set (An X)}
    (h : Set.range (An.map f) = s) (b : (t.lower f).Bulb d) (k : An X → V d)
    (hb : ∀ i x, (t.lower f).image (t.narrow f v) (b.s i) x = k (An.map f x) i) :
    ∃ c : Light t.p t.r d s, ∀ x : t.p ⁻¹' s, t.shade v x = 1 → c.z x = k (t.p x) := by
  obtain ⟨g, hg, eg⟩ := lift_open (f := t.raise f) (hf.base (t.cartesian f))
    ((reach (t.cartesian f).flip).trans (congrArg _ h))
  have e x : An.map f ((t.lower f).p (g x)) = t.p x := congrArg t.p (eg x)
  refine ⟨⟨b.beam.along hg, ?_⟩, ?_⟩
  · intro x y h
    have hp := An.map_injective hf.mono ((e x).trans (h.trans (e y).symm))
    have r := (t.r_raise f _ _ hp)
    rw [eg, eg] at r
    rw [r]
    exact b.scale hp
  · intro x w
    have u : (t.lower f).shade (t.narrow f v) (g x) = 1 := by rw [← t.shade_raise, eg, w]
    rw [← e]
    funext i
    rw [← hb, ← (t.lower f).shade_mul, u, mul_one]
    rfl

lemma clean (v : t.Shade) {f : Y ⟶ X} (hf : OpenImm f.left) {s : Set (An X)}
    (h : Set.range (An.map f) = s)
    (e : (t.lower f).Eye) (w : ∀ x, (t.lower f).image (t.narrow f v) e.s x = 1) :
    ∃ σ : s → An t.roof, Holo σ ∧ (∀ y, t.p (σ y) = y) ∧ ∀ y, t.shade v (σ y) = 1 := by
  obtain ⟨g, hg, eg⟩ := lift_open hf h
  exact ⟨_, (An.holo (e.lift ≫ t.raise f)).comp hg, eg,
    fun y => ((t.lower f).shade_lift _ e _).trans (w (g y))⟩

end Lantern

variable {t : Lantern Y} {v : t.Shade} {q : Y ⟶ X} {o : An X}
variable {s : Set (An X)} {z : An X → V d}

lemma Stem.spike (hy : IsScheme Y.left) (h : Stem t v q o) (b : Bud t v q s z)
    (hd : 0 < d) (hs : IsOpen s) (ho : o ∈ s) (hz : IsoAt z o) (zero : z o = 0) :
    Nonempty (Spike t.p t.r (An.map q) o d) := by
  obtain ⟨_, j, hj, hj', ej, ej', e, w⟩ := h.off
  obtain ⟨_, f, hf, ef, c, hc⟩ := b.core
  obtain ⟨C, hC⟩ := Lantern.light v hf ef c (z ∘ An.map q) hc
  obtain ⟨D, hD⟩ := Lantern.light v hj ej e.bulb (fun _ => 1) (fun _ => w)
  obtain ⟨σ, hσ, eq, ss⟩ := Lantern.clean v hj ej e w
  refine ⟨⟨t.gauge hy, An.holo q, ?_, ?_, hd, s, hs, ho, z, zero, hz, C, _, rfl, D,
    σ, eq, hσ, ?_, fun y _ => hD _ (ss y)⟩⟩
  · intro y k
    obtain ⟨u, rfl⟩ := show y ∈ Set.range (An.map j) by rw [ej]; exact k
    exact (An.localIso_open hj).isoAt.comp_iff.mp (An.localIso_open hj').isoAt
  · intro x k
    obtain ⟨u, rfl⟩ := show x ∈ Set.range (An.map (j ≫ q)) by rw [ej']; exact k
    exact ⟨An.map j u, rfl⟩
  · intro y k
    exact (hC _ (ss y)).trans (congrArg (z ∘ An.map q) (eq y))

open HTheory

def AxisAt (x : An X) (n : ℕ) : Prop :=
  ∃ (A : CommAlgCat.{0} ℂ) (f : An.ofAlg A ⟶ X) (y : An (An.ofAlg A)) (z : Fin n → A),
    OpenImm f.left ∧ An.map f y = x ∧ LocalIso (An.vector z) ∧
    Ideal.span (Set.range z) = RingHom.ker y.value

namespace Seed
open QIdeal

variable {A : CommAlgCat.{0} ℂ}

def functionOf (b : A) : (QC.unit (An.ofAlg A).left).Sec where
  eval x := CommAlgCat.Hom.hom x b
  naturality := by rintro _ _ x _ φ rfl; rfl

variable {x : basePt ℂ ⟶ X} {I : QIdeal X.left} {a : Stamp Y.left}

lemma spans (P : Z.PointChart d x q I a) (f : An.ofAlg A ⟶ X)
    (hf : OpenImm f.left) (y : An (An.ofAlg A))
    (hy : An.map f y = (An.pointEquiv X).symm x)
    (u : Fin d → A) (gen : Ideal.span (Set.range u) = RingHom.ker y.value) :
    span (functionOf ∘ u) = I.pull f.left := by
  let φ : CommAlgCat.of ℤ A ⟶ complexTest := y.val
  have w : 𝟙 _ ≫ x.left = Spec.map φ ≫ f.left := by
    rw [Category.id_comp]
    exact (ofPoint_app_id _).symm.trans ((congrArg An.hom hy).symm.trans (An.hom_map _ _))
  have sq : IsPullback (𝟙 _) (Spec.map φ) x.left f.left := by
    have := hf.mono
    refine IsPullback.mk' w (fun _ _ _ e _ => (cancel_mono _).mp e) ?_
    intro _ i j h
    exact ⟨i, Category.comp_id _, (cancel_mono f.left).mp
      ((Category.assoc ..).trans ((congrArg (i ≫ ·) w.symm).trans h))⟩
  let b := 𝟙 (CommAlgCat.of ℤ A)
  have hz := P.defines.val_ker (f.left.app b) (φ := φ) (i := 𝟙 _)
    (by rwa [ofPoint_app_id])
  have e : (span (functionOf ∘ u)).val b = (I.pull f.left).val b :=
    (val_span ..).trans (gen.trans hz.symm)
  exact QIdeal.ext fun c => ((span (functionOf ∘ u)).naturality c b).trans
    ((congrArg (Ideal.map _) e).trans ((I.pull f.left).naturality c b).symm)

theorem spike (G : Geometry ℂ) [CartierAPI] (P : Z.PointChart d x q I a)
    (h : AxisAt ((An.pointEquiv X).symm x) d) :
    Nonempty (Spike (lamp Y a).p (lamp Y a).r (An.map q) ((An.pointEquiv X).symm x) d) := by
  obtain ⟨A, f, y, u, hf, hy, hu, gen⟩ := h
  let : Nonempty (An (An.ofAlg A)) := ⟨y⟩
  obtain ⟨g, hg⟩ := (An.map_injective hf.mono).hasLeftInverse
  let z := An.vector u ∘ g
  have b := bud G P f hf _ (spans P f hf y hy u gen) z
    (fun _ _ => congrFun (congrArg (An.vector u) (hg _).symm) _)
  refine (stem G P).spike P.cspU.proper.finiteType.locallyFiniteType.representable.here
    b P.pos (An.open_embedding hf).isOpen_range ⟨y, hy⟩ ?_ ?_
  · rw [← hy]
    exact (An.localIso_open hf).isoAt.comp_iff.mp
      (hu.isoAt.congr (Eventually.of_forall fun _ => congrArg (An.vector u) (hg _).symm))
  · rw [← hy, show z (An.map f y) = An.vector u y from congrArg (An.vector u) (hg y)]
    exact funext fun i => show u i ∈ RingHom.ker y.value by
      rw [← gen]
      exact Ideal.subset_span ⟨i, rfl⟩

end Seed
end OAI.AlgebraicGeometry.Langlands.Betti.L
