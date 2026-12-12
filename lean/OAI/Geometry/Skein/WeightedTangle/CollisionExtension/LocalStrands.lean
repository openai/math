import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.GeneralPosition
import OAI.Geometry.Skein.WeightedTangle.Plots

/-!
Local inversion and isolated roots identify individual strands in a moving tangle near a regular
point.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension

section
variable {T : Type} [TopologicalSpace T] [FirstCountableTopology T]

def line (y : T) : ℕ → Set T := (exists_antitone_basis (𝓝 y)).choose

lemma nest (y : T) : (𝓝 y).HasAntitoneBasis (CollisionExtension.line y) :=
  (exists_antitone_basis (𝓝 y)).choose_spec

def IsolatedRoot (y : T) (R : T → Prop) (z : T) :=
  R z ∧ ∃ n, z ∈ CollisionExtension.line y n ∧ ∀ t ∈ CollisionExtension.line y n, R t → z = t

open scoped Classical in
/-- Select the solution if it is unique in some basic neighborhood. -/
def chooseRoot (y : T) (R : T → Prop) : T :=
  if h : ∃ z, IsolatedRoot y R z then h.choose else y

lemma chooseRoot_eq {y z : T} {R : T → Prop} (e : IsolatedRoot y R z) :
    chooseRoot y R = z := by
  have a := Exists.intro _ e
  rw [chooseRoot, dite_eq_left a]
  have b := a.choose_spec
  generalize a.choose = x at *
  obtain ⟨r, m, u, v⟩ := e
  obtain ⟨p, n, s, t⟩ := b
  rcases le_total m n with h|h
  · exact (v x ((nest y).2 h s) p).symm
  · exact t _ ((nest y).2 h u) r

end

variable {l m n : ℕ} {A : OpenManifold l} {B : OpenManifold m} {C : OpenManifold n}
variable {p : P} {x : A.X} {y : B.X}

/-- Equations for relation S cutting out a graph y=f(x). -/
def ImplicitSystem (C : OpenManifold n) (S : P → A.X → B.X → Prop)
    (p : P) (x : A.X) (y : B.X) :=
  ∀ᶠ s in Topology.AffinePlot.cover P.s, p.val ∈ s.v →
    ∃ (a : P.E × A.X → C.X) (b : P.E × B.X → C.X),
      SmoothAt ((vec P.E).prod A) C a (p.val, x) ∧
      SmoothAt ((vec P.E).prod B) C b (p.val, y) ∧
      LocalDiffeoAt B C (fun t => b (p.val, t)) y ∧
      ∀ᶠ z : (P × A.X) × B.X in 𝓝 ((p, x), y), z.1.1.val ∈ s.v →
        (S z.1.1 z.1.2 z.2 ↔ b (z.1.1.val, z.2) = a (z.1.1.val, z.1.2))

def Solution (S : P → A.X → B.X → Prop) (p : P) (x : A.X) (y : B.X)
    (f : P → A.X → B.X) :=
  f p x = y ∧ PlotAt A B f p x ∧
    ∀ᶠ z : (P × A.X) × B.X in 𝓝 ((p, x), y),
      S z.1.1 z.1.2 z.2 ↔ f z.1.1 z.1.2 = z.2

variable {S : P → A.X → B.X → Prop}

lemma first_countable (A : OpenManifold l) : FirstCountableTopology A.X := by
  constructor
  intro x
  obtain ⟨c, hx⟩ := A.atlas.exists_euclidean_chart x
  have h : LocalDiffeoAt A (TangleCategory.Euclidean l) c x :=
    localDiffeoAt_partialDiffeo (A := A) (B := TangleCategory.Euclidean l) c hx
  have eq := h.localDiffeoAt_inv.map
  rw [h.at_inv] at eq
  rw [← eq]
  infer_instance

attribute [local instance] first_countable

lemma solve (i : ImplicitSystem C S p x y) (ok : S p x y) :
    Solution S p x y (fun q z => chooseRoot y (S q z)) := by
  let T (z : (P × A.X) × B.X) :=
    S z.1.1 z.1.2 z.2 ↔ chooseRoot y (S z.1.1 z.1.2) = z.2
  suffices e : ∀ᶠ s in Topology.AffinePlot.cover P.s, p.val ∈ s.v →
      (∃ g : P.E × A.X → B.X, SmoothAt ((vec P.E).prod A) B g (p.val, x) ∧
         ∀ᶠ z : P × A.X in 𝓝 (p, x), z.1.val ∈ s.v → g (z.1.val, z.2) = chooseRoot y (S z.1 z.2)) ∧
      (∀ᶠ z : (P × A.X) × B.X in 𝓝 ((p, x), y), z.1.1.val ∈ s.v → T z) by
    have g := eventually_of_pieces (p := p) (l := 𝓝 ((p, x), y)) (u := fun z => z.1.1) (v := T)
      continuous_fst.fst.continuousAt (e.mono fun _ h a => (h a).2)
    exact ⟨g.self_of_nhds.mp ok, e.mono (fun _ h a => (h a).1), g⟩
  filter_upwards [i] with s q hp
  obtain ⟨a, b, ha, hb, r, k⟩ := q hp
  have hit : «over» a (p.val, x) = «over» b (p.val, y) :=
    Prod.ext rfl ((k.self_of_nhds hp).mp ok).symm
  have h := hb.localDiffeoAt_over r
  have sa : SmoothAt ((vec P.E).prod A) ((vec P.E).prod C) («over» a) (p.val, x) :=
    smoothAt_fst.pair ha
  let g z := (h.inv («over» a z)).2
  have gy : g (p.val,x) = y := by simp only [g,hit,h.at_inv]
  have sg : SmoothAt ((vec P.E).prod A) B g (p.val, x) := by
    have d := h.localDiffeoAt_inv.smoothAt
    rw [← hit] at d
    exact (PlotAt.post sa d).snd
  have tends : Tendsto (fun z : P × A.X => g (z.1.val, z.2)) (𝓝 (p, x)) (𝓝 y) := by
    rw [← gy]
    exact sg.continuous.tendsto.comp PlotAt.pv
  have e : ∀ᶠ z : (P × A.X) × B.X in 𝓝 ((p, x), y), z.1.1.val ∈ s.v →
      (S z.1.1 z.1.2 z.2 ↔ g (z.1.1.val, z.1.2) = z.2) := by
    have c : Tendsto (fun z : (P × A.X) × B.X => «over» a (z.1.1.val, z.1.2))
        (𝓝 ((p, x), y)) (𝓝 («over» b (p.val, y))) := by
      rw [← hit]
      exact sa.continuous.tendsto.comp (PlotAt.pv.comp continuous_fst.continuousAt)
    have d : Tendsto (fun z : (P × A.X) × B.X => (z.1.1.val, z.2))
        (𝓝 ((p, x), y)) (𝓝 (p.val, y)) :=
      ((continuous_subtype_val.comp continuous_fst.fst).prodMk continuous_snd).continuousAt
    filter_upwards [k, c.eventually h.right, d.eventually h.left] with z k u v i
    change «over» b (h.inv («over» a (z.1.1.val, z.1.2))) = «over» a (z.1.1.val, z.1.2) at u
    rw [k i]
    constructor
    · intro t
      have eq : «over» b (z.1.1.val, z.2) = «over» a (z.1.1.val, z.1.2) := Prod.ext rfl t
      exact congrArg Prod.snd ((congrArg _ eq.symm).trans v)
    · intro t
      have eq : h.inv («over» a (z.1.1.val, z.1.2)) = (z.1.1.val, z.2) :=
        Prod.ext (by have g := congrArg Prod.fst u; exact g) t
      rw [eq] at u
      exact congrArg Prod.snd u
  obtain ⟨V, hV, W, hW, m⟩ := mem_nhds_prod_iff.mp e
  obtain ⟨n, w⟩ := (nest y).mem_iff.mp hW
  have f : ∀ᶠ z : P × A.X in 𝓝 (p, x), z.1.val ∈ s.v →
      g (z.1.val, z.2) = chooseRoot y (S z.1 z.2) := by
    filter_upwards [hV, tends.eventually ((nest y).mem n)] with z hz hg h
    exact (chooseRoot_eq ⟨((m (show (_, _) ∈ V ×ˢ W from ⟨hz, w hg⟩)) h).mpr rfl, n, hg,
      fun _ a => ((m (show (_, _) ∈ V ×ˢ W from ⟨hz, w a⟩)) h).mp⟩).symm
  refine ⟨⟨g, sg, f⟩, ?_⟩
  filter_upwards [e, (continuous_fst.continuousAt (x := ((p, x), y))).eventually f] with z u v h
  exact (u h).trans (by rw [v h])

lemma Solution.on {f} (h : Solution S p x y f) :
    ∀ᶠ z : P × A.X in 𝓝 (p, x), S z.1 z.2 (f z.1 z.2) := by
  have a : Tendsto (uncurry f) (𝓝 (p, x)) (𝓝 y) := by
    rw [← h.1]; exact h.2.1.tendsto
  filter_upwards [(tendsto_id.prodMk_nhds a).eventually h.2.2] with z u
  exact u.mpr rfl

def inverseGerm (y : B.X) (f : B.X → A.X) (x : A.X) : B.X :=
  chooseRoot y (fun t => f t = x)

lemma return_solution {f} (h : PlotAt B A f p y) (r : LocalDiffeoAt B A (f p) y) :
    Solution (fun p x t => f p t = x) p (f p y) y (fun q => inverseGerm y (f q)) := by
  apply solve (C := A) _ rfl
  filter_upwards [h] with s e m
  obtain ⟨g, a, b⟩ := e m
  refine ⟨_, g, smoothAt_snd, a, ?_, ?_⟩
  · apply r.congr
    filter_upwards [((continuous_const.prodMk continuous_id).continuousAt
      (x := y)).eventually b] with t bt
    exact (bt m).symm
  · filter_upwards [((continuous_fst.fst.prodMk continuous_snd).continuousAt
      (x := ((p, f p y), y))).eventually b] with z bz m
    exact ⟨fun h => (bz m).trans h, fun h => (bz m).symm.trans h⟩

lemma return_left {f} (h : PlotAt B A f p y) (r : LocalDiffeoAt B A (f p) y) :
    ∀ᶠ z : P × B.X in 𝓝 (p, y), inverseGerm y (f z.1) (f z.1 z.2) = z.2 := by
  filter_upwards [(h.tendsto_graph.prodMk_nhds continuous_snd.continuousAt).eventually
    (return_solution h r).2.2] with z e
  exact e.mp rfl

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

/-! Germs of exterior wires on the free field. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

variable {n : ℕ} {A : OpenManifold n}

def Filament (w : P → Frame A) (p : P) (x : A.X) :=
  ∀ᶠ s in Topology.AffinePlot.cover P.s, p.val ∈ s.v →
    ∃ f : P.E × A.X → Plane, SmoothAt ((vec P.E).prod A) (TangleCategory.Euclidean 2) f (p.val, x) ∧
      ∀ᶠ z : P × A.X in 𝓝 (p, x), z.1.val ∈ s.v →
        (f (z.1.val, z.2) = 0 ↔ w z.1 z.2 ≠ 0) ∧
        (w z.1 z.2 ≠ 0 → Surjective (w z.1 z.2) ∧
          derivAt A (TangleCategory.Euclidean 2) (fun t => f (z.1.val, t)) z.2 = w z.1 z.2)

variable {w : P → Frame A} {p : P} {x : A.X}

lemma Filament.congr (h : Filament w p x) {u : P → Frame A}
    (e : uncurry w =ᶠ[𝓝 (p, x)] uncurry u) : Filament u p x := by
  filter_upwards [h] with s a i
  obtain ⟨f, b, c⟩ := a i
  refine ⟨f, b, ?_⟩
  filter_upwards [e, c] with z g t
  rwa [← show w _ _ = u z.1 z.2 from g]

lemma Filament.regular (h : Filament w p x) : RegularFrameAt A (w p) x := by
  obtain ⟨S, _, a, b⟩ := Topology.AffinePlot.cover_finite P.cell h
  obtain ⟨s, m, j⟩ := mem_iUnion₂.mp ((Set.ext_iff.mp b _).mpr p.prop)
  obtain ⟨f, h, e⟩ := a s m j
  exact ⟨_, h.slice,
    ((((continuous_const (y := p)).prodMk continuous_id).continuousAt
      (x := x)).eventually e).mono fun _ h => h j⟩

lemma Filament.surj (h : Filament w p x) (e : w p x ≠ 0) : Surjective (w p x) :=
  (h.regular.choose_spec.2.self_of_nhds.2 e).1

lemma Filament.absent (h : Filament w p x) (e : w p x = 0) :
    ∀ᶠ y : P × A.X in 𝓝 (p, x), w y.1 y.2 = 0 := by
  apply eventually_prod_of_pieces
  filter_upwards [h] with s a i
  obtain ⟨f, b, c⟩ := a i
  filter_upwards [c, (PlotAt.pv (A := A)).eventually (b.continuous.eventually
    (isOpen_ne.eventually_mem (show f (p.val, x) ≠ 0 from
      fun u => (c.self_of_nhds i).1.mp u e)))] with y d n m
  exact by_contra fun u => n ((d m).1.mpr u)

lemma filament_act {s : P → WeightedTangle.Boundary M} {f : ∀ p, DecoratedTangle (s p)}
    (h : DecoratedTanglePlot f) (p x) : Filament (fun p => frame (f p)) p x := by
  filter_upwards [h] with t ht hp
  obtain ⟨ρ, e⟩ := exists_retract t.cell.nonempty
  obtain ⟨g, b, c⟩ := ((ht ρ e).compatible (p.val, x) hp).regularFrame
  refine ⟨g, b, ?_⟩
  filter_upwards [(PlotAt.pv (A := Inner M)).eventually c] with z d i
  specialize d i
  have a : frame (f (t.i (ρ z.1))) = frame (f z.1) := by rw [fixPiece t e z.1 i]
  rw [← a]
  exact d

lemma Plot.filament {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)} (h : Plot x)
    {z} (m : (p, z) ∈ field x) (c : ℝ) :
    Filament (fun p => (x p).profile c) p z := by
  obtain ⟨l, a⟩ := (h p).exists
  obtain ⟨b, u, v⟩ := agreesOutside a
  apply (filament_act (u.1 c) p z).congr
  filter_upwards [mem_interior_iff_mem_nhds.mp m,
    (continuous_fst.continuousAt (x := (p, z))).eventually l.fix] with y g e
  have o : outside (x (l.map y.1)) y.2 := by rw [e]; exact g
  exact ((v y.1 y.2).1 o c).trans (congrArg (fun p => (x p).profile c y.2) e)

def Strand (w : P → Frame A) (a : P → A.X → ℝ) (p : P) (x : A.X) (u : P → ℝ → A.X) :=
  Solution (A := R) (fun p t y => w p y ≠ 0 ∧ a p y = t) p (a p x) x u

lemma Filament.strand (h : Filament w p x) (hx : w p x ≠ 0)
    {a} (b : PlotAt A R a p x)
    (r : Bijective ((w p x).prod (derivAt A R (a p) x))) :
    ∃ u, Strand w a p x u := by
  exact ⟨_, solve (C := PortSpace) (by
    filter_upwards [h, b] with s ha hb i
    obtain ⟨f, hf, ef⟩ := ha i
    obtain ⟨g, hg, eg⟩ := hb i
    refine ⟨_, _, (smoothAt_const (B := TangleCategory.Euclidean 2) (0 : Plane)).pair smoothAt_snd,
        hf.pair hg, ?_, ?_⟩
    · apply ((hf.pair hg).slice).localDiffeoAt
      have gg : (fun y => g (p.val, y)) =ᶠ[𝓝 x] a p :=
        (((continuous_const.prodMk continuous_id).continuousAt).eventually eg).mono
          fun _ k => k i
      rw [hf.slice.d_pair hg.slice, ((ef.self_of_nhds i).2 hx).2, d_congr gg]
      exact r
    · have t : Tendsto (fun z : (P × ℝ) × A.X => (z.1.1, z.2))
          (𝓝 ((p, a p x), x)) (𝓝 (p, x)) :=
        (continuous_fst.fst.prodMk continuous_snd).continuousAt
      filter_upwards [t.eventually ef, t.eventually eg] with z k e m
      exact ⟨fun ⟨u, v⟩ => Prod.ext ((k m).1.mpr u) ((e m).trans v),
        fun g => ⟨(k m).1.mp (congrArg Prod.fst g), (e m).symm.trans (congrArg Prod.snd g)⟩⟩) ⟨hx, rfl⟩⟩

lemma Strand.gather {a u} (h : Strand w a p x u)
    (b : PlotAt A R a p x) :
    ∀ᶠ y : P × A.X in 𝓝 (p, x), w y.1 y.2 ≠ 0 →
      u y.1 (a y.1 y.2) = y.2 := by
  filter_upwards [(b.tendsto_graph.prodMk_nhds continuous_snd.continuousAt).eventually
    h.2.2] with y e m
  exact e.mp ⟨m, rfl⟩

/-- Functions stationary along wire have stationary restriction. -/
lemma Strand.stationary {a u} (h : Strand w a p x u)
    (nice : Filament w p x)
    {g : A.X → ℝ} (sg : SmoothAt A R g x)
    (z : ∀ v, w p x v = 0 → derivAt A R g x v = 0) :
    derivAt R R (g ∘ u p) (a p x) = 0 := by
  obtain ⟨f, hf, ef⟩ := nice.regular
  have hit : w p x ≠ 0 := ((h.2.2.self_of_nhds).mpr h.1).1
  have su : SmoothAt R A (u p) (a p x) := h.2.1.smoothGerm.self_of_nhds
  have eq := h.1
  have t : Tendsto (u p) (𝓝 (a p x)) (𝓝 x) := (show 𝓝 (u p (a p x)) = 𝓝 x from
    congrArg nhds eq) ▸ su.continuous.tendsto
  have off : f ∘ u p =ᶠ[𝓝 (a p x)] fun _ => 0 := by
    filter_upwards [t.eventually ef, ((continuous_const.prodMk continuous_id).continuousAt
      (x := a p x)).eventually (Solution.on h)] with y i j
    exact i.1.mpr j.1
  have hf' : SmoothAt A (TangleCategory.Euclidean 2) f (u p (a p x)) := by rwa [eq]
  have sg' : SmoothAt A R g (u p (a p x)) := by rwa [eq]
  have d := hf'.d_comp su
  erw [eq, (ef.self_of_nhds.2 hit).2, d_congr off, d_const] at d
  rw [sg'.d_comp su, eq]
  exact ContinuousLinearMap.ext fun v => z _ (DFunLike.congr_fun d.symm v)

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
