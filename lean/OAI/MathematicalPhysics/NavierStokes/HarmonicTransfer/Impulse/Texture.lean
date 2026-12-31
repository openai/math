module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.InteriorSeam
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Integral
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-! # Using a moving-coordinate algebra on part of the tile -/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
open Analysis.AsymptoticField Set Filter Topology TrigonometricField
open scoped FastPack

/-!
## Localizing a class

`Weave.localize` takes the closure of fields agreeing on an open
region with members of a given weave. For macro membership the
localized conditions can be recombined (by derivative promotion).
-/

section

variable [Scale] [Params] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}
  {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {b : Tile Y} {c : Cloth a} {d : Cloth b}

/-- An open region within the tile. -/
structure Zone (c : Cloth a) where
  area : Set X
  sub : area ⊆ a.dom
  isOpen : IsOpen area
  time : ∀ ⦃x⦄, x ∈ area → ∀ ⦃t⦄, t ∈ c.time.span → c.time.set x t ∈ area
  along : ∀ ⦃x⦄, x ∈ area → ∀ i ⦃s : 𝓡⦄, ‖s‖ < ‖K‖⁻¹ → x + s • c.dir i ∈ area

namespace Zone

def left (z : Zone c) (b : Tile Y) : Zone (c.left b) where
  area := z.area ×ˢ b.dom
  sub := prod_mono z.sub (subset_refl _)
  isOpen := z.isOpen.prod b.isOpen
  time _ hx _ ht := by
    change (c.time.left b).set _ _ ∈ _
    rw [Axis.left_set]
    exact ⟨z.time hx.1 ht, hx.2⟩
  along _ hx i _ hs := ⟨z.along hx.1 i hs, by simpa [Cloth.left] using hx.2⟩

def Agree (z : Zone c) (f g : TrigonometricField a) := EqOn f g z.area

variable {z : Zone c} {f g : TrigonometricField a}

lemma Agree.pdn (h : z.Agree f g) (v) (n : ℕ) : z.Agree (pdn v n f) (pdn v n g) := fun _ hx =>
  pdn_congr_of_eventuallyEq (z.sub hx) (z.sub hx)
    (EqOn.eventuallyEq_of_mem h (z.isOpen.mem_nhds hx)) _ _

lemma Agree.pd (h : z.Agree f g) (v) : z.Agree (pd v f) (pd v g) := h.pdn v 1

lemma Agree.prim (h : z.Agree f g) {t} (ht : t ∈ c.time.span) :
    z.Agree (c.time.prim t f) (c.time.prim t g) := by
  intro x hx
  rw [c.time.prim_apply ht _ (z.sub hx), c.time.prim_apply ht _ (z.sub hx)]
  exact intervalIntegral_congr fun _ hs => h (z.time hx (c.time.ordConnected.uIcc_subset ht
    (c.time.coord_mem (z.sub hx)) hs))

end Zone

namespace Weave

def restricted (A : Weave c) (z : Zone c) : Subalgebra 𝓒 (TrigonometricField a) where
  carrier := {f | ∃ g ∈ A.alg, z.Agree f g}
  algebraMap_mem' w := ⟨_, A.alg.algebraMap_mem w, fun _ _ => rfl⟩
  add_mem' := fun ⟨_, hg, e⟩ ⟨_, hk, r⟩ => ⟨_, A.alg.add_mem hg hk,
    fun _ hx => by rw [TrigonometricField.add_apply, TrigonometricField.add_apply, e hx, r hx]⟩
  mul_mem' := fun ⟨_, hg, e⟩ ⟨_, hk, r⟩ => ⟨_, A.alg.mul_mem hg hk,
    fun _ hx => by rw [mul_apply, mul_apply, e hx, r hx]⟩

def localize (A : Weave c) (z : Zone c) : Weave c where
  alg := (A.restricted z).topologicalClosure
  closed := isClosed_closure
  pd := fun h v => MapsTo.closure
    (show MapsTo (TrigonometricField.pd v) (A.restricted z : Set (TrigonometricField a))
      (A.restricted z : Set (TrigonometricField a))
     from fun _ ⟨_, hg, e⟩ => ⟨_, A.pd hg v, e.pd v⟩)
    (TrigonometricField.pd v).continuous h
  prim := fun h _ ht => MapsTo.closure
    (show MapsTo _ (A.restricted z : Set (TrigonometricField a))
      (A.restricted z : Set (TrigonometricField a))
     from fun _ ⟨_, hg, e⟩ => ⟨_, A.prim hg ht, e.prim ht⟩)
    (c.time.prim _).continuous h

variable {A : Weave c} {B : Weave d} {z : Zone c} {w : Zone d} {f g : TrigonometricField a}

lemma localized (hg : g ∈ A.alg) (h : z.Agree f g) :
    f ∈ (A.localize z).alg :=
  subset_closure (s := (A.restricted z : Set (TrigonometricField a))) ⟨_, hg, h⟩

lemma localized_map {L : TrigonometricField a →L[𝓒] TrigonometricField b}
    (hab : ∀ {f}, f ∈ A.alg → L f ∈ B.alg)
    (h : ∀ {f g}, z.Agree f g → w.Agree (L f) (L g))
    (hf : f ∈ (A.localize z).alg) :
    L f ∈ (B.localize w).alg :=
  MapsTo.closure (show MapsTo L (A.restricted z) (B.restricted w)
    from fun _ ⟨_, hg, e⟩ => ⟨_, hab hg, h e⟩) L.continuous hf

lemma point_major (h : f ∈ (c.major.localize z).alg) (i) {x} (hx : x ∈ z.area) :
    RateAt (c.dir i) ‖K‖ f x ‖f‖ := by
  intro n
  let R := (c.major.restricted z : Set (TrigonometricField a))
  refine closure_minimal (s := R) (t := {g | ‖pdn (c.dir i) n g x‖ ≤ ‖g‖ * ‖K‖ ^ n})
    ?_ (isClosed_le (((TrigonometricField.continuous_apply x).comp (pdn _ _).continuous).norm)
      (by fun_prop)) h
  rintro g ⟨k, hk, e⟩
  change c.Mild k at hk
  rw [mem_ofPred, e.pdn _ n hx]
  refine (hk i).promote (c.ok i) (z.sub hx) (fun s hs _ => ?_) n
  rw [← e (z.along hx i hs)]
  exact g.norm_apply_le _

lemma glue_major {u v : Zone c} (cover : a.dom ⊆ u.area ∪ v.area)
    (h : f ∈ (c.major.localize u).alg) (k : f ∈ (c.major.localize v).alg) : c.Mild f :=
  fun i => ⟨_, fun _ hx => (cover hx).elim (point_major h i) (point_major k i)⟩

end Weave

end

/-!
## The micro algebra

The class on one vertical band, including all vertical primitives
and with macro endpoint at the top.
-/

section

variable [Scale] [Params] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}

/-- Micro algebra on a strip with macro upper traces; includes lifts from macro. -/
structure Texture (c : Cloth a) (b : Band) extends Weave (c.left b.tile) where
  lift : ∀ {f}, c.Mild f → fst f ∈ alg
  vertical : ∀ {f}, f ∈ alg → b.prim f ∈ alg
  edge : ∀ {f}, f ∈ alg → c.Mild (slice b.hi f)

variable {c : Cloth a} {b : Band} {f g : TrigonometricField (a.prod b.tile)}

namespace Texture

def major (c : Cloth a) (b : Band) : Texture c b where
  toWeave := (c.left b.tile).major
  lift := Cloth.Mild.fst
  vertical h := Cloth.Mild.map h _ (fun i _ => (b.prim_pd (c.dir i) _).symm)
  edge h := Cloth.Mild.slice h _

lemma total (s : Texture c b) (h : f ∈ s.alg) : c.Mild (b.total f) := by
  have e : b.total f = slice b.hi (b.prim f) := by
    ext x hx
    rw [b.total_apply _ hx, slice_apply _ b.hi_mem hx, b.prim_apply _ hx b.hi_mem]
  rw [e]
  exact s.edge (s.vertical h)

lemma upper (s : Texture c b) (h : f ∈ s.alg) : b.upper f ∈ s.alg := by
  have e : b.upper f = fst (b.total f) - b.prim f := by
    ext ⟨x, y⟩ hx
    rw [b.upper_apply _ hx.1 hx.2, TrigonometricField.sub_apply, fst_apply _ hx,
      b.total_apply _ hx.1, b.prim_apply _ hx.1 hx.2,
      ← intervalIntegral_add_adjacent (b.ni_interval _ hx.1 b.lo_mem hx.2)
        (b.ni_interval _ hx.1 hx.2 b.hi_mem),
      add_sub_cancel_left]
  rw [e]
  exact s.alg.sub_mem (s.lift (s.total h)) (s.vertical h)

abbrev near (s : Texture c b) (z : Zone c) := s.toWeave.localize (z.left b.tile)

variable {s : Texture c b} {z : Zone c}

lemma vertical_near (h : f ∈ (s.near z).alg) : b.prim f ∈ (s.near z).alg := by
  refine Weave.localized_map (L := b.prim) s.vertical ?_ h
  intro f g e
  rintro ⟨x, y⟩ hx
  have hm := z.sub hx.1
  rw [b.prim_apply _ hm hx.2, b.prim_apply _ hm hx.2]
  exact intervalIntegral_congr fun _ ht => e ⟨hx.1, b.ordConnected.uIcc_subset b.lo_mem hx.2 ht⟩

lemma edge_near (h : f ∈ (s.near z).alg) : slice b.hi f ∈ (c.major.localize z).alg := by
  refine Weave.localized_map s.edge ?_ h
  intro f g e x hx
  have hm := z.sub hx
  rw [slice_apply _ b.hi_mem hm, slice_apply _ b.hi_mem hm]
  exact e ⟨hx, b.hi_mem⟩

def splice {u v : Zone c} (cover : a.dom ⊆ u.area ∪ v.area)
    (s t : Texture c b) : Texture c b where
  alg := (s.near u).alg ⊓ (t.near v).alg
  closed := (s.near u).closed.inter (t.near v).closed
  pd h w := ⟨(s.near u).pd h.1 w, (t.near v).pd h.2 w⟩
  prim := fun h _ ht => ⟨(s.near u).prim h.1 ht, (t.near v).prim h.2 ht⟩
  lift h := ⟨Weave.localized (s.lift h) (fun _ _ => rfl),
    Weave.localized (t.lift h) (fun _ _ => rfl)⟩
  vertical h := ⟨vertical_near h.1, vertical_near h.2⟩
  edge h := Weave.glue_major cover (edge_near h.1) (edge_near h.2)

end Texture

end

/-!
## Tensoring micros with macros

In the center we have the pullback of a packet algebra in moving
coordinates: the `Rotor`. Allow products with macro factors and
closure. Time primitives remain in the algebra by integrating by
parts repeatedly (time differentiation of the rotor factor is cheap
compared to inverse duration).
-/

section

variable [Scale] [Params] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}

inductive Spun (c : Cloth a) (b : Band) (S : Set (TrigonometricField (a.prod b.tile))) :
    TrigonometricField (a.prod b.tile) → Prop
| mix {f g} : f ∈ S → c.Mild g → Spun c b S (f * fst g)
| add {f g} : Spun c b S f → Spun c b S g → Spun c b S (f + g)

variable {c : Cloth a} {b : Band} {f g : TrigonometricField (a.prod b.tile)}
  {S : Set (TrigonometricField (a.prod b.tile))}

namespace Spun

lemma of (h : f ∈ S) : Spun c b S f := by
  simpa only [fst, pull_one, mul_one] using mix h (show c.Mild 1 from Cloth.Mild.const _)

lemma lift {g} (h : c.Mild g) (one : 1 ∈ S) : Spun c b S (fst g) := by
  simpa only [one_mul] using mix one h

lemma mul (hm : ∀ {f g}, f ∈ S → g ∈ S → f * g ∈ S)
    (hf : Spun c b S f) (hg : Spun c b S g) : Spun c b S (f * g) := by
  induction hf with
  | add _ _ ih₁ ih₂ => rw [add_mul]; exact ih₁.add ih₂
  | mix hv hw =>
    induction hg with
    | add _ _ ih₁ ih₂ => rw [mul_add]; exact ih₁.add ih₂
    | mix hx hy => rw [mul_mul_mul_comm]; exact mix (hm hv hx) (hw.mul hy)

end Spun

/-- Carrier from which we'll generate a micro algebra, adjoining macro factors. -/
structure Rotor (c : Cloth a) (b : Band) where
  carrier : Set (TrigonometricField (a.prod b.tile))
  one : 1 ∈ carrier
  mul : ∀ {f g}, f ∈ carrier → g ∈ carrier → f * g ∈ carrier
  vertical : ∀ {f}, f ∈ carrier → b.prim f ∈ carrier
  edge : ∀ {f}, f ∈ carrier → c.Mild (slice b.hi f)
  pd : ∀ {f}, f ∈ carrier → ∀ v, Spun c b carrier (pd v f)
  cheap : ∀ {f}, f ∈ carrier → Rate (c.left b.tile).time.dir (fun _ => raw) f

namespace Rotor

variable (r : Rotor c b)

def span : Subalgebra 𝓒 (TrigonometricField (a.prod b.tile)) where
  carrier := {f | Spun c b r.carrier f}
  add_mem' := Spun.add
  mul_mem' := Spun.mul r.mul
  algebraMap_mem' z := Spun.lift (Cloth.Mild.const z) r.one

lemma derivative (h : f ∈ r.span) (v) : TrigonometricField.pd v f ∈ r.span := by
  induction h with
  | add _ _ i j => rw [map_add]; exact r.span.add_mem i j
  | mix h k =>
    rw [pd_mul, pd_fst]
    exact r.span.add_mem (r.span.mul_mem (r.pd h v) (Spun.lift k r.one)) (Spun.mix h (k.pd _))

lemma prim_span (h : f ∈ r.span) : b.prim f ∈ r.span := by
  induction h with
  | add _ _ i j => rw [map_add]; exact r.span.add_mem i j
  | mix h k => rw [b.prim_mul_fst]; exact Spun.mix (r.vertical h) k

lemma edge_span (h : f ∈ r.span) : c.Mild (slice b.hi f) := by
  induction h with
  | add _ _ i j => rw [map_add]; exact i.add j
  | @mix f g h k =>
    change c.Mild (slice b.hi f * slice b.hi (fst (b := b.tile) g))
    rw [slice_fst]
    exact (r.edge h).mul k

local notation "τ" => Cloth.time (Cloth.left c (Band.tile b))
variable {t : 𝓡}

private lemma prim_lift (ht : t ∈ (τ).span) (g : TrigonometricField a) :
    (τ).prim t (fst g) = fst (c.time.prim t g) := by
  ext x hx
  rw [(τ).prim_apply ht _ hx, fst_apply _ hx, c.time.prim_apply ht _ hx.1]
  refine intervalIntegral_congr fun s hs => ?_
  rw [fst_apply _ ((τ).set_mem hx ((τ).ordConnected.uIcc_subset ht ((τ).coord_mem hx) hs))]
  change g (((c.time.left b.tile).set x s).1) = _
  rw [Axis.left_set]

private lemma step (ht : t ∈ (τ).span) (f g : TrigonometricField (a.prod b.tile)) :
    (τ).prim t (f * g) = f * (τ).prim t g - (τ).prim t
      (TrigonometricField.pd (τ).dir f * (τ).prim t g) := by
  have e := (τ).prim_pd ht (f * (τ).prim t g)
  rw [pd_mul, (τ).pd_prim ht, map_add, pull_mul, (τ).pull_prim ht, mul_zero, sub_zero] at e
  rw [← e, add_sub_cancel_left]

variable [FarApart]

private lemma approx (ht : t ∈ (τ).span) (hf : f ∈ r.span) {g} (hg : c.Mild g)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ n, ‖pdn (τ).dir n f‖ ≤ A * raw ^ n)
    (n : ℕ) :
    ∃ u ∈ r.span, ‖(τ).prim t (f * fst g) - u‖ ≤ duration * (A * ‖g‖) * (raw * duration) ^ n := by
  have len : ∀ s ∈ (τ).span, ‖s - t‖ ≤ duration := by
    rw [(c.left b.tile).span] at ht ⊢
    exact length ht
  have d : 0 ≤ duration := by tfast
  have nr : 0 ≤ raw := by tfast
  have nd := mul_nonneg nr d
  induction n generalizing f g A with
  | zero =>
    refine ⟨0, r.span.zero_mem, ?_⟩
    rw [sub_zero, pow_zero, mul_one]
    refine ((τ).norm_prim_le ht _ len).trans (mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans ?_) d)
    rw [norm_fst]
    exact mul_le_mul_of_nonneg_right (by simpa [pdn_zero] using h 0) (norm_nonneg _)
  | succ n ih =>
    obtain ⟨u, hu, e⟩ := ih (r.derivative hf (τ).dir) (hg.prim ht) (mul_nonneg hA nr)
      (fun i => by rw [← pdn_succ, mul_assoc, ← pow_succ']; exact h _)
    rw [step ht, prim_lift ht]
    refine ⟨_ - u, r.span.sub_mem (r.span.mul_mem hf (Spun.lift (hg.prim ht) r.one)) hu, ?_⟩
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    calc
      _ ≤ _ := e
      _ ≤ duration * (A * raw * (duration * ‖g‖)) * (raw * duration) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (c.time.norm_prim_le ht g len) (mul_nonneg hA nr)) d)
            (pow_nonneg nd _)
      _ = _ := by rw [pow_succ]; ring

lemma primitive (ht : t ∈ (τ).span) (h : f ∈ r.span) :
    (τ).prim t f ∈ r.span.topologicalClosure := by
  induction h with
  | add _ _ i j => rw [map_add]; exact r.span.topologicalClosure.add_mem i j
  | @mix f g h k =>
    obtain ⟨A, ha⟩ := r.cheap h
    obtain ⟨x, hx⟩ := (a.prod b.tile).nonempty
    apply Metric.mem_closure_iff.mpr
    intro ε he
    have htend : Tendsto (fun n : ℕ => duration * (A * ‖g‖) * (raw * duration) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds (x := duration * (A * ‖g‖)) |>.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ raw * duration by tfast) (by tfast))
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds he)).exists
    obtain ⟨u, hu, e⟩ := r.approx ht (Spun.of h) k (ha x hx).nonneg
      (fun _ => norm_le fun y hy => ha y hy _) n
    exact ⟨u, hu, by rw [dist_eq_norm]; exact e.trans_lt hn⟩

def texture : Texture c b where
  alg := r.span.topologicalClosure
  closed := isClosed_closure
  pd := fun h v => MapsTo.closure (fun _ h => r.derivative h v) (TrigonometricField.pd v).continuous h
  prim := fun h _ ht => closure_minimal
    (t := (τ).prim _ ⁻¹' closure (r.span : Set (TrigonometricField (a.prod b.tile))))
    (fun _ h => r.primitive ht h) (isClosed_closure.preimage ((τ).prim _).continuous) h
  lift h := subset_closure (s := (r.span : Set (TrigonometricField (a.prod b.tile))))
    (Spun.lift h r.one)
  vertical h := MapsTo.closure (fun _ h => r.prim_span h) b.prim.continuous h
  edge h := closure_minimal (t := slice b.hi ⁻¹' {g | c.Mild g})
    (fun _ h => r.edge_span h) (c.closed.preimage (slice _).continuous) h

lemma included (h : f ∈ r.carrier) : f ∈ r.texture.alg :=
  subset_closure (s := (r.span : Set (TrigonometricField (a.prod b.tile)))) (Spun.of h)

end Rotor

end

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
