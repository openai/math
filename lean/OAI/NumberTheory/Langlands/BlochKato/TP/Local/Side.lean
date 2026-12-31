module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Wheel
public import OAI.ArithmeticGeometry.Langlands.PClosure
public import OAI.NumberTheory.Langlands.VisibleCp
public import OAI.NumberTheory.Langlands.LFieldCountable

/-!
# Representatives at finite places

Choice of a base localization and a continuous section of the orbit.
Countable cofinal Galois fields suffice for a locally constant finite-level
choice. We normalize at the base by a single (constant) stabilizer adjustment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open ArithmeticGeometry.Langlands

namespace Raster

variable {X : Type} [Raster X] {Y : Type} [TopologicalSpace Y]
  {I : Type} [Preorder I] [IsDirectedOrder I] [Countable I] [Nonempty I] {A : I → Type}

lemma Step.choose {B : Type} {s : X → Set B} (hs : Step s)
    (h : ∀ x, (s x).Nonempty) :
    ∃ f : Steps X B, ∀ x, f x ∈ s x := by
  classical
  obtain ⟨i,hi⟩ := hs
  exact ⟨⟨fun x => (h x).choose, i, fun _ _ hxy => by simp [hi hxy]⟩, fun x => (h x).choose_spec⟩

lemma select [CompactSpace Y]
    (s : X → Set Y) (ne : ∀ x, (s x).Nonempty) (cl : ∀ x, IsClosed (s x))
    (q : ∀ i, Y → A i) (r : ∀ i j, i ≤ j → A j → A i)
    (comp : ∀ i j (h : i ≤ j) y, r i j h (q j y) = q i y)
    (cont : ∀ i a, IsClosed {y | q i y = a})
    (im : ∀ i, Step (fun x => q i '' s x)) :
    ∃ f : X → Y, (∀ x, f x ∈ s x) ∧ ∀ i, Step (fun x => q i (f x)) := by
  obtain ⟨k,hk,hk'⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop I
  let P (n : ℕ) := {a : Steps X (A (k n)) // ∀ x, a x ∈ q (k n) '' s x}
  obtain ⟨a₀,h₀⟩ := (im (k 0)).choose (fun x => (ne x).image _)
  let b n := r (k n) (k (n+1)) (hk n.le_succ)
  have succ (n : ℕ) (a : P n) : ∃ c : P (n+1), ∀ x, b n (c.val x) = a.val x := by
    obtain ⟨c,hc⟩ := ((im (k (n+1))).map₂ a.val.step (fun U z => {v ∈ U | b n v = z})).choose
      (fun x => by
        obtain ⟨y,hy,e⟩ := a.property x
        exact ⟨_,⟨y,hy,rfl⟩,(comp _ _ _ y).trans e⟩)
    exact ⟨⟨c, fun x => (hc x).1⟩,fun x => (hc x).2⟩
  let a : ∀ n, P n := Nat.rec ⟨a₀,h₀⟩ fun n a => (succ n a).choose
  have one (x : X) : ∃ y ∈ s x, ∀ n, q (k n) y = (a n).val x := by
    let t n := s x ∩ {y | q (k n) y = (a n).val x}
    have closed (n) : IsClosed (t n) := (cl x).inter (cont ..)
    have anti (n) : t (n+1) ⊆ t n := by
      rintro y ⟨hy,e⟩
      exact ⟨hy,(comp _ _ _ _).symm.trans <| (congrArg (b n) e).trans
        ((succ n (a n)).choose_spec x)⟩
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      t anti (fun n => (a n).property x) (closed _).isCompact closed
    rw [Set.mem_iInter] at hy
    exact ⟨y,(hy 0).1,fun n => (hy n).2⟩
  choose f hf hf' using one
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨n,hn⟩ := (hk'.eventually (Filter.eventually_ge_atTop i)).exists
  simp only [← comp i (k n) hn, hf']
  exact (a n).val.step.map _

end Raster

open Raster Set

variable (p : ℕ) [Fact p.Prime]

lemma resChar_rat : (resChar (rat p).Comp).val = p := by
  erw [FinPlace.resChar_comp, rat, FinPlace.p_ratEquiv_symm]

lemma exists_base : ∃ α : ClosureHom ℚ ℚ_[p],
    (pClosure _ _ (resChar_rat p)).comp α = (rat p).loc := by
  let β := ClosureHom.of (algebraMap ℚ ℚ_[p])
  obtain ⟨σ,h⟩ := ((pClosure _ _ (resChar_rat p)).comp β).exists_auto
    (rat p).loc (Subsingleton.elim ..)
  exact ⟨β.comp (.auto σ), h⟩

def base : ClosureHom ℚ ℚ_[p] := (exists_base p).choose

lemma base_square (h : (resChar (rat p).Comp).val = p) :
    (pClosure _ _ h).comp (base p) = (rat p).loc := (exists_base p).choose_spec

lemma base_galMap_pGal (h : (resChar (rat p).Comp).val = p)
    (σ : AbsGal (rat p).Comp) :
    (base p).galMap (pGal _ _ h σ) = (rat p).loc.galMap σ := by
  rw [← base_square p h, ClosureHom.comp_galMap_apply]
  rfl

variable {p}

namespace Face

def ofMap (α : ClosureHom ℚ ℚ_[p]) : Face p where
  abv := (NormedField.toAbsoluteValue _).comp α.bar.injective
  abv_rat x := by
    let K : LField := ⊥
    have h : (K.visible α).restrict (algebraMap ℚ K) = rat p :=
      FinPlace.p_injective (by erw [FinPlace.p_restrict, LField.p_visible,
        rat, FinPlace.p_ratEquiv_symm])
    rw [← h, FinPlace.abv_restrict, ← LField.norm_localEmb]
    change ‖α.bar _‖ = ‖α.bar ((K.emb.comp (algebraMap ℚ K)) x)‖
    rw [Subsingleton.elim (K.emb.comp _) (algebraMap ℚ _)]

lemma ofMap_abv (α : ClosureHom ℚ ℚ_[p]) (x : AlgClosure ℚ) :
    (ofMap α).abv x = ‖α.bar x‖ := rfl

lemma ofMap_loc (α : ClosureHom ℚ ℚ_[p]) (K : LField) :
    (ofMap α).loc K = K.visible α := by
  apply Place.finite.inj
  refine Place.ext fun x => ((ofMap α).abv_loc K x).trans ?_
  exact K.norm_localEmb α x

instance : Nonempty (Face p) := ⟨ofMap (base p)⟩
instance : Nonempty (Ray p) :=
  ⟨⟨ofMap (base p),0,le_rfl,Ray.logFact.out⟩⟩

/-- Place in orbit, left-action convention. -/
def orbit (p : ℕ) [Fact p.Prime] (g : AbsGal ℚ) : Face p :=
  ofMap ((base p).comp (.auto g⁻¹))

lemma orbit_turn (g : AbsGal ℚ) :
    orbit p g = (ofMap (base p)).turn g⁻¹ := rfl

lemma continuous_orbit : Continuous (orbit p) :=
  (continuous_turn (ofMap (base p))).comp continuous_inv

lemma orbit_surjective : Function.Surjective (orbit p) := by
  intro w
  obtain ⟨g,rfl⟩ := (ofMap (base p)).turn_surjective w
  exact ⟨g⁻¹, by rw [orbit_turn,inv_inv]⟩

lemma orbit_loc (g : AbsGal ℚ) (K : GField) :
    (orbit p g).loc K = K.proj g • K.visible (base p) := by
  rw [orbit,ofMap_loc,GField.visible_auto,map_inv,inv_inv]

lemma orbit_one : orbit p 1 = ofMap (base p) := by
  rw [orbit,inv_one,ClosureHom.auto_one,ClosureHom.comp_id]

lemma orbit_eq_iff (g h : AbsGal ℚ) :
    orbit p g = orbit p h ↔ h⁻¹ * g ∈ range (base p).galMap := by
  rw [ClosureHom.mem_range_galMap_iff_norm _ (base p).dense_padic]
  let v := (ofMap (base p)).abv
  change _ ↔ ∀ x, v (h⁻¹ (g x)) = v x
  constructor
  · intro e x
    change (orbit p h).abv (g x) = _
    rw [← e]
    change v (g⁻¹ (g x)) = _
    simp
  · intro k
    refine Face.ext <| DFunLike.ext _ _ (fun x => ?_)
    change v (g⁻¹ x) = v (h⁻¹ x)
    simpa using (k (g⁻¹ x)).symm

lemma orbit_galMap (σ : Gp p) (g : AbsGal ℚ) :
    orbit p (g * (base p).galMap σ) = orbit p g := by
  rw [orbit_eq_iff,inv_mul_cancel_left]
  exact mem_range_self _

lemma proj_fiber (w : Face p) (K : GField) :
    K.proj '' {g | orbit p g = w} =
      {s | s • K.visible (base p) = w.loc K} := by
  obtain ⟨g,rfl⟩ := orbit_surjective w
  ext s
  constructor
  · rintro ⟨h,e,rfl⟩
    change orbit p h = _ at e
    rw [← e]
    exact (orbit_loc h K).symm
  · simp only [mem_ofPred_eq,orbit_loc]
    intro e
    have he : (K.proj g)⁻¹ * s ∈ (K.localProj (base p)).range := by
      rw [GField.range_localProj,FinPlace.mem_decomp,mul_smul,e,inv_smul_smul]
    obtain ⟨σ,hσ⟩ := he
    refine ⟨_, orbit_galMap σ g, ?_⟩
    rw [map_mul]
    exact (congrArg (K.proj g * ·) hσ).trans (mul_inv_cancel_left ..)

lemma exists_side (p : ℕ) [Fact p.Prime] :
    ∃ s : Face p → AbsGal ℚ, (∀ w, orbit p (s w) = w) ∧
      s (ofMap (base p)) = 1 ∧ ∀ K : GField, Step (fun w => K.proj (s w)) := by
  obtain ⟨f,hf,st⟩ := Raster.select (fun w : Face p => {g | orbit p g = w})
    orbit_surjective (fun _ => isClosed_eq continuous_orbit continuous_const)
    (fun K : GField => K.proj) (fun _ _ h => GField.res h)
    (fun _ _ h g => GField.res_proj h g)
    (fun K _ => isClosed_eq K.continuous_proj continuous_const)
    (fun K => by
      simp only [proj_fiber]
      exact (step_loc p K).map (fun v => {s | s • K.visible (base p) = v}))
  obtain ⟨σ,e⟩ := (orbit_eq_iff 1 (f (ofMap (base p)))).mp
    (orbit_one.trans (hf _).symm)
  rw [mul_one] at e
  refine ⟨fun w => f w * (base p).galMap σ, fun w => (orbit_galMap ..).trans (hf _),
    by simp [e], fun K => ?_⟩
  simp only [map_mul]
  exact (st K).map (· * K.proj ((base p).galMap σ))

def side : Face p → AbsGal ℚ := (exists_side p).choose

lemma orbit_side (w : Face p) : orbit p w.side = w :=
  (exists_side p).choose_spec.1 w

@[simp] lemma side_base : (ofMap (base p)).side = 1 :=
  (exists_side p).choose_spec.2.1

lemma step_side (p : ℕ) [Fact p.Prime] (K : GField) :
    Step (fun w : Face p => K.proj w.side) :=
  (exists_side p).choose_spec.2.2 K

lemma proj_side (w : Face p) (K : GField) :
    K.proj w.side • K.visible (base p) = w.loc K := by
  rw [← orbit_loc,orbit_side]

lemma continuous_side : Continuous (side (p := p)) := by
  open Topology in
  have emb : IsEmbedding (fun g => fun K : GField => K.proj g) := by
    refine ((continuous_pi (fun K : GField => K.continuous_proj)).isClosedEmbedding ?_).isEmbedding
    intro g h e
    ext x
    obtain ⟨K,x,rfl⟩ := GField.exists_emb x
    rw [← K.emb_proj, ← K.emb_proj]
    exact congrArg (fun s : K.G => K.emb (s x)) (congrFun e K)
  rw [emb.isInducing.continuous_iff]
  refine continuous_pi fun K => continuous_iff_continuousAt.mpr fun w => ?_
  obtain ⟨L,h⟩ := (step_iff _).mp (step_side p K)
  exact tendsto_const_nhds.congr' ((w.eventually_loc L).mono (fun _ e => h e.symm))

def α (w : Face p) : ClosureHom ℚ ℚ_[p] :=
  (base p).comp (.auto w.side⁻¹)

def eval (w : Face p) : AlgClosure ℚ →+* Cp p :=
  (algebraMap _ _).comp w.α.bar

lemma ofMap_α (w : Face p) : ofMap w.α = w :=
  w.orbit_side

lemma visible_α (w : Face p) (K : LField) :
    K.visible w.α = w.loc K := by rw [← ofMap_loc,ofMap_α]

lemma eval_emb (w : Face p) (K : LField) (x : K) :
    w.eval (K.emb x) = K.localCp w.α x := rfl

lemma norm_eval (w : Face p) (x : AlgClosure ℚ) : ‖w.eval x‖ = w.abv x := by
  obtain ⟨K,x,rfl⟩ := LField.exists_emb x
  rw [eval_emb,LField.norm_localCp,visible_α,abv_loc]

lemma step_bar (p : ℕ) [Fact p.Prime] (x : AlgClosure ℚ) :
    Step (fun w : Face p => w.α.bar x) := by
  obtain ⟨K,x,rfl⟩ := GField.exists_emb x
  change Step (fun w : Face p => (base p).bar (w.side⁻¹ (K.emb x)))
  simp only [← K.emb_proj, map_inv]
  exact (step_side p K).map (fun g => (base p).bar (K.emb (g⁻¹ x)))

lemma step_eval (p : ℕ) [Fact p.Prime] (x : AlgClosure ℚ) :
    Step (fun w : Face p => w.eval x) :=
  (step_bar p x).map (algebraMap _ _)

end Face

variable (p)

lemma speaker_exists (g : AbsGal ℚ) : ∃ σ,
    (base p).galMap σ = (Face.orbit p g).side⁻¹ * g :=
  (Face.orbit_eq_iff ..).mp (Face.orbit_side _).symm

def speaker (g : AbsGal ℚ) : Gp p := (speaker_exists p g).choose

lemma galMap_speaker (g : AbsGal ℚ) :
    (base p).galMap (speaker p g) = (Face.orbit p g).side⁻¹ * g :=
  (speaker_exists p g).choose_spec

lemma galMap_base_injective : Function.Injective (base p).galMap :=
  (base p).galMap_injective_of_denseRange (base p).dense_padic

lemma speaker_mul (g : AbsGal ℚ) (σ : Gp p) :
    speaker p (g * (base p).galMap σ) = speaker p g * σ := by
  apply galMap_base_injective
  rw [map_mul,galMap_speaker,galMap_speaker,Face.orbit_galMap,mul_assoc]

@[simp] lemma speaker_one : speaker p 1 = 1 := by
  apply galMap_base_injective
  rw [galMap_speaker,map_one,Face.orbit_one,Face.side_base,inv_one,mul_one]

lemma continuous_speaker : Continuous (speaker p) := by
  rw [((base p).galMap.continuous.isClosedEmbedding
    (galMap_base_injective p)).isEmbedding.isInducing.continuous_iff]
  rw [show (base p).galMap.toContinuousMap ∘ speaker p = _ from funext (galMap_speaker p)]
  exact (Face.continuous_side.comp (Face.continuous_orbit (p := p))).inv.mul continuous_id'
