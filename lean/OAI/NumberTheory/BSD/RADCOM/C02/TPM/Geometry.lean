module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Spine

/-!
# Cone geometry

Follows ER.Star (esp. Scene/Grove) for tripod products.
-/

@[expose] public section
noncomputable section

open WithLp
open OAI.NumberTheory.EllipticRank.Star
open OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {S T U V : Type}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type} [Fintype ι]

abbrev Brush (ι : Type) := PiLp 2 fun _ : ι => Tripod

lemma Duet.dist_sq [MetricSpace S] [MetricSpace T] (x y : Duet S T) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  norm_num [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

/-- Conical embedding. -/
structure ConeMap [MetricSpace S] [MetricSpace T] [Zero S] [Zero T]
    [SMul ℝ S] [SMul ℝ T] (f : S → T) : Prop where
  isom : Isometry f
  zero : f 0 = 0
  smul (a : ℝ) (ha : 0 ≤ a) (x) : f (a • x) = a • f x


variable [MetricSpace S] [MetricSpace T] [MetricSpace U] [MetricSpace V]
  [Zero S] [Zero T] [Zero U] [Zero V]
  [SMul ℝ S] [SMul ℝ T] [SMul ℝ U] [SMul ℝ V]

lemma ConeMap.comp {f : S → T} {g : T → U} (hg : ConeMap g) (hf : ConeMap f) :
    ConeMap (g ∘ f) where
  isom := hg.isom.comp hf.isom
  zero := by simp [hf.zero, hg.zero]
  smul a ha x := by simp [hf.smul a ha, hg.smul a ha]

lemma ConeMap.prod {f : S → U} {g : T → V} (hf : ConeMap f) (hg : ConeMap g) :
    ConeMap (fun x : Duet S T => toLp 2 (f x.fst, g x.snd)) where
  isom := Isometry.of_dist_eq fun x y => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq, Duet.dist_sq x]
    simp [hf.isom.dist_eq, hg.isom.dist_eq]
  zero := ofLp_injective _ (Prod.ext hf.zero hg.zero)
  smul a ha x := ofLp_injective _ (Prod.ext (hf.smul a ha x.fst) (hg.smul a ha x.snd))

lemma Charts.euclidean : Charts E :=
  fun x y => ⟨E, inferInstance, inferInstance, inferInstance, id,
    isometry_id, rfl, fun _ _ _ => rfl, ⟨x,rfl⟩, y,rfl⟩

lemma Charts.prod (hs : Charts S) (ht : Charts T) : Charts (Duet S T) := by
  intro x y
  obtain ⟨E,hE,iE,fE,f,hf,hf₀,hf',⟨a,ha⟩,b,hb⟩ := hs x.fst y.fst
  obtain ⟨F,hF,iF,fF,g,hg,hg₀,hg',⟨c,hc⟩,d,hd⟩ := ht x.snd y.snd
  have h := ConeMap.prod ⟨hf,hf₀,hf'⟩ ⟨hg,hg₀,hg'⟩
  exact ⟨Duet E F, inferInstance, inferInstance, inferInstance, _, h.isom, h.zero, h.smul,
    ⟨toLp _ (a,c), ofLp_injective _ (Prod.ext ha hc)⟩,
    toLp _ (b,d), ofLp_injective _ (Prod.ext hb hd)⟩

lemma Charts.tripod : Charts Tripod := by
  intro x y
  obtain ⟨r,s,hrs,h⟩ := Hub.pair_line x y
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, _, Hub.isometry_line hrs,
    Hub.line_zero .., fun _ ha t => (Hub.smul_line ha _ _ t).symm, h⟩

lemma Brush.dist_sq (x y : Brush ι) :
    dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num)]
  norm_num [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

def Brush.chart (r s : ι → Ray) (v : EuclideanSpace ℝ ι) : Brush ι :=
  toLp _ fun i => Hub.line (r i) (s i) (v i)

lemma Brush.chart_map {r s : ι → Ray} (h : ∀ i, r i ≠ s i) : ConeMap (Brush.chart r s) where
  isom := Isometry.of_dist_eq fun x y => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Brush.dist_sq, PiLp.dist_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· ^ 2) ((Hub.isometry_line (h i)).dist_eq (x i) (y i))
  zero := PiLp.ext fun i => Hub.line_zero (r i) (s i)
  smul a ha v := PiLp.ext fun i => (Hub.smul_line ha (r i) (s i) (v i)).symm

lemma Charts.brush : Charts (Brush ι) := by
  intro x y
  choose r s h f g using fun i => Hub.pair_line (x i) (y i)
  choose v hv using f
  choose w hw using g
  have h := Brush.chart_map h
  exact ⟨EuclideanSpace ℝ ι, inferInstance, inferInstance, inferInstance, _,
    h.isom, h.zero, h.smul, ⟨toLp _ v, PiLp.ext hv⟩, toLp _ w, PiLp.ext hw⟩

lemma Charts.grove : Charts (Grove E) := euclidean.prod brush

lemma Charts.one (h : Charts S) (x : S) : (1:ℝ) • x = x := by
  obtain ⟨_,_,_,_,_,_,_,hs,⟨v,rfl⟩,-⟩ := h x x
  rw [← hs _ zero_le_one, one_smul]

lemma Charts.zero (h : Charts S) (x : S) : (0:ℝ) • x = 0 := by
  obtain ⟨_,_,_,_,_,_,hz,hs,⟨v,rfl⟩,-⟩ := h x x
  rw [← hs _ le_rfl, zero_smul, hz]

lemma Charts.smul_zero (h : Charts S) {a : ℝ} (ha : 0 ≤ a) : a • (0:S) = 0 := by
  obtain ⟨_,_,_,_,_,_,hz,hs,-⟩ := h 0 0
  rw [← hz, ← hs _ ha, _root_.smul_zero]

lemma Charts.mul (h : Charts S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : S) : (a*b) • x = a • b • x := by
  obtain ⟨_,_,_,_,_,_,_,hs,⟨v,rfl⟩,-⟩ := h x x
  rw [← hs _ hb, ← hs _ ha, ← hs _ (mul_nonneg ha hb), mul_smul]

lemma Charts.dist (h : Charts S) {a : ℝ} (ha : 0 ≤ a) (x y : S) :
    dist (a • x) (a • y) = a * dist x y := by
  obtain ⟨_,_,_,_,_,hi,_,hs,⟨v,rfl⟩,w,rfl⟩ := h x y
  rw [← hs _ ha, ← hs _ ha, hi.dist_eq, hi.dist_eq, dist_smul₀,
    Real.norm_eq_abs, abs_of_nonneg ha]

omit [FiniteDimensional ℝ E] in
lemma ConeMap.lin {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E →ₗᵢ[ℝ] F) : ConeMap f where
  isom := f.isometry
  zero := map_zero _
  smul _ _ _ := map_smul _ _ _

lemma Charts.cover (h : Charts S) {e : ℝ → S} (he : ConeMap e)
    (x : S) : ∃ a : ℝ → S, ConeMap a ∧ ∃ t, a t = x := by
  obtain ⟨_,_,_,_,f,hi,hz,hs,⟨v,rfl⟩,-⟩ := h x x
  by_cases hv : v = 0
  · exact ⟨e, he, 0, by rw [he.zero, hv, hz]⟩
  have p := norm_pos_iff.mpr hv
  have q : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
  have hf : ConeMap f := ⟨hi,hz,hs⟩
  refine ⟨_, hf.comp (.lin (LinearIsometry.toSpanSingleton ℝ _ q)), ‖v‖, ?_⟩
  rw [Function.comp_apply, LinearIsometry.toSpanSingleton_apply,
    smul_smul, mul_inv_cancel₀ p.ne', one_smul]

lemma ConeMap.inl (h : Charts T) : ConeMap (fun x : S => toLp 2 (x, (0 : T))) where
  isom := Isometry.of_dist_eq fun x y => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq]
    simp
  zero := rfl
  smul _ ha _ := ofLp_injective _ (Prod.ext rfl (h.smul_zero ha).symm)

lemma ConeMap.inr (h : Charts S) : ConeMap (fun y : T => toLp 2 ((0 : S), y)) where
  isom := Isometry.of_dist_eq fun x y => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq]
    simp
  zero := rfl
  smul _ ha _ := ofLp_injective _ (Prod.ext (h.smul_zero ha).symm rfl)

namespace Grove

lemma base_map : ConeMap (@base S) := .inl Charts.brush

omit [Zero S] [SMul ℝ S] in
lemma over_isom {f : S → S} (hf : Isometry f) : Isometry (over f) :=
  Isometry.of_dist_eq fun x y => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq, Duet.dist_sq x]
    simp [over, hf.dist_eq]

open Sharp (Axis)

def ray (E : Type) [Zero E] (i : Axis) (r : Ray) : Grove E :=
  toLp _ (0, PiLp.single _ i (Hub.ray r 1))

variable (E)

lemma plant {r s : Axis → Ray} (h : ∀ i, r i ≠ s i) :
    ∃ f : EuclideanSpace ℝ Axis → Grove E, ConeMap f ∧
      ∀ i, ∃ x, ‖x‖ = 1 ∧ f x = ray E i (r i) ∧ f (-x) = ray E i (s i) := by
  refine ⟨_, (ConeMap.inr Charts.euclidean).comp (Brush.chart_map h), fun i => ?_⟩
  refine ⟨PiLp.single 2 i 1, by rw [PiLp.norm_single, norm_one], ?_, ?_⟩
  · refine ofLp_injective _ (Prod.ext rfl (PiLp.ext fun j => ?_))
    simp [Brush.chart, ray, PiLp.single_apply]
    split
    · subst j; rw [Hub.line_nonneg _ _ zero_le_one]
    · rw [Hub.line_zero]
  · rw [← PiLp.single_neg]
    refine ofLp_injective _ (Prod.ext rfl (PiLp.ext fun j => ?_))
    simp [Brush.chart, ray, PiLp.single_apply]
    split
    · subst j; rw [Hub.line_neg, Hub.line_nonneg _ _ zero_le_one]
    · rw [Hub.line_zero]

lemma line (i : Axis) {r s : Ray} (h : r ≠ s) :
    ∃ f : ℝ → Grove E, ConeMap f ∧ f 1 = ray E i r ∧ f (-1) = ray E i s := by
  obtain ⟨f,hf,g⟩ := plant E (fun _ => h)
  obtain ⟨x,n,a,b⟩ := g i
  refine ⟨_, hf.comp (.lin (LinearIsometry.toSpanSingleton ℝ _ n)), ?_⟩
  simpa [LinearIsometry.toSpanSingleton_apply] using And.intro a b

abbrev scene : Scene where
  Y := Grove E
  IsApt := ConeMap
  map_zero := ConeMap.zero
  map_smul h _ := h.smul _
  sub h f := h.comp (.lin f)
  cover := by
    obtain ⟨_,h,-⟩ := line E 0 (show (0 : Ray) ≠ 1 by decide)
    exact Charts.grove.cover h

def tripods : Sharp.Tripods (scene E) where
  ray := ray E
  line i _ _ h := by
    obtain ⟨_,hf,g⟩ := line E i h
    exact ⟨⟨_, hf⟩, g⟩
  pair i j hij r s r' s' hrs hrs' := by
    have h (k : Axis) : (if k=i then r else r') ≠ (if k=i then s else s') := by
      split <;> assumption
    obtain ⟨_, hf, g⟩ := plant E h
    obtain ⟨x, x1, hx⟩ := g i
    obtain ⟨y, y1, hy⟩ := g j
    simp only [↓reduceIte, hij.symm] at hx hy
    exact ⟨Spectrum.Frame.ofApt ⟨_,hf⟩, x, y,
      norm_ne_zero_iff.mp (x1.trans_ne one_ne_zero), norm_ne_zero_iff.mp (y1.trans_ne one_ne_zero),
      hx.1,hx.2,hy⟩

abbrev deck : Deck E where
  S := scene E
  a := ⟨_, base_map⟩
  tripods := tripods E

variable {E}

/-- Grove site as Grove with one higher Euclidean dimension. -/
def pack (a : (deck E).S.Site) : Grove (FloorSpace E) :=
  toLp _ (Scene.xy a.1 a.2.fst, a.2.snd)

lemma pack_smul (t : ℝ) (a : (deck E).S.Site) : pack (t • a) = t • pack a := rfl

lemma pack_site : pack ∘ (deck E).a.site = base := rfl

lemma pack_step {a b : (deck E).S.Site} {d} (h : Scene.Step a b d) :
    dist (pack a) (pack b) = d := by
  cases h with
  | apt e x y =>
    have he : ConeMap e.y := e.property
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq, Duet.dist_sq, Duet.dist_sq x]
    simp only [pack, Scene.xy, Scene.Apt.site, toLp_fst, toLp_snd]
    rw [add_assoc, ← Duet.dist_sq, he.isom.dist_eq]

lemma shift_over (r : ℝ) :
    ∃ f : FloorSpace E → FloorSpace E,
      Isometry f ∧ (pack ∘ Scene.shift r) = over f ∘ pack := by
  refine ⟨_, isometry_add_right (Scene.xy r 0), ?_⟩
  funext x
  simp [over, pack, Scene.xy, Scene.shift, ← toLp_add]

end Grove
end OAI.NumberTheory.BSD.RADCOM.TPM
