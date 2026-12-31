module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Warrant
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Galley
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Press.Shade

/-!
# Through a leg with an edition of passengers

For Paper IV §CA.2–3 (`Freight.low`). This is where the factorization
runs on the actual Picard approximations. `Edition` specifies an
ensemble on a common roster, with one Warrant per experiment.

* If departures are cached with derivatives, every baffled endpoint
  field can be cached.
* Bounded "books" of such fields (all passengers) issue packets **NI**,
  hence resulting arrays stay low-bits.
* The actual transmitted arrays are in the closure, by arbitrarily
  accurate baffled approximations.
* Departures from any bounded low-bits packet ensemble are indeed cached.
-/

open OAI.Analysis.AsymptoticField.Entropy OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ChronologicalExpansion.Press
open Analysis.AsymptoticField Set Function
open scoped FastCol FastVector FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale]
open CascadeTransport RegularStages CapsuleExposure Flue

/-! ## Generators in common

Grid steps are indexed by j. Even the final node can be equipped
with its step data (not actually used), as there's no limited
time window in the warrant silk condition.
-/

section
variable {X Y : Type} {X₀ Y₀ : RepresentativeSequence Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)] [ModelNorm X X₀]
  [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]
  [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y]
  [∀ i, CompleteSpace (X₀ i)] [∀ i, CompleteSpace (Y₀ i)]

lemma ii_prod (x : MCad X) (y : MCad Y) (a b : 𝓡) :
    MCad.ii a b (x.prod y) = (MCad.ii a b x, MCad.ii a b y) :=
  Prod.ext (MCad.ii_map (ILinear.clm (.fst 𝓡 X Y)) (fun _ _ => by simp)).symm
    (MCad.ii_map (ILinear.clm (.snd 𝓡 X Y)) (fun _ _ => by simp)).symm

end

variable [p : Params] {Ω R : Type} {R₀ : RepresentativeSequence Type} [Model R R₀] {K : Grate}

omit p in
def gases (f : Flue) (a b : 𝓡) (u : AsymptoticVector3) : Face :=
  (((f.drift a b u).1, (f.covar a b).1), ((f.drift a b u).2, (f.covar a b).2))

/-- The increments used in the sharp grid generators:
read from common histories. -/
lemma integrates {J : Warrant} {q : AsymptoticVector3} {w}
    (h : J.Admits q w) (a b : 𝓡) {u} (hu : u ∈ buffer) :
    gases (flue w) a b u = MCad.ii a b (J.fabric (q, u)) := by
  have he : J.fabric (q, u) =
      ((gust w.1.1 u).prod (CascadeTransport.matrix w.1)).prod
      ((gust w.2.1 u).prod (CascadeTransport.matrix w.2)) :=
    MCad.ext fun t => by
      rw [← h.2 _ _ hu, MCad.prod_apply, MCad.prod_apply, MCad.prod_apply]
      rfl
  rw [he, ii_prod, ii_prod, ii_prod, gases, flue_drift, flue_covar]

lemma thread_ii {Y : Type} {Y₀ : RepresentativeSequence Type}
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Model Y Y₀] [FiniteDimensional 𝓡 Y]
    [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]
    {F : Page → MCad Y} (h : JReg silkDom gauge F) (L : Y →L[𝓡] 𝓡)
    {s t : 𝓡 → 𝓡} (hs : NearlyInternal s) (ht : NearlyInternal t) (hd : ∀ j, ‖t j - s j‖ ≤ 1) :
    Thread K (fun j z => L (MCad.ii (s j) (t j) (F z))) := by
  have hr k := regular_dcLinear _ (MCad.iLinear_ii (X := Y) (s k) (t k)).ni
  obtain ⟨C, hb⟩ := h.jetNorm
  refine {
    ni := (ILinear.clm L).ni.after
      (MCad.niOn_ii (hs.after NearlyInternalOn.id.fst) (ht.after NearlyInternalOn.id.fst)
      (h.reg.ni.comp NearlyInternalOn.id.snd fun _ hp => hp.2))
    reg k _ := ((hr k).after h.reg).clm L
    bound := ⟨‖L‖ * C, fun k _ z hz => ?_⟩
  }
  exact (((hb z hz).clm_regular _ (hr k)).mono
    (mul_le_of_le_one_left (hb z hz).nonneg ((MCad.opNorm_ii_le ..).trans (hd k)))).clm L

/-! ## Through a leg -/

/-- Ensemble; departure already has ink (will use cached leaves).
Stability weights, prices etc. only need to be uniform within
each experiment (each member of Ω). -/
structure Edition (r : Roll R) (Ω : Type) where
  x : Ω → R → Flame -- departures
  ink : ∀ K, Ink r K (fun o _ i => x o i)
  lit : ∀ o i, Lit (x o i)
  bound : ∀ o, ∃ B, ∀ i, Price 1 (x o i) B
  J : Ω → Warrant
  w : Ω → R → Dot Motor
  admits : ∀ o i, (J o).Admits (r.loc i) (w o i)

namespace Edition
variable {r : Roll R} (E : Edition r Ω)

def pipe (o i) := flue (E.w o i)

abbrev a (o : Ω) := fixed (E.J o).leg.start
abbrev b (o : Ω) := fixed (E.J o).leg.stop

lemma le (o) : E.a o ≤ E.b o := leg_le _

/-- Actual endpoint. -/
def endpaper (o i) :=
  kindle (E.J o).multiplier
    ((E.pipe o i).run (E.a o) (E.b o) (E.x o i))

/-- Baffled endpoint. -/
def draft (n) (o i) :=
  kindle (E.J o).multiplier ((E.pipe o i).draft (E.a o) (E.b o) (E.x o i) n)

abbrev tick (K : Grate) (o) := K.tick (E.a o) (E.b o)

lemma common (L : Face →ₗ[𝓡] 𝓡) :
    Common r K (fun o t i x => L (gases (E.pipe o i) (E.tick K o t) (E.tick K o (t + 1)) x)) :=
  ⟨_, fun o => thread_ii (E.J o).silk L.toContinuousLinearMap
    (K.ni (NearlyInternalOn.const (E.a o)) (NearlyInternalOn.const (E.b o)) NearlyInternalOn.id)
    (K.ni (NearlyInternalOn.const (E.a o)) (NearlyInternalOn.const (E.b o))
      (NearlyInternalOn.id.add (NearlyInternalOn.const 1)))
    (fun _ => (K.length (length_unit (leg_sub leg_start) (leg_sub leg_stop))).trans K.mesh_le),
    fun o _ _ i _ hx => congrArg L (integrates (E.admits o i) _ _ hx)⟩

lemma rack {z} (h : Ink r K z) :
    Ink r K (fun o t i =>
      (E.pipe o i).rack K (E.a o) (E.b o) (fun j => z o j i) t) :=
  h.sear
    (fun j => E.common ⟨⟨fun g => g.1.1 j, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    (fun j => E.common ⟨⟨fun g => g.2.1 j, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    (fun j k => E.common ⟨⟨fun g => g.1.2 j k, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    (fun j k => E.common ⟨⟨fun g => g.2.2 j k, fun _ _ => rfl⟩, fun _ _ => rfl⟩)

lemma ink_baffle (K : Grate) (n) :
    Ink r K (fun o t i => (E.pipe o i).baffle K (E.a o) (E.b o) (E.x o i) n t) := by
  induction n with
  | zero => simp only [baffle]; exact E.ink K
  | succ n ih => simp only [baffle]; exact (E.ink K).add (E.rack ih).scan

lemma cached (n) :
    Cached r.cost (fun o => uncurry (E.draft n o)) (univ ×ˢ rim) :=
  ((E.ink_baffle _ n).kindle fun o => (E.J o).multiplier).cached (Grate.refine n).top

variable [Adapter]

lemma steady (o i) :
    (E.pipe o i).Steady (E.J o).d (E.J o).e (Icc (E.a o) (E.b o)) :=
  (E.admits o i).1.steady

lemma lit_draft (n o i) : Lit (E.draft n o i) :=
  (Torch.kindle _).lit (Flue.lit_draft (E.steady o i) (E.le o) (E.lit o i) n)

open Filter Topology in
lemma approximates (o) {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∀ i, Price 1 (E.endpaper o i - E.draft n o i) ε := by
  obtain ⟨B, hb⟩ : ∃ B, ∀ i, Price (E.J o).d (E.x o i) B := by
    obtain ⟨_, h⟩ := E.bound o
    exact ⟨_, fun i => (h i).reweight zero_lt_one _⟩
  obtain ⟨δ, hd, h⟩ : ∃ δ > 0, dm 1 (E.J o).multiplier * δ ≤ ε := by
    have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    exact (pos.and ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.const_mul _)).eventually (ge_mem_nhds (by simpa)))).exists
  obtain ⟨n, hn⟩ := (accurate (E.J o).d (E.J o).e B hd).exists
  refine ⟨n, fun i => ?_⟩
  have s := E.steady o i
  have hr := (s.torch leg_start leg_stop (E.le o)).lit (E.lit o i)
  have hf := Flue.lit_draft s (E.le o) (E.lit o i) n
  rw [endpaper, draft, ← (Torch.kindle _).sub hr hf]
  exact (Watt.kindle zero_le_one _ (hr.sub hf) (hn s (E.le o) (E.lit o i) (hb i))).mono h

end Edition

/-! ## Releasing bounded books -/

/-- A bounded Lit field bundle on the roster, represented by evaluation on
the rim (sufficient since all data are supported on the smaller ball). -/
@[ext] structure Book (R : Type) {R₀ : RepresentativeSequence Type} [Model R R₀] (M : ℝ) where
  field : R → Flame
  lit : ∀ i, Lit (field i)
  price : ∀ i, Price 1 (field i) M
  ni : NearlyInternalOn (uncurry field) (univ ×ˢ rim)

variable {M : ℝ}

abbrev Column := Fin 3 → ℝ

instance : Model (Book R M) (fun n => R₀ n × Column → Column × Column) where
  rel s u := RepOn s (uncurry u.field) (univ ×ˢ rim)
  sound' {s u v} h k := by
    refine Book.ext (funext fun i => funext fun x => ?_)
    by_cases hx : x ∈ tight
    · have hm : (i, x) ∈ univ ×ˢ rim := ⟨trivial, tight_rim hx⟩
      obtain ⟨_, hz⟩ := exists_represents (i, x)
      exact (h hm hz).eq (k hm hz)
    rw [(u.lit i).out hx, (v.lit i).out hx]
  exists' u := u.ni

lemma book_lantern : Lantern (fun z : Book R M × R => z.1.field z.2) univ where
  lit z _ := z.1.lit z.2
  bound := ⟨M, fun z _ => z.1.price z.2⟩
  ni := by
    refine ni_extend_ball rim_gap ?_ (fun z _ _ hx => (z.1.lit z.2).out hx)
    refine ⟨fun _ w => w.1.1 (w.1.2, w.2), ?_⟩
    rintro _ ⟨⟨u, i⟩, x⟩ h hz
    have hu : RepOn _ (uncurry u.field) (univ ×ˢ rim) := hz.fst.fst
    exact hu (show (i, x) ∈ _ from ⟨trivial, h.2⟩) (hz.fst.snd.prod hz.snd)

lemma Cached.books {b : ℝ} {f : Ω → R → Flame}
    (h : Cached b (fun o => uncurry (f o)) (univ ×ˢ rim)) :
    LowBits b {u : Book R M | u.field ∈ range f} :=
  h.map (fun _ => id) fun _ ⟨o, e⟩ => ⟨o, trivial, fun _ hx => by
    dsimp only at hx; rw [e] at hx; exact hx⟩

variable {ι : RepresentativeSequence Type} [∀ i, Fintype (ι i)] {d : Dock}

abbrev Run (ι : RepresentativeSequence Type) [∀ i, Fintype (ι i)] (d : Dock) := Dot (Papers ι d)

/-- Array of issued packets. -/
def release (d : Dock) (u : Book (Ultra ι) M) : Run ι d :=
  tile (fun i => issue d (u.field i))

variable [∀ i, Nonempty (ι i)]

lemma run_le {x : Run ι d} {B} (h : ∀ i, ‖dget x i‖ ≤ B) : ‖x‖ ≤ B :=
  max_le (ColArray.norm_le_iff.mpr fun i => (le_max_left ..).trans (h i))
    (ColArray.norm_le_iff.mpr fun i => (le_max_right ..).trans (h i))

lemma release_ni (d) : NearlyInternal (release (ι := ι) (M := M) d) :=
  niOn_tile ((book_lantern.ni_issue d).mono (subset_univ _))

lemma dget_release (u : Book (Ultra ι) M) (d i) :
    dget (release d u) i = issue d (u.field i) :=
  dget_tile ((book_lantern.ni_issue d).comp ((NearlyInternalOn.const u).prod NearlyInternalOn.id)
    (mapsTo_univ ..)) i

omit [∀ i, Nonempty (ι i)] in
lemma run_price (x : Run ι d) (i) (h : Journal (dget x i)) :
    Price 1 (publish (dget x i)) ‖x‖ := by
  rw [h.price_iff zero_lt_one, dm_one]
  exact norm_dget x i

lemma dist_release (x : Run ι d) (hx : ∀ i, Journal (dget x i))
    (u : Book (Ultra ι) M) {ε} (h : ∀ i, Price 1 (publish (dget x i) - u.field i) ε) :
    dist x (release d u) ≤ ε := by
  rw [dist_eq_norm]
  apply run_le
  intro i
  rw [dget_sub, dget_release]
  have he := (hx i).sub ((u.lit i).journal_issue d)
  rw [← dm_one, ← he.price_iff zero_lt_one, publish_sub, (u.lit i).publish_issue]
  exact h i

/-- Transmitted arrays stay cheap. We know their *fields* are endpapers;
recover the arrays by issuing, or (here) approximate by releasing drafts.
Taking the union over depth/price *before* closure avoids needing any
uniformity across members of Ω. -/
lemma Edition.low [Adapter] {r : Roll (Ultra ι)} (E : Edition r Ω)
    (x : Ω → Run ι d)
    (hx : ∀ o i, Journal (dget (x o) i))
    (he : ∀ o i, publish (dget (x o) i) = E.endpaper o i) :
    LowBits r.cost (range x) := by
  have h : LowBits r.cost (⋃ n, ⋃ m : ℕ,
      release d '' {u : Book (Ultra ι) m | u.field ∈ range (E.draft n)}) :=
    LowBits.iUnion fun n => LowBits.iUnion fun _ =>
      (E.cached n).books.image ((release_ni d).mono (subset_univ _))
  refine h.closure.subset ?_
  rintro _ ⟨o, rfl⟩
  refine Metric.mem_closure_iff.mpr fun ε he' => ?_
  obtain ⟨n, hn⟩ := E.approximates o (half_pos he')
  simp_rw [← he] at hn
  obtain ⟨m, hm⟩ := exists_nat_ge (max ‖x o‖ (ε / 2))
  have hp i : Price 1 (E.draft n o i) m := by
    have h1 := (run_price _ _ (hx o i)).mono ((le_max_left ..).trans hm)
    have h2 := (hn i).mono ((le_max_right ..).trans hm)
    simpa using h1.sub h2
  let u : Book (Ultra ι) m :=
    ⟨_, E.lit_draft _ o, hp, (E.cached _).ni o⟩
  exact ⟨release d u, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, u, ⟨o, rfl⟩, rfl⟩⟩,
    (dist_release _ (hx o) u hn).trans_lt (half_lt_self he')⟩

/-! ## Departure and the full theorem -/

/-- Cached leaves at departure. Here A will be the packet array type;
we evaluate its sharp field for one passenger. -/
lemma leaf_ingress {A : Type} {A₀ : RepresentativeSequence Type} [Model A A₀]
    (r : Roll R) {f : A × R → Plume} {x : Ω → A}
    (hl : LowBits r.cost (range x)) (h : WickFamily f (range x ×ˢ univ)) (j) :
    Leaf r (fun o i v => f (x o, i) v j) where
  reg o i := (h.wick (i := (x o, i)) ⟨mem_range_self _, trivial⟩).reg.apply j
  cached vs := by
    apply Cached.of_lowBits (g := fun a (k : R × AsymptoticVector3) =>
      cds univ vs (fun v => f (a, k.1) v j) k.2) hl (fun o => mem_range_self o)
    refine (((h.ni_cds vs).apply j).comp
      ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst).prod NearlyInternalOn.id.snd.snd)
      (fun _ hk => ⟨⟨hk.1, trivial⟩, trivial⟩)).congr fun k hk => ?_
    have hh := h.wick (i := (k.1, k.2.1)) ⟨hk.1, trivial⟩
    exact (hh.reg.cdr uniqueDiffOn_univ trivial).cds_apply j vs

variable [Adapter] {d' : Dock}

lemma bounded_ensemble
    {x : Ω → Run ι d} {y : Ω → Run ι d'} {q : Ultra ι → AsymptoticVector3} {b M : ℝ}
    (hn : NearlyInternal q) (hp : 100 * fee ≤ b)
    (hl : LowBits b (range x)) (hb : ∀ o, ‖x o‖ ≤ M)
    (h : ∀ o, Hauls q (x o) (y o)) :
    LowBits b (range y) := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨first⟩⟩
  · rw [range_eq_empty]
    exact LowBits.empty
  choose J hJ using h
  choose w hw sent using fun o i => (hJ o i).sent
  let r : Roll (Ultra ι) := ⟨q, fun i => (hJ first i).box, hn, b, hp⟩
  have hx : Lantern (fun z => publish (dget z.1 z.2)) (range x ×ˢ univ) := by
    refine Lantern.publish (B := M) (ni_dget NearlyInternalOn.id.fst NearlyInternalOn.id.snd) ?_ ?_
    · rintro ⟨_, i⟩ ⟨⟨o, rfl⟩, _⟩
      exact (hJ o i).dep
    · rintro ⟨_, i⟩ ⟨⟨o, rfl⟩, _⟩
      exact (norm_dget _ _).trans (hb o)
  let E : Edition r Ω :=
    { x := fun o i => publish (dget (x o) i)
      ink := fun _ => ⟨fun _ => .leaf (leaf_ingress r hl hx.stem _),
        fun _ => .leaf (leaf_ingress r hl hx.tip _)⟩
      lit := fun o i => (hJ o i).dep.lit
      bound := fun o => ⟨_, fun i => run_price _ _ (hJ o i).dep⟩
      J := J, w := w, admits := hw }
  exact E.low y (fun o i => (hJ o i).arr) sent

lemma full {q : Ultra ι → AsymptoticVector3} {b : ℝ} {S : Set (Run ι d)}
    (hn : NearlyInternal q) (hp : 100 * fee ≤ b) (hl : LowBits b S) :
    LowBits b {y : Run ι d' | ∃ x ∈ S, Hauls q x y} := by
  let pairs (m : ℕ) : Set (Run ι d × Run ι d') :=
    {z | z.1 ∈ S ∧ ‖z.1‖ ≤ m ∧ Hauls q z.1 z.2}
  have h (m : ℕ) : LowBits b (range (fun z : pairs m => z.val.2)) := by
    refine bounded_ensemble (x := fun z : pairs m => z.val.1)
      (y := fun z => z.val.2) (M := m) hn hp (hl.subset ?_)
      (fun z => z.property.2.1) (fun z => z.property.2.2)
    rintro _ ⟨z, rfl⟩
    exact z.property.1
  refine (LowBits.iUnion h).subset ?_
  rintro y ⟨x, hx, hq⟩
  obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
  exact mem_iUnion.mpr ⟨m, ⟨(x, y), hx, hm, hq⟩, rfl⟩

end StableCascade.ChronologicalExpansion.Press

namespace StableCascade.ChronologicalExpansion

public section

theorem freight [Adapter] : Freight where
  low := Press.full

end

end StableCascade.ChronologicalExpansion

end

end OAI.MathematicalPhysics.NavierStokes
