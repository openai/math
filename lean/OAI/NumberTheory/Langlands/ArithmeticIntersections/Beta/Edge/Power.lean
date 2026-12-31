module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge.ChamberBasic
public import OAI.NumberTheory.Langlands.Jensen.Power.Criterion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge.Vertex
import OAI.NumberTheory.Langlands.JointJensenOnCurves
import OAI.NumberTheory.Langlands.Jensen.PowerControl
import OAI.NumberTheory.Langlands.TestsBasic
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Power estimate: terminals on all collars
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge

open Rack Jensen BLine Filter Set Topology

variable {K V : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype V] [IsAlgClosed K] {E : Edge K V}
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}
  {g : Gens S (Parts K V)} {A : Row C} {i : Side}

open Power

variable {D : Deck S (Parts K V)}

/-- The Edge power argument uses `Primitive.tame` only through the Estimates
on each collar. For criteria supplying these directly. -/
public structure PowerReady (E : Edge K V) (g : Gens S (Parts K V)) (i : Side) :
    Prop extends E.Ready g where
  estimates (v) : Estimates (E.U v) (pull g (read v)) i
  test {A : Row C} {x : Parts K V → S A} (hx : Jensen.Word S g x) {f} (hf : E.Prescribe f)
    {y} (hy : Anchor E.active i x y) :
    E.Comp (fun z => i.gap (shift (x z) (f z)) y)

public theorem Primitive.powerReady (p : E.Primitive g i) (hc : S.Convolution) :
    E.PowerReady g i := by
  refine ⟨p.toReady, fun v => estimates hc ?_ i, p.test⟩
  rintro _ _ ⟨_, hx, rfl⟩
  exact p.tame hx _

public structure Fits (E : Edge K V) (g : Gens S (Parts K V))
    (D : Deck S (Parts K V)) : Prop where
  finite : D.Finite
  letters : D.letters ≤ g
  tones {f} : f ∈ D.tones → E.Prescribe f

def localDeck (D : Deck S (Parts K V)) (v : V) : Deck S K where
  letters := pull D.letters (read v)
  tones := (fun f => f ∘ read v) '' D.tones

omit [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K] [Fintype V] in
lemma local_tune {l f} (hf : D.Tune l f) (v : V) :
    (localDeck D v).Tune l (f ∘ read v) := by
  induction hf with
  | zero => exact .zero
  | tone h => exact .tone ⟨_, h, rfl⟩
  | add _ _ ih ik => exact ih.add ik

omit [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K] [Fintype V] in
lemma local_basic {l} {w : Parts K V → S A} (hw : D.Basic l w) (v : V) :
    (localDeck D v).Basic l (w ∘ read v) := by
  rcases hw with rfl|⟨m, hm, hw⟩
  · exact .inl rfl
  · refine .inr ⟨m, hm, ?_⟩
    clear hm
    induction hw with
    | letter h => exact .letter ⟨_, h, rfl⟩
    | mul _ _ ih ik => exact ih.mul ik

lemma Fits.prescribe (h : Fits E g D) {l f} (hf : D.Tune l f) :
    E.Prescribe f := by
  induction hf with
  | zero => exact prescribe_const _ _
  | tone ht => exact h.tones ht
  | add _ _ ih ik => exact ih.add ik

omit [IsAlgClosed K] in
lemma Fits.control (h : Fits E g D) (p : E.PowerReady g i)
    (v : V) {b : Box K} (hb : b.set ⊆ E.U v) :
    (localDeck D v).Control b.set i := by
  refine p.estimates v b hb _ ⟨?_, ?_⟩ ?_ ?_
  · refine (h.finite.1.image (fun x => (⟨x.1, x.2 ∘ read v⟩ : Σ A, K → S A))).subset ?_
    rintro ⟨A, x⟩ hy
    change x ∈ (localDeck D v).letters A at hy
    obtain ⟨_, hx, rfl⟩ := hy
    exact ⟨⟨_, _⟩, hx, rfl⟩
  · exact h.finite.2.image _
  · rintro _ _ ⟨_, hx, rfl⟩
    exact ⟨_, h.letters _ hx, rfl⟩
  · rintro _ ⟨_, hf, rfl⟩
    exact ((h.tones hf).harm v).mono hb

omit [IsAlgClosed K] in
lemma Fits.basic (h : Fits E g D) {l} {w : Parts K V → S A} (hw : D.Basic l w) :
    Expr S E.Prescribe g w ∧ (w = (fun _ => 0) ∨ Jensen.Word S g w) := by
  rcases hw with rfl|⟨m, -, hw⟩
  · exact ⟨.const _, .inl rfl⟩
  · suffices Expr S E.Prescribe g w ∧ Jensen.Word S g w from ⟨this.1, .inr this.2⟩
    induction hw with
    | letter hx => exact ⟨.var (h.letters _ hx), .var (h.letters _ hx)⟩
    | mul _ _ ih ik => exact ⟨.mul ih.1 ik.1, .mul ih.2 ik.2⟩

omit [IsUltrametricDist K] [IsAlgClosed K] in
lemma nonempty (E : Edge K V) : Nonempty V := by
  by_contra! h
  simpa using E.sum

omit [IsUltrametricDist K] [IsAlgClosed K] in
lemma mean_le {a : V → ℝ} {c : ℝ} (h : ∀ v, a v ≤ c) :
    ∑ v, E.weight v * a v ≤ c :=
  (Finset.sum_le_sum
    (fun v _ => mul_le_mul_of_nonneg_left (h v) (E.nonneg v))).trans
    (by rw [← Finset.sum_mul, E.sum, one_mul])

lemma bare {f} (hf : E.Prescribe f) (y : S A) {c : ℝ}
    (h : ∀ v, ∀ᶠ z in (E.x v).cn, i.gap (shift 0 (f (read v z))) y ≤ c) :
    i.gap (shift 0 (f none)) y ≤ c := by
  let a v := extend (f ∘ read v) (E.x v)
  have cont : Continuous (fun t => i.gap (shift 0 t) y) := by
    cases i
    · simp only [Side.pos_gap, gap_shift_left]
      exact (continuous_gap_shift ..).comp continuous_neg
    · exact continuous_gap_shift ..
  have bd v : i.gap (shift 0 (a v)) y ≤ c :=
    le_of_tendsto (cont.continuousAt.tendsto.comp (hf.harm v _ (E.mem _)).tendsto) (h v)
  rw [hf.center]
  have := E.nonempty
  cases i
  · obtain ⟨v, hv⟩ := Finite.exists_max a
    exact (gap_mono .pos (shift_mono_right _ (mean_le hv))).trans (bd v)
  · obtain ⟨v, hv⟩ := Finite.exists_min a
    have hm : a v ≤ E.mean f :=
      le_trans (by rw [← Finset.sum_mul, E.sum, one_mul]) <|
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hv w) (E.nonneg w)
    exact (gap_mono .neg (shift_mono_right _ hm)).trans (bd v)

variable [CompleteSpace K]

lemma cap (p : E.PowerReady g i) (h : Fits E g D)
    {w : Parts K V → S A} {m} (hw : D.Basic m w)
    {f} (hf : E.Prescribe f) {y} (hy : Anchor E.active i w y)
    {c : ℝ} (hb : ∀ v, ∀ᶠ z in (E.x v).cn, i.gap (shift (w (read v z)) (f (read v z))) y ≤ c) :
    i.gap (shift (w none) (f none)) y ≤ c := by
  obtain ⟨he, rfl|hw⟩ := h.basic hw
  · exact bare hf y hb
  refine (p.test hw hf hy).trans (mean_le (fun v => ?_))
  have wp := collar_wpsh (p.collar v) (expr_read (.shift hf he) v) i y
  exact (wp _ (E.mem v)).boundedAt.extend_le (hb v)

/-- PowerCurve.trial and Expands.center, for this boundary setting.
Trap the vertices to get finitely many samples among eligible terminals,
with exponentially small losses for phrases near vertices. Transfer
by the assumed sample tests above, then use Jensen's power gain. -/
public lemma center (p : E.PowerReady g i) (hc : S.Convolution) (h : Fits E g D)
    {k} {x : Parts K V → S A} (hx : D.Expands i x k 2)
    (hv : ∀ v, ∀ᶠ z in (E.x v).cn, value i (x (read v z)) ≤ 0) :
    value i (x none) ≤ 0 := by
  classical
  have := E.nonempty
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_
  have box v : ∃ b : Box K, E.x v ∈ interior b.set ∧ b.set ⊆ E.U v ∧
      ∀ z, pt z ∈ b.set → value i (x (read v z)) ≤ 0 := by
    obtain ⟨b, hx, hs⟩ := exists_box <|
      inter_mem ((E.isOpen v).mem_nhds (E.mem v)) (eventually_comap.mp (hv v))
    exact ⟨b, hx, hs.trans inter_subset_left, fun z hz => (hs hz).2 _ rfl⟩
  choose b hb hU hval using box
  choose t ht hs good using fun v =>
    vertex (h.control p v (hU v)) ((p.collar v).mono (hU v)) (hb v) k hδ
  let s := Finset.univ.biUnion fun v => (t v).image (read v)
  have include_t v z (hz : z ∈ t v) : read v z ∈ s :=
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩
  have hne : s.Nonempty := by
    let v : V := Classical.ofNonempty
    obtain ⟨z, hz⟩ := ht v
    exact ⟨_, include_t v z hz⟩
  have ok z (hz : z ∈ s) : z ∈ E.active ∧ value i (x z) ≤ 0 := by
    obtain ⟨v, -, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨z, htz, rfl⟩ := Finset.mem_image.mp hz
    have hb := hs v z htz
    exact ⟨.inr ⟨v, z, hU v hb, rfl⟩, hval v z hb⟩
  refine hx.gain (P := ⟨none, s, hne, δ⟩) hc (fun z hz => (ok z hz).2)
    fun n hn => ⟨_, (mul_inv_cancel₀ (by positivity)).le, ?_⟩
  let P : Trial (Parts K V) := ⟨none, s, hne, n*δ⟩
  suffices aux : ∀ {l f}, l ≤ k*n → D.Tune l f →
      ∀ {A} {w : Parts K V → S A}, D.Basic (k*n) w →
        P.loss i (fun z => shift (w z) (f z)) ≤ (2^n)⁻¹ from
    ⟨fun hl hf => aux hl hf (.inl rfl),
     fun hl hf _ _ _ hm hw => aux hl hf (.inr ⟨_, hm, hw⟩)⟩
  intro l f hl hf A w hw
  let u z := shift (w z) (f z)
  let y := i.collect hne u
  have he : Expr S E.Prescribe g u := .shift (h.prescribe hf) (h.basic hw).1
  have hy : Anchor E.active i w y :=
    .collect hne fun z hz => .sample (ok z hz).1 _
  have hb' v := good v hn hl (local_tune hf v) (local_basic hw v)
    ((expr_read he v).of_shift_imp (fun a => a.mono (hU v))) y
    (fun z hz => i.le_collect hne u (include_t v z hz))
  rw [Trial.loss, shift_shift]
  simp only [Function.comp_apply, shift_shift] at hb'
  exact cap p h hw ((h.prescribe hf).add (prescribe_const _ _)) hy hb'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge
