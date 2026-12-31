module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.BookLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Axis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.Tensor.Calc
import OAI.NumberTheory.Langlands.Tensor.WidthBasic

/-!
# Changing price units

Rescaling lemma used for arbitrary multiplier in directed prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac
open Tensor (Format coe_mul_add mul_inv_price)
open Classical

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {N : Type}

variable (p : Price C (RayStar N)) {r : ℝ}

/-- Change time units to divide times by r. -/
abbrev Ports.divide {X : Type} (A : Ports X) (r : ℝ) := A.mapTime (r⁻¹ * ·)

/-- Reprice in units multiplying all costs by r. -/
def Price.reprice (r : ℝ) : Price C (RayStar N) where
  val A B _ _ F s f := ↑r * p.val (A.divide r) (B.divide r)
    (F.map (Book.dilate r⁻¹)) (fun i => r⁻¹ * s i) f
  width w := r * p.width (w.image (Book.dilate r⁻¹))

variable {p} {A B : Ports C}

theorem Runs.divide {f} (h : Runs A B f) (hr : 0 < r) :
    Runs (A.divide r) (B.divide r) f :=
  h.mapTime fun _ _ h => mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)

theorem Allowed.divide {L} {F : Format (Book N) L} {s f}
    (h : Allowed good A B F s f) (hr : 0 < r) :
    Allowed good (A.divide r) (B.divide r)
      (F.map (Book.dilate r⁻¹)) (fun i => r⁻¹ * s i) f :=
  ⟨h.source, h.target, (h.scores.mul _).map _, fun i => (h.runs i).divide hr⟩

theorem Erasure.remap {S T L K : Type} {F : Format S L} {G : Format S K}
    {live d} (h : Erasure F G live d) (e : S → T) :
    Erasure (F.map e) (G.map e) live d where
  drop i hi hdi := by
    obtain ⟨x,hx⟩ := h.drop i hi hdi
    exact ⟨e x, fun j hj he => hx j hj (he _ rfl)⟩
  localize i j hi hj k l hk hl x hxy y hy :=
    h.localize i j hi hj k l hk hl y (hxy y hy)

section Helpers

variable {X : Type}

theorem Ports.On.divide {w : Finset (Book N)} {A : Ports X} (h : A.On w) (r : ℝ) :
    (A.divide r).On (w.image (Book.dilate r⁻¹)) :=
  fun i => Finset.mem_image.mpr ⟨_, h i, Prod.ext rfl (A.mapTime_time _ i).symm⟩

theorem Ports.At.divide {A : Ports X} {t c} (h : A.At t c) (r : ℝ) :
    (A.divide r).At (r⁻¹ * t) c :=
  fun i => ⟨by rw [Ports.mapTime_time, (h i).1], (h i).2⟩

end Helpers

namespace Price

variable (p) (r : ℝ)

theorem reprice_val (A B : Ports C) {L} [Finite L] (F : Format (Book N) L) (s f) :
    (p.reprice r).val A B F s f =
      ↑r * p.val (A.divide r) (B.divide r)
        (F.map (Book.dilate r⁻¹)) (fun i => r⁻¹ * s i) f := rfl

theorem reprice_width (w) : (p.reprice r).width w = r * p.width (w.image (Book.dilate r⁻¹)) :=
  rfl

theorem reprice_cost (A B : Ports C) (f) :
    (p.reprice r).cost A B f = ↑r * p.cost (A.divide r) (B.divide r) f := by
  rw [cost, reprice_val, cost]
  congr 2
  · exact Subsingleton.elim ..
  · ext; exact mul_zero _

theorem reprice_scalar (f) : (p.reprice r).scalar f = ↑r * p.scalar f :=
  reprice_cost ..

theorem reprice_size {X Y : C} (c d) (f : Mor X Y) :
    (p.reprice r).size c d f = ↑r * p.size c d f := by
  rw [size, reprice_cost]
  change ↑r * p.cost (.leaf X (r⁻¹*0) c) (.leaf Y (r⁻¹*0) d) f = _
  rw [mul_zero]

variable {p r}

private theorem scale_sup {ι : Type} [Finite ι] (hr : 0 < r) (f : ι → WithBot ℝ) :
    ↑r * (⨆ i, f i) = ⨆ i, ↑r * f i := by
  simpa only [mul_zero, Tensor.soft_nonpos le_rfl] using (Tensor.soft_scale hr 0 f).symm

private theorem reprice_translate (h : p.Law good) (hr : 0 < r)
    {L} [Finite L] {F : Format (Book N) L} {s f} (hf : Allowed good A B F s f) (t : ℝ) :
    (p.reprice r).val (A.mapTime (· + t)) (B.mapTime (· + t))
       (F.map fun x => (x.1, x.2+t)) s f = (p.reprice r).val A B F s f := by
  rw [reprice_val, reprice_val, ← h.translate (hf.divide hr) (r⁻¹*t)]
  congr 1
  rw [Format.map_map, Format.map_map]
  congr 1
  · simp [Ports.divide, Ports.mapTime, Ports.retime, Ports.vectors_eq, mul_add]
  · simp [Ports.divide, Ports.mapTime, Ports.retime, Ports.vectors_eq, mul_add]
  · simp only [Book.dilate, Function.comp_def, mul_add]

private theorem scaled_add (hr : 0 < r) (x : WithBot ℝ) (c : ℝ) :
    ↑r * (x + ↑(r⁻¹*c)) = ↑r * x + ↑c := by
  rw [coe_mul_add, WithBot.coe_mul, mul_inv_price hr.ne']

private theorem scaled_le (hr : 0 < r) {x y : WithBot ℝ} (h : x ≤ y) :
    ↑r * x ≤ ↑r * y :=
  mul_le_mul_of_nonneg_left h (WithBot.coe_le_coe.mpr hr.le)

theorem Law.reprice (h : p.Law good) (hr : 0 < r) : (p.reprice r).Law good where
  good_unit := h.good_unit
  good_tensor := h.good_tensor
  unit := by rw [reprice_scalar, h.unit, mul_zero]
  zero ha hb hs := by
    rw [reprice_val, h.zero _ _ ((hs.mul _).map _), Tensor.coe_mul_bot hr.ne']
    exact ha
    exact hb
  neg hf := by rw [reprice_val, reprice_val, h.neg (hf.divide hr)]
  tensor hf hg := by
    rw [reprice_val, reprice_val, reprice_val, ← coe_mul_add, Format.map_prod,
      ← h.tensor (hf.divide hr) (hg.divide hr)]
    simp only [mul_add]
  seq hf hg := by
    rw [reprice_val, reprice_val, reprice_val, ← coe_mul_add, Format.map_prod]
    simp only [mul_add]
    exact scaled_le hr (h.seq (hf.divide hr) (hg.divide hr))
  rewire hf ha hb := by
    rw [reprice_val, reprice_val]
    exact congrArg _ (h.rewire (hf.divide hr) (ha.mapTime _) (hb.mapTime _))
  fuse_input {A X B} _ _ _ _ _ _ _ hf hX := by
    rw [reprice_val, reprice_val]
    exact congrArg _ (h.fuse_input (A := A.divide r) (B := B.divide r) (X := X.divide r)
      (hf.divide hr) (hX.divide r))
  fuse_output {A B X} _ _ _ _ _ _ _ hf hX := by
    rw [reprice_val, reprice_val]
    exact congrArg _ (h.fuse_output (A := A.divide r) (B := B.divide r) (X := X.divide r)
      (hf.divide hr) (hX.divide r))
  feedback {A B Z} _ _ _ _ _ _ hf hg hc := by
    rw [reprice_val, reprice_val]
    exact scaled_le hr (h.feedback (A := A.divide r) (B := B.divide r) (Z := Z.divide r)
      (hf.divide hr) (fun i => (hg i).divide hr) hc)
  erase := by
    intro A B L K _ _ F s f hf G t d he ht c hcost
    rw [reprice_val, reprice_val, ← scaled_add hr]
    refine scaled_le hr (h.erase (hf.divide hr) d (he.remap _) ((ht.mul _).map _) _ ?_)
    intro i hi k hk
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (hcost i hi k hk) (inv_nonneg.mpr hr.le)
  shift hf c := by
    rw [reprice_val, reprice_val]
    simp only [mul_add]
    rw [h.shift (hf.divide hr), scaled_add hr]
  single x s f := by
    rw [reprice_val, Format.map_single]
    change ↑r * p.val .one .one _ _ f = _
    rw [h.single, scale_sup hr]
    simp only [reprice_scalar, scaled_add hr]
  instant s f ha hb ha' hb' := by
    rw [reprice_val, Format.map_single]
    change ↑r * p.val _ _ (.single (0, _)) _ _ = _
    rw [h.instant _ _ _ _ (ha'.divide r) (hb'.divide r), scale_sup hr]
    · simp only [reprice_size, scaled_add hr]
    exact ha
    exact hb
  size_id hX c := by
    rw [reprice_size]
    exact (scaled_le hr (h.size_id hX c)).trans_eq (mul_zero _)
  width_nonneg _ := mul_nonneg hr.le (h.width_nonneg _)
  width_empty := by rw [reprice_width, Finset.image_empty, h.width_empty, mul_zero]
  width_singleton x := by rw [reprice_width, Finset.image_singleton, h.width_singleton, mul_zero]
  diag {L} _ _ w hw := by
    rw [reprice_val, Format.map_diag, reprice_width,
      show (fun i : L => r⁻¹ * (0 : L → ℝ) i) = 0 by ext; exact mul_zero _]
    change ↑r * p.val .one .one _ _ _ = _
    rw [h.diag, mul_assoc, WithBot.coe_mul r]
  direct := by
    intro A B ι L _ _ w hw F s f hF ha hb ha' hb' hf
    simp only [reprice_val, reprice_width, Format.map_direct]
    rw [Tensor.soft_scale hr]
    exact congrArg _ (h.direct (A := A.divide r) (B := B.divide r) _ (hw.image _)
      (fun i => (hF i).map _) ha hb
      (ha'.divide r) (hb'.divide r) (fun i => (hf i).divide hr))
  sum_le {A B} _ _ _ _ _ _ f w ha hb hs hf ha' hb' hF := by
    simp only [reprice_val, reprice_width, Tensor.soft_scale hr]
    exact scaled_le hr (h.sum_le (A := A.divide r) (B := B.divide r) f _ ha hb ((hs.mul _).map _) 
      (fun i j => (hf i j).divide hr)
      (ha'.divide r) (hb'.divide r) (hF.map _))
  translate hf t := reprice_translate h hr hf t

end Price

theorem Config.Runs.smul {S L} {f : L → Mor A.obj B.obj}
    {x : Config A.pos B.pos S L} (h : x.Runs A B f) (hr : 0 ≤ r) :
    (r • x).Runs A B f := by
  intro i
  have k := (h i).mapTime (r := (r * ·)) (fun _ _ h => mul_le_mul_of_nonneg_left h hr)
  change Directed.Runs (A.retime _) (B.retime _) _ at k
  rw [Ports.vectors_eq, Ports.vectors_eq] at k
  exact k

namespace Price

theorem reprice_placed (p : Price C (RayStar N)) (hr : 0 < r)
    (A B : Ports C) {S L} [Finite L] (F : Format S L) (a : S → Apt N)
    (f : L → Mor A.obj B.obj) (x : Config A.pos B.pos S L) :
    (p.reprice r).placed A B F a f x = ↑r * p.placed A B F a f (r⁻¹ • x) := by
  unfold placed Config.format
  rw [reprice_val, Format.map_map]
  change ↑r * p.val (A.retime _) (B.retime _) _ _ _ = _
  rw [Ports.vectors_eq, Ports.vectors_eq]
  simp_rw [Function.comp_def, Book.dilate_site (inv_nonneg.mpr hr.le)]
  rfl

private theorem width_apt_reprice (h : p.BookLaw good) (hr : 0 < r)
    (a : Apt N) (s : Finset Plane) :
    (p.reprice r).width (s.image a.site) = Tensor.meanWidth s := by
  have he : Book.dilate r⁻¹ ∘ a.site = a.site ∘ (r⁻¹ • ·) :=
    funext (Book.dilate_site (inv_nonneg.mpr hr.le) a)
  rw [reprice_width, Finset.image_image, he, ← Finset.image_image,
    h.width_apt, Tensor.meanWidth_image_smul _ (inv_nonneg.mpr hr.le),
    mul_inv_cancel_left₀ hr.ne']

theorem BookLaw.reprice [Nontrivial N] (h : p.BookLaw good) (hr : 0 < r) :
    (p.reprice r).BookLaw good where
  toLaw := h.toLaw.reprice hr
  width_apt := width_apt_reprice h hr
  width_pair x y := by
    obtain ⟨a, ⟨x,rfl⟩, ⟨y,rfl⟩⟩ := Book.exists_apt x y
    simpa [Tensor.meanWidth_pair] using width_apt_reprice h hr a {x,y}
  joint := by
    intro A B ha hb S L ι _ _ F a f w x z hw hn hz hs hx hz'
    have hr' := inv_nonneg.mpr hr.le
    have hm : r⁻¹ • z = ∑ᶠ i, w i • (r⁻¹ • x i) := by
      let := Fintype.ofFinite ι
      rw [hz, finsum_eq_sum_of_fintype, Finset.smul_sum]
      simp_rw [finsum_eq_sum_of_fintype, smul_comm (w _) r⁻¹]
    have hj := h.joint ha hb F a f w (fun i => r⁻¹ • x i) (r⁻¹ • z)
      hw hn hm (fun i => (hs i).mul _) (fun i => (hx i).smul hr') (hz'.smul hr')
    let := Fintype.ofFinite ι
    simp only [reprice_placed _ hr]
    refine (scaled_le hr hj).trans_eq ?_
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Tensor.coe_mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm ..)

end Price
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
