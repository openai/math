module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Vision
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Score
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Fountain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.SheetDivision

/-!
# Moving matrix recognition for both types of interior matrices

From scores (jet matrices) to Reel Fountain. As a corollary,
`Scan.recognize` for literal evaluation matrices and pole matrices
(more generally Tiles).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Reel BLine Panel

variable {p : ℕ} [Fact p.Prime]
variable {S : StudyOf p}
variable {U : Region p} {X Y : Block}

private lemma transpose_good {F : Fountain p X Y} (h : F.Good S U) :
    F.transpose.Good S U where
  toOn := h.toOn
  toClear := h.toClear
  nonneg := h.nonneg
  bound := h.bound.mono (fun _ hh x hx i j => hh x hx j i)
  blue x hx := (h.blue x hx).mono fun _ hh k i j => hh k j i
  thins := h.thins_t
  thins_t := h.thins
  realizable A sub app x δ d₀ d₁ y yb yd η he := by
    filter_upwards [h.realizable A sub app x δ d₀ d₁ y yb yd η he] with N hn L hl
    obtain ⟨t,ht,hr⟩ := hn L hl
    exact ⟨t,ht,fun k i j => hr.reg k j i,
      hr.over.mono fun _ hh v hv => ⟨(hh v hv).1,fun k i j => (hh v hv).2 k j i⟩⟩

namespace Scan

variable (V : Scan S)

open Classical in
def fountain (b : Pin p) (G : Set (Pt V.P)) (C : ℝ)
    (I : Pt V.P → Ink X Y (Cp p)) : Fountain p X Y where
  Space := Pt V.P
  sep := dist
  obs := V.focus
  valid := G
  blue := {x | x ∈ G ∧ Good x}
  germs := {V.z,V.u}
  radius := min ‖b.a‖ (1/2)
  entry := I
  cost := C

structure Concert (V : Scan S) (X Y : Block) where
  score (k : ℕ) : Score V.P (X.idx k) (Y.idx k)

namespace Concert

variable {V} (L : Concert V X Y)

def play (b : Pin p) (G : Set (Pt V.P)) (C : ℝ) : Fountain p X Y :=
  V.fountain b G C (fun x k => Matrix.of ((L.score k).mat b x))

structure OK (L : Concert V X Y) (b : Pin p) (G : Set (Pt V.P)) (C : ℝ) (U : Region p) : Prop where
  nonneg : 0 ≤ C
  sub : U ⊆ V.dom
  valid {x} : pt x ∈ U → V.focus x ∈ G
  guard : Guard b G
  fields : ∀ᶠ E in stages p, ∀ k, (L.score k).OK G E
  fee : ∀ᶠ k in atTop, (L.score k).fee b ≤ Real.exp (C*k)

variable {L} {b : Pin p} {G : Set (Pt V.P)} {C : ℝ}

lemma OK.realizable (h : L.OK b G C U) :
    (L.play b G C).Realizable S U := by
  classical
  intro B sub ha x δ d₀ d₁ y _ yd η he
  change Pt V.P at y
  change dist y (V.focus x) ≤ δ at yd
  change δ ≤ min ‖b.a‖ (1/2) at d₁
  filter_upwards [V.reproduce (sub.trans h.sub) (ha _ (by simp [play,fountain]))
    (ha _ (by simp [play,fountain])) x d₀ (d₁.trans (min_le_right ..)) y yd he] with N hN M hM
  obtain ⟨t,tr,tf,td,tc⟩ := hN M hM
  have tv w : t w ∈ G :=
    h.guard (h.valid (sub w.2)) ((td w).trans (d₁.trans (min_le_left ..)))
  refine ⟨t,⟨tv,td,tc,?_⟩,?_,?_⟩
  · obtain ⟨r,hr,hz⟩ := M.reg_uniform tr.1 η he
    obtain ⟨s,hs,hu⟩ := M.reg_uniform tr.2 η he
    refine ⟨_,lt_min hr hs,fun v w hw => ?_⟩
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (by simpa [Sheet.sep] using hw :
      (dist (M.z v) (M.z w) ≤ r ∧ dist (M.u v) (M.u w) ≤ r) ∧
        dist (M.z v) (M.z w) ≤ s ∧ dist (M.u v) (M.u w) ≤ s)
    exact max_le (hz v w h₁ h₂) ((mul_le_of_le_one_left dist_nonneg (by norm_num)).trans (hu v w h₃ h₄))
  · obtain ⟨_,hf,hE⟩ := (h.fields.and (b.fieldOK V.P)).exists
    exact fun k j i' => ((hf k).control h.guard hE j i').reg M.divides tr tv
  · filter_upwards [tf,h.fields,b.fieldOK V.P,stages_le] with E ht hf hE hl w hw
    exact ⟨⟨tv w,hl (ht w hw).1,hl (ht w hw).2⟩, fun k j i' =>
      ((hf k).control h.guard hE j i').over (tv w) (ht w hw)⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma OK.thin (h : L.OK b G C U) (t : Pin p) {c ε : ℝ} (hε : 0 < ε)
    (ht : ∀ᶠ k : ℕ in atTop, Real.exp (C*k) * ‖t.a‖ ^ ⌊ε*k⌋₊ ≤ Real.exp (c*k)) :
    (L.play b G C).Thin (‖b.a‖ * ‖t.a‖) c ε ∧
    (L.play b G C).transpose.Thin (‖b.a‖ * ‖t.a‖) c ε := by
  let d (k : ℕ) := ⌊ε*k⌋₊
  let Z := Block.length ⟨ε,hε⟩
  have f : ∀ᶠ k in atTop, (L.score k).fee b * ‖t.a‖ ^ d k ≤ Real.exp (c*k) := by
    filter_upwards [h.fee,ht] with _ hf ht
    exact (mul_le_mul_of_nonneg_right hf (pow_nonneg (norm_nonneg _) _)).trans ht
  obtain ⟨_,hf⟩ := h.fields.exists
  constructor
  · rintro x ⟨hx,hxg⟩
    refine ⟨Z,fun k => Matrix.of fun j (l : Fin (d k)) => (L.score k).head (d k) x j l,
      le_rfl,?_,?_⟩
    · filter_upwards [h.fields,stages_over hxg] with E hf' he k j l
      exact (hf' k).head_mem he ..
    filter_upwards [f] with k hk y hy hd
    refine ⟨Matrix.of (fun (l : Fin (d k)) i => (L.score k).headAmp b (d k) x y i l),
      fun j i => ?_⟩
    have err := ((hf k).error_head (t := t) h.guard hx hy.1 hd (d k) j i).trans hk
    rw [Matrix.sub_apply,Matrix.mul_apply,← dist_eq_norm]
    simp only [mul_comm ((L.score k).headAmp ..), ← Fin.sum_univ_eq_sum_range] at err
    exact err
  · rintro x ⟨hx,hxg⟩
    refine ⟨Z,fun k => Matrix.of fun i (l : Fin (d k)) => (L.score k).foot b x i l,
      le_rfl,?_,?_⟩
    · filter_upwards [h.fields,b.fieldOK V.P,stages_over hxg] with E hf' hE he k i l
      exact (hf' k).foot_mem h.guard hE hx he ..
    filter_upwards [f] with k hk y hy hd
    refine ⟨Matrix.of (fun (l : Fin (d k)) j => (L.score k).footAmp x y j l),
      fun i j => ?_⟩
    have err := ((hf k).error_foot (t := t) h.guard hx hy.1 hd (d k) j i).trans hk
    rw [Matrix.sub_apply,Matrix.mul_apply,← dist_eq_norm]
    rw [← Fin.sum_univ_eq_sum_range] at err
    exact err

lemma OK.good (h : L.OK b G C U) :
    (L.play b G C).Good S U where
  self x := dist_self (α := Pt V.P) x
  symm x y := dist_comm (α := Pt V.P) x y
  triangle x y z := by change Pt V.P at x y z; exact dist_triangle_max x y z
  subset := fun _ hx => hx.1
  pos := lt_min b.pos (by norm_num)
  dense {x} hx ε hε := by
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp (dense_good (x : Pt V.P)) _ (lt_min b.pos hε)
    erw [dist_comm,lt_min_iff] at hd
    exact ⟨y,⟨h.guard hx hd.1.le,hy⟩,hd.2.le⟩
  nonneg := h.nonneg
  bound := by
    obtain ⟨_,hf,hE⟩ := (h.fields.and (b.fieldOK V.P)).exists
    filter_upwards [h.fee] with k hk x hx j i
    exact (((hf k).control h.guard hE j i).bound hx).trans hk
  blue := by
    rintro x ⟨hx,hxg⟩
    filter_upwards [h.fields,b.fieldOK V.P,stages_over hxg] with E hf hE he k j i
    exact ((hf k).control h.guard hE j i).over hx he
  thins c ε he := by
    obtain ⟨t,ht⟩ := rate p C (-c) he
    simp only [neg_neg] at ht
    exact ⟨_,mul_pos b.pos t.pos,(h.thin t he ht).1⟩
  thins_t c ε he := by
    obtain ⟨t,ht⟩ := rate p C (-c) he
    simp only [neg_neg] at ht
    exact ⟨_,mul_pos b.pos t.pos,(h.thin t he ht).2⟩
  valid := h.valid
  continuous hx ε he :=
    (Metric.tendsto_nhds.mp (V.continuousAt_focus (h.sub hx)) ε he).mono fun _ hh => hh.le
  germs := by
    classical
    simp only [play,fountain,Finset.mem_insert,Finset.mem_singleton]
    rintro f (rfl|rfl)
    · exact V.reg_z.mono h.sub
    · exact V.reg_u.mono h.sub
  realizable := h.realizable

lemma OK.good_t (h : L.OK b G C U) :
    (L.play b G C).transpose.Good S U :=
  transpose_good h.good

end Concert

variable {Λ : Type}

/-- Fountain for an explicit family of Tile matrices. -/
def tiles (l : Λ → Letter V.P) (b : Pin p)
    (T : ∀ k, Tile p Λ (X.idx k) (Y.idx k)) (C : ℝ) :
    Fountain p X Y :=
  V.fountain b {x | ∀ i, x ∈ (l i).region} C
    (fun x k => Matrix.of ((T k).matrix l b x))

/-- **Interior matrix recognition.**
Take a family of Tiles (evaluation, transpose pole, even mixtures thereof).
All points under consideration must observe in the letter regions:
outer/inner Laurent bounds or a fixed margin from pole readings.
Use a sufficiently small Pin (`pin_for_letters`).
Under linear order bounds and exponential weight bounds (weights jointly
in one finite field), get Reel fountains with good behavior for matrix
and transpose.

The derived matrices at observed points are literally the tile matrices
(`entry (obs x)`), with pullback from Cp available at all spots in the
region as these are blue. Thus apply the Bookcase machinery. -/
theorem recognize [Finite Λ] (l : Λ → Letter V.P)
    (b : Pin p) (hb : ∀ i, ‖b.a‖ < (l i).radius)
    (X Y : Block) (T : ∀ k, Tile p Λ (X.idx k) (Y.idx k))
    (D : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (sizes : ∀ k, (T k).Bound (D*(k+1)) (B^(k+1)))
    (fixed : ∀ᶠ E in stages p, ∀ k, (T k).Fixed E) :
    ∃ C, ∀ U : Region p, U ⊆ V.dom →
        (∀ x, pt x ∈ U → ∀ i, V.focus x ∈ (l i).region) →
        (V.tiles l b T C).Good S U ∧ (V.tiles l b T C).transpose.Good S U := by
  obtain ⟨C,hC⟩ := Tile.cost b D hB
  refine ⟨max 0 C,fun U sub valid => ?_⟩
  let L : Concert V X Y := ⟨fun k => (T k).score l b (D*(k+1)) (B^(k+1))⟩
  have h : L.OK b {x | ∀ i, x ∈ (l i).region} (max 0 C) U := by
    refine ⟨le_max_left ..,sub,fun hx => valid _ hx,
      fun _ hx _ hy i => (l i).guard (hb i) (hx i) hy,?_,?_⟩
    · filter_upwards [eventually_all.mpr (fun i => (l i).control (hb i)),fixed] with E hc hf k
      exact (T k).ok (sizes k) (hf k) fun i _ _ => (hc i ..).mono (fun _ hx => hx i) le_rfl
    · filter_upwards [hC] with k hk
      exact (hk l (T k) (sizes k)).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
  exact ⟨h.good,h.good_t⟩

end Scan

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
