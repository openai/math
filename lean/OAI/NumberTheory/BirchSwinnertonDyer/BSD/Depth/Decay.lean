module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete

/-!
# Depth-decaying matrices

Scaled operators between depth towers with log radii `p`, `q`.
`DecayWt S u F p q c r w` asks that after scaling to unweighted towers,
the entries decay with weight `w - c*(√|dx|+√|dy|)`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

namespace BSD.Depth

universe w w' v u₀

/-- A decay constant: positive, with inverse moderate. -/
structure DecayRate {I : Type*} (u c : I → ℝ) : Prop where
  pos : ∀ i, 0 < c i
  inv : Moderate u (fun i => (c i)⁻¹)

variable {C : Type u₀} [Category.{v} C] {R : Type}

structure DecayWt (S : WSys.{w} C R) {I : Type w} {X Y : I → DSeq C}
    (u : I → ℝ) (F : ∀ i, Mat (X i) (Y i))
    (p : ∀ i, (X i).ι → ℝ) (q : ∀ i, (Y i).ι → ℝ)
    (c : I → ℝ) (r : I → R) (w : I → ℝ) : Prop where
  source : Format u (fun i => (X i).toShape)
  target : Format u (fun i => (Y i).toShape)
  rate : DecayRate u c
  entries : S.Good (Entry.param u) (fun e : MEntry X Y => r e.i)
    (fun e => w e.i - c e.i * (√|(e.dx:ℝ)| + √|(e.dy:ℝ)|) - p e.i e.x + q e.i e.y)
    (fun e => F e.i e.y e.x)

/-- Decay for a single matrix. -/
def Decays (S : WSys.{w} C R) {X Y : DSeq C} (F : Mat X Y)
    (p : X.ι → ℝ) (q : Y.ι → ℝ) : Prop :=
  ∃ c r, DecayWt S (fun _ : PUnit => 0) (fun _ => F) (fun _ => p) (fun _ => q)
    (fun _ => c) (fun _ => r) (fun _ => 0)

section

variable [Preadditive C] [CostCat C] {I : Type*}

abbrev PDecay {X Y : I → DSeq C} (u : I → ℝ) (F : ∀ i, Mat (X i) (Y i))
    (p : ∀ i, (X i).ι → ℝ) (q : ∀ i, (Y i).ι → ℝ) (c w : I → ℝ) :=
  DecayWt (weightSys C) u F p q c (fun _ => ()) w

abbrev EDecay {X Y : I → DSeq (Formal C)} (u : I → ℝ) (F : ∀ i, Mat (X i) (Y i))
    (p : ∀ i, (X i).ι → ℝ) (q : ∀ i, (Y i).ι → ℝ) (c w : I → ℝ) :=
  DecayWt (entireSys C) u F p q c (fun _ => ()) w

abbrev PDecays {X Y : DSeq C} (F : Mat X Y) (p : X.ι → ℝ) (q : Y.ι → ℝ) :=
  Decays (weightSys.{0} C) F p q

abbrev EDecays {X Y : DSeq (Formal C)} (F : Mat X Y) (p : X.ι → ℝ) (q : Y.ι → ℝ) :=
  Decays (entireSys.{0} C) F p q

end

namespace DecayRate

variable {I : Type*} {u v c d : I → ℝ}

lemma const (u : I → ℝ) {a : ℝ} (ha : 0 < a) :
    DecayRate u (fun _ => a) :=
  ⟨fun _ => ha, .const ..⟩

lemma reindex (h : DecayRate u c) {J : Type*} (e : J → I) :
    DecayRate (fun j => u (e j)) (fun j => c (e j)) :=
  ⟨fun _ => h.pos _, h.inv.comp e⟩

lemma mono (h : DecayRate u c) (hu : Poly v u) :
    DecayRate v c :=
  ⟨h.pos, h.inv.mono hu⟩

lemma of_le (h : DecayRate u c) (hd : ∀ i, c i ≤ d i) :
    DecayRate u d := by
  have hp i := (h.pos i).trans_le (hd i)
  refine ⟨hp, h.inv.of_le fun i => ?_⟩
  simpa [abs_inv, abs_of_pos (h.pos i), abs_of_pos (hp i)]
    using inv_anti₀ (h.pos i) (hd i)

lemma min (h : DecayRate u c) (k : DecayRate u d) :
    DecayRate u (fun i => min (c i) (d i)) := by
  refine ⟨fun i => lt_min (h.pos i) (k.pos i), (h.inv.max k.inv).congr fun i => ?_⟩
  rcases le_total (c i) (d i) with e | e
  · rw [min_eq_left e, max_eq_left (inv_anti₀ (h.pos i) e)]
  · rw [min_eq_right e, max_eq_right (inv_anti₀ (k.pos i) e)]

lemma mul (h : DecayRate u c) (k : DecayRate u d) :
    DecayRate u (fun i => c i * d i) :=
  ⟨fun i => mul_pos (h.pos i) (k.pos i), (h.inv.mul k.inv).congr fun _ => by rw [mul_inv]⟩

lemma div (h : DecayRate u c) (kd : Moderate u d) (hd : ∀ i, 0 < d i) :
    DecayRate u (fun i => c i / d i) :=
  ⟨fun i => div_pos (h.pos i) (hd i), (kd.mul h.inv).congr fun _ => by
    rw [inv_div, div_eq_mul_inv]⟩

end DecayRate

variable {S : WSys.{w} C R} {I : Type w} {u v : I → ℝ} {r r' : I → R}
    {w w' c d : I → ℝ}
    {X Y : I → DSeq C} {F G : ∀ i, Mat (X i) (Y i)}
    {p p' : ∀ i, (X i).ι → ℝ} {q q' : ∀ i, (Y i).ι → ℝ}

namespace DecayWt

lemma congr (h : DecayWt S u F p q c r w) (he : ∀ i, F i = G i) :
    DecayWt S u G p q c r w :=
  funext he ▸ h

lemma rebase (h : DecayWt S u F p q c r w)
    (T : WSys.{w'} C R) [S.Reindexes T] {J : Type w'} (e : J → I) :
    DecayWt T (fun j => u (e j)) (fun j => F (e j)) (fun j => p (e j))
      (fun j => q (e j)) (fun j => c (e j)) (fun j => r (e j)) (fun j => w (e j)) :=
  ⟨h.source.comp e, h.target.comp e, h.rate.reindex e,
    h.entries.rebase T (Entry.map e)⟩

end DecayWt

section

variable [AddCommMonoid R] [SemilatticeSup R] [Preadditive C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [S.Law]

namespace DecayWt

lemma reindex (h : DecayWt S u F p q c r w) {J : Type w} (e : J → I) :
    DecayWt S (fun j => u (e j)) (fun j => F (e j)) (fun j => p (e j))
      (fun j => q (e j)) (fun j => c (e j)) (fun j => r (e j)) (fun j => w (e j)) :=
  letI := WSys.Reindexes.refl S
  h.rebase S e

lemma mono (h : DecayWt S u F p q c r w) (hu : Poly v u) :
    DecayWt S v F p q c r w :=
  ⟨h.source.mono hu, h.target.mono hu, h.rate.mono hu, h.entries.mono (Entry.poly_param hu)⟩

lemma relax (h : DecayWt S u F p q c r w) (hr : ∀ i, r i ≤ r' i) :
    DecayWt S u F p q c r' w :=
  ⟨h.source, h.target, h.rate, h.entries.relax (fun _ => hr _)⟩

lemma of_le_add (h : DecayWt S u F p q c r w) {z} (hz : Poly u z)
    (hw : ∀ i, w i ≤ w' i + z i) :
    DecayWt S u F p q c r w' :=
  ⟨h.source, h.target, h.rate, h.entries.of_le_add ((hz.comp Entry.i).mono (Entry.poly u))
    (fun e => by linarith only [hw e.i])⟩

lemma of_le (h : DecayWt S u F p q c r w) (hw : ∀ i, w i ≤ w' i) :
    DecayWt S u F p q c r w' :=
  h.of_le_add (.const _ 0) (by simpa using hw)

lemma weaken (h : DecayWt S u F p q c r w) (hd : DecayRate u d) (hc : ∀ i, d i ≤ c i) :
    DecayWt S u F p q d r w :=
  ⟨h.source, h.target, hd, h.entries.of_le fun _ =>
    add_le_add (sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (hc _)
      (by positivity))) le_rfl) le_rfl⟩

lemma adjust (h : DecayWt S u F p q c r w)
    (hp : ∀ i x, p' i x ≤ p i x) (hq : ∀ i y, q i y ≤ q' i y) :
    DecayWt S u F p' q' c r w :=
  ⟨h.source, h.target, h.rate, h.entries.of_le fun _ =>
    add_le_add (sub_le_sub le_rfl (hp ..)) (hq ..)⟩

lemma zero (hX : Format u (fun i => (X i).toShape))
    (hY : Format u (fun i => (Y i).toShape)) (hc : DecayRate u c) :
    DecayWt S u (fun i => (0 : Mat (X i) (Y i))) p q c r w :=
  ⟨hX, hY, hc, WSys.Good.zero⟩

lemma add (h : DecayWt S u F p q c r w) (k : DecayWt S u G p q c r w) :
    DecayWt S u (fun i => F i + G i) p q c r w :=
  ⟨h.source, h.target, h.rate, h.entries.add k.entries⟩

lemma add_sup (h : DecayWt S u F p q c r w) (k : DecayWt S u G p q d r' w) :
    DecayWt S u (fun i => F i + G i) p q (fun i => min (c i) (d i))
      (fun i => r i ⊔ r' i) w :=
  let hd := h.rate.min k.rate
  ((h.weaken hd (fun _ => min_le_left ..)).relax (fun _ => le_sup_left)).add
    ((k.weaken hd (fun _ => min_le_right ..)).relax (fun _ => le_sup_right))

lemma neg (h : DecayWt S u F p q c r w) :
    DecayWt S u (fun i => -F i) p q c r w :=
  ⟨h.source, h.target, h.rate, h.entries.neg⟩

lemma sub (h : DecayWt S u F p q c r w) (k : DecayWt S u G p q c r w) :
    DecayWt S u (fun i => F i - G i) p q c r w :=
  ⟨h.source, h.target, h.rate, h.entries.sub k.entries⟩

lemma mask (h : DecayWt S u F p q c r w) (hg : ∀ i y x, G i y x = F i y x ∨ G i y x = 0) :
    DecayWt S u G p q c r w := by
  refine ⟨h.source, h.target, h.rate, ?_⟩
  apply WSys.Good.glue (fun e => G e.i e.y e.x = F e.i e.y e.x)
  · exact (h.entries.reindex Subtype.val).congr (fun i => i.property.symm)
  · exact WSys.Good.zero.congr (fun i => ((hg ..).resolve_left i.property).symm)

section

variable {𝕜 : Type*} [NormedField 𝕜] [Linear 𝕜 C] [WSys.LawLinear 𝕜 S] {a : I → 𝕜}

lemma smul (h : DecayWt S u F p q c r w) {e : I → ℝ} (ha : ∀ i, ‖a i‖ ≤ Real.exp (e i)) :
    DecayWt S u (fun i => a i • F i) p q c r (fun i => e i + w i) :=
  ⟨h.source, h.target, h.rate,
    (h.entries.smul (fun x => a x.i) (fun x => ha x.i)).of_le fun _ => by linarith only⟩

lemma smul_moderate (h : DecayWt S u F p q c r w) (ha : Moderate u fun i => ‖a i‖) :
    DecayWt S u (fun i => a i • F i) p q c r w := by
  refine (h.smul ?_).of_le_add ha.ell (fun _ => (add_comm ..).le)
  intro i
  rw [exp_ell, abs_norm]
  exact le_add_of_nonneg_left zero_le_one

lemma smul_const (h : DecayWt S u F p q c r w) (a : 𝕜) :
    DecayWt S u (fun i => a • F i) p q c r w :=
  h.smul_moderate (.const ..)

end

lemma decays (h : DecayWt S u F p q c r w) (i : I) :
    Decays S (F i) (p i) (q i) :=
  ⟨c i, r i, ((h.reindex (fun _ => i)).mono (.const ..)).of_le_add (.const _ (w i))
    (by simp)⟩

end DecayWt

namespace Decays

variable {X Y : DSeq C} {F G : Mat X Y}
    {p p' : X.ι → ℝ} {q q' : Y.ι → ℝ}

lemma zero : Decays S (0 : Mat X Y) p q :=
  ⟨1, 0, .zero (.const ..) (.const ..) (.const _ zero_lt_one)⟩

lemma add (h : Decays S F p q) (k : Decays S G p q) :
    Decays S (F + G) p q := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact ⟨_, _, h.add_sup k⟩

lemma neg (h : Decays S F p q) :
    Decays S (-F) p q := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_, _, h.neg⟩

lemma sub (h : Decays S F p q) (k : Decays S G p q) :
    Decays S (F - G) p q :=
  sub_eq_add_neg F G ▸ h.add k.neg

lemma adjust (h : Decays S F p q) (hp : ∀ x, p' x ≤ p x) (hq : ∀ y, q y ≤ q' y) :
    Decays S F p' q' := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_, _, h.adjust (fun _ => hp) (fun _ => hq)⟩

lemma smul {𝕜 : Type*} [NormedField 𝕜] [Linear 𝕜 C] [WSys.LawLinear 𝕜 S]
    (h : Decays S F p q) (a : 𝕜) : Decays S (a • F) p q := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_, _, h.smul_const a⟩

end Decays

end

lemma Decays.transfer {X Y : DSeq C} {F : Mat X Y} {p : X.ι → ℝ} {q : Y.ι → ℝ}
    (h : Decays S F p q) (T : WSys.{w'} C R) [S.Reindexes T] : Decays T F p q := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_, _, h.rebase T (fun _ => .unit)⟩

namespace DecayWt

variable [Preadditive C] [CostCat C] {J : Type*}

lemma preindex (h : PDecay u F p q c w) (e : J → I) :
    PDecay (fun j => u (e j)) (fun j => F (e j)) (fun j => p (e j))
      (fun j => q (e j)) (fun j => c (e j)) (fun j => w (e j)) :=
  h.rebase (weightSys C) e

lemma pdecays (h : PDecay u F p q c w) (i : I) :
    PDecays (F i) (p i) (q i) :=
  (h.decays i).transfer (weightSys C)

variable {X Y : I → DSeq (Formal C)} {F : ∀ i, Mat (X i) (Y i)}
    {p : ∀ i, (X i).ι → ℝ} {q : ∀ i, (Y i).ι → ℝ}

lemma ereindex (h : EDecay u F p q c w) (e : J → I) :
    EDecay (fun j => u (e j)) (fun j => F (e j)) (fun j => p (e j))
      (fun j => q (e j)) (fun j => c (e j)) (fun j => w (e j)) :=
  h.rebase (entireSys C) e

lemma edecays (h : EDecay u F p q c w) (i : I) :
    EDecays (F i) (p i) (q i) :=
  (h.decays i).transfer (entireSys C)

end DecayWt

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
