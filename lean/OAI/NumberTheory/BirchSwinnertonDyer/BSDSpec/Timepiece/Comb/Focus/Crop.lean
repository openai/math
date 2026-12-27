module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.MotionAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.BoxRank

/-!
# Freezing extra axes at spectators: geometry and cutting to a block
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus

open _root_.CategoryTheory CategoryTheory BSD.SharedCat
open scoped Classical

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

open BSD.P3.Radial MeasureTheory

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}
variable {I : Type} [Fintype I] {J : Type} [Fintype J] (e : I ↪ J)

/-- Relative cell volume reads the relative volume on the active axes,
since the spectator cell just contributes its volume. -/
lemma relative (c : J → ℝ) (hc : ∀ j, 0 < c j) (s : Zone I) (m : Cell I) (l : ℝ) :
    l / (∏ j, c j) * vol (s.pull (restrict e) ⊓ cell c (plug e 0 m)) =
    l / (∏ i, c (e i)) * vol (s ⊓ cell (c ∘ e) m) := by
  let K := {j // j ∉ Set.range e}
  let g : I ⊕ K ≃ J :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl K)).trans
      (Equiv.sumCompl (· ∈ Set.range e))
  have side : (∏ j, c j) = (∏ i, c (e i)) * ∏ k : K, c k := by
    rw [← g.prod_comp, Fintype.prod_sum_type]
    rfl
  let split : (J → ℝ) ≃ᵐ (I → ℝ) × (K → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) g).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))
  have hs : MeasurePreserving split :=
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) g).symm.trans
      (volume_measurePreserving_sumPiEquivProdPi _)
  let box : Set (K → ℝ) := Set.univ.pi fun k => Set.Ico 0 (c k)
  have vb : volume.real box = ∏ k : K, c k := by
    rw [Measure.real, Real.volume_pi_Ico, ENNReal.toReal_prod]
    simp only [sub_zero, ENNReal.toReal_ofReal (hc _).le]
  have split_set :
      ((s.pull (restrict e) ⊓ cell c (plug e 0 m) : Zone J)).carrier =
      split ⁻¹' ((s ⊓ cell (c ∘ e) m : Zone I).carrier ×ˢ box) := by
    ext x
    change ((x ∘ e ∈ s ∧ x ∈ cell c _) ↔
      ((x ∘ e ∈ s ∧ x ∘ e ∈ cell (c ∘ e) m) ∧ (fun k : K => x k) ∈ box))
    simp only [and_assoc, mem_cell, Function.comp_apply, box, Set.mem_univ_pi]
    apply and_congr_right'
    constructor
    · intro h
      constructor
      · intro i
        simpa only [plug_apply] using h (e i)
      · intro k
        simpa [off_plug _ _ _ _ k.prop] using h k
    · rintro ⟨hi, hk⟩ j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        simpa only [plug_apply] using hi i
      · simpa [off_plug _ _ _ _ hj] using hk ⟨j,hj⟩
  have nz : (∏ k : K, c k) ≠ 0 := (Finset.prod_pos fun (k : K) _ => hc k).ne'
  unfold vol
  rw [side, split_set, Measure.real, hs.measure_preimage_emb split.measurableEmbedding,
    ← Measure.real, Measure.volume_eq_prod, measureReal_prod_prod, vb, ← div_div]
  rw [mul_comm _ (∏ k : K, c k), ← mul_assoc, div_mul_cancel₀ _ nz]

variable (Z : Geometry J X)

def ice : LM J (End X) →+ LM I (End X) := LM.blockAdd e 0 0

omit [Length C] [Fintype I] [Fintype J] in
lemma entry_ice (M : LM J (End X)) (i j) :
    (ice e M).entry i j = M.entry (plug e 0 i) (plug e 0 j) := rfl

omit [Length C] [Fintype I] [Fintype J] in
lemma ice_one : ice e (1 : LM J (End X)) = 1 := LM.block_one_same ..

lemma ice_cell (m : Cell I) :
    ice e (Z.cut ((cell (Z.c ∘ e) m).pull (restrict e))) = LM.delta m := by
  let d := Z.c ∘ e
  let s := (cell d m).pull (restrict e)
  have known (i : Cell I) (x) (hx : x ∈ cell Z.c (plug e 0 i)) :
      x ∈ s ↔ i = m := by
    have hx' : x ∘ e ∈ cell d i := by
      rw [mem_cell]
      intro j
      simpa only [plug_apply] using! (mem_cell.mp hx) (e j)
    have hd : ∀ k, 0 < d k := fun _ => Z.pos _
    rw [mem_cell_iff_address hd] at hx'
    change x ∘ e ∈ cell d m ↔ _
    rw [mem_cell_iff_address hd, hx']
  apply LM.Diagonal.ext _ (LM.diagonal_delta _)
  · intro i
    rw [LM.entry_delta_same]
    change Z.proj (plug e 0 i) s = _
    rw [← Z.proj_local]
    split
    · rename_i h
      rw [inf_of_le_right (fun x hx => (known i x hx).2 h)]
      simp
    · rename_i h
      have : s ⊓ cell Z.c (plug e 0 i) ≤ ⊥ := fun x hx => h ((known i x hx.2).1 hx.1)
      rw [le_bot_iff.mp this, Z.proj_bot]
  · intro i j hij
    exact Z.cut_diagonal s _ _ ((plug_injective _ _).ne hij)

omit [Fintype I] in
lemma ice_mul {M : LM J (End X)}
    (h : ∀ j ∉ Set.range e, Z.Level M (ax j)) (N : LM J (End X)) :
    ice e (M * N) = ice e M * ice e N :=
  LM.block_mul_left (Geometry.shape_off h) ..

/-- Ring evaluation: from operators respecting spectator coordinates,
pass to the zero-cell spectator block. Use as a stamp with constant sequence. -/
def freeze : Stamp (LM J (End X)) (LM I (End X)) where
  Says x y := (∀ j ∉ Set.range e, Z.Level (x 0) (ax j)) ∧ ice e (x 0) = y
  unique h k := h.2.symm.trans k.2
  zero := ⟨fun _ _ _ => .zero_left _, map_zero _⟩
  one := ⟨fun _ _ _ => .one_left _, ice_one e⟩
  add' := by
    rintro _ _ _ _ ⟨h, rfl⟩ ⟨k, rfl⟩
    exact ⟨fun _ hj t => (h _ hj t).add_left (k _ hj t), map_add _ _ _⟩
  mul' := by
    rintro _ _ _ _ ⟨h, rfl⟩ ⟨k, rfl⟩
    exact ⟨fun _ hj t => (h _ hj t).mul_left (k _ hj t), ice_mul e Z h _⟩
  neg' := by
    rintro _ _ ⟨h, rfl⟩
    exact ⟨fun _ hj t => (h _ hj t).neg_left, map_neg _ _⟩

/-- Restricted geometry at zero-cell spectators. -/
def slice : Geometry I X where
  c := Z.c ∘ e
  pos _ := Z.pos _
  cut s := ice e (Z.cut (s.pull (restrict e)))
  cut_top := by change ice e (Z.cut ⊤) = _; rw [Z.cut_top, ice_one]
  cut_compl s := by
    change ice e (Z.cut ((s.pull _)ᶜ)) = _
    rw [Z.cut_compl, map_sub, ice_one]
  cut_inf s t := by
    change ice e (Z.cut (s.pull (restrict e) ⊓ t.pull (restrict e))) = _
    rw [Z.cut_inf, ice_mul e Z (fun _ _ => Z.level_cut _ _)]
  cut_cell := ice_cell e Z
  mass s m := by rw [entry_ice, Z.mass, relative e _ Z.pos]; rfl

lemma freeze_cut (s : Zone I) :
    (freeze e Z).Says (fun _ => Z.cut (s.pull (restrict e))) ((slice e Z).cut s) :=
  ⟨fun _ _ => Z.level_cut _ _, rfl⟩

/-! ## Cropping a net -/

omit [Fintype I] [Fintype J] in
lemma away_of (a : Edge I) {j} (hj : j ∉ Set.range e) :
    (a.map e).Away j :=
  ⟨fun he => hj ⟨_, he.symm⟩, fun he => hj ⟨_, he.symm⟩⟩

variable (N : Net J X)

lemma pattern :
    Pattern (freeze e N.toGeometry) e (fun _ => N) (slice e N.toGeometry)
      (fun a r t => ice e (N.wr (a.map e) r t)) where
  cut := freeze_cut e _
  wr a r t := ⟨fun _ hj => N.spec (away_of e a hj) r t, rfl⟩

def crop : Net I X := (pattern e N).net

lemma traces : Traces (freeze e N.toGeometry) e (fun _ => N) (crop e N) :=
  (pattern e N).traces

lemma crop_c : (crop e N).c = N.c ∘ e := rfl

lemma crop_eval (t : Term I) :
    (crop e N).eval t = ice e (N.eval (Term.onAxes e t)) :=
  ((traces e N).eval t).2.symm

lemma crop_graded (h : N.Graded) : (crop e N).Graded := by
  intro a r t
  apply (traces e N).level ((traces e N).wr a r t)
  intro _
  apply (h (a.map e) r t).of_diff
  apply Geometry.level_diff
  intro j hj
  refine N.spec (away_of e a ?_) r t
  rintro ⟨i, rfl⟩
  simp at hj

section
variable {r s : ℝ} (tr : Translation N r s)

omit [Fintype I] in
lemma iceU (a : Edge I) :
    (freeze e N.toGeometry).Says (fun _ => tr.U (a.map e)) (ice e (tr.U (a.map e))) :=
  ⟨fun _ hj => tr.level _ _ (away_of e a hj), rfl⟩

def cropTr : Translation (crop e N) r s :=
  let h := traces e N
  let k := iceU e N tr
  let φ := freeze e N.toGeometry
  { U a := ice e (tr.U (a.map e))
    slides_i a := h.slides (k a) _ _ (fun _ => tr.slides_i _)
    slides_j a := h.slides (k a) _ _ (fun _ => tr.slides_j _)
    level a i hi := h.level (k a) _ (fun _ => tr.level _ _ ((a.away_map e i).2 hi))
    fixed a := ((h.wr ..).mul (k a)).eq (h.wr ..) (fun _ => tr.fixed _)
    flip a := ((k a).mul (k _)).eq φ.one (fun _ => tr.flip _)
    chain path := ((k _).mul (k _)).eq (k _) (fun _ => tr.chain (path.map e))
    commute a b := (k a).commute (k b) (fun _ => tr.commute ..)
    preserves a := h.preserves (k a) (fun _ => tr.preserves _) }

lemma cropTr_thin (a : Edge I) (h : tr.Thin (a.map e)) :
    (cropTr e N tr).Thin a := by
  intro m
  let φ := freeze e N.toGeometry
  exact (((traces e N).wr a _ _).mul (((iceU e N tr a).sub φ.one).pow m)).eq φ.zero
    (fun _ => h m)

end

/-! ## Scores -/

/-- The relationship we want between a net restricted to some axes and
a larger net. -/
def Observes (P : Net I X) (N : Net J X) : Prop :=
  ∀ t : Term I, P.eval t = ice e (N.eval (Term.onAxes e t))

def plunged : Cell I ↪ Cell J := ⟨plug e 0, plug_injective e 0⟩

/-- Lift a test from some axes. -/
def expand : Aim I → Aim J
  | .low t s => .low (Term.onAxes e t) (s.map (plunged e))
  | .high t m => .high (Term.onAxes e t) (plunged e m)

variable {e N} {P : Net I X}

lemma Observes.entry (h : Observes e P N) (t : Term I) (i j) :
    (P.eval t).entry i j =
    (N.eval (Term.onAxes e t)).entry (plunged e i) (plunged e j) := by
  rw [h t, entry_ice]
  rfl

lemma Observes.score (h : Observes e P N) (a : Aim I) :
    a.score P = (expand e a).score N := by
  cases a with
  | high t m =>
    simp only [expand, Aim.score, h.entry]
  | low t s =>
    let u := s.map (plunged e)
    have bij : Function.Bijective
        (fun i : s => (⟨plunged e i, Finset.mem_map.mpr ⟨_, i.prop, rfl⟩⟩ : u)) := by
      refine ⟨fun i j E => Subtype.ext ((plunged e).injective (congrArg Subtype.val E)), ?_⟩
      rintro ⟨x, hx⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨⟨i,hi⟩,rfl⟩
    simp only [expand, Aim.score]
    let g := Equiv.ofBijective _ bij
    have reindex : (P.eval t).boxRank s s = (N.eval (Term.onAxes e t)).boxRank u u :=
      matrixRank_congr _ _ g g (fun i j => h.entry t i j)
    rw [reindex]

lemma observes_crop (e : I ↪ J) (N : Net J X) : Observes e (crop e N) N :=
  crop_eval e N

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus
