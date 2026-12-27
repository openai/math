module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PageDiagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Negligible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Downscale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Laws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.WeightCost


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P5.Lie Bead Y P2 Log Filter
open scoped ENNReal

/-- Durations affordable for sublinear log-radius (in g). -/
def Brief (D : ℕ → ℕ) :=
  ∀ f : ℕ → ℝ, Poly pc f → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, (D n + 1 : ℝ) * f n ≤ ε * g n

lemma Brief.of_le {D : ℕ → ℕ} {c : ℝ}
    (h : ∀ n, (D n : ℝ) ≤ c * (g n / (d n : ℝ))) :
    Brief D := by
  intro f hf ε hε
  have t := poly_le_mul_d (n := id)
    (poly_pc.trans ((Poly.const _ (c + 1)).mul hf.abs)) hε
  rw [comap_id] at t
  filter_upwards [t] with n hn
  have one : 1 ≤ g n / (d n : ℝ) := by
    rw [one_le_div (by exact_mod_cast d_pos n)]
    exact_mod_cast d_le_g n
  calc
    _ ≤ (D n + 1 : ℝ) * |f n| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ (c + 1) * (g n / (d n : ℝ)) * |f n| :=
      mul_le_mul_of_nonneg_right (by linarith [h n]) (abs_nonneg _)
    _ = (c + 1) * |f n| * (g n / (d n : ℝ)) := by ring
    _ ≤ ε * (d n : ℝ) * (g n / (d n : ℝ)) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast (d_pos n).ne')]

lemma Brief.eventually_le {D} (h : Brief D) : ∀ᶠ n in atTop, D n ≤ g n := by
  filter_upwards [h _ (.const _ 1) _ zero_lt_one] with n hn
  exact_mod_cast (show (D n : ℝ) ≤ g n by linarith)

section Cost
variable {R : Realization} {A B C : ℕ → Raw R.A}

def Thin (D : ℕ → ℕ) (x : ∀ n, A n ⟶ B n) :=
  ∃ f : ℕ → ℝ, Poly pc f ∧
    (R.lie dyad).Achieves id (fun n => am (x n)) (fun n => (D n + 1 : ℝ) * f n)

variable {D : ℕ → ℕ} {x : ∀ n, A n ⟶ B n} {y : ∀ n, B n ⟶ C n}

lemma Thin.of_tame (hx : (R.lie dyad).Tame pc (fun n => am (x n))) :
    Thin D x := by
  have := R.lie_laws dyad
  obtain ⟨r,hr,w⟩ := hx.negligible id (.refl _) (.refl _)
  refine ⟨_,hr.abs,w _ (Eventually.of_forall fun n => ?_)⟩
  rw [zero_add, add_mul, one_mul]
  exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))

lemma Thin.comp (hx : Thin D x) (hy : Thin D y) :
    Thin D (fun n => x n ≫ y n) := by
  have := R.lie_laws dyad
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  refine ⟨_,hv.add hu,?_⟩
  simp_rw [am_comp]
  exact hy.mul hx (Eventually.of_forall fun n => (mul_add ..).symm.le)

lemma Thin.cheap (hx : Thin D x) (h : Poly pc (fun n => (D n : ℝ))) :
    (R.lie dyad).Cheap id (fun n => am (x n)) := by
  have := R.lie_laws dyad
  obtain ⟨f,hf,hx⟩ := hx
  exact hx.cheap_poly ((h.add (.const _ 1)).mul hf)

lemma Thin.subG (hx : Thin D x) (h : Brief D) :
    SubG (R.lie dyad) (fun n => am (x n)) := by
  intro ε hε
  have := R.lie_laws dyad
  obtain ⟨f,hf,hx⟩ := hx
  exact hx.mono (comap_id ▸ h _ hf _ hε)

end Cost

/-!
## One finite inversion with cell bounds
-/

section Iterate

variable {R : Realization} {A B : Raw R.A}

abbrev price (x : A ⟶ B) (l : ℝ) := (R.lie dyad).cost (am x) l

open Real Ops

private lemma exp_step {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    exp (l + k * (l + 1)) + exp l ≤ exp (((k + 1 : ℕ) : ℝ) * (l + 1)) := by
  rw [show (((k + 1 : ℕ) : ℝ) * (l + 1)) = 1 + (l + k * (l + 1)) by push_cast; ring,
    exp_add 1]
  calc
    _ ≤ 2 * exp (l + k * (l + 1)) := by
      rw [two_mul]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      gcongr
      linarith [add_one_le_exp 1]

private lemma price_step {H T : A ⟶ B} {M : B ⟶ B} {l : ℝ} (hl : 0 ≤ l) (k : ℕ)
    {c : ℝ≥0∞} (hH : price H l ≤ c) (hM : price M l ≤ c)
    (hT : price T (k * (l + 1)) ≤ 2 * k * c) :
    price (T ≫ M + H) ((k + 1 : ℕ) * (l + 1)) ≤ 2 * (k + 1 : ℕ) * c := by
  have := R.lie_laws dyad
  rw [price, am_add, am_comp]
  apply (Laws.cost_add _ _ (exp_step hl k)).trans
  apply (add_le_add ((Laws.cost_mul ..).trans (add_le_add hM hT)) hH).trans
  push_cast; apply le_of_eq; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Cell (row : ι → (A ⟶ B)) (l : ℝ) (c : ℝ≥0∞)
    {X Y : Raw R.A} (u : B ⟶ X) (v : B ⟶ Y) :=
  ∃ H, Advances row H u v ∧ price (factor row H) l ≤ c ∧ ∀ i, price (H i) l ≤ c

lemma invert (row : ι → (A ⟶ B))
    (split : ∃ U : ι → (B ⟶ A), ∑ i, row i ≫ U i = 𝟙 _)
    (D : ℕ) {X : ℕ → Raw R.A} (u : ∀ k, B ⟶ X k) (zero : u 0 = 0) (full : Mono (u D))
    {l : ℝ} (hl : 0 ≤ l) {c : ℝ≥0∞}
    (cell : ∀ k, k < D → Cell row l c (u k) (u (k+1))) :
    ∃ T : ι → (B ⟶ A), ∑ i, row i ≫ T i = 𝟙 _ ∧
      ∀ i, price (T i) ((D + 1 : ℝ) * (l + 1)) ≤ 2 * D * c := by
  have := R.lie_laws dyad
  have solve (k : ℕ) (hk : k ≤ D) : ∃ T, Solves row T (u k) ∧
      ∀ i, price (T i) (k * (l + 1)) ≤ 2 * k * c := by
    induction k with
    | zero =>
      rw [zero]
      exact ⟨fun _ => 0, fun _ _ => Limits.comp_zero, fun _ => by
        rw [price, am_zero, Laws.cost_zero]; exact zero_le⟩
    | succ k ih =>
      obtain ⟨T,hT,pT⟩ := ih (le_of_lt hk)
      obtain ⟨H,hH,pM,pH⟩ := cell k hk
      exact ⟨_,hT.step hH,fun i => price_step hl k (pH i) pM (pT i)⟩
  obtain ⟨T,hT,pT⟩ := solve D le_rfl
  exact ⟨T,hT.left_inv full split,
    fun i => (Laws.cost_mono _ (by linarith)).trans (pT i)⟩

end Iterate

/-! ## How cheap must a cell be? -/

private def precision (D n : ℕ) : ℝ :=
  2 + ell D + Real.log n ^ 4

private lemma precision_one (D n : ℕ) : 1 ≤ precision D n := by
  unfold precision
  linarith [ell_nonneg D, show 0 ≤ Real.log n ^ 4 from by positivity]

private def chip (D n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-precision D n))

open Real in
private lemma chip_bound (D n : ℕ) :
    2 * D * chip D n ≤ ENNReal.ofReal (Real.exp (-1 * Real.log n ^ 4)) := by
  have h : (2 : ℝ) * D ≤ exp (2 + ell D) := by
    rw [exp_add]
    gcongr
    · linarith [add_one_le_exp 2]
    · unfold ell; rw [exp_log (by positivity), abs_of_nonneg (by positivity)]; linarith
  have h' : (2 : ℝ≥0∞) * D ≤ ENNReal.ofReal (exp (2 + ell D)) := by
    simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal h
  apply (mul_le_mul_left h' _).trans
  rw [chip, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, precision]
  exact le_of_eq (by ring_nf)

/-! ## A scroll on the entropy scale -/

variable {C : Context} {B : Bead C}

/-- `ell (g n)`, to authorize a duration `g n` (or shorter). -/
abbrev weight (n : ℕ) := pc (g n)

lemma scale_poly : Poly pc weight := moderate_g

abbrev season (B : Bead C) : Scroll C where
  α := ℕ
  b := .basic weight
  x _ := B.x
  light := Budget.light_basic _

lemma season_poly : Poly pc (season B).b.u :=
  ((Poly.const _ 1).add scale_poly.abs).congr fun n => (Budget.basic_u _ n).symm

abbrev long (B : Bead C) : (season B).Run where
  j := g
  ctrl := (season B).b.v_lin

lemma season_tame {X Y : (season B).W.vp}
    (hx : X.IsConcrete) (hy : Y.IsConcrete) (f : X ⟶ Y) :
    (C.R.lie dyad).Tame pc (fun n => am (f.raw n)) := by
  have := C.R.lie_laws dyad
  exact ((C.R.lie_good_iff dyad).mp (VP.Hom.shows f hx hy).real.good).2.2.mono scale_poly

/-! ## Uniform cells from the scroll of all steps -/

variable (D : (season B).Run)

abbrev grid : (season B).Batch where
  β := Σ n, Fin (D.j n)
  c := (season B).b.comp Sigma.fst
  r := Sigma.fst
  light := (season B).light.comp Sigma.fst
  linLe := .refl _

private abbrev Radius := {l : ℕ → ℝ // Poly pc l}

private lemma high_chip {X Y : (grid D).dst.W.vp}
    (hx : X.IsConcrete) (hy : Y.IsConcrete) (f : X ⟶ Y) :
    ∀ᶠ l : Radius in atTop,
      ∀ a, price (f.raw a) (l.val a.1) ≤ chip (D.j a.1) a.1 := by
  have := C.R.lie_laws dyad
  have h : (C.R.lie dyad).Tame (fun a : (grid D).β => weight a.1)
      (fun a => am (f.raw a)) :=
    ((C.R.lie_good_iff dyad).mp (VP.Hom.shows f hx hy).real.good).2.2
  obtain ⟨P,hP⟩ := h
  have p : Poly pc (fun n => precision (D.j n) n) :=
    ((Poly.const _ 2).add (season_poly.trans D.ctrl.ell.poly)).add (poly_log.pow 4)
  filter_upwards [eventually_ge_atTop (⟨_,(scale_poly.abs.add p).growth P⟩ : Radius)] with l hl
  intro a
  have t := hP a _ (precision_one (D.j a.1) a.1)
  rw [zero_add] at t
  exact (Ops.Laws.cost_mono _ (hl a.1)).trans t

private lemma map_factor {ι : Type*} [Fintype ι]
    {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {A B : C}
    (r : ι → (A ⟶ B)) (H : ι → (B ⟶ A)) :
    factor (fun i => F.map (r i)) (fun i => F.map (H i)) = F.map (factor r H) := by
  simp [factor]

variable {D}
variable {V : Primary} {q : ℝ} {P : Width} {h : ℝ} {e : P infinity = h}
variable {Y : (season B).W.vp} {row : V.obj.ι → (Y ⟶ D.paneVP h)}

private lemma cells (hr : D.Counts V q e row) (hy : Y.IsConcrete) :
    ∃ l : ℕ → ℝ, Poly pc l ∧ 0 ≤ l ∧ ∀ n k, k < D.j n →
      Cell (fun i => (row i).raw n) (l n) (chip (D.j n) n)
        (B.paneCrop h (D.j n) k) (B.paneCrop h (D.j n) (k+1)) := by
  let f := grid D
  let d := f.run D
  have one (a : f.β) : a.2.val + 1 ≤ d.j a := a.2.isLt
  have start (a : f.β) : a.2.val ≤ d.j a := (Nat.le_succ _).trans (one a)
  let m : f.dst.Run := ⟨_, d.ctrl.of_le fun a => by exact_mod_cast one a⟩
  let k : f.dst.Run := ⟨_, d.ctrl.of_le fun a => by exact_mod_cast start a⟩
  obtain ⟨H,hH⟩ := (hr.pull f).advances (m := m) (k := k) (fun _ => rfl) one start
  have yc : (f.pull.obj Y).IsConcrete := Y.license_pull hy _ f.linLe.le
  have : IsDirectedOrder Radius :=
    ⟨fun x y => ⟨⟨_,x.2.max y.2⟩, fun _ => le_max_left .., fun _ => le_max_right ..⟩⟩
  have z := eventually_ge_atTop (⟨_,.const _ 0⟩ : Radius)
  have mcost := high_chip D yc yc (factor (fun i => f.pull.map (row i)) H)
  have hcost := eventually_all.mpr (fun i => high_chip D (d.paneVP_concrete h) yc (H i))
  have : Nonempty Radius := ⟨⟨_,.const _ 0⟩⟩
  obtain ⟨l,z,mc,hc⟩ := (z.and (mcost.and hcost)).exists
  refine ⟨_,l.2,z,?_⟩
  intro n j hj
  let a : f.β := ⟨n,⟨j,hj⟩⟩
  refine ⟨_,hH.map (VP.eval a),?_,fun i => hc i a⟩
  erw [map_factor (VP.eval a) (fun i => f.pull.map (row i)) H]
  exact mc a

private lemma zero_crop (B : Bead C) (h : ℝ) (j : ℕ) : B.paneCrop h j 0 = 0 := by
  rw [paneCrop, P3.Pane.crop_zero _ (C.R.binary_sWire _) (by simp)]
  rfl

private lemma self_crop (B : Bead C) (h : ℝ) (j : ℕ) : B.paneCrop h j j = 𝟙 _ := by
  rw [paneCrop, P3.Pane.crop_id _ (C.R.binary_sWire _)]
  rfl

/-- Integral retraction with negligible cost at log radius
`(duration+1) * polylog`. -/
theorem thaw (hr : D.Counts V q e row) (hy : Y.IsConcrete) :
    ∃ T : ∀ n, V.obj.ι → (B.paneObj h (D.j n) ⟶ Y.raw n),
      (∀ n, ∑ i, (row i).raw n ≫ T n i = 𝟙 _) ∧
      ∀ i, Thin D.j (fun n => T n i) := by
  obtain ⟨l,p,z,c⟩ := cells hr hy
  choose T hT price using fun n =>
    invert (fun i => (row i).raw n) (hr.split_at n) (D.j n)
      (B.paneCrop h (D.j n)) (zero_crop ..)
      (by rw [self_crop]; exact inferInstanceAs (Mono (𝟙 (B.paneObj h (D.j n))))) (z n) (c n)
  refine ⟨T,hT,fun i => ⟨_,p.add (.const _ 1),1,zero_lt_one,?_⟩⟩
  exact Eventually.of_forall fun n => (price n i).trans (chip_bound ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel
