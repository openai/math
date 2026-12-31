module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Actual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Eliminate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

/-!
# Matching the finite logs

For the PBH probes the finite obstructions to matching actual cube
to model cube are known in advance: the coefficients of the column
corrections, and measurements by a fixed finite set of pins.
In this file we work solely with real waves, even to cancel all the
mixed obstructions. We freeze the left weights before selecting the
right weights.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Branching.Stab SmoothBranching.Stab SmoothBranching.Ultra SmoothBranching.Generic.Waves.Eliminate
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

/-! ## Combining waves -/

lemma PageOK.add {R} {u v : Hy Page} (hu : PageOK R u) (hv : PageOK R v) :
    PageOK R (u+v) :=
  ⟨fun j => by
    have h : Ev (Weyl.size j (u+v) ≤ Weyl.size j u + Weyl.size j v) :=
      .of_forall (map_add_le_add ..)
    have h0 : Ev (0 ≤ Weyl.size j (u+v)) := .of_forall (Weyl.size_nonneg ..)
    ugrow [h, h0, hu.size j, hv.size j],
   (hu.support.and hv.support).mono fun h => (Page.supported _).add_mem h.1 h.2⟩

lemma PageOK.zero (R : ℝ) : PageOK R 0 :=
  ⟨fun _ => .const _, .of_forall (fun [_] => (Page.supported _).zero_mem)⟩

lemma PageOK.smul {R} {u : Hy Page} (hu : PageOK R u) {c : Hy ℝ} (hc : Modest c) :
    PageOK R (c • u) :=
  ⟨fun j => by
    simp only [map_smul_eq_mul]
    unfold Modest at hc
    ugrow [hc, hu.size j],
   hu.support.mono fun h => (Page.supported _).smul_mem _ h⟩

lemma PageOK.sum {ι : Type*} {s : Finset ι} {R} {u : Hy (ι → Page)}
    (hu : ∀ i, PageOK R (u i)) : PageOK R (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero R
  | insert i _ hi ih => simpa only [Finset.sum_insert hi] using (hu i).add ih

namespace Probe

variable {θ : Turf} {n N : ℕ} {B : Finset Meter}

abbrev ctrl (n : ℕ) (B : Finset Meter) := V n × Volts B

abbrev m (n : ℕ) (B : Finset Meter) := Module.finrank ℝ (ctrl n B)

def pack (n : ℕ) (B : Finset Meter) : ctrl n B ≃L[ℝ] V (m n B) :=
  (Module.finBasis ℝ _).equivFun.toContinuousLinearEquiv

def send (a : Atelier θ n B) (p : Page) : Shot θ n B :=
  a.play (p,0)

def key (t : Shot θ n B) : V (m n B) := pack n B (t.delta, t.z)

def printMap (a : Atelier θ n B) : V (m n B) →ₗ[ℝ] Page :=
  (((LinearMap.fst ..).comp (a.recipe.blade B)).comp (LinearMap.snd ..)
   + (a.recipe.wind n).comp (LinearMap.fst ..)).comp (pack n B).symm.toLinearMap

def cols (a : Atelier θ n B) (i : Fin (m n B)) : Page :=
  printMap a (Pi.single i 1)

variable {a : Atelier θ n B} {s : Console θ} {R : ℝ} {U T : Set (View B)}

lemma push_key (t : Shot θ n B) :
    Pure.wind (cols a) (key t) =
      (a.recipe.blade B t.z).1 + a.recipe.wind n t.delta := by
  have h : ∑ i, key t i • (Pi.single i 1 : V (m n B)) = key t := by
    ext; simp [Pi.single_apply]
  rw [Pure.wind_apply]
  simp only [cols, ← map_smul (printMap a), ← map_sum, h]
  simp [printMap,key]

section Cube

variable [Cusp.Engine]

lemma cols_built (h : a.Chart s R U T) (i) : Page.Built θ (cols a i) := by
  let d := (pack n B).symm (Pi.single i 1)
  change Page.Built θ ((a.recipe.blade B d.2).1 + a.recipe.wind n d.1)
  rw [Recipe.blade, Recipe.columns_apply, Prod.fst_sum, Recipe.wind, Recipe.columns_apply]
  have hb := h.built
  rw [Recipe.Built,h.board] at hb
  exact (Page.built_sum fun j _ => (hb.rods j).smul _).add
    (Page.built_sum fun j _ => (hb.wires j).smul _)

lemma regular_key {S : Finset ℕ} {t : HC (Shot θ n B)}
    (h : Shot.Boxed poly (box S) t) :
    Regular S (key t) := by
  intro T ht
  unfold key
  simp only [coef_map,coef_pair]
  exact (Modest.const (pack n B).toContinuousLinearMap).app (.pair
    (gbound_ofNorm_iff.mp (h.delta.coeff (.of_forall (fun [_] => ht))))
    (gbound_ofNorm_iff.mp (h.z.coeff (.of_forall (fun [_] => ht)))))

omit [Cusp.Engine] in
lemma pages_root [UIdx] (l r : Single) : vertex ∅ (pages l r) = 0 := by
  simp [vertex, page_pair, mark]

omit [Cusp.Engine] in
lemma send_zero (h : a.Basic s R U T) : send a 0 = ⟨s, 0, 0⟩ :=
  h.play_zero

lemma send_boxed (h : a.Chart s R U T) {q : HC Page} {b : Hy Ultra.Box}
    (hd : Ev (b.dim ≤ 6)) (hq : Message b 0 q) :
    Shot.Boxed poly b (send a q) :=
  h.play_box hd (hq.inside h.open_u h.zero) (hq.post _)

variable {l r : Hy Single}

omit [Cusp.Engine] in
lemma pages_message (hl : PageOK R l.1) (hr : PageOK R r.1) :
    Message (box two) 0 (pages l r) := by
  simp only [page_pair]
  exact Message.pair hl hr

lemma pages_box (h : a.Chart s R U T) (hl : PageOK R l.1) (hr : PageOK R r.1) :
    Shot.Boxed poly (box two) (send a (pages l r)) :=
  send_boxed h (.of_forall (by intro; change two.card ≤ 6; decide)) (pages_message hl hr)

lemma pages_cast (h : a.Chart s R U T) (hl : PageOK R l.1) (hr : PageOK R r.1) :
    Cast s.toTake l r (cols a)
      (send a (pages l r)).toTake (key (send a (pages l r))) := by
  have hb := pages_box h hl hr
  have : s.toTake = (a.play 0).toTake := by rw [h.play_zero]
  rw [this]
  refine cast_cube (w := (pages l r,0)) h h.zero hl hr
    (.of_forall (Prod.ext (pages_root _ _) rfl))
    (.of_forall (fun [_] _ _ => (zero_add _).symm))
    ((pages_message hl hr).inside h.open_u h.zero) hb (cols_built h) (regular_key hb)
    (.of_forall ?_) (.of_forall ?_)
  · intro i
    change key (send a (vertex ∅ (pages l r))) = 0
    rw [pages_root, send_zero h.toBasic]
    exact map_zero (pack n B)
  · intro i j _
    rw [push_key, h.play_zero, sub_zero, sub_zero]
    rfl

end Cube

/-! ## The log -/

abbrev Pins (θ : Turf) (N : ℕ) := Fin N → Pure.Probe θ 0

abbrev Log (n : ℕ) (B : Finset Meter) (N : ℕ) := V (m n B) × V N

def test (ps : Pins θ N) : Body θ →ₗ[ℝ] V N :=
  (Pure.pins ps).comp (LinearMap.inr ..)

def log (a : Atelier θ n B) (ps : Pins θ N) (p : Page) : Log n B N :=
  (key (send a p), test ps (send a p).body)

section
variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]
variable {f g : Hy (ι → E)}

lemma modest_pi (h : ∀ i, Modest (f i)) : Modest f := by
  classical
  suffices ∀ s : Finset ι, Modest (∑ i ∈ s, (Pi.single i (f i) : ι → E)) by
    simpa only [Finset.univ_sum_single] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine Modest.add ?_ ih
    simpa only [Modest, Pi.norm_single] using h i

lemma close_pi : Close f g ↔ ∀ i, Close (f i) (g i) := by
  classical
  refine ⟨fun h i => Close.of_bound h (.of_forall (norm_le_pi_norm (f - g) i)), fun h => ?_⟩
  suffices ∀ s : Finset ι, Close (∑ i ∈ s, (Pi.single i (f i) : ι → E))
      (∑ i ∈ s, Pi.single i (g i)) by
    simpa only [Finset.univ_sum_single] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine Close.add ?_ ih
    simpa only [Close, ← Pi.single_sub, Pi.norm_single] using h i

variable {F : Type*} [NormedAddCommGroup F]

lemma close_fst {x : Hy E} {y : Hy F} (h : Close (x, y) 0) : Close x 0 :=
  Close.of_bound h (.of_forall (norm_fst_le ((x,y)-0)))

lemma close_snd {x : Hy E} {y : Hy F} (h : Close (x, y) 0) : Close y 0 :=
  Close.of_bound h (.of_forall (norm_snd_le ((x,y)-0)))

lemma close_real {x : Hy ℝ} (h : Close x 0) : x ≺[poly] 1 := by ugrow [close_zero.mp h]

end

section

variable [Cusp.Engine]

lemma regular_test {S : Finset ℕ} {t : HC (Shot θ n B)}
    (h : Shot.Boxed poly (box S) t) (ps : Pins θ N) :
    Regular S (test ps t.body) := by
  intro T ht
  simp only [coef_map]
  refine modest_pi fun i => ?_
  change Modest ((ps i).read (0, coef T t.body))
  have hz : Ev (T ⊆ (box S).axes) := .of_forall (fun [_] => ht)
  cases ps i with
  | coeff i => exact Fin.elim0 i
  | field y x g =>
    have hu : Modest (coef T t.u y x) :=
      gbound_ofNorm_iff.mp ((h.u.coeff hz).map (.of_forall (fun [_] _ h =>
        Ground.Iso_eval h (Set.mem_univ y) x)))
    change Modest (g (Body.u (coef T t.body) y x))
    simp only [← coef_map]
    exact (Modest.const g.toContinuousLinearMap).app hu
  | slot y g =>
    have hv : Modest (coef T t.slots y) :=
      gbound_ofNorm_iff.mp ((h.slots.coeff hz).map (.of_forall (fun [_] _ h =>
        Gauge.cube_apply h (Set.mem_univ y))))
    change Modest (g (Body.slots (coef T t.body) y))
    simp only [← coef_map]
    exact (Modest.const g.toContinuousLinearMap).app hv

abbrev three : Finset ℕ := {0,1,2}

omit [Cusp.Engine] in
lemma jump_message {t : Hy ℝ} {b : Hy Ultra.Box} (ht : t ≺[poly] 1)
    (ha : Ev (b.axes = three)) (hb : Ev (b.len = fun _ => t))
    {u v w : Hy Page} (hu : PageOK R u) (hv : PageOK R v) (hw : PageOK R w) :
    Message b 0 (jump t u v w) := by
  have h (i : ℕ) (hi : i ∈ three) : Ev (i ∈ b.axes ∧ b.len i = t) :=
    (ha.and hb).mono fun ⟨ha,hb⟩ => ⟨ha.symm ▸ hi, congrFun hb i⟩
  simpa only [add_zero, ite_smul, zero_smul, jump] using
    (((Message.spike hu ht 0 (h _ (by decide))).add
      (Message.spike hv ht 1 (h _ (by decide)))).add
      (Message.spike hw ht 2 (h _ (by decide))))

lemma calm_log (h : a.Chart s R U T) (ps : Pins θ N) :
    Calm (PageOK R) step (log a ps) := by
  refine Calm.of_box (b := box three) (.of_forall rfl) ?_
  intro u v w hu hv hw D hd
  have hb := send_boxed (b := box three) h
    (.of_forall (by intro; change three.card ≤ 6; decide))
    (jump_message step_tiny (.of_forall rfl) (.of_forall rfl) hu hv hw)
  change Modest (coef D (log a ps (jump step u v w)))
  simp only [log, coef_pair]
  exact (regular_key hb D hd).pair (regular_test hb ps D hd)

end

/-! ## Three positive cube coefficients -/

lemma axes_cases {S : Finset ℕ} (h : S ⊆ two) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = two := by
  have : two.powerset = {∅, {0}, {1}, two} := by decide
  simpa [this] using Finset.mem_powerset.mpr h

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UIdx]

lemma blend_coeffs (e l r f : E) :
    coef ∅ (blend e l r f) = e ∧
    coef {0} (blend e l r f) = l ∧
    coef {1} (blend e l r f) = r ∧
    coef two (blend e l r f) = f := by
  simp [coef_eq,two,cdif_insert,cdif_singleton,vertex,cshift,blend,mark]
  refine ⟨inv_smul_smul₀ step_pos.ne' _, inv_smul_smul₀ step_pos.ne' _, ?_⟩
  rw [← sub_add_eq_add_sub, add_sub_cancel_left, add_sub_cancel_left, ← sq,
    inv_smul_smul₀ (pow_ne_zero _ step_pos.ne')]

lemma send_coeffs (F : Page → E) (l r : Single) :
    coef {0} (F (pages l r)) = d1 step F l.1 ∧
    coef {1} (F (pages l r)) = d1 step F r.1 ∧
    coef two (F (pages l r)) = d2 step F l.1 r.1 := by
  have [CIdx] : pages l r = jump step l.1 r.1 0 := by simp [page_pair,jump,mark,ite_smul]
  simp only [this]
  exact ⟨coeff_row _ _ _ _ _ _ rfl,
    coeff_col _ _ _ _ _ _ rfl, coeff_mix _ _ _ _ _ _ rfl⟩

def alone (θ : Turf) : Field →ₗ[ℝ] Body θ :=
  LinearMap.inl ..

lemma model_coeffs (τ : Take θ) (l r : Single) (f : Field) :
    coef ∅ (model τ l r f) = τ.body ∧
    coef {0} (model τ l r f) = alone θ l.2 ∧
    coef {1} (model τ l r f) = alone θ r.2 ∧
    coef two (model τ l r f) = alone θ f := by
  have [CIdx] : model τ l r f = blend τ.body (alone θ l.2) (alone θ r.2) (alone θ f) := by
    refine Body.ext rfl ?_
    simp only [blend,map_add,map_smul]
    change τ.slots = τ.slots + _ • 0 + _ • 0 + _ • 0
    simp
  simp only [this]
  exact blend_coeffs ..

end

section
variable (a : Atelier θ n B) (ps : Pins θ N)

/-- Target log from one positive model wave coefficient. -/
def expect : Field →ₗ[ℝ] Log n B N :=
  LinearMap.prod 0 ((test ps).comp (alone θ))

def rowError [UIdx] (l : Single) :=
  d1 step (log a ps) l.1 - expect ps l.2

def mixError [UIdx] (l r : Single) (f : Field) :=
  d2 step (log a ps) l.1 r.1 - expect ps f

variable {l r : Hy Single} {f : Hy Field}

lemma cancel (h : a.Basic s R U T)
    (hl : Close (rowError a ps l) 0) (hr : Close (rowError a ps r) 0)
    (hm : Close (mixError a ps l r f) 0) :
    Match two (key (send a (pages l r))) 0 ∧
      ∀ S ⊆ two, ∀ i, (ps i).read
        (0, diff s.toTake l r f (send a (pages l r)).toTake S) ≺[poly] 1 := by
  have h0 S (hS : S ⊆ two) : Close
      (coef S (log a ps (pages l r)) -
        (0, test ps (coef S (model s.toTake l r f)))) 0 := by
    rcases axes_cases hS with rfl|rfl|rfl|rfl
    · refine Close.of_ev (.of_forall ?_)
      intro i
      rw [(model_coeffs ..).1, coef_empty]
      change log a ps (vertex ∅ (pages l r)) - _ = 0
      rw [pages_root, log, send_zero h]
      exact sub_eq_zero.mpr (Prod.ext (map_zero (pack n B)) rfl)
    · simp only [model_coeffs, send_coeffs]
      exact hl
    · simp only [model_coeffs, send_coeffs]
      exact hr
    · simp only [model_coeffs, send_coeffs]
      exact hm
  simp only [log,coef_pair,coef_map,Prod.mk_sub_mk, sub_zero, ← map_sub, ← coef_sub] at h0
  constructor
  · intro S hS
    simp only [coef_zero]
    exact close_fst (h0 S hS)
  · intro S hS i
    exact close_real (close_pi.mp (close_snd (h0 S hS)) i)

end

/-! ## Selection -/

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type*} [Fintype ι]

lemma linear_pi {f : Hy (F → ι → E)}
    (h : ∀ i, LinearEnough (fun x => f x i)) : LinearEnough f := by
  choose L hL using h
  exact ⟨LinearMap.pi (fun i => L i), fun x hx => close_pi.mpr fun i => hL i x hx⟩

lemma linear_pair {f : Hy (F → E)} {g : Hy (F → G)}
    (h : LinearEnough f) (k : LinearEnough g) : LinearEnough (fun x => (f x, g x)) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := k
  exact ⟨L.prod M, fun x hx => (hL x hx).pair (hM x hx)⟩

lemma linear_sub {f : Hy (F → E)}
    (h : LinearEnough f) (M : Hy (F →ₗ[ℝ] E)) : LinearEnough (fun x => f x - M x) := by
  obtain ⟨L,hL⟩ := h
  exact ⟨L - M, fun x hx => (hL x hx).sub .rfl⟩
end

variable {ι : Type*} [Fintype ι]

def wave (g : ι → Single) : (ι → ℝ) →ₗ[ℝ] Single :=
  Recipe.columns g

/-- Different replicas have no model interaction on account of privacy;
only the diagonal contributes here. -/
def face (f : ι → Field) (x : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] Field :=
  Recipe.columns (fun i => x i • f i)

lemma page_wave {g : Hy (ι → Single)} (hg : ∀ i, PageOK R (g i).1)
    (x : Hy (ι → ℝ)) (hx : Small x) : PageOK R (wave g x).1 := by
  simp only [wave, Recipe.columns_apply, Prod.fst_sum, Prod.smul_fst]
  exact PageOK.sum fun i => (hg i).smul (hx.apply i).modest

section
variable [Cusp.Engine]
variable (h : a.Chart s R U T) (ps : Pins θ N)
include h

lemma linear_wave {g : Hy (ι → Single)} (hg : ∀ i, PageOK R (g i).1) :
    LinearEnough (fun x => rowError a ps (wave g x)) := by
  have hh := (calm_log h ps).almost_row (g := fun x => (wave g x).1) (page_wave hg)
    (by intro _ x y; rw [map_add]; rfl)
  exact linear_sub hh.linear ((expect ps).comp ((LinearMap.snd ..).comp (wave g)))

lemma linear_face {g : Hy (ι → Single)} {l : Hy Single}
    (hg : ∀ i, PageOK R (g i).1) (hl : PageOK R l.1)
    (f : Hy (ι → Field)) (x : Hy (ι → ℝ)) :
    LinearEnough (fun y => mixError a ps l (wave g y) (face f x y)) := by
  have hh := (calm_log h ps).almost_mix (g := fun x => (wave g x).1) (page_wave hg)
    (by intro _ x y; rw [map_add]; rfl) hl
  exact linear_sub hh.linear ((expect ps).comp (face f x))

end

abbrev ColumnLog (n : ℕ) (B : Finset Meter) (N : ℕ) :=
  Bool → (Log n B N × (Bool → Log n B N))

/-- Required number of replicas. -/
def count (n : ℕ) (B : Finset Meter) (N : ℕ) : ℕ :=
  (Module.finrank ℝ (Bool → Log n B N) + 1) *
  (Module.finrank ℝ (ColumnLog n B N) + 1)

def Accepted (s : Console θ) (a : Atelier θ n B) (ps : Pins θ N)
    (l r : Hy Single) (f : Hy Field) : Prop :=
  Match two (key (send a (pages l r))) 0 ∧
    ∀ S ⊆ two, ∀ i, (ps i).read
      (0, diff s.toTake l r f (send a (pages l r)).toTake S) ≺[poly] 1

lemma pick [Cusp.Engine] (h : a.Chart s R U T) (ps : Pins θ N)
    (hc : count n B N ≤ Fintype.card ι)
    {l r : Hy (Bool → ι → Single)} (f : Hy (Bool → Bool → ι → Field))
    (hl : ∀ b i, PageOK R (l b i).1)
    (hr : ∀ c i, PageOK R (r c i).1) :
    ∃ (x y : Hy (ι → ℝ)) (i : ι),
      Small x ∧ Small y ∧ Ev (x i = 1 ∧ y i = 1) ∧
      ∀ b c, Accepted s a ps (wave (l b) x) (wave (r c) y) (face (f b c) x y) := by
  let F : Hy ((ι → ℝ) → Bool → Log n B N) :=
    fun x b => rowError a ps (wave (l b) x)
  let G : Hy ((ι → ℝ) → (ι → ℝ) → ColumnLog n B N) :=
    fun x y c =>
      (rowError a ps (wave (r c) y), fun b =>
        mixError a ps (wave (l b) x) (wave (r c) y) (face (f b c) x y))
  have hF : LinearEnough F := linear_pi fun b => linear_wave h ps (hl b)
  have hG (x : Hy (ι → ℝ)) (hx : Small x) : LinearEnough (G x) :=
    linear_pi fun c => linear_pair (linear_wave h ps (hr c))
      (linear_pi fun b => linear_face h ps (hr c) (page_wave (hl b) x hx) (f b c) x)
  obtain ⟨x,y,i,hx,hy,hf,hg,hi⟩ := select hc hF hG
  exact ⟨x,y,i,hx,hy,hi,fun b c =>
    cancel a ps h.toBasic (close_pi.mp hf b) (close_fst (close_pi.mp hg c))
      (close_pi.mp (close_snd (close_pi.mp hg c)) b)⟩

/-! ## Comparing arrays -/

section
variable [Cut] [CutAPI] {M : Wedge.Mold}
variable {S : Show θ} {l r : Hy (ι → Single)} {f : Hy (ι → Field)}

lemma collapse {r' : Hy Single} (i : ι) (h : ∀ j, Joined S M (l j) r' (f j))
    {x : Hy (ι → ℝ)} (hx : Small x) :
    Joined S M (wave l x) r' (∑ j, x j • f j) := by
  classical
  suffices ∀ t : Finset ι,
      Joined S M (∑ j ∈ t, x j • l j) r' (∑ j ∈ t, x j • f j) from
    this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (h i).smul_left (.const 0)
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((h j).smul_left (hx.apply j).modest).add_left ih

lemma joined (i : ι) (h : ∀ j, Joined S M (l j) (r j) (f j))
    (hc : ∀ j k, j ≠ k → Joined S M (l j) (r k) 0)
    {x y : Hy (ι → ℝ)} (hx : Small x) (hy : Small y) :
    Joined S M (wave l x) (wave r y) (face f x y) := by
  classical
  have hone (k : ι) : Joined S M (r k) (wave l x) (x k • f k) := by
    have hz (j : ι) : Joined S M (l j) (r k) (if j = k then f k else 0) := by
      split
      · subst j; exact h k
      · exact hc _ _ ‹_›
    simpa using (collapse i hz hx).swap
  exact (collapse i hone hy).swap

end

structure Hit (R : ℝ) (τ : Take θ) (M : Wedge.Mold) (a : Atelier θ n B)
    (l r : Hy Single) (f : Hy Field) : Prop where
  left : PageOK R l.1
  right : PageOK R r.1
  quiet (S : Finset ℕ) (hS : S ⊆ two) :
    Quiet M (diff τ l r f (send a (pages l r)).toTake S)

structure Wins (R : ℝ) (τ : Take θ) (M : Wedge.Mold) (a : Atelier θ n B)
    (l r : Hy (Bool → ι → Single)) (f : Hy (Bool → Bool → ι → Field))
    (x y : Hy (ι → ℝ)) (i : ι) : Prop where
  x_small : Small x
  y_small : Small y
  one : Ev (x i = 1 ∧ y i = 1)
  hit (b c : Bool) :
    Hit R τ M a (wave (l b) x) (wave (r c) y) (face (f b c) x y)

variable [Cut] [CutAPI] [Cusp.Engine]

/-- Sufficient replica count. -/
def Enough (s : Console θ) (n : ℕ) (B : Finset Meter) (k : ℕ) : Prop :=
  ∀ {R a U T}, Atelier.Chart (θ := θ) (n := n) (B := B) a s R U T →
  ∀ {M : Wedge.Mold}, M.Built s.ref →
  ∀ {l r : Hy (Bool → Fin k → Single)} {f : Hy (Bool → Bool → Fin k → Field)},
    (∀ b i, PageOK R (l b i).1) → (∀ c i, PageOK R (r c i).1) →
    (∀ b c i, Joined s.toShow M (l b i) (r c i) (f b c i)) →
    (∀ b c i j, i ≠ j → Joined s.toShow M (l b i) (r c j) 0) →
      ∃ x y i, Wins R s.toTake M a l r f x y i

theorem enough [Tracks] [Stage] [CompareAPI] {e : Cal.Env} {s : Console e.θ}
    (hs : Rendered e false s.toShow) (n : ℕ) (B : Finset Meter) :
    ∃ k, Enough s n B k := by
  obtain ⟨N,hN⟩ := CompareAPI.pbh hs
  refine ⟨count n B N, ?_⟩
  intro R a U T h M hM l r f hl hr hp hd
  obtain ⟨ps,cmp⟩ := hN M hM
  obtain ⟨x,y,i,hx,hy,hi,ha⟩ := pick h ps (by simp) f hl hr
  refine ⟨x,y,i,hx,hy,hi,fun b c => ?_⟩
  have hL := page_wave (hl b) x hx
  have hR := page_wave (hr c) y hy
  exact ⟨hL,hR,(cmp (joined i (hp b c) (hd b c) hx hy) (pages_cast h hL hR)
    (ha b c).1 (ha b c).2).2⟩

end Probe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
