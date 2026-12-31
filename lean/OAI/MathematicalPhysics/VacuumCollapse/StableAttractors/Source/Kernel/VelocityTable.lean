module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel.VelocityWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Wave-velocity recursion

Structural proofs of smooth jet-factorization, affinity, triangular
dependence, and the fixed point property. The arity bound comfortably
exceeds the depth of all total-derivative expressions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Filter Topology Cyl ER
open scoped EO Est

variable {c : Config} {n m : ℕ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Affine combination. -/
def blend (a : ℝ) (x y : E) := (1-a) • x + a • y

lemma blend_self (a : ℝ) (x : E) : blend a x x = x := by
  unfold blend; rw [← add_smul, sub_add_cancel, one_smul]

lemma blend_linear {L : E → F} (h : IsLinearMap ℝ L) (a : ℝ) (x y : E) :
    L (blend a x y) = blend a (L x) (L y) := by
  unfold blend; rw [h.map_add, h.map_smul, h.map_smul]

lemma blend_add (a : ℝ) (x y z w : E) :
    blend a x y + blend a z w = blend a (x+z) (y+w) := by
  simp only [blend, smul_add]; abel

/-- Recover an affine map from its first jet at zero. -/
lemma affine_eq [FiniteDimensional ℝ E] {f : E → F}
    (h : ∀ a x y, f (blend a x y) = blend a (f x) (f y)) (x : E) :
    f x = f 0 + fderiv ℝ f 0 x := by
  have lin : IsLinearMap ℝ (fun x => f x - f 0) := by
    constructor
    · intro x y
      have e : x+y = blend 2 0 (blend (1/2) x y) := by unfold blend; module
      rw [e, h, h]; unfold blend; module
    · intro a x
      rw [show a • x = blend a 0 x by simp [blend], h]; unfold blend; module
  let L := (lin.mk' _).toContinuousLinearMap
  rw [← fderiv_sub_const (f 0)]
  change f x = f 0 + fderiv ℝ L 0 x
  rw [L.fderiv]
  exact (add_sub_cancel ..).symm

/-- The properties we propagate. -/
structure Note (n : ℕ) (f : Expr c E) : Prop where
  smooth : Factors n f
  affine (r) : Ok n r → ∀ a x y, f r (blend a x y) = blend a (f r x) (f r y)

namespace Note
variable {f : Expr c E}

lemma raise (hf : Note n f) (hn : n ≤ m) : Note m f :=
  ⟨hf.smooth.raise hn, fun r hr => hf.affine r (hr.lower (by enat_omega))⟩

lemma const (x : E) : Note n (c := c) (fun _ _ => x) :=
  ⟨Factors.const x, fun _ _ _ _ _ => (blend_self ..).symm⟩

lemma pi {ι : Type} [Fintype ι] {f : Expr c (ι → E)}
    (hf : ∀ i, Note n (fun r w => f r w i)) : Note n f :=
  ⟨Factors.pi (fun i => (hf i).smooth), fun r hr a x y => funext fun i => (hf i).affine r hr a x y⟩

lemma eval {ι : Type} [Fintype ι] {f : Expr c (ι → E)}
    (hf : Note n f) (i : ι) : Note n (fun r w => f r w i) :=
  ⟨hf.smooth.post (fun y => y i) (by intros; est), fun r hr a x y =>
    congrFun (hf.affine r hr a x y) i⟩

lemma linear (hf : Note n f) {A : Scene c → F}
    (ha : Factors n (fun r _ => A r)) (L : F → E → G)
    (hl : ∀ r, Ok n r → IsLinearMap ℝ (L (A r)))
    (hs : ∀ r, Ok n r → ∀ x, CAt ⊤ (Function.uncurry L) (A r, x)) :
    Note n (fun r w => L (A r) (f r w)) :=
  ⟨(ha.pair hf.smooth).post (Function.uncurry L) (fun r hr _ => hs r hr _), fun r hr a x y => by
    rw [hf.affine r hr, blend_linear (hl r hr)]⟩

lemma smul (hf : Note n f) {a : Scene c → ℝ} (ha : Factors n (fun r _ => a r)) :
    Note n (fun r w => a r • f r w) := by
  refine hf.linear ha (fun b x => b • x) ?_ ?_
  · exact fun _ _ => ⟨smul_add _, fun _ _ => smul_comm ..⟩
  · unfold Function.uncurry; intros; est

lemma add (hf : Note n f) {g : Expr c E} (hg : Note n g) :
    Note n (fun r w => f r w + g r w) :=
  ⟨(hf.smooth.pair hg.smooth).post (fun p => p.1 + p.2) (by intros; est), fun r hr a x y => by
    rw [hf.affine r hr, hg.affine r hr, blend_add]⟩

lemma sub (hf : Note n f) {g : Expr c E} (hg : Note n g) :
    Note n (fun r w => f r w - g r w) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.smul (Factors.const (-1)))

lemma sum {ι : Type} (s : Finset ι) {f : ι → Expr c E} (hf : ∀ i, Note n (f i)) :
    Note n (fun r w => ∑ i ∈ s, f i r w) := by
  simpa only [Finset.sum_fn] using
    s.sum_induction f (Note n) (fun _ _ ha hb => ha.add hb) (const 0) (fun _ _ => hf _)

end Note

lemma Ok.step {r : Scene c} (h : Ok n r) :
    ∀ᶠ a in 𝓝 0, Ok n (r.step a) := by
  have ht : Tendsto (fun a : ℝ => (r.t+a, r.z+a • r.z1, (0 : Voices c))) (𝓝 0) (𝓝 (state r 0)) := by
    have hc : ContinuousAt (fun a : ℝ => (r.t+a, r.z+a • r.z1, (0 : Voices c))) 0 := by
      fun_prop
    simpa [ContinuousAt, state] using hc
  exact ht.eventually (h.ev (by simp) 0)

lemma Note.dt {f : Expr c E} {y : Expr c (Voices c)} (hf : Note n f)
    (hy : Note (n+1) y) (hn : c.N ≤ n) :
    Note (n+1) (fun r w => r.dt w (y r w) f) := by
  refine ⟨hf.smooth.dt hy.smooth hn, fun r hr a v w => ?_⟩
  have gv (v) := hf.smooth.step_deriv hr v (y r v)
  have b := ((gv v).const_smul (1-a)).add ((gv w).const_smul a)
  refine (gv _).unique (b.congr_of_eventuallyEq ?_)
  filter_upwards [(hr.lower (l := n) (by enat_omega)).step] with t ht
  have e : blend a v w + t • y r (blend a v w) = blend a (v + t • y r v) (w + t • y r w) := by
    rw [hy.affine r hr, ← blend_add]
    congr 1
    simp only [blend, smul_add, smul_comm t]
  rw [e, hf.affine _ ht]
  rfl

/-! Matrix operations. -/

lemma Note.mix {A : Scene c → Mixer} {f : Expr c Column} (hf : Note n f)
    (ha : Factors n (fun r _ => A r)) : Note n (fun r w => mix (A r) (f r w)) := by
  unfold Kernel.mix mixVector
  apply pi; intro j; apply pi; intro k
  exact sum _ fun i => ((hf.eval j).eval i).smul (ha.post (fun b => b k i) (by intros; est))

lemma gen_reg {v : Rates} (hv : Good c v) (w : Word) (e : X 2) :
    CAt ⊤ (fun v => gen v (w.gain v) e) v := by
  have h := (Radio.Weight.gain w).smooth v hv.pos.ne'
  have := Radio.Weight.m.smooth v hv.pos.ne'
  unfold gen Rates.κ Rates.ω
  est

lemma Factors.mu (hn : c.N+1 ≤ n) :
    Factors n (fun (r : Scene c) _ => r.mu) := by
  refine (z.pair ((z1.raise hn).pair data)).post
    (fun q => -1 - Raw.z q.2.2.a ⬝ᵥ X.cons 1 (q.1.1.dt q.2.1.1 focus)) ?_
  intro r hr w
  let p := (r.z, r.z1, r.data r.base)
  have h : CAt ⊤ (fun q => q.1.1.dt q.2.1.1 focus) p :=
    (show CAt ⊤ (fun q => (q.1.1, q.2.1.1, focus)) p by est).thenPost (hr.valid.smooth_dt _ _)
  unfold Raw.z Data.a
  est

lemma Note.right {f : Expr c Column} (hf : Note n f) (hn : c.N+1 ≤ n) (i : Node c) :
    Note n (fun r w => r.right i (f r w)) := by
  unfold Scene.right applyCol
  apply pi; intro j
  have hg := Factors.v (n := n) (c := c) |>.post (fun v => gen v (i.word.gain v) (Pi.single j 1))
    (fun r hr _ => gen_reg hr.good _ _)
  refine add ?_ ((hf.eval j).smul (Factors.mu hn))
  exact sum _ fun k => (hf.eval k).smul (hg.post (fun a => a k) (by intros; est))

/-! Propagating the properties. -/

attribute [local est] RootCalc.symJ RootCalc.liftTT

lemma smooth_col {g : Ten ℝ} (ht : Temporal (unpack g)) {s : Slots c} (hs : s.Valid) :
    CAt ⊤ (fun q => column q.1 q.2) (g, s) := by
  have h : CAt ⊤ (fun q => (q.2.1, q.1)) (g, s) := by est
  have hc : CAt ⊤ (fun q => q.2.1.cov q.1) (g, s) := h.thenPost (Frame.smooth_cov hs ht)
  have he : CAt ⊤ (fun q => q.2.1.screen q.1) (g, s) := h.thenPost (Frame.smooth_screen hs ht)
  have hd : CAt ⊤ (fun q => q.2.1.density q.1) (g, s) := h.thenPost (Frame.smooth_density hs ht)
  refine contDiffAt_pi.mpr fun i => ?_
  unfold column; split
  · change CAt ⊤ _ _
    unfold lead Voices.lead
    est; exact (Frame.density_pos hs ht).ne'
  · change CAt ⊤ _ _
    unfold Voices.high
    est

lemma blend_column (g : Ten ℝ) (z : Frame c) (a : ℝ) (x y : Voices c) :
    column g (z, blend a x y) = blend a (column g (z, x)) (column g (z, y)) := by
  funext i j
  change column _ (_, blend a x y) i j = blend a (column _ (_, x) i j) (column _ (_, y) i j)
  unfold column; split
  · dsimp only [lead]
    rw [show (blend a x y).lead j = blend a (x.lead j) (y.lead j) from rfl,
      blend_linear (Raw.symJ_linear ..), ← blend_add, blend_self]
  · rfl

lemma C_note : Note n (c := c) Scene.C :=
  ⟨(Factors.g.pair (Factors.z.pair Factors.voices)).post
    (fun p => column p.1 p.2) (fun _ hr _ => smooth_col hr.temp hr.valid),
   fun _ _ => blend_column _ _⟩

lemma Note.readGauge {f : Expr c (Ten ℝ)} (hf : Note n f) :
    Note n (fun r w => r.z.readGauge (r.g r.base) (f r w)) := by
  refine hf.linear (A := fun r => (r.z, r.g r.base)) (Factors.z.pair Factors.g)
    (fun p => p.1.readGauge p.2) (fun _ _ => Frame.readGauge_linear ..) ?_
  intro r hr x
  exact (show CAt ⊤ (fun q => (q.1.1, q.1.2, q.2)) ((r.z, r.g r.base), x) by est).thenPost
    (Frame.smooth_readGauge hr.valid hr.temp _)

lemma vel_note {B : Table c} (hn : c.N+1 ≤ n) (h : Note n B) :
    Note n (velOf B) := by
  have t (i : Node c) := (h.eval i).sub ((C_note.eval i).right hn i)
  apply Note.pi; intro a; cases a with
  | high i j k => exact ((t i.val).eval j).eval k
  | lead j k =>
    have hd := ((C_note.eval (root c)).dt (Note.const 0) (le_refl _)).raise hn
    exact (((t (root c)).eval j).sub (hd.eval j)).readGauge.eval k

lemma more_note {B : Table c} (hn : c.N+1 ≤ n) (h : Note n B) :
    Note (n+1) (more B) :=
  Note.pi fun i => ((h.eval i).dt ((vel_note hn h).raise (by omega)) (by omega)).add
    (((h.eval i).right hn i).raise (by omega))

lemma for_note {B : Table c} (hn : c.N+1 ≤ n) (h : Note n B) (o : Op) :
    Note (n+1) (forOp B o) := by
  have h' := h.raise (Nat.le_succ n)
  cases o <;> first | exact more_note hn h | exact h' | exact C_note

lemma parent_note {B : Table c} (hn : c.N+1 ≤ n) (hd : c.D+1 ≤ n) (h : Note n B) :
    Note (n+1) (parentTerm B) := by
  apply Note.pi
  rintro ⟨_|⟨i, l⟩, p⟩
  · exact Note.const _
  · exact ((for_note hn h i.val.1).eval _).mix
      (Factors.taylor (by omega) (by omega) i.val)

lemma step_note {B : Table c} (hn : c.N+1 ≤ n) (hd : c.D+1 ≤ n) (h : Note n B) :
    Note (n+1) (step B) :=
  Note.pi fun i => ((C_note.eval i).mix (Factors.indicial (by omega))).sub
    (((parent_note hn hd h).eval i).smul (Factors.invd (by omega)))

def beginOrder (c : Config) := max c.N c.D + 1
def order (c : Config) := beginOrder c + (c.D+1)

lemma order_ok : c.N+1 ≤ order c := by unfold order beginOrder; omega

lemma order_lt {v : Rates} (h : Good c v) : order c < c.arity := by
  have := h.deep
  have := h.many
  unfold order beginOrder Config.arity; omega

lemma table_note : Note (order c) (table c) := by
  suffices ∀ i, Note (beginOrder c + i) ((step (c := c))^[i] 0) from this _
  intro i
  induction i with
  | zero => exact Note.const 0
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    apply step_note (n := beginOrder c + i) _ _ ih <;> unfold beginOrder <;> omega

lemma velocity_note : Note (order c) (velocity (c := c)) :=
  vel_note order_ok table_note

/-! Independent of all smoothness: strictly parent-dependent update. -/

def depth (i : Node c) := i.val.length

def level : Tone c → ℕ
  | .lead .. => 0
  | .high i _ _ => depth i.val

def Same (n : ℕ) (v w : Voices c) :=
  ∀ a, level a < n → v a = w a

/-- Modulo the depth filter: if inputs agree at depths < n so do outputs. -/
def Through (n : ℕ) (B D : Table c) : Prop :=
  ∀ (r : Scene c) {v w}, Same n v w → ∀ i, depth i < n → B r v i = D r w i

variable {v w : Voices c} {B D : Table c}

lemma Same.line (h : Same n v w) {dv dw : Voices c} (hd : Same n dv dw) (t : ℝ) :
    Same n (v+t • dv) (w+t • dw) :=
  fun i hi => by simp only [Pi.add_apply, Pi.smul_apply, h i hi, hd i hi]

lemma Same.mono (h : Same n v w) (hle : m ≤ n) : Same m v w := fun i hi => h i (hi.trans_le hle)

lemma Same.C (h : Same n v w) (r : Scene c) (i : Node c) (hi : depth i < n) :
    r.C v i = r.C w i := by
  unfold Scene.C column; split
  · ext1 j
    have e : v.lead j = w.lead j :=
      funext fun k => h (.lead j k) (by simp only [level]; omega)
    simp only [lead, e]
  · rename_i ne
    exact funext fun j => funext fun k => h (.high ⟨i, ne⟩ j k) hi

lemma Through.vel (h : Through m B D) (r : Scene c) (hv : Same m v w) :
    Same m (velOf B r v) (velOf D r w) := by
  rintro (⟨j, i⟩|⟨a, j, i⟩) hl
  · have hi : depth (root c) < m := hl
    dsimp only [velOf, Scene.dt]
    rw [h r hv _ hi, hv.C r _ hi]
    have e (t : ℝ) := (hv.line (dv := 0) (dw := 0) (fun _ _ => rfl) t).C (r.step t) _ hi
    rw [funext e]
  · dsimp only [velOf]
    rw [h r hv a.val hl, hv.C r a.val hl]

lemma Through.more (h : Through n B D) : Through n (more B) (more D) := by
  intro r v w hv i hi
  have e (t : ℝ) := h (r.step t) (hv.line (h.vel r hv) t) i hi
  unfold Kernel.more Scene.dt
  rw [h r hv i hi, funext e]

lemma Through.forOp (h : Through n B D) (o : Op) :
    Through n (forOp B o) (forOp D o) := by
  unfold Kernel.forOp
  have hC : Through n (c := c) Scene.C Scene.C := fun r _ _ hv => hv.C r
  cases o <;> first | exact h.more | exact h | exact hC

lemma Through.parent (h : Through m B D) (r : Scene c) (hv : Same m v w)
    (i : Node c) (hi : depth i ≤ m) :
    parentTerm B r v i = parentTerm D r w i := by
  rcases i with ⟨_|⟨e, l⟩, p⟩
  · rfl
  · rw [parentTerm, parentTerm]
    unfold push
    rw [h.forOp e.val.1 r hv]
    simpa [depth] using hi

lemma Through.step (h : Through n B D) : Through (n+1) (step B) (step D) := by
  intro r v w hv i hi
  unfold Kernel.step
  rw [hv.C r i hi, h.parent r (hv.mono (Nat.le_succ _)) i (by omega)]

lemma iter (n : ℕ) (B D : Table c) : Through n (step^[n] B) (step^[n] D) := by
  induction n with
  | zero => intro _ _ _ _ i hi; omega
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.step

lemma table_eq : table c = step (table c) := by
  have h : Through (c.D+1) (table c) (step (table c)) := by
    unfold table
    rw [← Function.iterate_succ_apply' step (c.D+1), Function.iterate_succ_apply step (c.D+1)]
    exact iter _ _ _
  funext r v i
  exact h r (fun _ _ => rfl) i (Nat.lt_succ_of_le i.length_le)

lemma table_tri : Through n (table c) (table c) := by
  have ht : step^[n] (table c) = table c := Function.IsFixedPt.iterate table_eq.symm n
  rw [← ht]
  exact iter _ _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel
