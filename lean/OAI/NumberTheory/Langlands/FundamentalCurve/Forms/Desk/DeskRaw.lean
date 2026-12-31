module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.JointStock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Small
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory

/-!
# Raw sections from physical inputs

Approximable elements on a fixed word form a closed subspace, a footprint.
Each such element has a unique raw image. This is linear: by joint billing,
the map sends physically convergent sequences on the footprint into
harmonically convergent sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Window

open CategoryTheory Filter Topology TensorProduct

variable {k : Type} [Field k] [Points k] {X : Desk k} (V : X.Window)
  (I : Finset X.pool.I)

/-- Approximants supported on a word. -/
def seeds : Submodule ℚ (Phi V.S) where
  carrier := {p | p ∈ V.toOpen.Pb ∧ V.toOpen.On (X.B.word I) p}
  zero_mem' := ⟨zero_mem _,fun _ _ _ _ => by simp⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1,fun _ f g h => by
    rw [map_add, map_add, ha.2 f g h, hb.2 f g h]⟩
  smul_mem' := fun _ _ ha => ⟨Submodule.smul_mem _ _ ha.1,fun _ f g h => by
    rw [map_smul, map_smul, ha.2 f g h]⟩

lemma turn_seed {p} (hp : p ∈ V.seeds I) : Phi.i p ∈ V.seeds I := by
  refine ⟨?_,fun _ f g h => by rw [Phi.map_i, Phi.map_i, hp.2 f g h]⟩
  obtain ⟨q,e⟩ := hp.1
  exact ⟨Phi.i q, by rw [Phi.map_i, e]⟩

lemma seeds_mono {J} (h : I ≤ J) : V.seeds I ≤ V.seeds J :=
  fun _ hp => ⟨hp.1,fun _ _ _ e => hp.2 _ _ fun _ hx => e _ (X.B.word_mono h hx)⟩

lemma val_i (p) : V.toOpen.val (Phi.i p) = Complex.I • V.toOpen.val p := by
  simp only [Board.Open.val, LinearMap.comp_apply, Phi.map_i, Phi.of_i]

def footprint : Submodule ℚ X.P :=
  ((V.seeds I).map V.toOpen.val).topologicalClosure

lemma closed : IsClosed (V.footprint I : Set X.P) := isClosed_closure

lemma footprint_iff (x) : x ∈ V.footprint I ↔ ∃ p : ℕ → Phi V.S,
    (∀ n, p n ∈ V.seeds I) ∧ Tendsto (fun n => V.toOpen.val (p n)) atTop (𝓝 x) := by
  change x ∈ closure (((V.seeds I).map V.toOpen.val) : Set X.P) ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨_,h,lim⟩
    choose p hp he using h
    exact ⟨p,hp,lim.congr fun n => (he n).symm⟩
  · rintro ⟨p,hp,lim⟩
    exact ⟨_,fun _ => ⟨_,hp _,rfl⟩,lim⟩

lemma footprint_of {p} (hp : p ∈ V.seeds I) :
    V.toOpen.val p ∈ V.footprint I :=
  (V.footprint_iff ..).mpr ⟨fun _ => p,fun _ => hp,tendsto_const_nhds⟩

lemma mono {J} (h : I ≤ J) : V.footprint I ≤ V.footprint J :=
  Submodule.topologicalClosure_mono (Submodule.map_mono (V.seeds_mono I h))

omit [Points k] in
private lemma seq (a : ℝ) : ∃ q : ℕ → ℚ, Tendsto (fun n => (q n : ℝ)) atTop (𝓝 a) := by
  obtain ⟨x,h,lim⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast a)
  choose q hq using h
  exact ⟨q,lim.congr fun n => (hq n).symm⟩

lemma real {x} (h : x ∈ V.footprint I) (a : ℝ) : a • x ∈ V.footprint I := by
  obtain ⟨q,hq⟩ := seq a
  apply (V.closed I).mem_of_tendsto (hq.smul_const x)
  filter_upwards with n
  simpa using! (V.footprint I).smul_mem (q n) h

lemma imag {x} (h : x ∈ V.footprint I) : Complex.I • x ∈ V.footprint I := by
  rw [V.footprint_iff] at h ⊢
  obtain ⟨p,hp,lim⟩ := h
  refine ⟨_,fun n => V.turn_seed I (hp n), ?_⟩
  simpa only [val_i] using lim.const_smul Complex.I

lemma complex {x} (h : x ∈ V.footprint I) (z : ℂ) : z • x ∈ V.footprint I := by
  rw [← Complex.re_add_im z, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  exact add_mem (V.real I h _) (V.real I (V.imag I h) _)

lemma represents (p : ℕ → Phi V.S) (hp : ∀ n, p n ∈ V.seeds I) {x}
    (lim : Tendsto (fun n => V.toOpen.val (p n)) atTop (𝓝 x)) :
    V.toOpen.Represents p x :=
  ⟨⟨_,⟨I,rfl⟩,fun n => (hp n).2⟩, fun n => (hp n).1, lim⟩

lemma mem_D {x} (h : x ∈ V.footprint I) : x ∈ V.toOpen.D := by
  obtain ⟨_,hp,lim⟩ := (V.footprint_iff ..).mp h
  exact (V.represents I _ hp lim).mem

variable {I}

lemma footprint_of_D {x} (hx : x ∈ V.toOpen.D) : ∃ I, x ∈ V.footprint I := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,h⟩ := hx
    obtain ⟨_,⟨I,rfl⟩,hi⟩ := h.written
    exact ⟨I,(V.footprint_iff ..).mpr ⟨a,fun n => ⟨h.pb n,hi n⟩,h.lim⟩⟩
  | zero => exact ⟨∅,zero_mem _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨I,hx⟩ := hx
    obtain ⟨J,hy⟩ := hy
    exact ⟨I ⊔ J, add_mem (V.mono I le_sup_left hx) (V.mono J le_sup_right hy)⟩
  | smul _ _ _ hx =>
    obtain ⟨I,hx⟩ := hx
    exact ⟨_, V.complex I hx _⟩

lemma seeds_of_repr {a x} (h : V.toOpen.Represents a x) : ∃ I, ∀ n, a n ∈ V.seeds I := by
  obtain ⟨_,⟨I,rfl⟩,hi⟩ := h.written
  exact ⟨I,fun n => ⟨h.pb n,hi n⟩⟩

lemma sub_repr {a b x y} (h : V.toOpen.Represents a x) (g : V.toOpen.Represents b y) :
    V.toOpen.Represents (a-b) (x-y) := by
  classical
  obtain ⟨I,hI⟩ := V.seeds_of_repr h
  obtain ⟨J,hJ⟩ := V.seeds_of_repr g
  apply V.represents (I ⊔ J) _ (fun n => sub_mem
    (V.seeds_mono I le_sup_left (hI n)) (V.seeds_mono J le_sup_right (hJ n)))
  simpa using h.lim.sub g.lim

variable [X.Geared] [Points.HeightAPI k] [Points.AccessAPI k]
  [HaveComponent k] [ClockRead k]

lemma witness {x} (hx : x ∈ V.footprint I) :
    ∃ a : Symbol V.dec, V.toOpen.Represents a x ∧ ∀ n, a n ∈ V.seeds I := by
  obtain ⟨a,ha,lim⟩ := (V.footprint_iff ..).mp hx
  have hr := V.represents I _ ha lim
  exact ⟨⟨_,V.symbol hr⟩,hr,ha⟩

lemma represents_D (x : V.toOpen.D) : ∃ a : Symbol V.dec, V.toOpen.Represents a x := by
  obtain ⟨_,h⟩ := V.footprint_of_D x.2
  obtain ⟨_,ha,_⟩ := V.witness h
  exact ⟨_,ha⟩

variable [HaveOmega k]

lemma small_repr {x : ℕ → X.P} (lim : Tendsto x atTop (𝓝 0))
    (a : ℕ → Symbol V.dec) (ha : ∀ i n, a i n ∈ V.seeds I)
    (h : ∀ i, Tendsto (fun n => V.toOpen.val (a i n)) atTop (𝓝 (x i))) :
    V.dec.Small (fun i => Expr.realize (1 ⊗ₜ[ℚ] a i)) := by
  obtain ⟨b,hb,pay⟩ := V.invoice (fun m : ℕ × ℕ => a m.1 m.2)
    (fun _ => (ha _ _).1) (fun _ => (ha _ _).2) zero_lt_one
  apply Deco.Tiny.toSmall
  rw [Deco.tiny_iff]
  refine ⟨_,hb,1,fun i => ‖x i‖+tol i, by simpa using lim.norm.add tendsto_tol, fun i => ?_⟩
  refine Budget.On.affords ⟨_,rfl,Short.of ⟨1,a i,?_,?_,rfl⟩⟩ le_rfl
  · rw [Nat.cast_one]
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    simp
  · have hi : ‖x i‖ < 1*(‖x i‖+tol i) := by simpa using tol_pos i
    exact ((h i).norm.eventually (gt_mem_nhds hi)).mono fun n => pay (i,n) _

lemma zero_repr (a : Symbol V.dec) (ha : V.toOpen.Represents a 0) :
    Expr.realize (1 ⊗ₜ[ℚ] a) = 0 := by
  obtain ⟨_,h⟩ := V.seeds_of_repr ha
  exact (Deco.small_const _).mp
    (V.small_repr tendsto_const_nhds _ (fun _ => h) (fun _ => ha.lim))

private def out (x : V.toOpen.D) : V.dec.O :=
  Expr.realize (1 ⊗ₜ[ℚ] (V.represents_D x).choose)

private lemma out_eq (a : Symbol V.dec) (x : V.toOpen.D) (h : V.toOpen.Represents a x) :
    V.out x = Expr.realize (1 ⊗ₜ[ℚ] a) := by
  rw [out, ← sub_eq_zero, ← map_sub, ← tmul_sub]
  apply V.zero_repr
  have h' := V.sub_repr (V.represents_D x).choose_spec h
  rw [sub_self] at h'
  exact h'

private lemma out_sub (x y : V.toOpen.D) : V.out (x-y) = V.out x - V.out y := by
  obtain ⟨a,ha⟩ := V.represents_D x
  obtain ⟨b,hb⟩ := V.represents_D y
  rw [V.out_eq a x ha, V.out_eq b y hb, ← map_sub, ← tmul_sub]
  exact V.out_eq _ _ (V.sub_repr ha hb)

private def output : V.toOpen.D →+ V.dec.O where
  toFun := V.out
  map_zero' := by simpa using V.out_sub 0 0
  map_add' x y := by rw [← sub_eq_iff_eq_add, ← V.out_sub]; simp

private lemma small_output {x : ℕ → V.toOpen.D} (hx : ∀ i, (x i).val ∈ V.footprint I)
    (lim : Tendsto (fun i => (x i).val) atTop (𝓝 0)) :
    V.dec.Small (fun i => V.output (x i)) := by
  choose a h ha using fun i => V.witness (hx i)
  change V.dec.Small (fun i => V.out (x i))
  simp_rw [fun i => V.out_eq _ _ (h i)]
  exact V.small_repr lim a ha (fun i => (h i).lim)

private lemma output_real (x : V.toOpen.D) (r : ℝ) :
    V.output (r • x) = r • V.output x := by
  obtain ⟨q,hq⟩ := seq r
  obtain ⟨I,hx⟩ := V.footprint_of_D x.2
  let a n := r - q n
  have lim : Tendsto a atTop (𝓝 0) := by simpa using hq.const_sub r
  have h₁ : V.dec.Small (fun n => V.output (a n • x)) :=
    V.small_output (fun _ => V.real I hx _) (by simpa using lim.smul_const x.val)
  have lim' : Tendsto (fun n => ((a n:ℝ):ℂ) • (1 : Complexes V.S)) atTop (𝓝 0) := by
    simpa using lim.ofReal.smul_const (1 : Complexes V.S)
  have h₂ : V.dec.Small (fun n => a n • V.output x) := by
    convert Deco.small_act (V.output x) lim' using 1
    funext n
    rw [map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply, Complex.coe_smul]
  rw [← sub_eq_zero, ← Deco.small_const]
  convert h₁.sub h₂ using 1
  funext n
  let := Module.restrictScalars ℚ ℝ V.dec.O
  unfold a
  rw [sub_smul, map_sub, sub_smul, Rat.cast_smul_eq_qsmul, map_rat_smul,
    Rat.cast_smul_eq_qsmul, sub_sub_sub_cancel_right]

private lemma output_i (x : V.toOpen.D) :
    V.output (Complex.I • x) = Complex.I • V.output x := by
  obtain ⟨a,h⟩ := V.represents_D x
  obtain ⟨I,hI⟩ := V.seeds_of_repr h
  have hr : V.toOpen.Represents (Symbol.i a) (Complex.I • x.val) :=
    V.represents I _ (fun n => V.turn_seed I (hI n)) (by
      simpa only [Symbol.i_apply, val_i] using h.lim.const_smul Complex.I)
  change V.out _ = _ • V.out x
  rw [V.out_eq _ _ hr, V.out_eq _ _ h, ← Expr.realize_i, Expr.i_tmul]

private def exportRaw : V.toOpen.D →ₗ[ℂ] V.dec.O where
  __ := V.output
  map_smul' z x := by
    change V.output (z • x) = z • V.output x
    rw [← Complex.re_add_im z, add_smul, add_smul, map_add, mul_smul, mul_smul]
    simp only [Complex.coe_smul, output_real, output_i]

lemma raw : V.toOpen.Raw where
  repr x := by obtain ⟨_,h⟩ := V.represents_D x; exact ⟨_,h⟩
  symbol := V.symbol
  has := ⟨V.exportRaw,V.out_eq⟩

lemma small_raw {x : ℕ → V.toOpen.D} (hx : ∀ i, (x i).val ∈ V.footprint I)
    (lim : Tendsto (fun i => (x i).val) atTop (𝓝 0)) :
    V.dec.Small (fun i => V.toOpen.raw (x i)) := by
  convert V.small_output hx lim using 1
  funext i
  obtain ⟨a,h⟩ := V.represents_D (x i)
  exact (V.raw.sends a _ h).trans (V.out_eq a _ h).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Window

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

variable {k : Type} [Field k] [Points k] (X : Desk k) [X.Geared]
  [Points.HeightAPI k] [Points.AccessAPI k] [HaveComponent k] [ClockRead k] [HaveOmega k]

lemma working : X.Working where
  raw := ⟨X.whole.raw, fun x h => (X.patch x h).raw, by
    have hm := X.probe.manyUnits X.rat
    have he : X.q = ((Reading.fixed X.eval).price X.probe.meter).q :=
      (X.probe.rational_eval X.rat).ok.q_eq_price hm
    change X.q.IsLCQ
    rw [he]
    exact Trop.Price.q_isLCQ _ hm⟩
