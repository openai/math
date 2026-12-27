module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Watch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.PhasePoly

/-!
# Signals on exact clocks

The inverse Laplace variables used for phases on marked slots.
In addition to tick and stripe, we also use the residual
binary clock (linear phase test) on any watched pair, at an allowed mesh.

No descent or PM precision is used in this file.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

section Base
variable {W V : WX C} {X Y : Daylit W} {x y : W.I} {g : W.α → Ticks}
  {d : W.T} {R : W.arch.Cat}

/-- Enough exact data for clock operations on a pair. -/
structure FieldOfView (X : Daylit W) (x y : W.I) : Prop where
  lit : Sunlit X
  watch : Watches X x y

namespace FieldOfView

variable (v : FieldOfView X x y)

abbrev pane (r : Sample X d R) (i : W.α) :=
  v.lit.pane v.watch r i

lemma resolves (r : Sample X d R) (i : W.α) :
    (v.pane r i).Resolves := v.lit.resolves v.watch ..

lemma bits (r : Sample X d R) (hg : Ticks.Allowed W.b.u g) :
    Bit.Controlled W.b.u (fun i => (v.pane r i).bits (g i)) :=
  (v.lit.controlled v.watch r).bits (g := g) hg

end FieldOfView

/-- The exact residual binary fraction at mesh g, using the positive
wall convention of the clocks. -/
@[no_expose] def sawtooth (X : Daylit W) (x y : W.I) (g : W.α → Ticks) : X ⟶ X :=
  phasePoly X x y g (fun _ => Polynomial.X)

variable (a : FieldOfView X x y) (b : FieldOfView Y x y)

lemma FieldOfView.see_saw (hg : Ticks.Allowed W.b.u g) (r : Sample X d R) (i) :
    r.see i (sawtooth X x y g) = ((a.pane r i).bits (g i)).time := by
  rw [sawtooth,a.lit.see_phasePoly a.watch hg (.variable_ok _),Polynomial.aeval_X]

include a b in
lemma FieldOfView.saw_sat (hg : Ticks.Allowed W.b.u g) (f : Sat X Y d) :
    f.prepend (sawtooth X x y g) = f.append (sawtooth Y x y g) :=
  a.lit.phasePoly_sat a.watch hg (.variable_ok _) b.lit b.watch f

variable {Z : Daylit V} {x' y' : V.I} {K : W.arch.Cat ⥤ V.arch.Cat} [K.Additive]
  {τ : TMap W.T V.T} {ι : V.α → W.α} (c : FieldOfView Z x' y')

include a c in
lemma FieldOfView.saw_txn (G : Txn (Obj.change K) τ X Z)
    (lit : W.arch.Illuminates V.arch ι K) (rays : τ.Rays W.rays V.rays)
    (sx : Sync τ ι x x') (sy : Sync τ ι y y')
    (hg : Ticks.Allowed W.b.u g) (hg' : Ticks.Allowed V.b.u (g ∘ ι)) :
    G.NatRel G (sawtooth X x y g) (sawtooth Z x' y' (g ∘ ι)) :=
  a.lit.phasePoly_txn a.watch hg (.variable_ok _) c.lit c.watch G lit rays sx sy hg' (.variable_ok _)

/-- Binary mesh after reading j prefix bits. -/
def mesh (o : ℝ) (j : ℕ) : Ticks := (grid o).dyadic j

lemma grid_allowed (u o : I → ℝ) : Ticks.Allowed u (grid ∘ o) := by
  constructor
  · exact .const _ 1
  · exact .const _ (grid 0).loss

lemma mesh_allowed (o : I → ℝ) {j : I → ℕ} (hj : Moderate u (fun i => (j i : ℝ))) :
    Ticks.Allowed u (fun i => mesh (o i) (j i)) :=
  (grid_allowed u o).dyadic (n := j) hj

def signal (X : Daylit W) (x y : W.I) : Flavor W.α → (X ⟶ X)
  | .exp b => tick X x - tick X y + tint X b
  | .saw o j => sawtooth X x y (fun i => mesh (o i) (j i))
  | .stripe o => stripe X x y (grid ∘ o)

def Audible (u : I → ℝ) : Flavor I → Prop
  | .exp b => Moderate u b
  | .saw _ j => Moderate u (fun i => (j i : ℝ))
  | .stripe _ => True

lemma Suitable.audible {e : Crossing (hs.wx u)} {F} (h : Suitable P e F) :
    Audible (hs.wx u).b.u F := by
  cases F with
  | exp b => exact h.1.moderate.mono (hs.wx u).b.v_lin.poly
  | saw _ _ => exact h.1.moderate.mono (hs.wx u).b.v_lin.poly
  | stripe _ => exact True.intro

variable {F : Flavor W.α}

include a b in
lemma FieldOfView.signal_sat (h : Audible W.b.u F) (f : Sat X Y d) :
    f.prepend (signal X x y F) = f.append (signal Y x y F) := by
  cases F with
  | saw o j => exact a.saw_sat b (mesh_allowed o (j := j) h) f
  | stripe o =>
    exact a.lit.stripe_sat b.lit a.watch b.watch (grid_allowed _ o) f
  | exp p =>
    rw [signal,signal]
    apply Sat.ext
    intro d₁ d₂ le
    have e₁ := a.lit.tick_sat b.lit a.watch.xmark b.watch.xmark f
    have e₂ := a.lit.tick_sat b.lit a.watch.ymark b.watch.ymark f
    have e₃ := tint_sat a.lit.light a.lit.pm b.lit.pm (a := p) h f
    simp only [Sat.prepend_app, Sat.append_app, NatTrans.app_add, NatTrans.app_sub,
      Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp, Preadditive.comp_sub]
    have read {u : X ⟶ X} {v : Y ⟶ Y} (e : f.prepend u = f.append v) :
        u.app d₁ ≫ f.app d₁ d₂ le = f.app d₁ d₂ le ≫ v.app d₂ :=
      congrArg (fun g => g.app d₁ d₂ le) e
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (read e₁) (read e₂)) (read e₃)

include a b in
lemma FieldOfView.signal_natural (h : Audible W.b.u F) (f : X ⟶ Y) :
    signal X x y F ≫ f = f ≫ signal Y x y F := by
  apply NatTrans.ext; funext d
  have e := a.signal_sat b h (.ofNat f)
  have e' := congrArg (fun g => g.app d d (add_zero _).le) e
  simpa using e'

private lemma Γmap_neg (p : X ⟶ X) : Γmap (-p) = -Γmap p := by
  rw [eq_neg_iff_add_eq_zero, ← Γmap_add, neg_add_cancel, Γmap_zero]

include a c in
lemma FieldOfView.signal_txn (G : Txn (Obj.change K) τ X Z)
    (lit : W.arch.Illuminates V.arch ι K) (rays : τ.Rays W.rays V.rays)
    (sx : Sync τ ι x x') (sy : Sync τ ι y y')
    (h : Audible W.b.u F) (h' : Audible V.b.u (F.reindex ι)) :
    G.NatRel G (signal X x y F) (signal Z x' y' (F.reindex ι)) := by
  cases F with
  | saw o j =>
    exact a.saw_txn c G lit rays sx sy
      (mesh_allowed o (j := j) h) (mesh_allowed (o ∘ ι) (j := j ∘ ι) h')
  | stripe o =>
    exact a.lit.stripe_txn c.lit G lit rays sx sy a.watch c.watch
      (grid_allowed _ o) (grid_allowed _ (o ∘ ι))
  | exp p =>
    rw [Flavor.reindex,signal,signal]
    intro d
    have e₁ := a.lit.tick_txn c.lit G lit rays sx a.watch.xmark c.watch.xmark d
    have e₂ := a.lit.tick_txn c.lit G lit rays sy a.watch.ymark c.watch.ymark d
    have e₃ := tint_txn G lit rays a.lit.light c.lit.light a.lit.pm c.lit.pm (p := p) h h' d
    simp only [sub_eq_add_neg, Γmap_add, Γmap_neg, NatTrans.app_add,NatTrans.app_neg,
      Functor.map_add,Functor.map_neg,Preadditive.add_comp,Preadditive.comp_add,
      Preadditive.neg_comp,Preadditive.comp_neg]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) e₁ (congrArg (- ·) e₂)) e₃

end Base

/-- Does this phase take an exponential? -/
def Flavor.dynamic : Flavor I → Bool
  | .stripe _ => false
  | _ => true

lemma Flavor.dynamic_reindex (F : Flavor I) (r : J → I) :
    (F.reindex r).dynamic = F.dynamic := by cases F <;> rfl

/-- An admissible signal on a marked seam. -/
structure Calibrated (P : Rail u) (e : Crossing (hs.wx u))
    (F : Flavor I) (X : Daylit (hs.wx u)) : Prop where
  ok : Suitable P e F
  view : FieldOfView X e.x e.y
  kill : QSlot.Killed X e.cut

variable {e : Crossing (hs.wx u)} {F : Flavor I} {X : Daylit (hs.wx u)}
  {d : (hs.wx u).T} {R : (hs.wx u).arch.Cat} {o b : I → ℝ} {j : I → ℕ}

namespace Calibrated

abbrev signal (_a : Calibrated P e F X) := Phase.signal X e.x e.y F

abbrev pane (a : Calibrated P e F X) (r : Sample X d R) (i : I) :=
  a.view.pane r i

lemma covers (a : Calibrated P e F X) (r : Sample X d R) (i) :
    (a.pane r i).Covers (e.when i) :=
  a.view.lit.covered e a.kill a.view.watch r i

lemma bit_law (a : Calibrated P e F X) (r : Sample X d R) (i) (g) :
    (a.pane r i).BitLaw (e.when i) ((a.pane r i).bits g) g (fun x y => x-y) :=
  Pane.bit_law (a.view.resolves r i).has (a.covers r i) g

lemma stripe_law (a : Calibrated P e (.stripe o) X) (r : Sample X d R) (i) :
    (a.pane r i).Law (e.when i) (r.see i a.signal)
      (fun x y => lamp (x-y ∈ (grid (o i)).stripe)) :=
  (a.view.lit.stripe_law a.view.watch (g := grid ∘ o) (grid_allowed _ o) r i).restricts (a.covers r i)

lemma see_exp (a : Calibrated P e (.exp b) X) (ho : Range e o)
    (r : Sample X d R) (i) :
    r.see i a.signal =
      (o i + b i) • 1 + ((a.pane r i).bits (mesh (o i) 0)).time := by
  have t := a.view.lit.tick_eq e a.kill a.view.watch r i (grid (o i)) (ho i)
  rw [signal,Phase.signal,r.see_add,t,a.view.lit.see_tint (a := b) a.ok.audible r i,
    show (grid (o i)).h = 1 from rfl, one_smul,mesh,Ticks.dyadic_zero,add_smul]
  exact add_right_comm ..

lemma mesh_F (a : Calibrated P e F X) (o : I → ℝ) :
    Ticks.Allowed (hs.wx u).b.u (fun i => mesh (o i) (F.extra i)) := by
  apply mesh_allowed
  cases F with
  | saw => exact a.ok.audible
  | _ => exact .const _ (0 : ℕ)

lemma see_saw (a : Calibrated P e (.saw o j) X) (r : Sample X d R) (i) :
    r.see i a.signal = ((a.pane r i).bits (mesh (o i) (j i))).time := by
  rw [signal,Phase.signal]
  rw [pane]
  let g : (hs.wx u).α → Ticks := fun i => mesh (o i) (j i)
  have e := a.view.see_saw (g := g) (a.mesh_F o) r i
  dsimp only [g] at e
  exact e

lemma dynamic_formula (a : Calibrated P e F X) (dyn : F.dynamic) (r : Sample X d R) :
    ∃ o u' : I → ℝ, Fits P u' ∧ ∀ i, r.see i a.signal =
      u' i • 1 + ((a.pane r i).bits (mesh (o i) (F.extra i))).time := by
  cases F with
  | exp b =>
    obtain ⟨o,g,h⟩ := a.ok.2
    exact ⟨o,o+b,h,fun i => a.see_exp g r i⟩
  | saw o j =>
    refine ⟨o,0,.zero P,fun i => ?_⟩
    rw [Pi.zero_apply,zero_smul,zero_add,Flavor.extra]
    exact a.see_saw r i
  | stripe => cases dyn

lemma saw_zero (a : Calibrated P e (.saw o 0) X)
    (a' : Calibrated P e (.exp (-o)) X) :
    a.signal = a'.signal := by
  refine a.view.lit.ext_see (fun r i => ?_)
  rw [a'.see_exp a.ok.2, Pi.neg_apply,add_neg_cancel,zero_smul,zero_add]
  exact a.see_saw r i

open BSD.Depth

private lemma wall (o t : ℝ) (j : ℕ) :
    lamp (t ∈ ((mesh o j).dyadic 1).stripe) =
      ((ClockFace.unit o).digit j t).toNat := by
  have e : t ∈ ((mesh o j).dyadic 1).stripe ↔ (ClockFace.unit o).digit j t := by
    rw [ClockFace.digit_eq_true,mesh, ← Ticks.dyadic_add,
      ClockFace.step,ClockFace.unit_width]
    rfl
  rw [e]; cases (ClockFace.unit o).digit j t <;> simp [lamp]

private lemma twice {D : Type*} [Category* D] [Preadditive D] [CostCat D]
    [Linear ℝ D] [CostLinear ℝ D] {X : I → D} {b : ∀ i, Bit (X i)}
    (h : Bit.Controlled u b) (i) :
    (b i).time + (b i).time = ((b i).shift 1).time + (b i).bit 0 := by
  rw [← two_smul ℝ, h.time_shift i 1, Bit.pref_succ, Bit.pref_zero, zero_add,
    Bit.term,Nat.zero_add,smul_add,smul_smul,smul_smul,Bit.mesh,pow_one,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),one_smul,one_smul,add_comm]

lemma double (a : Calibrated P e (.saw o j) X) (a' : Calibrated P e (.saw o (j+1)) X)
    (β : Bool) (hβ : ∀ i t, t ∈ (e.p i).times → (ClockFace.unit (o i)).digit (j i) t = β) :
    a.signal + a.signal = a'.signal + tint X (fun _ => β.toNat) := by
  refine a.view.lit.ext_see (fun r i => ?_)
  rw [r.see_add,r.see_add,a.see_saw,a'.see_saw,a.view.lit.see_tint (.const ..)]
  have h := twice (a.view.bits r (g := fun i => mesh (o i) (j i)) (a.mesh_F o)) i
  rw [Pane.bits_shift] at h
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [Pi.add_apply,Pi.one_apply,mesh,mesh,Ticks.dyadic_add]
  · refine (a.bit_law r i (mesh (o i) (j i)) 0).eq_const (fun x y t => ?_)
    rw [Nat.zero_add,wall,hβ _ _ t]

lemma stripe_eq (a : Calibrated P e (.stripe o) X) {o'}
    (a' : Calibrated P e (.stripe o') X)
    (agree : ∀ i t, t ∈ (e.p i).times →
      (t ∈ (grid (o i)).stripe ↔ t ∈ (grid (o' i)).stripe)) :
    a.signal = a'.signal := by
  refine a.view.lit.ext_see (fun r i =>
    (a.stripe_law r i).eq (a'.stripe_law r i)
      (fun x y h => ?_))
  rw [agree _ _ h]

lemma stripe_full (a : Calibrated P e (.stripe o) X)
    (full : ∀ i, (e.p i).times ⊆ (grid (o i)).stripe) :
    a.signal = 𝟙 _ :=
  a.view.lit.stripe_full (grid_allowed _ _) e a.kill a.view.watch (fun i _ h => full i h)

lemma stripe_void (a : Calibrated P e (.stripe o) X)
    (void : ∀ i, (e.p i).times ⊆ (grid (o i)).stripeᶜ) :
    a.signal = 0 :=
  a.view.lit.stripe_void (grid_allowed _ _) e a.kill a.view.watch (fun i _ h => void i h)

variable {e' e'' : Crossing (hs.wx u)} {b' b'' : I → ℝ}

lemma triangle (a : Calibrated P e (.exp b) X) (a' : Calibrated P e' (.exp b') X)
    (a'' : Calibrated P e'' (.exp b'') X)
    (x : e.x = e''.x) (y : e.y = e'.x) (z : e'.y = e''.y) (sum : b + b' = b'') :
    a.signal + a'.signal = a''.signal := by
  subst b''
  have eT : tint X (b + b') = tint X b + tint X b' :=
    tint_add a.view.lit.light a.view.lit.pm a.ok.audible a'.ok.audible
  simp only [signal,Phase.signal,x,y,z,eT]
  rw [add_add_add_comm,sub_add_sub_cancel]

lemma roundtrip (a : Calibrated P e (.exp b) X) (a' : Calibrated P e' (.exp b') X)
    (x : e.x = e'.y) (y : e.y = e'.x) (sum : b + b' = 0) :
    a.signal + a'.signal = 0 := by
  have eT : tint X (b + b') = tint X b + tint X b' :=
    tint_add a.view.lit.light a.view.lit.pm a.ok.audible a'.ok.audible
  rw [sum] at eT
  simp only [signal,Phase.signal,x,y]
  rw [add_add_add_comm,sub_add_sub_cancel,sub_self,zero_add, ← eT]
  exact tint_zero a.view.lit.light a.view.lit.pm

lemma plus (a : Calibrated P e (.exp b) X) (a' : Calibrated P e (.exp b') X)
    (t : ℝ) (hb : ∀ i, b i + t = b' i) :
    a.signal + tint X (fun _ => t) = a'.signal := by
  simp only [signal,Phase.signal]
  rw [add_assoc, ← tint_add a.view.lit.light a.view.lit.pm (a := b) a.ok.audible (.const ..)]
  rw [← funext hb]
  rfl

lemma central (a : Calibrated P e F X) {Y} (b : Calibrated P e' F Y)
    (x : e.x = e'.x) (y : e.y = e'.y) (f : Sat X Y d) :
    f.prepend a.signal = f.append b.signal := by
  have v := b.view; rw [← x,← y] at v
  unfold signal
  rw [← x,← y]
  exact a.view.signal_sat v a.ok.audible f

lemma comm (a : Calibrated P e F X) (f : X ⟶ X) :
    a.signal ≫ f = f ≫ a.signal :=
  a.view.signal_natural a.view a.ok.audible f

end Calibrated

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
