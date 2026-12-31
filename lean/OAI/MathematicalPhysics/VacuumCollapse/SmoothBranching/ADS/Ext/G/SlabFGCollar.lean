module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFGWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Grade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
Inversion of the gauge and tangential operators in the narrow collar;
propagation of the constraints; comparison at the indicial roots.

# Indicial solver in a collar

In a collar (z of price ℓ, strictly better than the cost r for tangential
derivatives), solve the radial gauge equations and the tangential Einstein
equations. We work with fields weighted by powers of z; 'rain' bookkeeping
divides by powers of z. Approximate inversion by the indicial operator gains
ℓ-r, so we get exact inversion via a contraction (Neumann series). In
particular neither high cost of the mesh in the normal direction nor low
regularity of an approximate solution is a problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealLinear

section
namespace SlabFG

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

variable {d : Day} {l : Lace} {s : Set (KV 4)} {x : KV 4} {p q ℓ : ℝ}

structure Bay (d : Day) (l : Lace) (s : Set (KV 4)) (ℓ : ℝ) : Prop
    extends Reach d l s, Zone l s where
  gap : l.r < ℓ
  priceZ ⦃x : _⦄ : x ∈ s → Price ℓ (z x)

omit [Zoom] in
theorem ladder (P : ℝ → Prop) {lo hi δ : ℝ} (pos : 0 < δ)
    (start : P lo) (le : lo ≤ hi)
    (step : ∀ a ∈ Icc lo hi, P a → ∀ b ∈ Icc a hi, b ≤ a + δ → P b) :
    P hi := by
  let p (n : ℕ) := min hi (lo + n * δ)
  have mem (n : ℕ) : p n ∈ Icc lo hi := ⟨le_min le
    (le_add_of_nonneg_right (mul_nonneg (by positivity) pos.le)), min_le_left ..⟩
  have all (n : ℕ) : P (p n) := by
    induction n with
    | zero => simpa [p, le] using start
    | succ n ih =>
      have eqn : p (n+1) = min hi (lo + n * δ + δ) := by
        simp only [p, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
      refine step _ (mem n) ih _ ⟨?_, (mem _).2⟩ ?_ <;>
        rw [eqn] <;> unfold p <;> rlinear [pos]
  obtain ⟨n, hn⟩ := Archimedean.arch (hi-lo) pos
  rw [nsmul_eq_mul] at hn
  exact (show p n = hi from min_eq_left (by rlinear [hn])) ▸ all n

omit [Zoom] in
theorem boost (P : ℝ → Prop) {δ : ℝ} (pos : 0 < δ) (start : P p)
    (step : ∀ a, P a → ∀ b, b ≤ q → b ≤ a + δ → P b) :
    P q := by
  rcases le_total p q with pq|pq
  · exact ladder P pos start pq fun a _ ha b hb => step a ha b hb.2
  · exact step _ start _ le_rfl (by rlinear [pq, pos])

section
variable {A A₀ : Type} [Reps A A₀]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

/-- Relational fixed point in a price ball, modulo equality on the region. -/
theorem servo (P : Pad A) (T : (A → B) → (A → B) → Prop)
    {δ : ℝ} (pos : 0 < δ)
    (run : ∀ x, Fringe P p x → ∃ y, Fringe P p y ∧ T x y)
    (gain : ∀ x x' y y', Fringe P p x → Fringe P p x' →
      Fringe P p y → Fringe P p y' → T x y → T x' y' →
      ∀ a, Fringe P a (x-x') → Fringe P (a+δ) (y-y')) :
    ∃ x y, Fringe P p x ∧ Fringe P p y ∧ T x y ∧ EqOn x y P.s := by
  let M : Grade (A → B) := ⟨Fringe P, .zero, Fringe.sub, Fringe.mono⟩
  have complete : M.Complete := Grade.complete_fields P.s id
    (fun _ _ _ => rfl) Function.surjective_id
    (fun _ _ h _ => Fringe.price h) fun _ _ h => Fringe.limit h
  choose! f hf t using run
  have pulls : Pulls M f p δ := fun a _ x x' hx hx' =>
    gain x x' _ _ hx hx' (hf x hx) (hf x' hx') (t x hx) (t x' hx') a
  obtain ⟨x, hx, e⟩ := pulls.fix pos complete (hf 0 .zero)
  exact ⟨x, f x, hx, hf x hx, t x hx, fun _ ha => eq_of_price fun q =>
    Fringe.price (e q) ha⟩

end

variable {n : ℕ}

section
variable {B : Type} [Prices B] {f g : KV 4 → B}

theorem Rain.congr (r : Rain s n p f) (e : EqOn f g s) : Rain s n p g :=
  fun x hx a ha => e hx ▸ r x hx a ha

theorem Rain.mono (r : Rain s n p f) (le : q ≤ p) : Rain s n q f :=
  fun x hx a ha => (r x hx a ha).mono (by rlinear [le])

theorem Brim.level_rain (h : Brim l s) (r : Rain s n p f)
    (hx : x ∈ s) {a : ℝ} (ha : ExactPrice a (z x)) : Level l x (p+n*a) f :=
  fun y d e => r y (h.cl hx d) a (e.symm ▸ ha)

variable [AddCommGroup B] [PriceGroup B]

theorem Rain.sub (r : Rain s n p f) (t : Rain s n p g) : Rain s n p (f-g) :=
  fun x hx a ha => (r x hx a ha).sub (t x hx a ha)

theorem rain_zero : Rain s n p (0 : KV 4 → B) :=
  fun _ _ _ _ => .zero

end

section
variable {B : Type} [AddCommGroup B] [Module K B] {f g : KV 4 → B}

theorem coat_sub (n : ℕ) (f g : KV 4 → B) : coat n (f-g) = coat n f - coat n g :=
  funext fun _ => smul_sub _ _ _

theorem coat_congr (n : ℕ) (e : EqOn f g s) : EqOn (coat n f) (coat n g) s :=
  fun _ hx => by rw [coat, coat, e hx]

variable [Prices B] [Arcs B] [Cart B] {R : Type} [Reps B R]

theorem rain_coat (hf : Fringe (l.pad s) p f) (n : ℕ) : Rain s n p (coat n f) :=
  fun _ hx _ ha => ((ha.pow n).price.smul (hf.price hx)).mono (add_comm ..).le

variable [Tools]

theorem Rain.est (r : Rain s n q (coat n f)) (h : Brim l s) (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) q f := by
  refine h.reprice_off hf fun x hx hz => ?_
  obtain ⟨a, ha⟩ := exists_exact hz
  have b := (ha.pow n).inv.price.smul (r x hx a ha)
  rw [coat, inv_smul_smul₀ (ha.pow n).ne_zero] at b
  exact b.mono (by rlinear [])

omit [Reps B R] in
theorem locally_rad : Local (rad (B := B)) x where
  congr _ e := difZ_congr e _
  add hf hg := ((hf.hasDifZ _).add (hg.hasDifZ _)).difZ
  smul hf c := ((hf.hasDifZ _).const_smul c).difZ

omit [Reps B R] in
theorem locally_step (c : K) : Local (step (B := B) c) x where
  congr hf e := by
    unfold step eul
    rw [locally_rad.congr hf e, Cal.hood_self e]
  add hf hg := by
    unfold step eul
    rw [locally_rad.add hf hg, Pi.add_apply, smul_add, smul_add, add_add_add_comm]
  smul hf a := by
    unfold step eul
    rw [locally_rad.smul hf a, Pi.smul_apply, smul_add, smul_comm _ a, smul_comm c a]

variable [AddCommGroup R] [Module ℝ R] [RepsCart B R]

theorem Zone.step_est (h : Zone l s) (hn : 0 < n) (hf : Fringe (l.pad s) p f)
    (hs : Fringe (l.pad s) q (step n f)) : Fringe (l.pad s) q f :=
  (fr_soak h hs n).congr (soak_step h hf hn)

end

section
variable {A A₀ : Type} [Reps A A₀]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]
variable {P : Pad A} {f g : A → B}

/-- Like Fringe.sub, in Pi spelling. -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe.zminus (hf : Fringe P p f) (hg : Fringe P p g) :
    Fringe P p (f-g) := hf.sub hg

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe.zplus (hf : Fringe P p f) (hg : Fringe P p g) :
    Fringe P p (f+g) := hf.add hg

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe.zsum (hf : Fringe P p f) (hg : Fringe P q g) :
    Fringe P (min p q) (f+g) :=
  (hf.mono (min_le_left ..)).zplus (hg.mono (min_le_right ..))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe.zdif (hf : Fringe P p f) (hg : Fringe P q g) :
    Fringe P (min p q) (f-g) :=
  (hf.mono (min_le_left ..)).zminus (hg.mono (min_le_right ..))

end

/-! ## Two positive indicial weights (normal and tangential) -/

def along (v : Arrow) (x : KV 4) := bar (inward x) *ᵥ v x
def duo (n : ℕ) (c : K) (v : Arrow) (x : KV 4) := step n v x + c • along v x

variable [Tools] {v w : Arrow}

theorem locally_duo (n : ℕ) (c : K) : Local (duo n c) x where
  congr hv e := by unfold duo along; rw [(locally_step _).congr hv e, Cal.hood_self e]
  add hv hw := by
    unfold duo along
    rw [(locally_step _).add hv hw, Pi.add_apply, Matrix.mulVec_add, smul_add, add_add_add_comm]
  smul hv a := by
    unfold duo along
    rw [(locally_step _).smul hv a, Pi.smul_apply, Matrix.mulVec_smul, smul_comm c a, smul_add]

namespace Brim
open scoped TensorLinear

variable (h : Brim l s)
include h

theorem fr_along (hv : Fringe (l.pad s) p v) : Fringe (l.pad s) p (along v) :=
  ((fr_bar h.fr_inward).mulVec hv).zleft

theorem idem (hx : x ∈ s) (a : KV 4) :
    bar (inward x) *ᵥ (bar (inward x) *ᵥ a) = bar (inward x) *ᵥ a := by
  tensor_linear unfolding [bar] [inward_dot (h.exact hx)]

theorem step_along (hx : x ∈ s) (hv : Fringe (l.pad s) p v) (c : K) :
    step c (along v) x = bar (inward x) *ᵥ step c v x := by
  have e : rad (along v) x = bar (inward x) *ᵥ rad v x :=
    rad_linear (L := fun e a => bar e *ᵥ a) (h.exact hx)
      ⟨Matrix.mulVec_add _, fun _ _ => Matrix.mulVec_smul ..⟩
      (fun _ _ ha => (((fr_bar h.fr_inward).price hx).mulVec ha).mono (zero_add _).ge)
      (hv.holAt h.cozy hx)
  rw [step, eul, e, step, eul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rfl

theorem fr_duo (hv : Fringe (l.pad s) p v) (n : ℕ) {c : K} (hc : Price 0 c) :
    Fringe (l.pad s) (p - l.fee) (duo n c v) :=
  (fr_step h hv (.natCast n)).add
    (((Fringe.const hc).smul (h.fr_along hv)).mono (by rlinear [h.fit.fee]))

end Brim

namespace Zone
variable (h : Zone l s) {m : ℕ} {c : K}
include h

theorem duo_est (hn : 0 < n) (hm : 0 < m) (e : (m : K) = n + c)
    (hv : Fringe (l.pad s) p v) (hd : Fringe (l.pad s) q (duo n c v)) :
    Fringe (l.pad s) q v := by
  have hc : Price 0 c := (show (m:K)-n = c by rw [e, add_sub_cancel_left]) ▸
    (Price.natCast m).sub (Price.natCast n)
  have b : Fringe (l.pad s) q (along v) := by
    refine h.step_est hm (h.fr_along hv) ((h.fr_along hd).congr fun x hx => ?_)
    rw [h.step_along hx hv, along, duo, along, Matrix.mulVec_add,
      Matrix.mulVec_smul, h.idem hx, step, e, step, add_smul,
      ← add_assoc, Matrix.mulVec_add _ (_ + _) _, Matrix.mulVec_smul _ c]
  refine h.step_est hn hv ((hd.sub ((Fringe.const hc).smul b).zleft).congr fun x _ => ?_)
  exact add_sub_cancel_right ..

theorem duo_solve (hn : 0 < n) (hm : 0 < m) (e : (m : K) = n + c)
    (hv : Fringe (l.pad s) p v) :
    ∃ w, Fringe (l.pad s) p w ∧ EqOn (duo n c w) v s := by
  -- Shape the soak-m solution to live in tangential component.
  have a := fr_soak h hv n
  have b := fr_soak h hv m
  have d := h.fr_along (b.zminus a)
  refine ⟨_, a.zplus d, fun x hx => ?_⟩
  have f := step_soak h hv hm hx
  rw [e, step, add_smul, ← add_assoc, ← step] at f
  rw [duo, (locally_step _).add (a.holAt h.cozy hx) (d.holAt h.cozy hx),
    h.step_along hx (b.zminus a),
    (locally_step _).sub (b.holAt h.cozy hx) (a.holAt h.cozy hx),
    step_soak h hv hn hx, along, Pi.add_apply, along, Pi.sub_apply,
    Matrix.mulVec_add, h.idem hx, Matrix.mulVec_sub _ (soak m v x),
    add_sub_cancel, ← Matrix.mulVec_smul, add_assoc, ← Matrix.mulVec_add,
    sub_add_eq_add_sub, f, sub_self, Matrix.mulVec_zero, add_zero]

end Zone

/-! ## Gauge solution -/

def skid (d : Day) (n : ℕ) (v : Arrow) :=
  grab d (coat n v) - coat n (duo n 1 v)

namespace Bay

variable (h : Bay d l s ℓ)
include h

theorem fr_skid (hv : Fringe (l.pad s) p v) (n : ℕ) :
    Fringe (l.pad s) (p - l.fee) (skid d n v) :=
  (h.fr_grab (fr_coat h.toBrim hv n)).zminus
    (fr_coat h.toBrim (h.fr_duo hv n Price.one) n)

theorem skid_sub (hv : Fringe (l.pad s) p v) (hw : Fringe (l.pad s) q w) (n : ℕ) :
    EqOn (skid d n (v-w)) (skid d n v - skid d n w) s := by
  intro x hx
  have a := hv.holAt h.cozy hx
  have b := hw.holAt h.cozy hx
  unfold skid
  simp only [Pi.sub_apply]
  rw [coat_sub, (locally_grab d).sub (hol_coat (h.exact hx) a n) (hol_coat (h.exact hx) b n),
    coat, (locally_duo _ _).sub a b, smul_sub, sub_sub_sub_comm]
  rfl

theorem skid_gain (hv : Fringe (l.pad s) p v) (n : ℕ) :
    Rain s n (p + (ℓ-l.r)) (skid d n v) := by
  intro x hx a ha
  have b := h.sharp_grab hx (fr_coat h.toBrim hv n) ha.price
    (h.level_rain (rain_coat hv n) hx ha)
  rw [eul_coat (h.exact hx) (hv.holAt h.cozy hx), coat, coat,
    Matrix.mulVec_smul, ← smul_add] at b
  rw [skid, Pi.sub_apply, coat, duo, one_smul]
  exact b.mono (by rlinear [(h.priceZ hx).le ha.low])

theorem duo_est (hn : 0 < n) (hv : Fringe (l.pad s) p v)
    (r : Rain s n q (coat n (duo n 1 v))) : Fringe (l.pad s) q v :=
  h.toZone.duo_est hn (Nat.succ_pos _) (Nat.cast_succ n) hv
    (r.est h.toBrim (h.fr_duo hv n Price.one))

theorem grab_est (hn : 0 < n) (hv : Fringe (l.pad s) p v)
    (r : Rain s n q (grab d (coat n v))) : Fringe (l.pad s) q v := by
  refine boost (fun a => Fringe (l.pad s) a v) (sub_pos.mpr h.gap) hv
    fun _ ha _ le₁ le₂ => h.duo_est hn hv ?_
  have b := (r.mono le₁).sub ((h.skid_gain ha n).mono le₂)
  rwa [skid, sub_sub_cancel] at b

theorem grab_solve (hn : 0 < n) (hv : Fringe (l.pad s) p v) :
    ∃ w : Arrow, Fringe (l.pad s) p w ∧ EqOn (grab d (coat n w)) (coat n v) s := by
  have pos := sub_pos.mpr h.gap
  let T (a b : Arrow) := EqOn (coat n (duo n 1 b)) (coat n v - skid d n a) s
  refine (servo (p := p) (l.pad s) T pos ?_ ?_).imp ?done
  case done =>
    rintro a ⟨b, ha, _, t, e⟩
    refine ⟨ha, fun x hx => ?_⟩
    have k := t hx
    rw [coat, ← (locally_duo _ _).eq h.toBrim ha hx e,
      ← coat, Pi.sub_apply, skid, Pi.sub_apply] at k
    rw [eq_sub_iff_add_eq, add_sub_cancel] at k
    exact k
  · intro a ha
    obtain ⟨e₁, f⟩ := coat_peel h.toZone ((fr_coat h.toBrim hv n).zdif (h.fr_skid ha n))
      ((rain_coat hv n).sub ((h.skid_gain ha n).mono (by rlinear [pos])))
    obtain ⟨b, hb, e₂⟩ := h.duo_solve hn (Nat.succ_pos _) (Nat.cast_succ n) f
    exact ⟨b, hb, (coat_congr n e₂).trans e₁⟩
  · intro a a' b b' ha ha' hb hb' t t' q sub
    refine h.duo_est hn (hb.zminus hb') ?_
    refine (rain_zero.sub (h.skid_gain sub n)).congr fun x hx => ?_
    rw [Pi.sub_apply, Pi.zero_apply, h.skid_sub ha ha' n hx, Pi.sub_apply, coat,
      (locally_duo _ _).sub (hb.holAt h.cozy hx) (hb'.holAt h.cozy hx),
      smul_sub, ← coat, ← coat, t hx, t' hx, Pi.sub_apply, Pi.sub_apply,
      sub_sub_sub_cancel_left, zero_sub, neg_sub]

theorem grab_unique (hn : 0 < n) (hv : Fringe (l.pad s) p v) (hw : Fringe (l.pad s) q w)
    (e : EqOn (grab d (coat n v)) (grab d (coat n w)) s) : EqOn v w s := by
  intro x hx
  refine eq_of_price fun a => (h.grab_est (q := a) hn (hv.zdif hw) ?_).price hx
  rw [coat_sub]
  exact rain_zero.congr fun y hy => by
    rw [(locally_grab d).sub ((fr_coat h.toBrim hv n).holAt h.cozy hy)
      ((fr_coat h.toBrim hw n).holAt h.cozy hy), e hy, sub_self, Pi.zero_apply]

end Bay

/-! ## Tangential solution -/

def lead (f : Field4) := step 4 (rad f)
def skid₂ (d : Day) (f : Field4) := test d (coat 3 f) - coat 4 (lead f)

structure Balanced (l : Lace) (s : Set (KV 4)) (ℓ p : ℝ) (f : Field4) : Prop where
  base : Fringe (l.pad s) p f
  slope : Fringe (l.pad s) (p-ℓ) (rad f)

def Trace (s : Set (KV 4)) (c : K) (f g : Field4) :=
  ∀ x ∈ s, z x = c → f x = g x

variable {f g : Field4} {c : K}

def plane (f : Field4) (x : KV 4) := plaque (inward x) (f x)

namespace Levelled
omit [Tools]

theorem zero : Levelled s 0 := fun _ _ => .zero
theorem sub (hf : Levelled s f) (hg : Levelled s g) : Levelled s (f-g) :=
  fun x hx => (hf x hx).sub (hg x hx)
theorem congr (hf : Levelled s f) (e : EqOn f g s) : Levelled s g :=
  fun x hx => e hx ▸ hf x hx
theorem coated (hf : Levelled s f) (n : ℕ) : Levelled s (coat n f) :=
  fun x hx => (hf x hx).smul _
theorem planed (hf : Levelled s f) : EqOn (plane f) f s :=
  fun x hx => (hf x hx).plaque

end Levelled

omit [Tools] in
theorem plane_sub (f g : Field4) : plane (f-g) = plane f - plane g :=
  funext fun _ => (plaque_linear _).map_sub ..

omit [Tools] in
theorem plane_coat (f : Field4) (n : ℕ) : plane (coat n f) = coat n (plane f) :=
  funext fun _ => (plaque_linear _).map_smul ..

namespace Brim

variable (h : Brim l s)
include h

theorem lev_plane (f : Field4) : Levelled s (plane f) :=
  fun _ hx => flat_plaque (inward_dot (h.exact hx)) _

theorem fr_plane (hf : Fringe (l.pad s) p f) : Fringe (l.pad s) p (plane f) :=
  h.fr_plaque hf

theorem rad_plane (hf : Fringe (l.pad s) p f) : EqOn (rad (plane f)) (plane (rad f)) s :=
  fun _ hx => h.rad_plaque hf hx

theorem lead_plane (hf : Fringe (l.pad s) p f) :
    EqOn (lead (plane f)) (plane (lead f)) s := by
  intro x hx
  rw [lead, step, eul, h.rad_congr (h.rad_plane hf) hx,
    h.rad_plane (fr_rad h hf) hx, h.rad_plane hf hx]
  unfold plane
  rw [lead, step, eul, (plaque_linear _).map_add, (plaque_linear _).map_smul,
    (plaque_linear _).map_smul]

theorem lev_lead (hf : Fringe (l.pad s) p f) (lev : Levelled s f) :
    Levelled s (lead f) :=
  let a := lev.rad h hf
  let b := a.rad h (fr_rad h hf)
  fun x hx => ((b x hx).smul _).add ((a x hx).smul _)

theorem rad_sub {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {R : Type} [Reps B R] {f g : KV 4 → B}
    (hf : Fringe (l.pad s) p f) (hg : Fringe (l.pad s) q g) :
    EqOn (rad (f-g)) (rad f - rad g) s :=
  fun _ hx => locally_rad.sub (hf.holAt h.cozy hx) (hg.holAt h.cozy hx)

theorem lead_sub (hf : Fringe (l.pad s) p f) (hg : Fringe (l.pad s) q g) :
    EqOn (lead (f-g)) (lead f - lead g) s :=
  fun _ hx =>
    ((locally_step 4).eq h (fr_rad h (hf.zdif hg)) hx (h.rad_sub hf hg)).trans
      ((locally_step 4).sub ((fr_rad h hf).holAt h.cozy hx) ((fr_rad h hg).holAt h.cozy hx))

end Brim

theorem set_set (hx : ExactPrice 0 (srad x)) {c : K} (hc : c < K.pi/2) (t : K) :
    setZ t (setZ c x) = setZ t x := by
  have pos := srad_pos_of_exact hx
  rw [show t = c + (t-c) from (add_sub_cancel ..).symm,
    setZ_add x]
  rw [show c + (t-c) = z (setZ c x) + (t-c) by rw [z_setZ pos hc],
    setZ_line, dr_setZ pos hc]

theorem rad_set {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (hx : ExactPrice 0 (srad x)) (c : K) (f : KV 4 → B) :
    rad (f ∘ setZ c) x = 0 := by
  rw [rad, ← difZ_const (f (setZ c x)) x (inward x)]
  exact difZ_congr_line ((set_line hx).mono fun _ e => congrArg f (e c))

namespace Bay

variable (h : Bay d l s ℓ)
include h

theorem fr_depth : Fringe (l.pad s) ℓ z := h.fr_z.reprice h.priceZ

theorem fr_prim (hf : Fringe (l.pad s) (p-ℓ) f) : Fringe (l.pad s) p (prim f) :=
  (h.fr_depth.smul (fr_soak h.toZone hf 1)).mono (by rlinear [])

theorem anchor_est (hc : Anchor s c) (hf : Fringe (l.pad s) p f)
    (hr : Fringe (l.pad s) (q-ℓ) (rad f)) (ha : ∀ x ∈ s, z x = c → Price q (f x)) :
    Balanced l s ℓ q f := by
  have b := h.fr_prim hr
  refine ⟨hf.reprice fun x hx => ?_, hr⟩
  have j := hc.set hx
  have a := prim_rad h.toZone hf j
  rw [atWall, set_set (h.exact hx) hc.lt] at a
  have k := ((b.price hx).sub (b.price j)).add (ha _ j (h.z_set hx hc))
  rwa [prim_rad h.toZone hf hx, a, sub_sub_sub_cancel_right, sub_add_cancel] at k

theorem lead_est (hc : Anchor s c) (hf : Fringe (l.pad s) p f)
    (hl : Fringe (l.pad s) (q-ℓ) (lead f)) (ha : ∀ x ∈ s, z x = c → Price q (f x)) :
    Balanced l s ℓ q f :=
  h.anchor_est hc hf (h.step_est (by decide : 0 < 4) (fr_rad h.toBrim hf) hl) ha

theorem lead_solve (hc : Anchor s c) (hf : Fringe (l.pad s) (p-ℓ) f)
    (hg : Fringe (l.pad s) p g) (lev : Levelled s g) :
    ∃ u, Balanced l s ℓ p u ∧ Levelled s u ∧ Trace s c u g ∧ EqOn (lead u) (plane f) s := by
  let a := prim (soak 4 f)
  let b := (a - g) ∘ setZ c
  have t := fr_soak h.toZone hf 4
  have ha : Fringe (l.pad s) p a := h.fr_prim t
  have hb : Fringe (l.pad s) p b := (ha.zminus hg).comp (h.map_set hc)
  have e : EqOn (rad (a-b)) (soak 4 f) s := by
    intro x hx
    rw [h.rad_sub ha hb hx, Pi.sub_apply, show rad b x = 0 from rad_set (h.exact hx) .., sub_zero]
    exact rad_prim h.toZone t hx
  have k : EqOn (lead (a-b)) f s := by
    intro x hx
    rw [lead, ← (locally_step 4).eq h.toBrim t hx e.symm]
    exact step_soak h.toZone hf (by decide : 0 < 4) hx
  have j := ha.zminus hb
  refine ⟨_, ⟨h.fr_plane j, (h.fr_plane (t.congr e.symm)).congr (h.rad_plane j).symm⟩,
    h.lev_plane _, ?_, (h.lead_plane j).trans fun x hx => congrArg (plaque (inward x)) (k hx)⟩
  intro x hx eq
  unfold plane b
  rw [Pi.sub_apply, Function.comp_apply, ← eq, setZ_self, Pi.sub_apply, sub_sub_cancel]
  exact (lev x hx).plaque

end Bay

omit [Tools] in
theorem price_four : Price 0 (4 : K) := Price.natCast 4

namespace Brim

variable (h : Brim l s)
include h

theorem fr_lead (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p - l.c - l.fee) (lead f) :=
  fr_step h (fr_rad h hf) price_four

theorem eul_step (hf : Fringe (l.pad s) p f) (hx : x ∈ s) :
    eul (step (-3) f) x = ind f x := by
  have a := (fr_eul h hf).holAt h.cozy hx
  have b := hf.holAt h.cozy hx
  have d : rad (eul f) x = step 1 (rad f) x :=
    rad_one (h.exact hx) ((fr_rad h hf).holAt h.cozy hx)
  have c : HolAt ((-3 : K) • f) x := (HolAt.const (-3:K)).smul b
  rw [show step (-3) f = eul f + (-3 : K) • f from rfl, eul,
    locally_rad.add a c, locally_rad.smul b, d, step, eul, ind, second, eul]
  module

theorem ind_coat (hf : Fringe (l.pad s) p f) :
    EqOn (ind (coat 3 f)) (coat 4 (lead f)) s := by
  have e : EqOn (step (-3) (coat 3 f)) (coat 4 (rad f)) s := by
    intro x hx
    rw [step, eul_coat (h.exact hx) (hf.holAt h.cozy hx), coat, step, eul, coat, coat]
    norm_num
    module
  intro x hx
  rw [← h.eul_step (fr_coat h hf 3) hx, eul, h.rad_congr e hx, ← eul,
    eul_coat (h.exact hx) ((fr_rad h hf).holAt h.cozy hx)]
  rfl

end Brim

namespace Bay

variable (h : Bay d l s ℓ)
include h

theorem skid₂_gain (hf : Balanced l s ℓ p f) (lev : Levelled s f) :
    Rain s 4 (p-l.r) (skid₂ d f) := by
  have rain : Rain s 2 p (rad (coat 3 f)) := by
    have b : Fringe (l.pad s) p (step (2+1) f) :=
      ((h.fr_depth.smul hf.slope).mono (show p ≤ _ by rlinear [])).add
        ((Fringe.const (price_two.add Price.one)).smul hf.base).zleft
    refine (rain_coat b 2).congr fun _ hx => ?_
    exact (rad_coat (h.exact hx) (hf.base.holAt h.cozy hx) 2).symm
  intro x hx a ha
  rw [skid₂, Pi.sub_apply, ← h.ind_coat hf.base hx]
  exact (h.sharp_test hx (fr_coat h.toBrim hf.base 3) (lev.coated _) ha.price
    (h.level_rain (rain_coat hf.base _) hx ha) (h.level_rain rain hx ha)
    (by push_cast; rlinear [h.gap, (h.priceZ hx).le ha.low])
    (by push_cast; rlinear [])).mono (by push_cast; rlinear [])

theorem fr_skid₂ (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (min (p - 2*l.fee) (p - l.c - l.fee)) (skid₂ d f) :=
  (h.fr_test (fr_coat h.toBrim hf 3)).zdif (fr_coat h.toBrim (h.fr_lead hf) 4)

theorem lev_test (hf : Fringe (l.pad s) p f) (lev : Levelled s f) :
    Levelled s (test d f) :=
  fun _ hx => h.flat_test (h.sub hx) (h.sym hf (fun x hx => (lev x hx).symm) hx)

theorem lev_skid₂ (hf : Fringe (l.pad s) p f) (lev : Levelled s f) :
    Levelled s (skid₂ d f) :=
  (h.lev_test (fr_coat h.toBrim hf 3) (lev.coated _)).sub
    ((h.lev_lead hf lev).coated _)

theorem skid₂_sub (hf : Fringe (l.pad s) p f) (hg : Fringe (l.pad s) q g) :
    EqOn (skid₂ d (f-g)) (skid₂ d f - skid₂ d g) s := by
  intro x hx
  simp only [skid₂, Pi.sub_apply, coat_sub]
  rw [(locally_test d).sub ((fr_coat h.toBrim hf 3).holAt h.cozy hx)
    ((fr_coat h.toBrim hg 3).holAt h.cozy hx), coat, h.lead_sub hf hg hx,
    Pi.sub_apply, smul_sub, sub_sub_sub_comm]
  rfl

theorem test_est (hc : Anchor s c) (hf : Fringe (l.pad s) p f) (lev : Levelled s f)
    (r : Rain s 4 (q-ℓ) (test d (coat 3 f))) (ha : ∀ x ∈ s, z x = c → Price q (f x)) :
    Balanced l s ℓ q f := by
  have start : Balanced l s ℓ (p-l.c) f :=
    ⟨hf.mono (by rlinear [h.fit.rc, h.fit.r0]),
      (fr_rad h.toBrim hf).mono (by rlinear [h.fit.r0, h.gap])⟩
  refine boost (fun a => Balanced l s ℓ a f) (sub_pos.mpr h.gap) start
    fun t ht a aq le => h.lead_est hc hf ?_ fun x hx e => (ha x hx e).mono aq
  have b := (r.mono (sub_le_sub_right aq ℓ)).sub
    ((h.skid₂_gain ht lev).mono (by rlinear [le]))
  rw [skid₂, sub_sub_cancel] at b
  exact b.est h.toBrim (h.fr_lead hf)

/-- Tangential solution with one prescribed value of the uncoated field. -/
theorem test_solve (hc : Anchor s c) (hf : Fringe (l.pad s) (p-ℓ) f)
    (hg : Fringe (l.pad s) p g) (lf : Levelled s f) (lg : Levelled s g) :
    ∃ u, Balanced l s ℓ p u ∧ Levelled s u ∧ Trace s c u g ∧
      EqOn (test d (coat 3 u)) (coat 4 f) s := by
  let T (a b : Field4) := ∃ u, Balanced l s ℓ p u ∧ Levelled s u ∧ Trace s c u g ∧
    EqOn (lead u) (plane a) s ∧ EqOn (coat 4 b) (coat 4 f - skid₂ d u) s
  refine (servo (p := p-ℓ) (l.pad s) T (sub_pos.mpr h.gap) ?_ ?_).elim ?done
  case done =>
    rintro a ⟨b, _, _, ⟨u, hu, lu, tr, leadEq, eb⟩, ab⟩
    have ea := (coat_congr 4 ab).trans eb
    have k := (((lf.coated 4).sub (h.lev_skid₂ hu.base lu)).congr ea.symm).planed
    rw [plane_coat] at k
    have t := (coat_congr 4 leadEq).trans (k.trans ea)
    refine ⟨u, hu, lu, tr, fun x hx => ?_⟩
    have e := t hx
    rwa [Pi.sub_apply, skid₂, Pi.sub_apply, eq_sub_iff_add_eq, add_sub_cancel] at e
  · intro a ha
    obtain ⟨u, hu, lu, tr, e⟩ := h.lead_solve hc ha hg lg
    obtain ⟨k, hb⟩ := coat_peel h.toZone ((fr_coat h.toBrim hf 4).zdif (h.fr_skid₂ hu.base))
      ((rain_coat hf 4).sub ((h.skid₂_gain hu lu).mono (by rlinear [h.gap])))
    exact ⟨_, hb, u, hu, lu, tr, e, k⟩
  · rintro a a' b b' _ _ hb hb' ⟨u, hu, lu, tr, e, k⟩ ⟨u', hu', lu', tr', e', k'⟩ q diff
    -- Gain on transformed data from the corresponding lead stability.
    have sub : Balanced l s ℓ (q+ℓ) (u-u') := by
      apply h.lead_est hc (hu.base.zminus hu'.base)
      · rw [add_sub_cancel_right]
        refine (h.fr_plane diff).congr fun x hx => ?_
        rw [plane_sub, h.lead_sub hu.base hu'.base hx, Pi.sub_apply, Pi.sub_apply, e hx, e' hx]
      · intro x hx eq
        rw [Pi.sub_apply, tr x hx eq, tr' x hx eq, sub_self]
        exact .zero
    have rain := h.skid₂_gain sub (lu.sub lu')
    rw [← add_sub_assoc]
    refine Rain.est (n := 4) ((rain_zero.sub rain).congr fun x hx => ?_) h.toBrim (hb.zminus hb')
    rw [coat_sub, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, k hx, k' hx,
      h.skid₂_sub hu.base hu'.base hx, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      sub_sub_sub_cancel_left, zero_sub, neg_sub]

theorem test_unique (hc : Anchor s c) (hf : Fringe (l.pad s) p f)
    (hg : Fringe (l.pad s) q g) (lf : Levelled s f) (lg : Levelled s g)
    (e : EqOn (test d (coat 3 f)) (test d (coat 3 g)) s) (tr : Trace s c f g) :
    EqOn f g s := by
  intro x hx
  refine eq_of_price fun a =>
    (h.test_est (q := a) hc (hf.zdif hg) (lf.sub lg) ?_ ?_).base.price hx
  · rw [coat_sub]
    exact rain_zero.congr fun y hy => by
      rw [(locally_test d).sub ((fr_coat h.toBrim hf 3).holAt h.cozy hy)
        ((fr_coat h.toBrim hg 3).holAt h.cozy hy), e hy, sub_self, Pi.zero_apply]
  · intro y hy eq
    rw [Pi.sub_apply, tr y hy eq, sub_self]
    exact .zero

end Bay

end SlabFG
end

/-!
# Transfer of smallness along depth intervals

An estimate with an Euler integrating factor goes through arbitrarily many
scales without price loss: log has price 0 on every nonzero K-point.
This is useful at indicial roots where we don't have contraction to spare.
Here we apply it to constraint propagation.
-/

namespace SlabFG

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

variable [Tools]
variable {p q : ℝ} {a b : K}

theorem log_mean {f f' : K → K} (ha : 0 < a) (lt : a < b)
    (hf : LiftsOn f (Icc a b)) (dif : ∀ t ∈ Ioo a b, HasDifZ f t 1 (f' t)) :
    ∃ t ∈ Ioo a b, f b - f a = (K.log b - K.log a) * (t * f' t) := by
  let l := K.log b - K.log a
  let d := f b - f a
  have hl := LiftsOn.id.log (U := Icc a b) (fun _ ht => (ha.trans_le ht.1).ne')
  obtain ⟨t, ht, e⟩ := mean_valueZ (f' := fun t => l * f' t - d * (1/t)) lt
    (((LiftsOn.const l).mul hf).sub ((LiftsOn.const d).mul hl))
    (fun t ht => ((dif t ht).const_smul l).sub
      ((HasDifZ.id.log (ha.trans ht.1).ne').const_smul d))
  rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub] at e
  change l * d - d * l = _ at e
  rw [mul_comm, sub_self] at e
  have k := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right
    (sub_ne_zero.mpr lt.ne'))
  refine ⟨t, ht, show d = l * (t * f' t) from ?_⟩
  rw [mul_comm t, ← mul_assoc, k, mul_assoc, one_div,
    inv_mul_cancel₀ (ha.trans ht.1).ne', mul_one]

variable {d : Day} {l : Lace} {s : Set (KV 4)} {x : KV 4} {ℓ : ℝ}

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

theorem log_price {f f' : K → B} (ha : 0 < a) (le : a ≤ b)
    (hf : LiftsOn f (Icc a b)) (dif : ∀ t ∈ Ioo a b, HasDifZ f t 1 (f' t))
    (hp : ∀ t ∈ Ioo a b, Price p (t • f' t)) :
    Price p (f b - f a) := by
  rcases le.eq_or_lt with rfl | lt
  · rw [sub_self]; exact .zero
  have g t (ht : t ∈ Ioo a b) :
      HasDifZ (fun u => Cart.coord (f u)) t 1 (Cart.coord (f' t)) := by
    intro q
    obtain ⟨r, h⟩ := dif t ht q
    refine ⟨r, fun c hc nz => ?_⟩
    rw [← map_sub, ← map_smul, ← map_sub]
    exact Cart.price_coord.mpr (h c hc nz)
  refine Cart.price_iff.mpr fun i => ?_
  obtain ⟨t, ht, e⟩ := log_mean ha lt (hf.coord.apply i) (fun t ht => (g t ht).apply i)
  have k := Cart.price_iff.mp (hp t ht) i
  rw [map_smul] at k
  rw [map_sub, Pi.sub_apply, e]
  exact (((Price.log b).sub (Price.log a)).mul k).mono (zero_add _).ge

omit [Tools] in
theorem dif_inv_pow (nz : a ≠ 0) (n : ℕ) :
    HasDifZ (fun t => (t⁻¹)^n) a 1 ((a⁻¹)^n * (-n) * a⁻¹) := by
  have e := (HasDifZ.id (x := a) (v := 1) |>.inv nz).pow n
  convert e using 1; try rfl
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ, Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow]
    ring

variable {f : KV 4 → B}

theorem Zone.transfer (h : Zone l s) (hf : Fringe (l.pad s) p f) (hx : x ∈ s)
    (ha : a ∈ Ioc 0 1) (n : ℕ)
    (hp : ∀ t ∈ Ioo a 1, Price q ((t⁻¹)^n • step (-n) f (SlabFG.contract t x))) :
    Price q (f x - (a⁻¹)^n • f (SlabFG.contract a x)) := by
  have sub := Icc_subset_Icc ha.1.le (le_refl 1)
  have lift := (((LiftsOn.id (U := Icc a 1)).inv (fun _ ht => (ha.1.trans_le ht.1).ne')).pow n).smul
    ((lift_contract h hf hx).mono (by rw [unitZ_set_k]; exact sub))
  rw [← show (1⁻¹ : K)^n • f (SlabFG.contract 1 x) = f x from by simp [contract_one]]
  refine log_price ha.1 ha.2 lift
    (fun t ht => (dif_inv_pow (ha.1.trans ht.1).ne' n).smul
      (t_contract_comp h.toBrim hx (sub (Ioo_subset_Icc_self ht))
        (hf.holAt h.cozy (h.contract hx (sub (Ioo_subset_Icc_self ht))))))
      (fun t ht => ?_)
  have nz := (ha.1.trans ht.1).ne'
  rw [smul_add, mul_smul, smul_comm t, smul_inv_smul₀ nz, mul_smul, smul_comm t,
    smul_smul t, ← h.z_contract hx (sub (Ioo_subset_Icc_self ht)),
    ← smul_add, add_comm]
  exact hp t ht

end

/-- An exterior weight for propagating the constraints; only measured
off the very narrow starting collar. -/
def Weight {B : Type} [Prices B] (s : Set (KV 4)) (c q : ℝ) (f : KV 4 → B) :=
  ∀ x ∈ s, ∀ v ≤ c, ExactPrice v (z x) → Price (q + 4*v) (f x)

variable {c : ℝ}

omit [Zoom] [Tools] in
theorem price_recover {B : Type} [AddCommGroup B] [Prices B] [PriceGroup B]
    {x y : B} (py : Price p y) (d : Price p (x-y)) : Price p x :=
  sub_add_cancel x y ▸ d.add py

theorem Zone.euler_est {n : ℕ} (h : Zone l s) (hn : (n : ℝ) ≤ 4)
    {f : Arrow} (hf : Fringe (l.pad s) p f)
    (seed : ∀ x ∈ s, Price c (z x) → Price (q+4*c) (f x))
    (rhs : Weight s c q (step (-n) f)) :
    Weight s c q f := by
  intro x hx v vc hz
  let a := mon (c-v)
  have ha : a ∈ Ioc 0 1 :=
    ⟨mon_pos _, (mon_strictAnti.antitone (sub_nonneg.mpr vc)).trans mon_zero.le⟩
  have ea := ExactPrice.mon (c-v)
  have ma := Ioc_subset_Icc_self ha
  have init := seed _ (h.contract hx ma) (by
    rw [h.z_contract hx ma]
    exact (ea.price.mul hz.price).mono (by rlinear []))
  have ok (w : ℝ) (w0 : 0 ≤ w) : q+4*v ≤ n*(-w)+(q+4*(w+v)) := by
    rw [mul_neg]
    rlinear [mul_le_mul_of_nonneg_right hn w0]
  have start := ((ea.inv.pow n).price.smul init).mono (show q+4*v ≤ _ from by
    simpa only [sub_add_cancel] using ok (c-v) (by rlinear [vc]))
  refine price_recover start (h.transfer hf hx ha n ?_)
  intro t ht
  have pos := ha.1.trans ht.1
  obtain ⟨w, ew⟩ := exists_exact pos.ne'
  have wc := (ew.price.of_le ha.1.le ht.1.le).le ea.low
  have mt : t ∈ Icc 0 1 := ⟨pos.le, ht.2.le⟩
  exact ((ew.inv.pow n).price.smul
    (rhs _ (h.contract hx mt) (w+v) (by rlinear [wc]) (by
      rw [h.z_contract hx mt]; exact ew.mul hz))).mono (ok w ((price_t mt).le ew.low))

def drift (v : Arrow) := step (-3) v - along v

namespace Brim

variable (h : Brim l s)
include h

theorem price_tan (hx : x ∈ s) {u : KV 4} (hu : Price p u) :
    Price p (bar (inward x) *ᵥ u) :=
  (((fr_bar h.fr_inward).price hx).mulVec hu).mono (zero_add _).ge

theorem drift_along {f : Arrow} (hf : Fringe (l.pad s) p f) (hx : x ∈ s) :
    bar (inward x) *ᵥ drift f x = step (-4) (along f) x := by
  rw [drift, Pi.sub_apply, along, Matrix.mulVec_sub, h.idem hx, ← h.step_along hx hf,
    step, step, show (-4:K) = -3 + -1 by norm_num, add_smul, neg_one_smul,
    ← add_assoc, ← sub_eq_add_neg]
  rfl

end Brim

theorem Zone.drift_est {f : Arrow} (h : Zone l s) (hf : Fringe (l.pad s) p f)
    (seed : ∀ x ∈ s, Price c (z x) → Price (q+4*c) (f x)) (rhs : Weight s c q (drift f)) :
    Weight s c q f ∧ Weight s c q (eul f) := by
  have a : Weight s c q (along f) := by
    refine h.euler_est (n := 4) (by norm_num) (h.fr_along hf)
      (fun x hx hz => h.price_tan hx (seed x hx hz)) (fun x hx v vc hz => ?_)
    push_cast
    rw [← h.drift_along hf hx]
    exact h.price_tan hx (rhs _ hx v vc hz)
  have b : Weight s c q (step (-3) f) :=
    fun x hx v vc hz => price_recover (a x hx v vc hz) (rhs x hx v vc hz)
  have g := h.euler_est (n := 3) (by norm_num) hf seed b
  refine ⟨g, fun x hx v vc hz => ?_⟩
  have k := b x hx v vc hz
  rw [step, neg_smul, ← sub_eq_add_neg] at k
  exact price_recover (((Price.natCast 3).smul (g x hx v vc hz)).mono (zero_add _).ge) k

def toe (f : Field4) (x : KV 4) := f x *ᵥ inward x

def Gathers (s : Set (KV 4)) (f : Field4) :=
  ∀ x ∈ s, (f x).IsSymm ∧ face (inward x) (f x) = 0

variable {f : Field4}

namespace Brim

variable (h : Brim l s)
include h

theorem price_toe (hx : x ∈ s) {m : Sq 4 K} (hm : Price p m) :
    Price p (m *ᵥ inward x) :=
  (hm.mulVec (h.fr_inward.price hx)).mono (add_zero _).ge

theorem toe_price (g : Gathers s f) (hx : x ∈ s) (t : Price p (toe f x)) :
    Price p (f x) := by
  have a := h.fr_inward
  have b : Fringe (l.pad s) p _ := Fringe.const t
  rw [← face_chin (g x hx).1 (inward x), (g x hx).2, zero_add]
  exact (fr_sym a (b.sub
    ((((Fringe.const half_price).mul (a.dot b).zleft).zleft.smul a).zright))).price hx

theorem eul_toe (hf : Fringe (l.pad s) p f) (hx : x ∈ s) :
    eul (toe f) x = toe (eul f) x := by
  have e : rad (toe f) x = rad f x *ᵥ inward x :=
    rad_linear (L := fun e a => a *ᵥ e) (h.exact hx)
      ⟨fun _ _ => Matrix.add_mulVec .., fun _ _ => Matrix.smul_mulVec ..⟩
      (fun _ _ => h.price_toe hx) (hf.holAt h.cozy hx)
  rw [eul, e, toe, eul, Matrix.smul_mulVec]

theorem gathers_eul (hf : Fringe (l.pad s) p f) (g : Gathers s f) :
    Gathers s (eul f) := by
  have a : EqOn (plane f) 0 s := by
    intro x hx
    rw [plane, plaque, even_eq (g x hx).1, (g x hx).2, Pi.zero_apply]
  intro x hx
  have m := eul_symm (h.sym hf (fun y hy => (g y hy).1) hx)
  refine ⟨m, ?_⟩
  have e := h.rad_congr a hx
  rw [locally_rad.zero, h.rad_plane hf hx, plane] at e
  have k : plaque (inward x) (eul f x) = 0 := by
    rw [eul, (plaque_linear _).map_smul, e, smul_zero]
  rwa [plaque, even_eq m] at k

end Brim

namespace Bay

variable (h : Bay d l s ℓ)
include h

theorem sharp_drift (hf : Fringe (l.pad s) p f) (g : Gathers s f)
    (base : Weight s c q f) (slope : Weight s c q (eul f)) :
    Weight s c (q+(ℓ-l.r)) (drain d f - drift (toe f)) := by
  intro x hx v vc hz
  have lev : Level l x (q+4*v) f :=
    fun y n e => base y (h.cl hx n) v vc (by rwa [e])
  rw [Pi.sub_apply, drift, Pi.sub_apply, step, h.eul_toe hf hx,
    neg_smul, ← sub_eq_add_neg]
  exact (h.sharp_drain hx hf hz.price lev (slope x hx v vc hz)
    (h.sym hf (fun y hy => (g y hy).1) hx) (g x hx).2).mono
      (by rlinear [(h.priceZ hx).le hz.low])

/-- If the constraints are small in a narrower collar, they remain so if
the conservation error is also small, losing only the price of the fourth
power of the (narrower) collar thickness. -/
theorem propagate (hf : Fringe (l.pad s) p f) (g : Gathers s f)
    (c0 : 0 ≤ c)
    (seed : ∀ x ∈ s, Price c (z x) → Price q (f x))
    (rhs : ∀ x ∈ s, Price q (drain d f x)) :
    Fringe (l.pad s) (q-4*c) f := by
  have t : Fringe (l.pad s) p (toe f) := (hf.mulVec h.fr_inward).zright
  let P a := Weight s c a f ∧ Weight s c a (eul f)
  have start : P (p-l.fee-4*c) :=
    ⟨fun _ hx _ vc _ => (hf.price hx).mono (by rlinear [vc, h.fit.fee]),
      fun _ hx _ vc _ => ((fr_eul h.toBrim hf).price hx).mono (by rlinear [vc])⟩
  have ok : P (q-4*c) := by
    refine boost P (sub_pos.mpr h.gap) start fun a ha b bq le => ?_
    have sharp := h.sharp_drift hf g ha.1 ha.2
    have t₀ := fun x hx hz => h.price_toe hx
      ((seed x hx hz).mono (show b+4*c ≤ q by rlinear [bq]))
    have driftSmall : Weight s c b (drift (toe f)) := by
      intro x hx v vc hz
      have d := (sharp x hx v vc hz).mono (show b+4*v ≤ _ by rlinear [le])
      have k := ((rhs x hx).mono (show b+4*v ≤ q by rlinear [bq, vc])).sub d
      rwa [Pi.sub_apply, sub_sub_cancel] at k
    obtain ⟨v₀, v₁⟩ := h.drift_est t t₀ driftSmall
    exact ⟨fun x hx v vc hz => h.toe_price g hx (v₀ x hx v vc hz),
      fun x hx v vc hz =>
        h.toe_price (h.gathers_eul hf g) hx (by rw [← h.eul_toe hf hx]; exact v₁ x hx v vc hz)⟩
  refine h.reprice_off hf fun x hx nz => ?_
  obtain ⟨v, hv⟩ := exists_exact nz
  rcases le_total v c with vc|cv
  · exact (ok.1 x hx v vc hv).mono (by rlinear [(h.fr_z.price hx).le hv.low])
  · exact (seed x hx (hv.price.mono cv)).mono (by rlinear [c0])

end Bay

/-! ## Two-ended comparison

Compare regular and rough tangential solutions agreeing at an outer
anchor. The difference has a small source. Even with very narrow mesh,
avoid dividing by high powers of z in the estimate: use the two ends
according to the indicial root.
-/

def Sunny (s : Set (KV 4)) (q : ℝ) (f : Field4) :=
  ∀ x ∈ s, 0 < z x → Price q (f x)

theorem pos_contract (h : Brim l s) (hx : x ∈ s) (hz : 0 < z x) (ha : a ∈ Ioc 0 1) :
    0 < z (contract a x) := by
  rw [h.z_contract hx (Ioc_subset_Icc_self ha)]
  exact mul_pos ha.1 hz

theorem root_zero (h : Zone l s) (hf : Fringe (l.pad s) p f)
    (wall : ∀ x ∈ s, z x = 0 → Price q (f x)) (rhs : Sunny s q (eul f)) :
    Sunny s q f := by
  let a := mon (max 0 (q-p+l.c))
  have ha : a ∈ Ioc 0 1 :=
    ⟨mon_pos _, (mon_strictAnti.antitone (le_max_left ..)).trans mon_zero.le⟩
  intro x hx hz
  have init : Price q (f (contract a x)) := by
    have mem := h.contract hx (Ioc_subset_Icc_self ha)
    refine price_recover (wall _ (h.zero.set mem) (h.z_set mem h.zero)) ?_
    rw [← prim_rad h hf mem, prim, h.z_contract hx (Ioc_subset_Icc_self ha)]
    exact (((Price.mon _).mul (h.fr_z.price hx)).smul
      ((fr_soak h (fr_rad h.toBrim hf) 1).price mem)).mono (by rlinear [])
  refine price_recover init ?_
  rw [← one_smul K (f (contract a x)), ← pow_zero (a⁻¹)]
  refine h.transfer hf hx ha 0 fun t ht => ?_
  rw [pow_zero, one_smul, step, Nat.cast_zero, neg_zero, zero_smul, add_zero]
  have m : t ∈ Ioc 0 1 := ⟨ha.1.trans ht.1, ht.2.le⟩
  exact rhs _ (h.contract hx (Ioc_subset_Icc_self m)) (pos_contract h.toBrim hx hz m)

theorem root_three (h : Zone l s) (hf : Fringe (l.pad s) p f)
    (rhs : Sunny s q (step (-3) f))
    (hx : x ∈ s) (hz : 0 < z x) (ha : a ∈ Ioc 0 1) {v : ℝ} (ea : ExactPrice v a) :
    Price (q-3*v) (f x) ↔ Price q (f (contract a x)) := by
  have t : Price (q-3*v) (f x - (a⁻¹)^3 • f (contract a x)) := by
    refine h.transfer hf hx ha 3 fun t ht => ?_
    have m : t ∈ Ioc 0 1 := ⟨ha.1.trans ht.1, ht.2.le⟩
    have pt := ea.inv.price.of_le (inv_pos.mpr m.1).le
      (by simpa only [one_div] using one_div_le_one_div_of_le ha.1 ht.1.le)
    exact ((pt.pow 3).smul
      (rhs _ (h.contract hx (Ioc_subset_Icc_self m)) (pos_contract h.toBrim hx hz m))).mono
        (by push_cast; rlinear [])
  constructor
  · intro g
    have k := (ea.price.pow 3).smul (g.sub t)
    rw [sub_sub_cancel, inv_pow, smul_inv_smul₀ (pow_ne_zero _ ea.ne_zero)] at k
    exact k.mono (by push_cast; rlinear [])
  · intro g
    exact price_recover (((ea.inv.price.pow 3).smul g).mono (by push_cast; rlinear [])) t

theorem outer_anchor (h : Bay d l s ℓ) (hf : Fringe (l.pad s) p f)
    (hb : Anchor s b) (bp : 0 < b) (eb : ExactPrice ℓ b)
    (seed : ∀ x ∈ s, z x = b → Price q (f x)) (rhs : Sunny s q (step (-3) f)) :
    Sunny s q f := by
  intro x hx hz
  have hy := hb.set hx
  have zy := h.z_set hx hb
  have init := seed _ hy zy
  rcases le_total b (z x) with le|le
  · have k : b/z x ∈ Ioc 0 1 := ⟨div_pos bp hz, (div_le_one hz).mpr le⟩
    have t : ExactPrice 0 (b/z x) := by
      obtain ⟨v, ev⟩ := exists_exact hz.ne'
      have : v = ℓ := le_antisymm ((ev.price.of_le bp.le le).le eb.low)
        ((h.priceZ hx).le ev.low)
      simpa only [this, sub_self] using eb.div ev
    have iff := root_three h.toZone hf rhs hx hz k t
    rw [mul_zero, sub_zero, contract, div_mul_cancel₀ _ hz.ne'] at iff
    exact iff.mpr init
  · have k : z x/b ∈ Ioc 0 1 := ⟨div_pos hz bp, (div_le_one bp).mpr le⟩
    obtain ⟨v, ev⟩ := exists_exact k.1.ne'
    have iff := root_three h.toZone hf rhs hy (by rwa [zy]) k ev
    rw [contract, zy, div_mul_cancel₀ _ bp.ne', set_set (h.exact hx) hb.lt, setZ_self] at iff
    exact iff.mp (init.mono (by rlinear [(price_t (Ioc_subset_Icc_self k)).le ev.low]))

omit [Tools] in
theorem price_neg_three : Price 0 (-3 : K) := (Price.natCast 3).neg

theorem Bay.two_ends (h : Bay d l s ℓ) (hf : Fringe (l.pad s) p f)
    (lev : Levelled s f)
    (wall : ∀ x ∈ s, z x = 0 → Price q (f x))
    (hb : Anchor s b) (bp : 0 < b) (eb : ExactPrice ℓ b)
    (seed : ∀ x ∈ s, z x = b → Price q (f x)) (testSmall : Sunny s q (test d f)) :
    Sunny s q f := by
  have stepFr := fr_step h.toBrim hf price_neg_three
  let P a := Sunny s a f ∧ Sunny s a (step (-3) f)
  have start : P (p-l.fee) :=
    ⟨fun _ hx _ => (hf.price hx).mono (by rlinear [h.fit.fee]), fun _ hx _ => stepFr.price hx⟩
  suffices P q from this.1
  refine boost P (sub_pos.mpr h.gap) start fun a ha t tq le => ?_
  suffices w : Sunny s t (step (-3) f) from
    ⟨outer_anchor h hf hb bp eb (fun x hx hz => (seed x hx hz).mono tq) w, w⟩
  apply root_zero h.toZone stepFr
  · intro x hx hz
    rw [step, eul, hz, zero_smul, zero_add]
    exact (price_neg_three.smul (wall x hx hz)).mono (by rlinear [tq])
  · intro x hx hz
    obtain ⟨v, ev⟩ := exists_exact hz.ne'
    have ge := (h.priceZ hx).le ev.low
    have l₀ : Level l x a f := fun y n e => ha.1 y (h.cl hx n) (by rwa [e])
    have l₁ : Level l x (a-v) (rad f) := by
      intro y n e
      have k := ev.inv.price.smul ((ha.2 y (h.cl hx n) (by rwa [e])).sub
        ((price_neg_three.smul (l₀ y n e)).mono (zero_add _).ge))
      rw [step, add_sub_cancel_right, eul, e, inv_smul_smul₀ hz.ne'] at k
      exact k.mono (by rlinear [])
    have j := h.sharp_test hx hf lev ev.price l₀ l₁ (by rlinear [ge, h.gap]) le_rfl
    have k := ((testSmall x hx hz).mono tq).sub (j.mono (by rlinear [le, ge]))
    rwa [sub_sub_cancel, ← h.eul_step hf hx] at k

end SlabFG

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
