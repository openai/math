module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit.Critical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Fade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors

/-!
# Basic inputs for extraction

* Ordinary preparation from the integral seeds.
* Packing the mill columns as a single arrow.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Real
open P2 P3 P3.Odd P4 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {R : Realization} [R.World]

lemma prepared (R : Realization) [R.World] (P : Primary) (low : P.Low)
    (law : (R.kit P).Laws) (crop : (R.kit P).CheapCrop) (N : (R.kit P).Test) :
    ∃ β : ℝ, 2 ≤ β ∧ (R.kit P).Reach β id := by
  obtain ⟨β,hβ,h⟩ := Seed.has_zero_low R P low
  refine ⟨β,hβ, Kit.Reach.peel law N crop (by linarith) (Kit.reach_of_family law ?_)⟩
  intro I u s _ win ctl
  let B := β + 1
  obtain ⟨pack⟩ := h B
  let j (i) : Seed.Request β B := ⟨(s i).x, (s i).y, (s i).b, (s i).a, (s i).p, (s i).z,
    (s i).pair, (s i).pos, (win i).lo, (win i).upper, (win i).long⟩
  let f (i) : (s i).band ⟶ (s i).band := pack.map (j i)
  refine ⟨f,fun i => ⟨⟨?_,?_,?_,pack.tail (j i)⟩,pack.supp (j i)⟩,?_⟩
  · rw [one_smul]; exact pack.pre (j i)
  · rintro ⟨p,n⟩
    exact (Subobject.push_top _).trans (pack.range (j i) p n) |>.le
  · rw [one_smul]
    rintro ⟨p,n⟩
    change Subobject.push ((R.eye p n).map (𝟙 ((j i).arch R P.obj.ι) - pack.map (j i)))
      ((j i).V R P p n) ≤ ⊥
    rw [← pack.range, le_bot_iff, Subobject.push_eq_bot_iff, Subobject.image_le_kernel_iff,
      ← Functor.map_comp, Preadditive.comp_sub, Category.comp_id, pack.idem,
      sub_self, Functor.map_zero]
  · have b : Lin (Budget.basic u).u u := (Budget.basic u).v_lin
    exact R.W.plotA_ordinary (F := fun i => pack.map (j i)) (pack.good j (Budget.light_basic u)
      (ctl.cutoff.mono b).moderate (ctl.inv.mono b).moderate
      (ctl.bg.mono b).moderate (ctl.left.mono b).moderate (ctl.right.mono b).moderate)

open SharedCat

lemma Obs.Error.erase {C : Type*} [Category* C] [Preadditive C] {E : Obs C} {X Y : C} {f : X ⟶ Y}
    {N ε} (h : E.Error N f ⊤ ⊥ ε) {s} (hs : s ∈ E.tests N) :
    erk ((E.see s).map f) ≤ ENNReal.ofReal (E.unit s * ε) := by
  have : Mono (⊥ : Subobject ((E.see s).obj Y)).proj :=
    Subobject.kernel_eq_bot_iff.mp (by rw [← Subobject.pull_bot, Subobject.pull_proj_bot])
  simpa only [Pi.top_apply, Pi.bot_apply, erk_epi_comp, erk_comp_mono] using h.le s hs

variable {I : Type} {P : Primary}

lemma quick_archL (R : Realization) [R.World] (P : Primary) (x : I → ℝ) {u a b : I → ℝ}
    (ha : ExpLin u a) (hb : ExpLin u b) :
    R.plot.Good (.quick u) (fun i => (R.archL (x i) P.obj.ι (a i) (b i)).proj) :=
  R.good_archL _ (Budget.room _ _) (Budget.quick_sm.mpr ((hb.sub ha).max (.const _ 0)))

lemma Kit.Control.good {u : I → ℝ} {s : I → (R.kit P).Scene} (h : (R.kit P).Control u s) :
    R.plot.Good (.basic u) (fun i => (s i).band.proj) :=
  (quick_archL R P (fun i => (s i).x) h.left h.right).mono (Budget.quick_le_basic u)

abbrev twoP : Nat.Primes := ⟨2,Nat.prime_two⟩
abbrev threeP : Nat.Primes := ⟨3,Nat.prime_three⟩
lemma separates (R : Realization) [R.World] (P : Primary) : (R.kit P).Separates := by
  intro X Y f send
  refine R.joint_eye twoP _ _ fun n => ?_
  rw [Functor.map_zero]
  have h := send (twoP,n)
  rw [Pi.top_apply, Pi.bot_apply, le_bot_iff, Subobject.push_top, Subobject.image_eq_bot_iff] at h
  exact h

abbrev Mill (R : Realization) [R.World] (P : Primary) :=
  Columns.Mill P.obj R.plot R.sWire

/-- One invocation. -/
structure Pour (M : Mill R P) where
  x : ℝ
  b : Backdrop
  s : ℝ
  t : ℝ
  w : ℝ
  N : ℕ
  st : s ≤ t
  pos : 0 < w
  npos : 0 < N
  width : t + M.d * w ≤ b.mass

namespace Pour
variable {M : Mill R P} (r : Pour M)

def req : Columns.Request := ⟨realAxis r.x,r.b.atDepth r.s,r.s,r.t,r.w,r.N⟩

lemma valid : r.req.Valid M.d := by
  refine ⟨?_,r.st,r.pos,r.npos,?_⟩
  · intro x
    change (r.b.atDepth r.s) x.lab = -r.s
    have b : r.b.pole x.lab = 0 := by
      rw [Backdrop.pole, PlaceOver.lab, Pole.uniform_inl, x.property]
      exact r.b.finite
    rw [Backdrop.atDepth, Pole.sub_apply, b, Pole.smul_apply, x.atBase_lab, mul_one, zero_sub]
  · simp only [req, Backdrop.atDepth_width]
    linarith [r.width]

def pulp : Columns.RawPulse P.obj (R.sWire (realAxis r.x)) r.s r.t := M.pulse r.req r.valid

open Raw in
/-- Pulse matrix. -/
def pour (z : ℝ) : R.archL r.x P.obj.ι r.s r.t ⟶ R.archL r.x P.obj.ι r.s z :=
  sumDesc fun i => sumLift fun j => (r.pulp.entry j i z).raw

open Raw
@[reassoc]
lemma entry (z : ℝ) (i j : P.obj.ι) :
    sumIncl _ i ≫ r.pour z ≫ sumProj _ j = (r.pulp.entry j i z).raw := by
  rw [pour, sumIncl_desc_assoc, lift_sumProj]

lemma over (z : ℝ) {S : Set ℝ} (h : r.x ∈ S) : (r.pour z).over (R.live S) :=
  sumDesc_over fun i => sumLift_over fun j k l =>
    R.live_of_mem h ((r.pulp.entry j i z).raw_over k l)

lemma shorten {u z : ℝ} (uz : u ≤ z) :
    r.pour z ≫ R.cropL r.x P.obj.ι r.s z r.s u = r.pour u := by
  apply sumIncl_ext
  intro i
  apply sumProj_ext
  intro j
  rw [Category.assoc, Category.assoc, Category.assoc, entry]
  let g := Pane.crop Columns.arch (R.sWire (realAxis r.x)) r.s z r.s u
  change _ ≫ _ ≫ sumMap (fun _ => g.raw) ≫ _ = _
  rw [map_sumProj, entry_assoc]
  have sh : r.pulp.entry j i z ≫ g = r.pulp.entry j i u := by
    unfold g
    rw [Pane.crop_move _ (R.binary_sWire _) le_rfl]
    exact r.pulp.shorten j i uz
  exact congrArg (RawOver.forget _).map sh

lemma exact : r.pour r.t = 𝟙 _ := by
  apply sumIncl_ext
  intro i
  apply sumProj_ext
  intro j
  rw [Category.comp_id, Category.assoc, entry, r.pulp.exact]
  split_ifs with e
  · subst j
    rw [sumIncl_proj]
    exact (RawOver.forget _).map_id _
  · rw [sumIncl_proj_ne (Ne.symm e)]
    rfl

lemma pre {z : ℝ} (tz : r.t ≤ z) :
    r.pour z ≫ R.cropL r.x P.obj.ι r.s z r.s r.t = 𝟙 _ := (r.shorten tz).trans r.exact

def fee (p : Nat.Primes) (n : ℕ) : ℝ := M.d * r.w * n * log p.val

lemma lands (p : Nat.Primes) (n : ℕ) (hn : p.val ^ n ∣ r.N) :
    r.pulp.Lands ((r.b.pin p (r.fee p n)).atDepth r.s) p n := by
  rw [Backdrop.atDepth, Backdrop.pin_pole, add_sub_right_comm]
  exact M.lands r.req r.valid p n hn

end Pour

variable (R : Realization) [R.World] (P : Primary)

def gate (x : ℝ) (b : Backdrop) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    Gate R.sat.RAb where
  toCropSystem := (R.archBands x P.obj.ι).map (R.eye twoP n)
  M := b.mass
  u := u
  u_nonneg := hu
  V t a p z := R.sheet x P (b.pin twoP t) a p z twoP n
  W a p z := R.sheet x P (b.pin threeP u) a p z twoP n

structure Mechanics (H : ℝ) (d : ℕ) : Prop where
  shift : 0 ≤ H
  pos : 0 < d
  lands {M : Mill R P} (r : Pour M) (p n) {a t z : ℝ} :
    p.val ^ n ∣ r.N → 0 < a → r.fee p n ≤ t → r.s ≤ z →
    Subobject.push ((R.eye p n).map (r.pour z)) ⊤ ≤ R.sheet r.x P (r.b.pin p t) a r.s z p n
  widen {x} {b : Backdrop} {s t a z : ℝ} (p : Nat.Primes) (n) :
    s ≤ b.mass → 0 ≤ t → 0 < a → s ≤ z →
    R.sheet x P b a s z p n ≤ R.sheet x P (b.pin p t) a s z p n
  laws (x b) {u : ℝ} (hu : 0 ≤ u) (n) : (gate R P x b hu n).Laws
  turns (x b) {u : ℝ} (hu : 0 ≤ u) (n) : (gate R P x b hu n).Turns H d

variable {R P}

lemma Mechanics.pass {H : ℝ} {d : ℕ} (k : Mechanics R P H d)
    {M : Mill R P} (r : Pour M) {n : ℕ} {t u a c β z : ℝ}
    (w : r.s ≤ r.b.mass) (sz : r.s ≤ z)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (ha : 0 < a) (ac : a ≤ c)
    (budget : a < c → d * (2*t + 2*c) ≤ n*a)
    (long : r.b.mass + t + u + (H+1)*c ≤ z)
    (nt : twoP.val ^ (n+n) ∣ r.N) (nu : threeP.val ^ n ∣ r.N)
    (ft : r.fee twoP (n+n) ≤ t) (fu : r.fee threeP n ≤ u)
    {g h} (rg : (R.kit P).Reel r.x r.b a r.s z β 1 g)
    (rh : (R.kit P).Reel r.x (r.b.pin threeP u) c r.s z β 1 h) :
    Joint twoP threeP n (r.pour z) g h := by
  refine Joint.of_intersection (k.lands r _ _ nu (ha.trans_le ac) fu sz)
    (rh.kill_one (threeP, n)) (k.lands r _ _ nt ha ft sz) (rh.send (twoP, n+n))
    (rg.kill_one (twoP, n+n)) ?_

  have h0 := CoeffMod.map_char (R.eval.flip.obj (R.archL r.x P.obj.ι r.s z)) (twoP.val ^ (n+n))
  have cross := Gate.crossing (z := z) (k.laws r.x r.b hu (n+n)) k.shift (k.turns _ _ hu _) w
    twoP.prop h0 k.pos ht ha ac budget long
  change _ ≤ R.sheet r.x P (r.b.pin twoP 0) a r.s z twoP (n+n) at cross
  rw [Backdrop.pin_zero] at cross
  exact cross

lemma size_pin {u t : I → ℝ} {p : I → Nat.Primes} {b : I → Backdrop}
    (h : ExpLin u (fun i => (b i).size)) (hp : ExpLin u (fun i => (p i).val)) (ht : ExpLin u t) :
    ExpLin u (fun i => ((b i).pin (p i) (t i)).size) := by
  rw [← Backdrop.controlled_iff] at h ⊢
  simp only [Backdrop.pin_pole]
  exact h.add ((Controlled.pole_atBase (v := fun i => .finite (p i)) hp).pole_smul ht)

lemma mass_pin (b : Backdrop) (p : Nat.Primes) (t : ℝ) :
    (b.pin p t).mass = b.mass + t := by
  simp [Backdrop.mass,Backdrop.pin_pole]

lemma cropL_price (R : Realization) [R.World] (P : Primary) (x : I → ℝ)
    {u a b c d : I → ℝ} (ha : ExpLin u a) (hb : ExpLin u b) (hc : ExpLin u c) (hd : ExpLin u d) :
    let f := fun i => R.cropL (x i) P.obj.ι (a i) (b i) (c i) (d i)
    Ordinary u f ∧ Cheap u f :=
  R.W.plotA_quick (F := fun i => R.cropL (x i) P.obj.ι (a i) (b i) (c i) (d i))
    (R.good_cropL x (Budget.room _ _)
    (Budget.quick_sm.mpr ((hb.sub ha).max (.const _ 0)))
    (Budget.quick_sm.mpr ((hd.sub hc).max (.const _ 0))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
