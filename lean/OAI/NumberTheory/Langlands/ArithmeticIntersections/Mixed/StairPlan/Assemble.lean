module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan.Mesh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stairs.Kernel
public import OAI.NumberTheory.Langlands.Study.StudyWittModule
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.Digit.Shift
import OAI.NumberTheory.Langlands.Study.StudyWittOps

@[expose] public section

noncomputable section

open OAI.ArithmeticGeometry.Langlands

/-!
# Staircase ideals over the extended coefficient field
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan

open Digit OrdFrame First Filter Topology

variable {F : GField} {p : ℕ} [Fact p.Prime]
variable (b : StairPlan F p)

open Mixed.Stairs
variable {K : GField} (le : F ≤ K)

/-- Base change for equations. -/
def bc (p : ℕ) [Fact p.Prime] {F K : GField} (le : F ≤ K) :
    AinfOrder p F →ₐ[AinfC p] AinfOrder p K :=
  AinfOrder.map p (GField.incl le)

/-- Moving level equation before base change. -/
def twist (u : ℝ) (x : AinfOrder p F) := AinfOrder.phi p F (b.rib u) x
def moving (u : ℝ) (y : AinfC p) := b.twist u (b.r.letter b.ι y)
def fixedPart (n : ℕ) (u : ℝ) (i : ℕ) : AinfOrder p F :=
  (p : AinfOrder p F) ^ b.powV n i * word b.ι (b.staticRoll n u i)

def equation (n : ℕ) (u : ℝ) (x : AinfOrder p F) (i : ℕ) : AinfOrder p K :=
  bc p le (b.fixedPart n u i * x ^ b.c n u i)

def eqn (n : ℕ) (u : ℝ) (y : AinfC p) := b.equation le n u (b.moving u y)

def actualX (u : ℝ) (k : ℤ) (h : F.G) := seed b.ι (b.rib u + k,h)

def ideal (y : AinfC p) (t : ℝ) (n : ℕ) (u : ℝ) : Ideal (AinfOrder p K) :=
  ker p (b.count n) (b.eqn le n u y) (b.depth t n u)

lemma actual_eq (n u k h i) :
    b.equation le n u (b.actualX u k h) i =
      bc p le (p ^ b.powV n i * word b.ι (b.splitRoll k h n u i)) := by
  rw [splitRoll,word_add,word_single,←mul_assoc]
  rfl

namespace Good

variable {b} (g : b.Good)
include g

lemma fixed_anti (n u) {i j} (h : i ≤ j) :
    b.fixedPart n u j ∣ b.fixedPart n u i :=
  mul_dvd_mul (pow_dvd_pow _ (g.powV_anti n h))
    (word_dvd _ (g.static_anti n u h))

lemma eqn_anti (n u x) {i j} (h : i ≤ j) :
    b.equation le n u x j ∣ b.equation le n u x i :=
  map_dvd _ (mul_dvd_mul (g.fixed_anti n u h) (pow_dvd_pow x (g.c_anti n u h)))

lemma dep {t} (ht : 0 ≤ t) (n u) : Stairs.Depth (b.depth t n u) :=
  ⟨fun _ _ h ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (g.stride_nonneg ht n u),
   by simp [depth]⟩

lemma ideal_zero (y n u) : b.ideal le y 0 n u = ⊤ := by
  have := terminal (p := p) (m := b.eqn le n u y) (n := b.count n) (g.dep le_rfl n u)
  rw [depth,g.stride_zero,mul_zero,theta_zero] at this
  exact top_unique (fun x _ ↦ Ideal.mem_of_dvd _ (one_dvd x) this)

lemma ideal_step (t n)
    (rad : StepOn (roundRadius p n.factorial) (slit p)) :
    StepOn (fun u y ↦ b.ideal le y t n u) (slit p) := by
  refine ((rad.pair b.rib_step).pair ((g.static_step n).pair (b.c_step n))).of_fiber ?_
  intro u _ v _ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨e1,e2⟩,e3,e4⟩ := e
  funext y
  have d : b.depth t n u = b.depth t n v := funext fun _ ↦ by rw [depth,depth,stride,stride,e1]
  have eq : b.eqn le n u y = b.eqn le n v y := by
    funext i
    simp only [eqn,equation,fixedPart,moving,twist,e2,e3,e4]
  exact congrArg₂ (ker p (b.count n)) eq d

lemma substitution (n u) {t} (ht : 0 ≤ t) {x y : AinfOrder p F}
    (cx : Chain p (b.equation le n u x)) (cy : Chain p (b.equation le n u y))
    (e : boxSlice p (bc p le x) (b.stride t n u) = boxSlice p (bc p le y) (b.stride t n u)) :
    ker p (b.count n) (b.equation le n u x) (b.depth t n u) =
      ker p (b.count n) (b.equation le n u y) (b.depth t n u) := by
  unfold equation at cx cy ⊢
  simp only [map_mul,map_pow] at cx cy ⊢
  refine ker_subst cx cy (fun _ _ h ↦ map_dvd _ (g.fixed_anti _ _ h)) (g.c_drop _ _)
    (g.dep ht n u) (g.stride_nonneg ht n u) (fun i k ↦ ?_) e
  rw [depth,depth,Nat.cast_add,add_mul]

variable {t : ℝ} {d : ℚ} {y y' : AinfC p}

lemma d_nonneg (ht : 0 ≤ t) (fee : t ≤ b.r.rate p * d) : 0 ≤ d := by
  have pr : 0 < b.r.rate p := mul_pos (mul_pos g.slope (Real.exp_pos _)) (logP_pos p)
  exact_mod_cast nonneg_of_mul_nonneg_right (ht.trans fee) pr

lemma transport (n u) (ht : 0 ≤ t) (fee : t ≤ b.r.rate p * d)
    {x y : AinfOrder p F} (eq : boxSlice p x d = boxSlice p y d) :
    boxSlice p (bc p le (b.twist u x)) (b.stride t n u) =
    boxSlice p (bc p le (b.twist u y)) (b.stride t n u) := by
  refine slice_reduce ?_ (g.stride_contact u n ht (g.d_nonneg ht fee) fee)
  let f := (bc p le).toRingHom.comp (AinfOrder.phi p F (b.rib u)).toRingHom
  have scale : f (boxScale p _ d) = boxScale p _ ((p:ℚ)^b.rib u*d) := by
    change bc p le (AinfOrder.phi _ _ _ _) = _
    rw [boxScale,AinfOrder.phi_left,boxPhi_boxBracket,AlgHom.commutes]
    rfl
  have h := congrArg (Ideal.map f) eq
  simp only [boxSlice,boxPair,Ideal.map_span,Set.image_insert_eq,
    Set.image_singleton,scale] at h
  exact h

lemma ideal_close (n u) (ht : 0 ≤ t) (fee : t ≤ b.r.rate p * d)
    (cl : b.r.Close b.ι y y' d)
    (cy : Chain p (b.eqn le n u y)) (cy' : Chain p (b.eqn le n u y')) :
    b.ideal le y t n u = b.ideal le y' t n u :=
  g.substitution le n u ht cy cy' (g.transport le n u ht fee cl)

lemma ideal_hit [BoxBranchAPI] (n u k h) (ht : 0 ≤ t) (fee : t ≤ b.r.rate p * d)
    (hit : b.r.Hits b.ι k h y d)
    (cy : Chain p (b.eqn le n u y))
    (cx : Chain p (b.equation le n u (b.actualX u k h))) :
    b.ideal le y t n u =
      ker p (b.count n) (b.equation le n u (b.actualX u k h)) (b.depth t n u) := by
  refine g.substitution le n u ht cy cx ((g.transport le n u ht fee hit).trans
    (slice_assoc (Associated.map (bc p le) ?_)))
  have ha := (BoxBranchAPI.branch (σ b.ι h) (-k)).phi (b.rib u)
  rw [show -k - b.rib u = -(b.rib u + k) by omega] at ha
  exact ha

end Good

/-- Slot rectangle written using the original (not refined) field. -/
def box (k : ℤ) (h : F.G) (s x : ℝ) (n : ℕ) (u : ℝ) : Ideal (AinfOrder p K) :=
  boxSlice p (bc p le ((p:AinfOrder p F)^ b.vertical s n *
    word b.ι (rollN (b.piece k h s) p u n.factorial))) (roundDepth p n.factorial x u)

def actual (k : ℤ) (h : F.G) (t : ℝ) (n : ℕ) (u : ℝ) : Ideal (AinfOrder p K) :=
  ker p (b.count n) (b.equation le n u (b.actualX u k h)) (b.depth t n u)

namespace Good

variable {b} (g : b.Good) (k : ℤ) (h : F.G)
include g

omit g in
private lemma slice_le' {x y : AinfOrder p K} {d d' : ℚ} (dvd : y ∣ x) (dep : d' ≤ d) :
    boxSlice p x d ≤ boxSlice p y d' :=
  slice_le (Ideal.mem_of_dvd _ dvd slice_first)
    (Ideal.mem_of_dvd _ (theta_dvd dep) slice_second)

lemma lower_box {t s x} (ht : 0 ≤ t) (hs : s ∈ Set.Ioc 0 (b.S:ℝ)) (hx : x ∈ Set.Ico 0 (s*t)) :
    ∀ᶠ n in atTop, ∀ u, b.actual le k h t n u ≤ b.box le k h s x n u := by
  filter_upwards [g.lower_mesh ht hs hx] with n hn u
  obtain ⟨i,hi,hs,hv,hd⟩ := hn
  refine le_trans (ker_le hi) (slice_le' ?_ (hd u))
  rw [actual_eq]
  exact map_dvd _ (mul_dvd_mul (pow_dvd_pow _ hv) (word_dvd _ (g.lower_roll _ _ _ _ _ hs)))

lemma upper_box {t ε} (ht : 0 < t) (he : 0 < ε) :
    ∃ (ss : Finset ℝ) (_ : ss.Nonempty), (∀ s ∈ ss, s ∈ Set.Ico 0 (b.S:ℝ)) ∧
      ∀ᶠ n in atTop, ∀ u i, i < b.count n → ∃ s ∈ ss,
        b.box le k h s ((s+ε)*t) n u ≤
          boxSlice p (b.equation le n u (b.actualX u k h) i) (b.depth t n u (i+1)) := by
  obtain ⟨ss,hb,hs,evt⟩ := g.upper_mesh ht he
  refine ⟨ss,hb,hs,?_⟩
  filter_upwards [evt] with n hn u i hi
  obtain ⟨s,hs,hscore,hv,hd⟩ := hn i hi
  refine ⟨s,hs,slice_le' ?_ (hd u)⟩
  rw [actual_eq]
  exact map_dvd _ (mul_dvd_mul (pow_dvd_pow _ hv)
    (word_dvd _ (g.upper_roll _ _ _ _ _ hscore)))

end Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan

/-!
# Regular generators for staircase inks
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan

open Digit OrdFrame First Filter Topology

variable {F : GField} {p : ℕ} [Fact p.Prime]
variable (b : StairPlan F p)

open Mixed.Stairs
variable {K : GField} (le : F ≤ K)

open Study

lemma eqn_reg (n u i) {S : Study (Tilt p (Cp p))} {V} (sub : V ⊆ S.region)
    {f} (hf : S.WRegOn V f) :
    S.MRegOn V (fun z ↦ b.eqn le n u (f z) i) := by
  have h : S.MRegOn V (fun z ↦ b.moving u (f z)) := by
    simp only [moving,twist,Request.letter,AinfOrder.motion,map_add,map_mul,map_sub,
      AinfOrder.phi_left]
    exact (mRegOn_const _).add ((mRegOn_const _).mul ((mRegOn_const _).sub
      (hf.boxPhi sub _).algebraMap))
  exact ((mRegOn_const _).mul (h.pow _)).map (bc p le).toLinearMap

def generators (n : ℕ) (u t : ℝ) (y : AinfC p) :
    Option (Fin (b.count n)) → AinfOrder p K
  | none => boxScale p _ (b.depth t n u (b.count n))
  | some i => b.eqn le n u y i * boxScale p _ (b.depth t n u i)

variable {b} in
lemma Good.generates (g : b.Good) (n u) {t} (ht : 0 ≤ t) {y}
    (cy : Chain p (b.eqn le n u y)) :
    Ideal.span (Set.range (b.generators le n u t y)) = b.ideal le y t n u := by
  have hd := g.dep ht n u
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨(_|i),rfl⟩
    · exact terminal hd
    · exact gen cy hd i

  · exact ker_span cy hd (Ideal.subset_span ⟨none,rfl⟩)
      (fun i hi ↦ Ideal.subset_span ⟨some ⟨i,hi⟩,rfl⟩)

local notation "T" => AinfOrder p K

variable {ι : Type} [Fintype ι]

private lemma span_plate {α β : Type} (x : α → T) (v : β → ι → T)
    (hv : Submodule.span (AinfC p) (Set.range v) = ⊤) :
    Submodule.span (AinfC p) (Set.range (fun j : α × β ↦ x j.1 • v j.2)) =
      plate p K ι (Ideal.span (Set.range x)) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact (mem_plate ..).mpr fun _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩)
  let W := Submodule.span (AinfC p) (Set.range (fun j : α × β ↦ x j.1 • v j.2))
  have aux {a : T} (ha : a ∈ Ideal.span (Set.range x)) (y : ι → T) : a • y ∈ W := by
    induction ha using Submodule.span_induction generalizing y with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      have hy : y ∈ Submodule.span (AinfC p) (Set.range v) := hv.symm ▸ trivial
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j,rfl⟩ := hy; exact Submodule.subset_span ⟨(i,j),rfl⟩
      | zero => simp
      | add _ _ _ _ h h' => rw [smul_add]; exact add_mem h h'
      | smul a _ _ h => rw [smul_comm]; exact W.smul_mem a h

    | zero => simp
    | add _ _ _ _ h h' => rw [add_smul]; exact add_mem (h y) (h' y)
    | smul _ _ _ h => rw [smul_eq_mul,mul_comm,mul_smul]; exact h _
  intro z hz
  have eq : z = ∑ i, z i • (Pi.single i 1 : ι → T) := by
    ext i
    simp [Pi.single_apply]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ ↦ aux ((mem_plate ..).mp hz i) _

lemma gen_plate [Module.Finite (AinfC p) T]
    (l : ℕ+) {S : Study (Tilt p (Cp p))} {V}
    (I : Tilt p (Cp p) → ℝ → Ideal T)
    (step : StepOn (fun u z ↦ I z u) (slit p))
    (gen : ∀ u, ∃ (α : Type) (_ : Finite α) (x : Tilt p (Cp p) → α → T),
      (∀ i, S.MRegOn V (fun z ↦ x z i)) ∧
      ∀ z, BLine.pt z ∈ V → Ideal.span (Set.range (x z)) = I z u) :
    GenOn S V (fun z u ↦ ink p K ι l (I z u)) := by
  obtain ⟨m,v,hv⟩ := Module.Finite.exists_fin (R := AinfC p) (M := ι → T)
  refine ⟨step.map (fun i z ↦ ink p K ι l (i z)), fun u _ ↦ ?_⟩
  obtain ⟨α,_,x,hx,expr⟩ := gen u
  refine ⟨α × Fin m, inferInstance,
    fun j z ↦ page p K ι l (x z j.1 • v j.2), fun j ↦ ?_, fun z hz ↦ ?_⟩
  · apply MRegOn.map _ (page ..)
    let f : T →ₗ[AinfC p] (ι → T) :=
      (LinearMap.toSpanSingleton T _ (v j.2)).restrictScalars _
    exact (hx j.1).map f
  · rw [ink, ←expr z hz, ← span_plate _ v hv,
      Submodule.map_comp, Submodule.map_span (page ..), ← Set.range_comp]
    rfl

variable [Module.Finite (AinfC p) (AinfOrder p K)]

lemma gen_top (l : ℕ+) {S : Study (Tilt p (Cp p))} {V} :
    GenOn S V (fun _ _ ↦ ink p K ι l ⊤) := by
  refine gen_plate l (fun _ _ ↦ ⊤) (StepOn.const _) (fun _ ↦ ?_)
  refine ⟨Unit,inferInstance, fun _ _ ↦ 1, fun _ ↦ mRegOn_const _, fun _ _ ↦ ?_⟩
  simp

variable {b}

lemma Good.gen (g : b.Good)
    (l : ℕ+) (n : ℕ) {S : Study (Tilt p (Cp p))} {V} (sub : V ⊆ S.region)
    {f} (hf : S.WRegOn V f) {t} (ht : 0 ≤ t)
    (rad : StepOn (roundRadius p n.factorial) (slit p))
    (hc : ∀ z, BLine.pt z ∈ V → ∀ u, Chain p (b.eqn le n u (f z))) :
    GenOn S V (fun z u ↦ ink p K ι l (b.ideal le (f z) t n u)) := by
  refine gen_plate l (fun z ↦ b.ideal le (f z) t n)
    ((g.ideal_step le t n rad).map (fun i z ↦ i (f z))) (fun u ↦ ?_)
  refine ⟨_, inferInstance, fun z ↦ b.generators le n u t (f z), ?_,
    fun z hz ↦ g.generates le n u ht (hc z hz u)⟩
  rintro (_|i)
  · exact mRegOn_const _
  · exact (b.eqn_reg le n u i sub hf).mul (mRegOn_const _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan

/-!
# Assemble staircase, given precision and word properties
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan

open Digit OrdFrame First Filter Topology

variable {F : GField} {p : ℕ} [Fact p.Prime]
variable (b : StairPlan F p)

open Mixed.Stairs
variable {K : GField} (le : F ≤ K)
variable {o : OrdFrame} (m : Axes o) (W : Width o)
local notation "Θ" => Thick b.δ
local notation "J" => Set.Icc 0 b.H
local notation "G" => o.digitScale.geom p (vec K m W)
local notation "modulus" n:max => ((W.L n : ℕ) : AinfOrder p K)

def Enabled (n : ℕ) : Prop :=
  ∀ y, Θ y → ∀ t ∈ J, ∀ u ∈ slit p, modulus n ∈ b.ideal le y t n u

structure Ready : Prop where
  good : b.Good
  pure : W.Pure p
  broad : b.Broad le W
  chain {y} : Θ y → ∀ n u, Chain p (b.eqn le n u y)
  chain_actual (k h n u) : Chain p (b.equation le n u (b.actualX u k h))
  same {y y'} : Θ y → Θ y' → ∀ n u i q, 0 ≤ q →
    len p (boxSlice p (b.eqn le n u y i) q) = len p (boxSlice p (b.eqn le n u y' i) q) ∧
    len p (boxSlice p (b.eqn le n u y i) q) ≠ ⊤
  evt : ∀ᶠ n in o.U.f, b.Enabled le W n
  refineBox (τ : K →+* Cp p) : τ.comp (GField.incl le) = b.ι →
    ∀ k h s x, slotIdeal τ (refineSlot le (b.piece k h s)) (b.vertical s) x =
      b.box le k h s x

  rad (n) : StepOn (roundRadius p n) (slit p)

open Classical in
def shell (y : AinfC p) (t : ℝ) : OShell p (vec K m W) :=
  fun n ↦ if b.Enabled le W n then readInk m W (b.ideal le y t) n
    else (G).std n

namespace Ready

variable {b le W} (r : b.Ready le W)
include r

omit r in
lemma upper (y t) : b.shell le m W y t ≤ (G).std := by
  intro n
  rw [shell]
  split
  · exact readInk_le_std m W _ n
  · exact le_rfl

lemma step (y t n) : StepOn (b.shell le m W y t n) (slit p) := by
  rw [shell]
  split
  · exact (r.good.ideal_step le t n (r.rad _)).map (fun f ↦ ink p K _ _ (f y))
  · exact StepOn.const _

lemma zero (y) : b.shell le m W y 0 = (G).std := by
  funext n u
  rw [shell]
  split
  · rw [readInk,r.good.ideal_zero,ink_top]; rfl
  · rfl

lemma between (y) {t} (ht : 0 ≤ t) (n) :
    BetweenOn 0 (o.digitScale.n n * (b.S*t)) (b.shell le m W y t n) (-logP p) 0 := by
  intro u _
  rw [zero_mul,shell]
  split
  · exact ink_between _ _ ((r.good.dep ht n u).nonneg _) (terminal (r.good.dep ht n u))
      (r.good.depth_le ht n u _ le_rfl)
  · change Between _ _ (std _ _)
    unfold Between
    exact ⟨(shift_anti (show 0 ≤ _ by positivity)).trans_eq (shift_zero _), (shift_zero _).ge⟩

lemma bounds (y) {t} (ht : 0 ≤ t) (n) : IsShell (b.shell le m W y t n) := by
  refine ⟨⟨_,_,r.between m y ht n⟩,fun _ ↦ _,fun _ ↦ r.step m y t n,
    fun _ _ hu ↦ ⟨_,_,r.between m y ht n hu⟩, Eventually.of_forall (fun u ↦ ?_)⟩
  let x := b.shell le m W y t n u
  change Tendsto (fun _ ↦ boxGap p x x + boxGap p x x) _ _
  simp [boxGap]

variable {y y' : AinfC p} {t t' : ℝ}

lemma close (hy : Θ y) (hy' : Θ y') {d}
    (cl : b.r.Close b.ι y y' d) (ht : t ∈ J) (fee : t ≤ b.r.rate p * d) :
    b.shell le m W y t = b.shell le m W y' t := by
  funext n u
  rw [shell,shell]
  split
  · rw [readInk, readInk, r.good.ideal_close le n u ht.1 fee cl (r.chain hy n u) (r.chain hy' n u)]
  · rfl

lemma shifted (hy : Θ y) (hy' : Θ y') (ht : t ∈ J) (ht' : t' ∈ J)
    (n) {u} (hu : u ∈ slit p) {x} (hx : 0 ≤ x) :
    boxGap p (shift x (b.shell le m W y t n u)) (b.shell le m W y t' n u) =
    boxGap p (shift x (b.shell le m W y' t n u)) (b.shell le m W y' t' n u) := by
  simp only [shell]
  split
  next hn =>
    have := r.pure.vec K m n
    exact gap_shifted_ker _ _ (r.chain hy n u) (r.chain hy' n u)
      (r.good.dep ht.1 n u) (r.good.dep ht'.1 n u) (r.same hy hy' n u)
      (hn y hy _ ht' u hu) (hn y' hy' _ ht' u hu) hx
  rfl

lemma cost (hy : Θ y) (hy' : Θ y') (ht : t ∈ J) (n) :
    (physical p _).cost (b.shell le m W y t n) =
    (physical p _).cost (b.shell le m W y' t n) := by
  have h0 : 0 ∈ J := ⟨le_rfl,r.good.high.le⟩
  unfold Geometry.cost
  congr 1
  · apply physical_gap_congr
    intro u hu
    have h := r.shifted m hy hy' h0 ht n hu le_rfl
    rw [shift_zero,shift_zero,r.zero,r.zero] at h
    exact h
  · apply physical_gap_congr
    intro u hu
    have h := r.shifted m hy hy' ht h0 n hu le_rfl
    rw [shift_zero,shift_zero,r.zero,r.zero] at h
    exact h

lemma ord_shifted (hy : Θ y) (hy' : Θ y') (ht : t ∈ J) (ht' : t' ∈ J) {x} (hx : 0 ≤ x) :
    (G).gap ((G).delta x (b.shell le m W y t)) (b.shell le m W y t') =
    (G).gap ((G).delta x (b.shell le m W y' t)) (b.shell le m W y' t') :=
  ord_gap_congr <| Eventually.of_forall fun n u hu ↦
    r.shifted m hy hy' ht ht' n hu
      (show 0 ≤ o.digitScale.n n * x * Real.exp (-u) by positivity)

lemma distance (hy : Θ y) (hy' : Θ y') (ht : t ∈ J) (ht' : t' ∈ J) :
    (G).dSq (b.shell le m W y t) (b.shell le m W y t') =
    (G).dSq (b.shell le m W y' t) (b.shell le m W y' t') := by
  unfold Geometry.dSq
  refine congrArg _ (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_)
  intro x hx
  dsimp only
  rw [r.ord_shifted m hy hy' ht ht' (le_of_lt hx),
      r.ord_shifted m hy hy' ht' ht (le_of_lt hx)]

lemma analytic [Module.Finite (AinfC p) (AinfOrder p K)]
    {S : Study (Tilt p (Cp p))} {V} {f} (sub : V ⊆ S.region)
    (hf : S.WRegOn V f) (thick : ∀ z, BLine.pt z ∈ V → Θ (f z))
    (ht : t ∈ J) (n) : GenOn S V (fun z ↦ b.shell le m W (f z) t n) := by
  by_cases en : b.Enabled le W n

  · simp only [shell,ite_eq_left en]
    exact r.good.gen le _ n sub hf ht.1 (r.rad _) (fun z h ↦ r.chain (thick z h) n)
  · simp only [shell,ite_eq_right en]
    change GenOn S V (fun _ _ ↦ std _ _)
    rw [← ink_top]
    exact gen_top _

variable [BoxBranchAPI]

lemma shell_actual (hy : Θ y) {d k h} (hit : b.r.Hits b.ι k h y d)
    (ht : t ∈ J) (fee : t ≤ b.r.rate p * d) (n u) :
    b.ideal le y t n u = b.actual le k h t n u :=
  r.good.ideal_hit le n u k h ht.1 fee hit (r.chain hy n u) (r.chain_actual ..)

lemma hit (hy : Θ y) {d k h} (hit : b.r.Hits b.ι k h y d)
    (ht : t ∈ J) (fee : t ≤ b.r.rate p * d)
    (τ : K →+* Cp p) (ext : τ.comp (GField.incl le) = b.ι) :
    Tracks (G) (b.shell le m W y t) b.S t (b.bar le m W τ k h) := by
  have eq : b.bar le m W τ k h = fun s x ↦ readInk m W (b.box le k h s x) := by
    funext s x
    rw [bar,slotV,r.refineBox τ ext]
  rw [eq]
  constructor
  · intro s x hs hx
    apply ord_gap_zero
    filter_upwards [r.evt, (r.good.lower_box le k h ht.1 hs hx).filter_mono o.free]
      with n hn hbox u _
    rw [shell,ite_eq_left hn, readInk,readInk,r.shell_actual hy hit ht fee]
    exact ink_mono _ _ _ _ (hbox u)

  · intro ε he _
    rcases ht.1.eq_or_lt with rfl|hpos
    · refine ⟨{0},by simp, by simp,?_⟩
      rw [Finset.inf'_singleton,r.zero]
      exact ord_gap_zero (Eventually.of_forall fun _ _ _ ↦ ink_le_std ..)
    obtain ⟨ss,ne,sub,evt⟩ := r.good.upper_box le k h hpos he
    refine ⟨ss,ne,fun s hs ↦ Set.Ico_subset_Icc_self (sub s hs), ord_gap_zero ?_⟩
    filter_upwards [r.evt,evt.filter_mono o.free] with n hn hbox u hu
    have eq := r.shell_actual hy hit ht fee n u
    rw [shell,ite_eq_left hn,readInk,eq]
    have := r.pure.vec K m n
    intro x hx
    have mem {s} (hs : s ∈ ss) :
        x ∈ ink p K (m.ι n) (W.L n) (b.box le k h s ((s+ε)*t) n u) :=
      (Finset.inf'_le (fun s ↦ readInk m W (b.box le k h s ((s+ε)*t))) hs) n u hx
    obtain ⟨_,hs⟩ := ne
    obtain ⟨x',_,rfl⟩ := mem hs
    refine write_mem _ _ x' (fun j ↦ mem_ker.mpr (fun i hi ↦ ?_))
    obtain ⟨s,hs,le⟩ := hbox u i hi
    unfold actual at eq
    exact (write_mem_iff (ker_le hi (eq ▸ hn y hy _ ht u hu)) x').mp
      (ink_mono _ _ _ _ le (mem hs)) j

theorem stair [Module.Finite (AinfC p) (AinfOrder p K)] :
    Nonempty (b.Stair le m W) :=
  ⟨r.broad,b.shell le m W,
    fun _ ht n ↦ ⟨r.bounds m _ ht.1 n,r.between m _ ht.1 n⟩,
    fun _ ↦ r.zero m _, fun x y z ↦ r.close m x y z, r.cost m, r.distance m,
    fun sub _ ↦ r.analytic m sub, fun hy _ hit ht ↦ r.hit m hy hit ht⟩

end Ready
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan
