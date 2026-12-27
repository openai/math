module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Song
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Shell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RecordPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Stage.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Device.Estimate

/-!
# Full recording and anchor coil
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops

open _root_.Filter Filter Topology H2 Row Approx Sync
open CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)

section
variable {K D E : Type} [NormedField K]

/-- A fixed cash adjustment. -/
def coin (c : ℝ) : Reel Temp K D :=
  Reel.cash (fun _ => c)

@[simp] lemma coin_zero : (coin 0 : Reel Temp K D) = 1 := Reel.cash_zero

lemma coin_add (a b : ℝ) : (coin (a+b) : Reel Temp K D) = coin a * coin b :=
  Reel.cash_add ..

@[simp] lemma pull_coin (f : E → D) (a) :
    Reel.pull f (coin a : Reel Temp K D) = coin a := Reel.pull_cash ..

@[simp] lemma shift_coin (d) (a) :
    Reel.shift d (coin a : Reel Temp K D) = coin a := Reel.shift_cash ..

lemma coin_pair (x y : Reel Temp K D) (a b : ℝ) :
    x * coin a * (y * coin b) = x * y * coin (a+b) := by
  rw [coin_add]
  exact mul_mul_mul_comm ..

lemma Price.coin_pair [Finite D] {x y : Reel Temp K D} {d c}
    (h : Price (x * Reel.shift d y) c) (a b) :
    Price (x * coin a * Reel.shift d (y * coin b)) (c+(a+b)) := by
  rw [map_mul,shift_coin,Loops.coin_pair]
  exact h.cash (a+b)

lemma coin_nsmul (n : ℕ) (c : ℝ) :
    (coin ((n:ℝ)*c) : Reel Temp K D) = coin c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,coin_add,ih,pow_succ]

def twin (b : ℝ) : Reel Temp K D :=
  Reel.record 0 id * Reel.record (locs fun _ => b • (north:Base)) id

lemma twin_zero : (twin 0 : Reel Temp K D) = Reel.record 0 id := by
  simp only [twin,zero_smul]
  exact funext fun _ => (Factor.holds_record _ id).mul_record

/-- Two records and cash. -/
def pole (b : ℝ) : Loop K D where
  reel _ := twin b * coin (-(Real.log (Nat.card D)*b)/2)
  close _ := ((Close.record_zero _).mul (.record ..)).mul (.cash _)
  holds _ _ := ((Factor.holds_record _ id).mul _).mul _

lemma pole_zero : (pole 0 : Loop K D) = 0 := by
  ext; simp [pole,twin_zero]

lemma pole_pull (b) (e : E ≃ D) :
    (pole b : Loop K D).pull e = pole b := by
  have eq (p) :
      (Reel.pull e (Reel.record p id) : Reel Temp K E) = Reel.record p id :=
    (Reel.pull_record ..).trans (Reel.record_congr _ fun _ _ => e.injective.eq_iff)
  ext
  simp only [Loop.reel_pull,pole,twin,map_mul,pull_coin,eq,Nat.card_congr e]

lemma pole_tensor [Finite D] [Finite E] [Nonempty D] [Nonempty E] (b) :
    (pole b : Loop K D).tensor (pole b : Loop K E) = pole b := by
  have et :
      (Reel.pull (Prod.fst (β := E)) (twin b : Reel Temp K D)) *
        Reel.pull Prod.snd (twin b) = twin b := by
    ext
    simp only [twin,map_mul,Reel.pull_record,id_eq,Pi.mul_apply,Reel.record_apply]
    rw [mul_mul_mul_comm,record_mul,record_mul]; rfl
  ext R : 2
  simp only [Loop.reel_tensor,pole,map_mul,pull_coin]
  rw [coin_pair,et,Nat.card_prod,Nat.cast_mul,Real.log_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  ring_nf

lemma pole_pow (b) (ι : Type) [Fintype ι] :
    Loop.pi (fun _ : ι => (pole b : Loop K D)) = pole b := by
  have et :
      (∏ i, Reel.pull (fun f : ι → D => f i) (twin b : Reel Temp K D)) = twin b := by
    ext
    simp [twin,Finset.prod_mul_distrib,record_pi]
  ext R : 2
  simp only [Loop.reel_pi,pole,map_mul,pull_coin]
  rw [Finset.prod_mul_distrib,et,Finset.prod_const,Finset.card_univ,
    ← coin_nsmul,Nat.card_fun,Nat.cast_pow,Real.log_pow,← Nat.card_eq_fintype_card]
  ring_nf


private lemma rec_insert [DecidableEq Point] (s : Finset Point) (p) :
    (∏ x ∈ insert p s, Factor.record x id : Factor _ K D) =
      Factor.record p id * ∏ x ∈ s, Factor.record x id := by
  by_cases h : p ∈ s
  · rw [Finset.insert_eq_of_mem h,mul_comm,
      ((Factor.holds_record _ id).dvd (Finset.dvd_prod_of_mem (fun x => Factor.record x id) h)).mul_record]
  exact Finset.prod_insert h

private lemma charge [Finite D] [Nonempty D] (x y H : ℝ)
    {s : Finset Base} [DecidableEq Base]
    (e : s = {0,x • (north:Base),H • (east:Base),y • (north:Base) + H • (east:Base)}) :
    Price (twin x * Reel.shift (fun _ => H • (east:Base)) (twin y : Reel Temp K D))
      (gwidth s * Real.log (Nat.card D)) := by
  classical
  intro _ l
  apply Lens.good_of_eq tendsto_const_nhds
  refine Eventually.of_forall fun i j => ?_
  have tf := (l.atStep i).tf j
  have iso : Isometry Base.place := Space.isometry_ofBase
  have pos : s.Nonempty := by simp [e]
  rw [← Flat.TF.width_image_eq tf.realizes tf.large iso, ← Factor.price_diag _ _ (pos.image _)]
  congr 1
  simp only [e, Finset.image_insert,Finset.image_singleton,
    rec_insert,Finset.prod_singleton,twin,map_mul, Reel.shift_record_zero,
    Reel.shift_record_locs, Pi.mul_apply, mul_assoc]
  rfl


lemma Price.congr [Finite D] {x : Reel Temp K D} {a b}
    (h : Price x a) (e : a = b) : Price x b := e ▸ h

lemma earn_pole [Finite D] [Nonempty D] {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (pole x : Loop K D).Earn (pole y) (Real.log (Nat.card D)*(x-y)^2) := by
  classical
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let C : Model.Collar p := ⟨1,zero_lt_one⟩
  let S : Shell p := ⟨north,1,zero_lt_one⟩
  refine ⟨_,tendsto_const_nhds,fun R => ⟨_,?_,
    C.anchor_expands x y _ north_east⟩⟩
  intro H _
  let s : Finset Base := {0,x • (north:Base),H • (east:Base),y • (north:Base) + H • (east:Base)}
  have pos : s.Nonempty := by simp [s]
  have eq (q : Plane) :
      max (x * (horizontal north q)⁺)
        (y * (horizontal north q)⁺ + H * horizontal east q) =
          s.sup' pos (fun z => pitch z q) := by
    simp [s, posPart, mul_max_of_nonneg _ _ hx,mul_max_of_nonneg _ _ hy,
      max_add]
    exact (show ∀ a b c : ℝ, max (max a 0) (max (b+c) c) =
      max 0 (max a (max c (b+c))) from fun a b c => by ac_rfl) _ _ _
  have E : C.shell north = S.μ := rfl
  simp_rw [MeasureTheory.integral_const_mul,E,eq]
  rw [S.integral_sup_pitch]
  refine ((charge (K:=K) (D:=D) x y H (s:=s) rfl).coin_pair
    (-(Real.log (Nat.card D)*x)/2) (-(Real.log (Nat.card D)*y)/2)).congr ?_
  have hp : 0 < Real.log p := Real.log_pos (by norm_num [p])
  field_simp
  ring

end

/-- Anchor tunes for unrestricted labels. -/
def towers (σ : Scale) (p : Nat.Primes) {τ : Option Scale} (A : Label τ)
    (t : ℝ) : Tune p A :=
  fun n => pole (σ.k n * t)

def slope (σ : Scale) {τ : Option Scale} (A : Label τ) (n : ℕ) :=
  Real.log (Nat.card (A n)) * (σ.k n : ℝ)^2

variable (σ : Scale)

lemma towers_melody (p : Nat.Primes) {τ : Option Scale} (A : Label τ) :
    Melody (towers σ p A) (slope σ A) := by
  intro n
  have kn : (0:ℝ) ≤ σ.k n := Nat.cast_nonneg _
  refine ⟨by simp [towers,pole_zero],fun {t u} ht hu => ?_⟩
  rw [slope,mul_assoc,← mul_pow,mul_sub]
  exact earn_pole (mul_nonneg kn ht) (mul_nonneg kn hu)

variable {F : P2.Level}

section
variable {v : FPlace F} (z : Site v) (τ : Option Scale)

def chorus (t : ℝ) : (radio σ z τ).Family :=
  fun A => play σ z (towers σ v.p A t)

lemma coherent (t : ℝ) (ht : 0 ≤ t) :
    Device.Coherent (chorus σ z τ t) := by
  have act (A : Label τ) := (towers_melody σ v.p A z.n).act ht
  constructor
  · intro A B e
    unfold chorus
    rw [← Tune.play_act _ _ (act A)]
    exact congrArg _ (funext fun n => pole_pull ..)
  · intro A B
    unfold chorus
    rw [← Tune.play_tensor _ _ (act A) (act B)]
    exact congrArg _ (funext fun n => (pole_tensor _).symm)


private lemma bridge {X : Type*} [MetricSpace X] [CAT.Busemann X]
    {x : ℝ → X} {p s t : ℝ} (h : CAT.Ray x p)
    (ht : 0 ≤ t) (le : t ≤ s)
    {f : X → X} (iso : Isometry f)
    (e : f (x 0) = x 0) (g : f (x s) = x s) :
    f (x t) = x t := by
  have hf : CAT.Ray (fun r => f (x r)) p :=
    fun _ _ hu hv => (iso.dist_eq ..).trans (h hu hv)
  have m := hf.radial_div ht le
  rw [e,g] at m
  exact m.unique (CAT.in_div ht le) (h.radial_div ht le)

lemma control {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (le : t ≤ s) :
    Device.Control (chorus σ z τ s) (chorus σ z τ t) := by
  intro A B g
  let y (u : ℝ) := chorus σ z τ s A ⊗ₛ chorus σ z τ u B
  have ray : CAT.Ray y _ := fun _ _ hu hv =>
    ((radio σ z τ).dist_ten_left ..).trans ((towers_melody σ _ B).ray σ z hu hv)
  let : CAT.Busemann ((radio σ z τ).pt (A ⊗ B)) :=
    inferInstanceAs (CAT.Busemann ((stage σ z).geo.pt ((labels τ F).obj (A ⊗ B))))
  apply bridge ray ht le ((radio σ z τ).isometry_act _)
  · unfold y chorus
    rw [(towers_melody σ _ B).zero σ z]
    exact control_zero_play _ _ ((towers_melody σ _ A _).act hs) _
  · have c := coherent σ z τ s hs
    unfold y
    rw [← c.tensor]
    exact c.act _


lemma chorus_coil : Device.Coil (Set.Ici 0) (chorus σ z τ) where
  coherent := coherent σ z τ
  control := control σ z τ
  ea t ht := by
    intro A B C f g x
    exact (coherent σ z none t ht).ea
      (A := allLabel A) (B := allLabel B) (C := allLabel C) f g x

end

variable {σ} (S : Finset (FPlace F)) (A : Label σ)

def anchors : Score S A := fun v => towers σ v.val.p A

lemma anchor_song : Song (anchors S A) A.rate := by
  refine ⟨slope σ A, fun v => towers_melody σ v.val.p A, ?_⟩
  apply (P2.Count.tendsto_rate_real A.bounded).congr
  intro n
  have kn : (σ.k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (σ.k_pos n).ne'
  unfold power slope
  rw [mul_comm (_^2),mul_div_mul_right _ _ (pow_ne_zero _ kn)]

lemma anchor_gen : Gen (trail (anchors S A)) 0 := by
  apply Gen.anchor (anchor_song S A).fit
  · intros; rfl
  intro r _ v i
  unfold wagon anchors towers amp
  rw [pole_pow]
  exact ⟨_,rfl⟩

lemma anchor_zero (v : S) (z : Site v.val) : trail (anchors S A) v z 0 = 0 :=
  (anchor_song S A).law.zero ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops
