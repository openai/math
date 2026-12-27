module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Raincoat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Blink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Col
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Roll

/-!
# Columns from coasts

A pinned column expression at a grid cutoff yields an actual
Laurent column. Likewise the correction column from the ambient
probe, with a column formula at any higher cutoff (`sleet`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

variable {τ : ℕ}

namespace BSD.P4.Reflex
open _root_.CategoryTheory CategoryTheory Limits Opposite _root_.MeasureTheory MeasureTheory
open Common Hodge P2 P3.Raw Local P3
open BirchSwinnertonDyer.MeasureTheory.SimpleFunc (evalRingHom mapRingHom)
open scoped _root_.Matrix

variable {C : Context} {r : Cabin C} {a : C.Coast}
variable (e : r.Seats a) (Y : Primary) (p : Nat.Primes)

attribute [local instance_reducible] Sheet.base Box.base

/-- Enter a column at a precision. -/
def drop (e : r.Seats a) (Y : Primary) (p : Nat.Primes) (c : ℝ) (n : ℕ) :
    (Y.obj.ι → Glint p n) →+ (Torch C p ⟶ (Rain Y p a).obj (op n)) :=
  (rain Y p a c n).comp (.mk' (e.covers.colL Y c p n)
    (by intros; rw [Cabin.Covers.colL, map_add, Preadditive.add_comp]))

lemma drop_apply (c n x) :
    drop e Y p c n x = rain Y p a c n (e.covers.colL Y c p n x) := rfl

lemma drop_ae (c n) {x y} (h : ∀ᵐ θ : Phase p, ∀ i, x i θ = y i θ) :
    drop e Y p c n x = drop e Y p c n y := by
  rw [drop_apply, Cabin.Covers.colL, e.covers.col_ae Y c p n h]
  rfl

lemma drop_red (c) {n m : ℕ} (u : op n ⟶ op m) (x) :
    drop e Y p c n x ≫ (Rain Y p a).map u =
      drop e Y p c m (vy (mapRingHom (WInt.reduce (leOfHom u.unop))) x) :=
  rain_red u (e.covers.col_melt Y c p n x u)

lemma drop_depth (c n x) :
    ((Boat Y a).shingle p (.finite p) c 0 (op n)).Factors (drop e Y p c n x) := by
  exact rain_depth (imageSubobject_factors_comp_self _ _)

lemma drop_rise {c d : ℝ} (i : c ≤ d) (n x) :
    drop e Y p c n x =
      drop e Y p d n ((((Y.obj.localRep p).phaseTau c d).map (Mist.red p n)) *ᵥ x) := by
  rw [drop_apply, ← rain_drift i, drift, transfer, e.covers.col_rise Y c p n i x]
  rfl

lemma drop_roll (c n x k) :
    drop e Y p c n x ≫ ((e.roll Y p).x k).app (op n) =
      drop e Y p c n ((SimpleFunc.const (Phase p) (WInt.map p n (AInf.z p ^ k))) • x) := by
  have sq :
      e.covers.colL Y c p n x ≫ (e.covers.turn Y c p n k).mapL =
        e.covers.colL Y c p n ((SimpleFunc.const (Phase p) (WInt.map p n (AInf.z p ^ k))) • x) := by
    rw [Cabin.Covers.colL, Cabin.Covers.colL, ← e.covers.col_turn, Category.assoc,
      (e.covers.turn Y c p n k).jetι_mapL (e.covers.turn_allows Y c p n k 0), Category.assoc]
  rw [drop_apply, drop_apply, rain_apply, rain_apply, Category.assoc, Category.assoc]
  have h : wet Y p a c n ≫ ((e.roll Y p).x k).app (op n) =
      (e.covers.turn Y c p n k).mapL ≫ wet Y p a c n := e.waveι_roll Y p k c (op n)
  erw [h, ← Category.assoc (e.covers.colL Y c p n x), sq]

abbrev PoleCol := Y.obj.ι → AInf p

private lemma sprig_red {n m : ℕ} (h : m ≤ n) (x : PoleCol Y p) :
    vy (mapRingHom (WInt.reduce h)) (sprig p n x) = sprig p m x :=
  funext fun _ => SimpleFunc.ext fun _ => WInt.reduce_map h _

lemma exists_pour (q : ℕ) :
    ∃ f : PoleCol Y p →+ (Torch C p ⟶ limit (Rain Y p a)),
      ∀ x n, f x ≫ limit.π _ (op n) = drop e Y p (grid p q) n (sprig p n x) := by
  have hex (x) : ∃ f, ∀ n, f ≫ limit.π (Rain Y p a) (op n) =
      drop e Y p (grid p q) n (sprig p n x) := by
    let cone := Cone.mk (Torch C p) (F := Rain Y p a) {
      app n := drop e Y p (grid p q) n.unop (sprig p n.unop x)
      naturality n m u := by
        erw [drop_red e Y p _ (n := n.unop) (m := m.unop) u, sprig_red]
        exact Category.id_comp _
    }
    exact ⟨_, fun _ => limit.lift_π cone _⟩
  choose f hf using hex
  refine ⟨.mk' f ?_, hf⟩
  intro x y
  apply limit.hom_ext
  rintro ⟨n⟩
  have hadd : sprig p n (x+y) = sprig p n x + sprig p n y :=
    funext fun i => SimpleFunc.ext fun _ => map_add (WInt.map p n) (x i) (y i)
  rw [Preadditive.add_comp, hf, hf, hf, hadd, map_add]

/-- Pinned column. -/
@[no_expose] def pour (e : r.Seats a) (Y : Primary) (p : Nat.Primes) (q : ℕ) :
    PoleCol Y p →+ (Torch C p ⟶ limit (Rain Y p a)) :=
  (exists_pour e Y p q).choose

@[reassoc] lemma pour_π (q x n) :
    pour e Y p q x ≫ limit.π _ (op n) = drop e Y p (grid p q) n (sprig p n x) :=
  (exists_pour e Y p q).choose_spec x n

lemma pour_depth (q x n) :
    ((Boat Y a).shingle p (.finite p) (grid p q) 0 (op n)).Factors
      (pour e Y p q x ≫ limit.π _ (op n)) := by
  rw [pour_π]
  exact drop_depth ..

lemma pour_roll (q x k) :
    pour e Y p q x ≫ limMap ((e.roll Y p).x k) =
      pour e Y p q (AInf.z p ^ k • x) := by
  apply limit.hom_ext (F := Rain Y p a)
  rintro ⟨n⟩
  erw [Category.assoc, limMap_π, ← Category.assoc, pour_π, pour_π, drop_roll]
  congr 1
  exact funext fun i => SimpleFunc.ext fun _ =>
    (map_mul (WInt.map p n) _ (x i)).symm

abbrev band (q : ℕ) : ℤ := q+1

lemma freq_grid (q : ℕ) :
    ∀ᵐ θ : Phase p, freq p (grid p q) θ = band q := by
  simpa [grid, band, Phase.period] using ae_freq_mul_period p q

lemma freq_gt_grid {q : ℕ} {c : ℝ} (h : grid p q < c) (θ : Phase p) :
    band q ≤ freq p c θ := by
  rw [band, Int.add_one_le_iff, lt_freq_apply, freqVal]
  simpa [grid, Phase.period] using (sub_le_self (grid p q) θ.time_mem.1).trans_lt h

lemma reducedTau_eval (c d : ℝ) (θ : Phase p) (n : ℕ) (x : PoleCol Y p) :
    vy (evalRingHom θ)
      ((((Y.obj.localRep p).phaseTau c d).map (Mist.red p n)) *ᵥ sprig p n x) =
    vy (WInt.map p n)
      ((Y.obj.localRep p).tau (freq p c θ) (freq p d θ) *ᵥ x) := by
  rw [vy_mulVec, vy_mulVec]
  rfl

lemma pour_tau {q q' : ℕ} (h : q ≤ q') (x) :
    pour e Y p q' ((Y.obj.localRep p).tau (band q) (band q') *ᵥ x) =
      pour e Y p q x := by
  apply limit.hom_ext
  rintro ⟨n⟩
  rw [pour_π, pour_π]
  symm
  rw [drop_rise _ _ _ ((grid_strictMono p).monotone h)]
  apply drop_ae
  filter_upwards [freq_grid p q, freq_grid p q'] with θ hθ hθ'
  intro i
  have e := reducedTau_eval Y p (grid p q) (grid p q') θ n x
  rw [hθ, hθ'] at e
  exact congrFun e i

lemma pour_glance (q : ℕ) {c} (h : grid p q ≤ c) (x n) :
    pour e Y p q x ≫ limit.π _ (op n) =
      drop e Y p c n (vy (Mist.red p n) ((Y.obj.localRep p).glance (band q) c x)) := by
  rw [pour_π, drop_rise _ _ _ h]
  apply drop_ae
  filter_upwards [freq_grid p q] with θ hθ
  intro i
  have e := reducedTau_eval Y p (grid p q) c θ n x
  rw [hθ] at e
  exact congrFun e i

variable {p} (s : Springlet (Y.obj.localRep p))

lemma exists_cloud :
    ∃ f, ∀ n, f ≫ limit.π (Rain Y p a) (op n) = drop e Y p 0 n (s.wink 0 n) := by
  let cone := Cone.mk (Torch C p) (F := Rain Y p a) {
    app n := drop e Y p 0 n.unop (s.wink 0 n.unop)
    naturality n m u := by
      erw [drop_red e Y p _ (n := n.unop) (m := m.unop) u, s.wink_reduce]
      exact Category.id_comp _
  }
  exact ⟨_, fun _ => limit.lift_π cone _⟩

/-- Correction column from tag lifts. -/
@[no_expose] def cloud (e : r.Seats a) (Y : Primary) (s : Springlet (Y.obj.localRep p)) :
    Torch C p ⟶ limit (Rain Y p a) :=
  (exists_cloud e Y s).choose

variable (w : (Y.obj.localRep p).DRWeights 0 τ)
include w in
lemma cloud_π {c} (h : 0 ≤ c) (n) :
    cloud e Y s ≫ limit.π _ (op n) =
      drop e Y p c n (s.wink c n) := by
  rw [cloud, (exists_cloud e Y s).choose_spec, drop_rise _ _ _ h, s.tau_wink w h]

/-- Corrected pinned column. -/
def sleet (q P : ℕ) (x : PoleCol Y p) : Torch C p ⟶ limit (Rain Y p a) :=
  p.val ^ P • cloud e Y s + pour e Y p q x

include w in
lemma sleet_π (q : ℕ) {c} (h : grid p q ≤ c) (P x n) :
    sleet e Y s q P x ≫ limit.π _ (op n) =
      drop e Y p c n (s.blink (band q) c P x n) := by
  rw [sleet, Preadditive.add_comp, Preadditive.nsmul_comp,
    cloud_π _ _ _ w ((grid_nonneg p q).trans h), pour_glance _ _ _ _ h,
    Springlet.blink, map_add, map_nsmul]

lemma sleet_tau {q q' : ℕ} (h : q ≤ q') (P x) :
    sleet e Y s q' P ((Y.obj.localRep p).tau (band q) (band q') *ᵥ x) =
      sleet e Y s q P x := by
  rw [sleet, sleet, pour_tau e Y p h]

end BSD.P4.Reflex

end OAI.NumberTheory.BirchSwinnertonDyer
