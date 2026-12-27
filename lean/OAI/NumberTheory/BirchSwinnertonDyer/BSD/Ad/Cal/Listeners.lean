module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Lock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Sampling

/-!
# Packet selection

Ask sampling to coordinate the echo levels over a countable family
of modes, temperatures and quotient probes. Galois approximations
impose packets of controlled density by finite counting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open H.Row _root_.Filter Filter Topology World Door Sample Common.TruncPath

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    (b : Batch L t a)

def reduced (k : ℕ) : L.G →* Matrix b.I b.I (ZMod (2^k)) :=
  (PadicInt.toZModPow k).mapMatrix.toMonoidHom.comp b.gal

variable {b}

lemma reduced_inv {k : ℕ} {x y : L.G}
    (h : reduced b k x = reduced b k y) : reduced b k x⁻¹ = reduced b k y⁻¹ := by
  rw [←mul_one (reduced b k x⁻¹),←map_one (reduced b k),←mul_inv_cancel y,map_mul,
    ←mul_assoc,←h,←map_mul,inv_mul_cancel,map_one,one_mul]

variable (U : OpenSubgroup L.G)

def embed : U →* GalAbs ℚ :=
  L.G.subtype.comp U.toSubgroup.subtype

instance : (embed U).range.FiniteIndex := by
  have h : IsOpen ((embed U).range : Set (GalAbs ℚ)) :=
    (L.K.fixingSubgroup_isOpen.isOpenMap_subtype_val.comp
      U.isOpen.isOpenMap_subtype_val).isOpen_range
  exact @Subgroup.finiteIndex_of_finite_quotient _ _ _ (Subgroup.quotient_finite_of_isOpen _ h)

variable (b)

def precision (γ : ℝ) := (γ/2) / ((Nat.card b.I : ℝ)^2 + 1)

lemma precision_pos {γ : ℝ} (h : 0 < γ) : 0 < precision b γ := by
  unfold precision
  positivity

private lemma size {γ : ℝ} (h : 0 < γ) (T : Tile) :
    Nat.card (Matrix b.I b.I (ZMod (2^⌊precision b γ * T.m⌋₊))) ≤ (T.k:ℝ)^(γ/2) := by
  let n := ⌊precision b γ * T.m⌋₊
  rw [Nat.card_congr Matrix.of.symm,Nat.card_fun,Nat.card_fun,Nat.card_eq_fintype_card
    (α:=ZMod (2^n)),ZMod.card]
  rw [Tile.k,←pow_mul,←pow_mul]
  push_cast
  rw [←Real.rpow_natCast_mul (by norm_num),←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have he : (n : ℝ) ≤ precision b γ * T.m :=
    Nat.floor_le (mul_nonneg (precision_pos b h).le (by positivity))
  have hd := (le_div_iff₀ (by positivity : 0 < (Nat.card b.I : ℝ)^2+1)).mp
    (show precision b γ ≤ _ from le_refl _)
  linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg T.m),
    mul_le_mul_of_nonneg_right he (show 0 ≤ (Nat.card b.I : ℝ)^2 + 1 by positivity),
    Nat.cast_nonneg (α:=ℝ) n]

def Match (ξ : ℝ) (T : Tile) (x y : U) :=
  reduced b ⌊ξ * T.m⌋₊ y = reduced b ⌊ξ * T.m⌋₊ x

def crowd (γ : ℝ) (T : Tile) (x : U) : Set (GalAbs ℚ) :=
  embed U '' {y | Match b U (precision b γ) T x y}

lemma crowd_nonempty (γ : ℝ) (T : Tile) (x : U) :
    (crowd b U γ T x).Nonempty := Set.Nonempty.image _ ⟨x,rfl⟩

def massCost (γ : ℝ) (T : Tile) :=
  (embed U).range.index * (T.k : ℝ)^(γ/2)

def heightCost (γ : ℝ) (T : Tile) :=
  T.R / (T.k : ℝ)^γ

variable {γ : ℝ}

lemma crowd_thick (hg : 0 < γ) (T : Tile) (K : SubNF) [FiniteDimensional ℚ K] (x : U) :
    Thick K (crowd b U γ T x) (massCost U γ T) :=
  (Thick.of_fiber (S:=crowd b U γ T x) (embed U)
    ((reduced b ⌊precision b γ * T.m⌋₊).comp U.toSubgroup.subtype) x
    (fun y h => ⟨y,h,rfl⟩)).mono
      (mul_le_mul_of_nonneg_left (size b hg T) (Nat.cast_nonneg _))

lemma one_le_massCost (hg : 0 < γ) (T : Tile) : 1 ≤ massCost U γ T :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr
    (show 0 < Nat.card (GalAbs ℚ ⧸ (embed U).range) from Nat.card_pos))
    (Real.one_le_rpow T.k_one (by positivity))

lemma r_le_heightCost (hg : γ ≤ 1 / 2) (T : Tile) : T.r ≤ heightCost γ T := by
  have h₁ : T.r ≤ T.k :=
    max_le T.k_one ((Real.log_le_sub_one_of_pos T.k_pos').trans (by linarith))
  rw [heightCost,le_div_iff₀ (Real.rpow_pos_of_pos T.k_pos' _),Tile.R,←T.w_sq,
    Real.sqrt_sq T.w_pos.le,sq]
  have h₂ : T.w * (T.k : ℝ)^γ ≤ T.k := calc
    _ ≤ √T.k * √T.k := mul_le_mul (Real.sqrt_le_sqrt h₁)
      (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le T.k_one hg)
      (Real.rpow_nonneg T.k_pos'.le _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt T.k_pos'.le
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h₂ T.w_pos.le

lemma tendsto_cost (hg : 0 < γ) {v : Ultrafilter ℕ} {T : ℕ → Tile}
    (hm : Tendsto (fun n => (T n).m) v atTop) :
    Tendsto (fun n => massCost U γ (T n) * heightCost γ (T n) / (T n).R) v (𝓝 0) := by
  apply (tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop (half_pos hg)).comp
      (tendsto_natCast_atTop_atTop.comp (Tile.tendsto_k hm)))
      (a:=((embed U).range.index:ℝ))).congr
  intro n
  change _ / ((T n).k:ℝ)^(γ/2) = _
  have e := Real.rpow_add (T n).k_pos' (γ/2) (γ/2)
  rw [add_halves] at e
  rw [massCost,heightCost,e]
  field_simp [(T n).R_pos.ne',(Real.rpow_pos_of_pos (T n).k_pos' _).ne']

/-! ## Locked echo sampling -/

variable {b U}

lemma Locked.bounded {T : Tile} {q : b.J → Quill} {c β D C : ℝ} {l : Lock b T}
    (h : Locked q U c β D C γ l) (hg : γ ≤ 1/2) (hc : 1 ≤ C)
    (hl : C < (T.k:ℝ)^γ) {ι : Type} (x : ι → U) (j : ℕ)
    (V : AddSubgroup (T.mail b.I)) {s : ℝ} (hs : 1 ≤ s) :
    (echo (l.G j) V s).Bounded spine l.K l.ρ (fun i => crowd b U γ T (x i))
      (echoCost C (density b T.l T.h) s * heightCost γ T)
      (echoCost C (density b T.l T.h) s * T.R) := by
  apply echo_bounded hc (r_le_heightCost hg _) (h.height j) _ _ hs
  rintro i _ ⟨f,_,rfl⟩ z hz
  obtain ⟨_,_,_,k⟩ := h.spells j f f.2 z hz
  have e := mul_le_mul_of_nonneg_left (T.k_d_le j) (zero_le_one.trans hc)
  exact (k.works (e.trans_lt (mul_lt_mul_of_pos_right hl T.R_pos))).mono e

/-- Tile family on fixed left and right band. -/
abbrev tiles (l r : ℕ) (m : ℕ → ℕ) (n : ℕ) : Tile := ⟨l,r,m n⟩

lemma free_law {v : Ultrafilter ℕ} {m : ℕ → ℕ} (hm : Tendsto m v atTop) :
    v.toFilter ≤ atTop := by
  apply tendsto_id'.mp
  apply tendsto_atTop.2
  intro k
  filter_upwards [hm.eventually_gt_atTop ((Finset.range k).sup m)] with n hn
  exact not_lt.mp (fun h => hn.not_ge (Finset.le_sup (Finset.mem_range.mpr h)))

variable {l r : ℕ} {m : ℕ → ℕ} {v : Ultrafilter ℕ}
    {q : b.J → Quill} {c β D C : ℝ}

variable (q U c β D v) in
structure Season (C γ : ℝ) (locks : ∀ n, Lock b (tiles l r m n)) : Prop where
  lim : Tendsto m v atTop
  C_one : 1 ≤ C
  g_pos : 0 < γ
  g_half : γ ≤ 1/2
  rho (n) : 0 < (locks n).ρ
  lock : ∀ᶠ n in v, Locked q U c β D C γ (locks n)


lemma Forge.season (h : Forge q U l r c β D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γ > 0, ∀ {v : Ultrafilter ℕ} {m : ℕ → ℕ}, Tendsto m v atTop →
      ∃ locks : ∀ n, Lock b (tiles l r m n), Season U v q c β D C γ locks := by
  obtain ⟨C,hC,g,hg,he⟩ := h
  let γ := min g (1/2)
  have pos : 0 < γ := by positivity
  refine ⟨C,hC,γ,pos,?_⟩
  intro v m hm
  have hex (n) : ∃ lock : Lock b (tiles l r m n), 0 < lock.ρ ∧
      ((∃ lock : Lock b (tiles l r m n), Locked q U c β D C g lock) →
        Locked q U c β D C γ lock) := by
    by_cases hc : ∃ lock : Lock b (tiles l r m n), Locked q U c β D C g lock
    · obtain ⟨lock,hl⟩ := hc
      exact ⟨lock,hl.radius.1,fun _ => hl.mono le_rfl le_rfl le_rfl (min_le_left ..)⟩
    · exact ⟨default,show (0:ℝ) < 1/2 by norm_num,fun h => (hc h).elim⟩
  choose locks hr hL using hex
  exact ⟨locks,hm,hC,pos,min_le_right ..,hr,(hm.eventually he).mono fun n => hL n⟩

variable {locks : ∀ n, Lock b (tiles l r m n)}

namespace Season

lemma large (h : Season U v q c β D C γ locks) (P : ℝ) :
    ∀ᶠ n in v, P < ((tiles l r m n).k:ℝ)^γ :=
  ((tendsto_rpow_atTop h.g_pos).comp (tendsto_natCast_atTop_atTop.comp
    (Tile.tendsto_k (t:=tiles l r m) h.lim))).eventually_gt_atTop _

lemma enough (h : Season U v q c β D C γ locks) {ι : Type} (x : ι → ℕ → U) :
    ∀ᶠ n in v,
      FiniteDimensional ℚ (locks n).K ∧ (locks n).ρ < 1 ∧
      1 ≤ massCost U γ (tiles l r m n) ∧ 1 ≤ heightCost γ (tiles l r m n) ∧
      ∀ i, Thick (locks n).K (crowd b U γ (tiles l r m n) (x i n))
        (massCost U γ (tiles l r m n)) := by
  filter_upwards [h.lock] with n hn
  have := hn.finite
  exact ⟨hn.finite, hn.radius.2, one_le_massCost U h.g_pos _,
    (Tile.one_le_r _).trans (r_le_heightCost h.g_half _),
    fun i => crowd_thick b U h.g_pos _ _ _⟩

end Season

variable {ι κ : Type}

variable (locks v) in
structure Listeners
    (tests : κ → ∀ n, AddSubgroup ((tiles l r m n).mail b.I))
    (ω : ι → ℕ → Draw spine) (g : ι → ℕ → U) : Prop where
  gal (i n) : (g i n).val.val = (ω i n).g
  circle (i n k) : ‖(ω i n).z k‖ = (locks n).ρ
  agrees (j : ℕ) (s : ℕ) (k : κ) : 1 ≤ s → ∃ y : ℝ, ∀ i,
    Tendsto (fun n => level ((locks n).G j) (tests k n) s (ω i n)) v (𝓝 y)

theorem Season.listen (h : Season U v q c β D C γ locks) [Countable κ]
    (x : ι → ℕ → U) (tests : κ → ∀ n, AddSubgroup ((tiles l r m n).mail b.I)) :
    ∃ ω : ι → ℕ → Draw spine, ∃ g : ι → ℕ → U,
      Listeners v locks tests ω g ∧
        ∀ i n, Match b U (precision b γ) (tiles l r m n) (x i n) (g i n) := by
  let E (w : ℕ × {s : ℕ // 1 ≤ s} × κ) (n : ℕ) :=
    echo ((locks n).G w.1) (tests w.2.2 n) w.2.1.val
  let T := tiles l r m
  obtain ⟨ω,hω,hE⟩ := canSample spine v (free_law h.lim)
    (fun n => (locks n).K) (fun n => (locks n).ρ)
    (fun n => massCost U γ (T n)) (fun n => heightCost γ (T n)) (fun n => (T n).R)
    (fun n i => crowd b U γ (T n) (x i n))
    h.rho (fun _ => Tile.R_pos _) (fun _ _ => crowd_nonempty ..)
    (h.enough x) (tendsto_cost U h.g_pos (T:=T) h.lim) E (by
      rintro ⟨j,⟨s,hs⟩,k⟩
      refine ⟨echoCost C (density b l r) s,echoCost_pos (one_pos.trans_le h.C_one) _ _,?_⟩
      filter_upwards [h.large C,h.lock] with n hn hl
      exact hl.bounded h.g_half h.C_one hn (fun i => x i n) j (tests k n)
        (by exact_mod_cast hs))
  have hex (i : ι) (n : ℕ) : ∃ y : U,
      Match b U (precision b γ) (T n) (x i n) y ∧ y.val.val = (ω i n).g :=
    (hω i n).mem
  choose g hM hg using hex
  refine ⟨ω,g,⟨hg,fun i n => (hω i n).circle,?_⟩,hM⟩
  intro j s k hs
  obtain ⟨y,hy⟩ := hE (j,⟨s,hs⟩,k)
  exact ⟨2*y^2,fun i => ((hy i).pow 2).const_mul 2⟩

/-! ## Integrating geometry -/

variable (q c β D C) in
structure Score {T : Tile} {d : Draw spine} (ε : ℝ) (y : Position b → Pitch b T d) : Prop where
  tonic : Tonic (Real.exp (-D * T.k)) C ε y
  near (τ) : IsPhase T c β τ → dist (y (port b q T τ)) (y (b.points q τ)) ≤ ε*T.w

variable (q) in
def compareAt {T : Tile} {d : Draw spine}
    (y : Position b → Pitch b T d) (f : L.G)
    (V : AddSubgroup (T.mail b.I)) (w : ℂ × ℤ) :=
  signal (dst b T w.2 f) (y (b.points q w.1)) V

variable (q c β D v) in
/-- Good geometry along macro scales. -/
def Harmonious {ω : ℕ → Draw spine}
    (y : ∀ n, Position b → Pitch b (tiles l r m n) (ω n)) :=
  ∀ C, 1 ≤ C → ∀ ε, 0 < ε → ∀ᶠ n in v, Score q c β D C ε (y n)

lemma Locked.score {T : Tile} {d : Draw spine} {lock : Lock b T}
    (h : Locked q U c β D C γ lock)
    {g : U} (hg : g.val.val = d.g) (hz : ∀ i, ‖d.z i‖ = lock.ρ)
    {j : ℕ} {s δ P : ℝ}
    (hs : 1 ≤ s) (hd : 0 < δ) (tune : Tune C (density b T.l T.h) s δ P)
    (hj : eta j ≤ δ) (focal : Focal b T s δ) (hp : P ≤ (T.k:ℝ)^γ)
    {y : Position b → Pitch b T d} (hy : Score q c β D C (slack δ j) y) :
    ∃ w : ℂ × ℤ, IsPhase T c β w.1 ∧
      ∀ V : AddSubgroup (T.mail b.I),
      |level (lock.G j) V s d - offset V s - 2*s*compareAt q y g V w| ≤
        10*density b T.l T.h := by
  obtain ⟨τ,p,hτ,h⟩ := h.spells j g g.2 d.z hz
  rw [hg] at h
  exact ⟨(τ,p),hτ,
    accuracy hs hd tune hj focal (mul_le_mul_of_nonneg_right hp T.R_pos.le) h
      hy.tonic (hy.near τ hτ)⟩

variable {tests : κ → ∀ n, AddSubgroup ((tiles l r m n).mail b.I)}
    {ω : ι → ℕ → Draw spine} {g : ι → ℕ → U}
    {y : ∀ i n, Position b → Pitch b (tiles l r m n) (ω i n)}
variable [Finite ι] [Finite κ]

private lemma level_diff {s a x y z u v : ℝ} (hs : 0 < s)
    (hx : |x - z - 2*s*u| ≤ 10*a) (hy : |y - z - 2*s*v| ≤ 10*a)
    (h : |x - y| ≤ 1) :
    |u - v| ≤ (10*a+1)/s := by
  rw [abs_le] at *
  constructor
  · rw [← neg_div,div_le_iff₀ hs]
    linarith
  · rw [le_div_iff₀ hs]
    linarith

lemma Listeners.eventually_choice
    (h : Listeners v locks tests ω g) (season : Season U v q c β D C γ locks)
    (hy : ∀ i, Harmonious v q c β D (y i))
    {s : ℕ} (hs : 1 ≤ s) :
    ∀ᶠ n in v, ∃ w : ι → ℂ × ℤ, (∀ i, IsPhase (tiles l r m n) c β (w i).1) ∧
      ∀ i i' k, |compareAt q (y i n) (g i n) (tests k n) (w i) -
        compareAt q (y i' n) (g i' n) (tests k n) (w i')| ≤
          (10*density b l r+1)/s := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨δ,hd,P,_,ht⟩ := Tune.exists season.C_one (one_le_density b l r) hs'
  obtain ⟨j,hj⟩ := (tendsto_eta.eventually_le_const hd).exists
  have hy' : ∀ᶠ n in v, ∀ i, Score q c β D C (slack δ j) (y i n) :=
    eventually_all.mpr (fun i => hy i C season.C_one _ (slack_pos hd j))
  let F i k n := level ((locks n).G j) (tests k n) s (ω i n)
  have hF : ∀ᶠ n in v, ∀ i i' k, |F i k n - F i' k n| ≤ 1 := by
    simp only [eventually_all]
    intro i i' k
    obtain ⟨z,hz⟩ := h.agrees j s k hs
    exact ((hz i).sub (hz i')).abs.eventually_le_const (by simp)
  filter_upwards [season.lock,season.large P,hy',hF,
    focal_eventually (s:=tiles l r m) season.lim b s hd] with n hn hl hy' hF focal
  choose w hw hL using fun i =>
    hn.score (h.gal i n) (h.circle i n) hs' hd ht hj focal hl.le (hy' i)
  exact ⟨w,hw,fun i i' k =>
    level_diff (one_pos.trans_le hs') (hL i _) (hL i' _) (hF i i' k)⟩

private lemma choose_diagonal {A : Type*} {P : ℕ → A → Prop} (hp : ∀ n, ∃ x, P n x)
    {Q : ℕ → ℕ → A → Prop} {m : ℕ → ℕ} (hm : Tendsto m v atTop)
    (h : ∀ s, 1 ≤ s → ∀ᶠ n in v, ∃ x, P n x ∧ Q s n x) :
    ∃ (s : ℕ → ℕ) (x : ℕ → A), Tendsto s v atTop ∧ (∀ n, P n (x n)) ∧
      ∀ᶠ n in v, Q (s n) n (x n) := by
  classical
  let R n s := ∃ x, P n x ∧ Q s n x
  let s n := Nat.findGreatest (R n) (m n)
  have hs : Tendsto s v atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hm.eventually_ge_atTop (k+1),h (k+1) (by omega)] with n hn he
    exact (Nat.le_succ k).trans (Nat.le_findGreatest (P:=R n) hn he)
  have w (n) : ∃ x, P n x ∧ (R n (s n) → Q (s n) n x) := by
    by_cases hn : R n (s n)
    · obtain ⟨x,hx,hq⟩ := hn
      exact ⟨x,hx,fun _ => hq⟩
    · obtain ⟨x,hx⟩ := hp n
      exact ⟨x,hx,fun h => (hn h).elim⟩
  choose x hx hq using w
  refine ⟨s,x,hs,hx,?_⟩
  filter_upwards [hm.eventually_ge_atTop 1,h 1 le_rfl] with n hn he
  exact hq n (Nat.findGreatest_spec hn he)

variable (v q c β tests y g) in
structure InTune (w : ι → ℕ → ℂ × ℤ) : Prop where
  phase (i n) : IsPhase (tiles l r m n) c β (w i n).1
  agrees (i i' : ι) (k : κ) :
    Tendsto (fun n => compareAt q (y i n) (g i n) (tests k n) (w i n) -
      compareAt q (y i' n) (g i' n) (tests k n) (w i' n)) v (𝓝 0)

theorem Listeners.tune (h : Listeners v locks tests ω g)
    (season : Season U v q c β D C γ locks)
    (hy : ∀ i, Harmonious v q c β D (y i)) :
    ∃ w, InTune v q c β tests g y w := by
  let F i k n := compareAt q (y i n) (g i n) (tests k n)
  have hw (n) : ∃ w : ι → ℂ × ℤ, ∀ i, IsPhase (tiles l r m n) c β (w i).1 := by
    obtain ⟨z,hz⟩ := exists_phase (tiles l r m n) c β
    exact ⟨fun _ => (z,0),fun _ => hz⟩
  obtain ⟨s,w,hs,hp,hq⟩ := choose_diagonal hw
    (Q:=fun s n w => ∀ i i' k, |F i k n (w i) - F i' k n (w i')| ≤
      (10*density b l r+1)/(s:ℝ)) season.lim
    (fun _ hs => h.eventually_choice season hy hs)
  refine ⟨fun i n => w n i,⟨fun i n => hp n i,fun i i' k => ?_⟩⟩
  exact squeeze_zero_norm' (hq.mono (fun _ ht => ht i i' k))
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs))

/-- Arithmetic-to-analytic transfer. Given the gate theorem's output,
we can choose draws such that *any* good geometric fields subsequently
provided admit phase synchronization of the finitely many quotient
tests. The precision is uniform in the family sizes, scales, and
ultrafilter. -/
theorem Forge.play (h : Forge q U l r c β D) :
    ∃ ξ > 0, ∀ {v : Ultrafilter ℕ} {m : ℕ → ℕ}, Tendsto m v atTop →
      ∀ {I J : Type} [Finite I] [Finite J] (x : I → ℕ → U)
      (tests : J → ∀ n, AddSubgroup ((tiles l r m n).mail b.I)),
      ∃ (ω : I → ℕ → Draw spine) (g : I → ℕ → U),
        (∀ i n, Match b U ξ (tiles l r m n) (x i n) (g i n)) ∧
        ∀ y : ∀ i n, Position b → Pitch b (tiles l r m n) (ω i n),
          (∀ i, Harmonious v q c β D (y i)) → ∃ w, InTune v q c β tests g y w := by
  obtain ⟨C,_,γ,hg,he⟩ := h.season
  refine ⟨_,precision_pos b hg,?_⟩
  intro v m hm I J _ _ x tests
  obtain ⟨locks,hs⟩ := he hm
  obtain ⟨ω,g,hl,hp⟩ := hs.listen x tests
  exact ⟨ω,g,hp,fun _ hy => hl.tune hs hy⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
