module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Decode
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win.Plateau
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Scale

/-!
# Geometry of lifted probes

Plateau fans on shrinking scales across faces. A component
contributing only when each arm comes close to lag modulo the
period has well-defined lift up to deck; these fans give a clear
lens.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function Finset DC
open scoped Classical

def zoom (h : ℝ) (s : Finset ℕ) := h / 8 * (1/4 : ℝ)^#s

def chip (h : ℝ) (J : Finset ℕ) := zoom h J / 8

section
variable {h : ℝ} {s t : Finset ℕ}

theorem zoom_pos (h0 : 0 < h) (s) : 0 < zoom h s := by
  unfold zoom; positivity

theorem chip_pos (h0 : 0 < h) (s) : 0 < chip h s :=
  div_pos (zoom_pos h0 s) (by norm_num)

theorem zoom_bound (h0 : 0 < h) (s) : zoom h s ≤ h / 8 :=
  mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem chip_bound (h0 : 0 < h) (s) : 8 * chip h s ≤ h / 8 := by
  unfold chip; linarith [zoom_bound h0 s]

theorem zoom_anti (h0 : 0 < h) (a : s ⊆ t) : zoom h t ≤ zoom h s :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card a)) (by positivity)

theorem zoom_step (h0 : 0 < h) (a : s ⊂ t) : 4 * zoom h t ≤ zoom h s := by
  unfold zoom
  have q := pow_le_pow_of_le_one (by norm_num) (show (1/4 : ℝ) ≤ 1 by norm_num)
    (Nat.succ_le_of_lt (card_lt_card a))
  rw [pow_succ] at q
  linarith [mul_le_mul_of_nonneg_left q h0.le]

end

lemma mask_ex {X : Fan} (t : ℕ → ℝ)
    (hx : ∀ i ∈ X.leaves, 0 < X.win i (t i - t X.root)) :
    ∃ x ∈ X.mask, x.t = t := by
  let w (i) := X.win i (t i - t X.root) / (1 + Real.exp (-(t i - t X.root)))
  have h : ∃ a, 0 < a ∧ ∀ i ∈ X.leaves, a < w i := by
    rcases X.leaves.eq_empty_or_nonempty with e|e
    · exact ⟨1,one_pos,by simp [e]⟩
    obtain ⟨j,hj,h⟩ := exists_min_image _ w e
    obtain ⟨a,ha,g⟩ := exists_between (show 0 < w j from div_pos (hx j hj) (by positivity))
    exact ⟨a,ha,fun i hi => g.trans_le (h i hi)⟩
  obtain ⟨a,ha,g⟩ := h
  refine ⟨⟨t,fun _ => a,fun _ => ha⟩, fun i hi => ?_,rfl⟩
  have m := (lt_div_iff₀ (by positivity)).mp (g i hi)
  simp only [Box.lag]; linarith

structure Dial (C : Type) (h : ℝ) where
  start : C → ℝ
  period : ℝ
  pos : 0 < h
  big : 8 * h ≤ period

namespace Dial

variable {C : Type} {h : ℝ} (P : Dial C h)
  {J s t : Finset ℕ} {u v : Tape C} {D E : ShortFan h}
  {i j : ℕ} {x : Box} {y r : ℝ}

def time (a : C × ℤ) := P.start a.1 + a.2 * P.period

def lag (u : Tape C) (i j : ℕ) := P.time (u i) - P.time (u j)

theorem lag_match (m : Match s u v) (hi : i ∈ s) (hj : j ∈ s) :
    P.lag u i j = P.lag v i j := by
  unfold lag; rw [m _ hi,m _ hj]

@[simp] theorem lag_wind (u n i j) :
    P.lag (wind n u) i j = P.lag u i j := by
  simp only [lag,time,wind,Int.cast_add]; ring

/-- Lag proximity on a box. -/
def Near (s : Finset ℕ) (u : Tape C) (x : Box) (r : ℝ) :=
  ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → |x.lag i j - P.lag u i j| ≤ r

theorem near_root (X : Fan) (hr : 0 ≤ r)
    (g : ∀ i ∈ X.leaves, |x.lag i X.root - P.lag u i X.root| ≤ r) :
    P.Near X.face u x (2*r) := by
  have b (i) (hi : i ∈ X.face) : |x.lag i X.root - P.lag u i X.root| ≤ r := by
    rcases eq_or_ne i X.root with rfl|ne
    · simpa [lag,Box.lag]
    exact g i (mem_erase.mpr ⟨ne,hi⟩)
  intro i hi j hj
  have a := abs_le.mp (b i hi)
  have c := abs_le.mp (b j hj)
  rw [abs_le]
  unfold Box.lag lag at a c ⊢
  constructor <;> linarith

theorem near_uniq (hu : P.Near s u x h) (hv : P.Near s v x h)
    (m : Match s (baseColor u) (baseColor v)) :
    ∃ n, Match s (wind n u) v := by
  rcases s.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · exact ⟨0,fun i hi => (notMem_empty i hi).elim⟩
  let n := (v j).2 - (u j).2
  have q : wind n u j = v j := Prod.ext (m j hj) (add_sub_cancel ..)
  refine ⟨n,fun i hi => Prod.ext (m i hi) ?_⟩
  have a := abs_le.mp (hv hi hj)
  have b := abs_le.mp (hu hi hj)
  rw [← P.lag_wind u n, lag, q] at b
  unfold lag at a
  unfold time at a b
  have e : (wind n u i).1 = (v i).1 := m i hi
  rw [e] at b
  have pos : 0 ≤ P.period := by linarith [P.pos,P.big]
  rcases lt_trichotomy (wind n u i).2 (v i).2 with lt|eq|gt
  · have z : ((wind n u i).2 : ℝ) + 1 ≤ (v i).2 := by exact_mod_cast (Int.add_one_le_iff.mpr lt)
    linarith [mul_le_mul_of_nonneg_right z pos,P.pos,P.big]
  · exact eq
  · have z : ((v i).2 : ℝ) + 1 ≤ (wind n u i).2 := by exact_mod_cast (Int.add_one_le_iff.mpr gt)
    linarith [mul_le_mul_of_nonneg_right z pos,P.pos,P.big]

/-- Centered stars. -/
def star (k : s.Nonempty) (u : Tape C) (n : ℕ) : ShortFan h :=
  let j := s.min' k
  ⟨⟨s,j,min'_mem s k,fun i => Win.plateau
    (P.lag u i j - zoom h s) (P.lag u i j + zoom h s) n (zoom_pos P.pos s)⟩,
    fun _ _ => Win.short_plateau (zoom_pos P.pos s) (by linarith [zoom_bound P.pos s,P.pos])⟩

@[simp] theorem star_face (k : s.Nonempty) (u n) : (P.star k u n).val.face = s := rfl

@[simp] theorem star_root (k : s.Nonempty) (u n) :
    (P.star k u n).val.root = s.min' k := rfl

theorem star_top (k : s.Nonempty) (u n i y) :
    (P.star k u n).val.win i y ≤ n :=
  Win.plateau_le (zoom_pos P.pos s) (by positivity) _

theorem star_hi (k : s.Nonempty) (n) (hy : |y - P.lag u i (s.min' k)| ≤ zoom h s) :
    (P.star k u n).val.win i y = n :=
  Win.plateau_eq (zoom_pos P.pos s) (by positivity) (by linarith [abs_le.mp hy]) (by linarith [abs_le.mp hy])

theorem star_pos (k : s.Nonempty) (n) (hy : 0 < (P.star k u n).val.win i y) :
    |y - P.lag u i (s.min' k)| ≤ 2 * zoom h s := by
  have w := Win.plateau_pos (hp := zoom_pos P.pos s) hy
  rw [abs_le]
  constructor <;> linarith

theorem star_near (k : s.Nonempty) (n) (hx : x ∈ (P.star k u n).val.mask) :
    P.Near s u x (4 * zoom h s) := by
  rw [show (4:ℝ) = 2 * 2 by norm_num,mul_assoc]
  exact P.near_root (P.star k u n).val (by linarith [zoom_pos P.pos s])
    (fun _ hi => P.star_pos k n (Fan.pos hx hi))

theorem star_step (k : s.Nonempty) {n m : ℕ} (a : n ≤ m)
    (e : ∀ i ∈ s, ∀ j ∈ s, P.lag u i j = P.lag v i j) :
    P.star k u n ≤ P.star k v m :=
  Fan.mk_le le_rfl (fun i hi => by
    rw [e i (mem_of_mem_erase hi) _ (min'_mem s k)]
    exact Win.plateau_mono _ le_rfl le_rfl (Nat.cast_le.mpr a))

theorem star_mono (k : s.Nonempty) (u) : Monotone (P.star k u) :=
  fun _ _ a => P.star_step k a (fun _ _ _ _ => rfl)

theorem le_star (k : s.Nonempty) (a : s ⊆ D.val.face)
    (hx : ∀ x ∈ D.val.mask, P.Near s u x (zoom h s)) :
    ∃ n, D ≤ P.star k u n := by
  obtain ⟨n,g⟩ := (Fan.star_scale_cofinal (min'_mem s k) a).exists
  refine ⟨n,a,fun x m i hi => ?_⟩
  have b : i ∈ s := mem_of_mem_erase hi
  rw [star_root,P.star_hi k n (hx x m b (min'_mem s k))]
  exact (g.2 m i hi).trans_le ((Win.scale_bounds n).high _)

def probe (s : Finset ℕ) (u : Tape C) (D : ShortFan h) :=
  D.val.face = s ∧ ∃ k n, D ≤ P.star (s := s) k u n

theorem probe_congr (e : ∀ i ∈ s, ∀ j ∈ s, P.lag u i j = P.lag v i j) :
    P.probe s u = P.probe s v := by
  funext D; apply propext; constructor
  · rintro ⟨h,k,n,d⟩
    exact ⟨h,k,n,d.trans (P.star_step k le_rfl e)⟩
  · rintro ⟨h,k,n,d⟩
    exact ⟨h,k,n,d.trans (P.star_step k le_rfl (fun i a j b => (e i a j b).symm))⟩

theorem probe_star (k : s.Nonempty) (u n) : P.probe s u (P.star k u n) :=
  ⟨rfl,k,n,le_rfl⟩

theorem probe_join (d : P.probe s u D) (e : P.probe s u E) :
    ∃ F, P.probe s u F ∧ D ≤ F ∧ E ≤ F := by
  obtain ⟨-,k,n,d⟩ := d
  obtain ⟨-,k',m,e⟩ := e
  exact ⟨_,P.probe_star k u (max n m),d.trans (P.star_mono k u (le_max_left ..)),
    e.trans (P.star_mono k u (le_max_right ..))⟩

theorem probe_near (d : P.probe s u D) (hx : x ∈ D.val.mask) :
    P.Near s u x (4 * zoom h s) := by
  obtain ⟨-,k,n,d⟩ := d
  exact P.star_near k n (d.2 hx)

theorem probe_close (d : P.probe s u D) (hx : x ∈ D.val.mask) :
    P.Near s u x h := by
  intro i hi j hj
  exact (P.probe_near d hx hi hj).trans (by linarith [zoom_bound P.pos s,P.pos])

theorem probe_extend (k : s.Nonempty) (a : s ⊆ t) (d : P.probe t u D) :
    ∃ E, P.probe s u E ∧ D ≤ E := by
  rcases a.eq_or_lt with rfl|b
  · exact ⟨D,d,le_rfl⟩
  obtain ⟨n,e⟩ := P.le_star (u := u) k (a.trans d.1.ge) (by
    intro x hx i hi j hj
    exact (P.probe_near d hx (a hi) (a hj)).trans (zoom_step P.pos b))
  exact ⟨_,P.probe_star k u n,e⟩

def Touch (J : Finset ℕ) (a : ℕ → C) (X : Fan) : Prop :=
  ∀ i ∈ X.leaves, ∃ y, 0 < X.win i y ∧ ∃ n : ℤ,
    |y - (P.start (a i) - P.start (a X.root) + n * P.period)| ≤ 2 * chip h J

def Hit (J : Finset ℕ) (u : Tape C) (X : Fan) : Prop :=
  ∃ x ∈ X.mask, P.Near X.face u x (4 * chip h J)

theorem hit_up {X Y} (p : X ≤ Y) (g : P.Hit J u X) :
    P.Hit J u Y := by
  obtain ⟨x,hx,h⟩ := g
  exact ⟨x,p.2 hx,fun _ hi _ hj => h (p.1 hi) (p.1 hj)⟩

theorem hit_exists {X a} (g : P.Touch J a X) :
    ∃ u, baseColor u = a ∧ P.Hit J u X := by
  have q i : ∃ y, ∃ n : ℤ, (i = X.root → y = 0 ∧ n = 0) ∧
      (i ∈ X.leaves → 0 < X.win i y ∧
        |y - (P.start (a i) - P.start (a X.root) + n * P.period)| ≤ 2 * chip h J) := by
    by_cases hi : i ∈ X.leaves
    · obtain ⟨y,p,n,b⟩ := g i hi
      exact ⟨y,n,fun e => ((mem_erase.mp hi).1 e).elim,fun _ => ⟨p,b⟩⟩
    exact ⟨0,0,fun _ => ⟨rfl,rfl⟩,fun e => (hi e).elim⟩
  choose t n r w using q
  obtain ⟨rt,rn⟩ := r X.root rfl
  obtain ⟨x,hx,xt⟩ := mask_ex t (X := X) (by intro i hi; rw [rt,sub_zero]; exact (w i hi).1)
  let u i := (a i, n i)
  refine ⟨u,rfl,x,hx,?_⟩
  rw [show (4:ℝ) = 2 * 2 by norm_num,mul_assoc]
  refine P.near_root X (by linarith [chip_pos P.pos J]) (fun i hi => ?_)
  have e : P.lag u i X.root = P.start (a i) - P.start (a X.root) + n i * P.period := by
    simp only [u,lag,time,rn,Int.cast_zero]
    ring
  rw [e,Box.lag,xt,rt,sub_zero]
  exact (w i hi).2

theorem probe_hit (p : P.probe s u D) (g : P.Touch J (baseColor u) D.val) :
    P.Hit J u D.val := by
  obtain ⟨v,e,x,hx,b⟩ := P.hit_exists g
  have a : P.Near D.val.face v x h := fun _ hi _ hj =>
    (b hi hj).trans (by linarith [P.pos,chip_bound P.pos J])
  obtain rfl := p.1
  obtain ⟨n,m⟩ := P.near_uniq a (P.probe_close p hx)
    (show Match D.val.face (baseColor v) (baseColor u) by rw [e])
  refine ⟨x,hx,?_⟩
  intro i hi j hj
  rw [← P.lag_match m hi hj,P.lag_wind]
  exact b hi hj

theorem tiny_probe (k : InPlay J D) (t : D.val.Short (chip h J))
    (g : P.Hit J u D.val) : P.probe D.val.face u D := by
  obtain ⟨x,hx,b⟩ := g
  refine ⟨rfl,k.face.ne,P.le_star k.face.ne le_rfl ?_⟩
  intro y hy i hi j hj
  have q := t.lag (chip_pos P.pos J) hy hx hi hj
  rw [Real.dist_eq,abs_lt] at q
  apply le_trans _ (zoom_anti P.pos k)
  have w := abs_le.mp (b hi hj)
  unfold chip at q w
  rw [abs_le]
  constructor <;> linarith

theorem arm_close {X} (t : Fan.Short X h) (g : P.Hit J u X)
    (hi : i ∈ X.leaves) (hy : 0 < X.win i y) :
    |y - P.lag u i X.root| ≤ 2 * h := by
  obtain ⟨x,hx,b⟩ := g
  have a := (t i hi).dist hy (Fan.pos hx hi)
  rw [Real.dist_eq,abs_lt] at a
  have w := abs_le.mp (b (mem_of_mem_erase hi) X.rooted)
  rw [abs_le]
  constructor <;> linarith [chip_bound P.pos J,P.pos]

variable {R : Type} [Ring R] {G : Germ R h}

/-- Projective decomposition on short fans, with each arm touching. -/
structure Mosaic (J : Finset ℕ) (G : Germ R h) where
  proj (a : ℕ → C) (D : ShortFan h) : G.val D →ₗ[R] G.val D
  congr {D : ShortFan h} (k : InPlay J D) {a b} (m : Match D.val.face a b) :
    proj a D = proj b D
  ortho {D : ShortFan h} (k : InPlay J D) {a b} (m : ¬ Match D.val.face a b) (x) :
    proj a D (proj b D x) = 0
  factor {D E : ShortFan h} (k : InPlay J D) (p : D ≤ E) (a x) :
    proj a D (G.res p (proj a E x)) = proj a D (G.res p x)
  ext {D : ShortFan h} (k : InPlay J D) {x y} : (∀ a, proj a D x = proj a D y) → x = y
  touch {D : ShortFan h} (k : InPlay J D) {a} : proj a D ≠ 0 → P.Touch J a D.val

namespace Mosaic

variable {P} (M : P.Mosaic J G)

def lens : Lens J C G where
  proj := M.proj
  proj_congr k m := M.congr k m
  factor a k p x := M.factor k p a x
  probe := P.probe
  face p := p.1
  localize m := P.probe_congr (fun _ hi _ hj => P.lag_match m hi hj)
  periodic _ _ _ := P.probe_congr (fun _ _ _ _ => P.lag_wind ..)
  join _ := P.probe_join
  extend k _ a := P.probe_extend k.ne a

theorem clear [Finite C] : M.lens.Clear (chip h J) where
  pos := chip_pos P.pos J
  bound := by linarith [chip_bound P.pos J,P.pos]
  ext k := M.ext k
  few {D} k := by
    let j : D.val.face := ⟨_,D.val.rooted⟩
    let f (b : D.val.face → C) (i) := if hi : i ∈ D.val.face then b ⟨i,hi⟩ else b j
    refine (Set.finite_range (fun b => M.proj (f b) D)).subset ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨fun i => a i, M.congr k (fun i hi => by simp [f,hi])⟩
  ortho k := M.ortho k
  lift k t _ live := by
    obtain ⟨u,e,g⟩ := P.hit_exists (M.touch k live)
    exact ⟨u,e,P.tiny_probe k t g⟩
  uniq k _ _ _ p q live m := by
    obtain ⟨x,hx,-⟩ := P.probe_hit p (M.touch k live)
    exact P.near_uniq (P.probe_close p hx) (P.probe_close q hx) m
  up k _ t _ p live a :=
    P.tiny_probe (k.up a) t (P.hit_up a (P.probe_hit p (M.touch k live)))

end Mosaic
end Dial
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
