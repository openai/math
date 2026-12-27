module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Hypotheses
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thick


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Real

namespace BSD.P3.Telescope

open Stars

variable {ι G : Type}
variable {b : Base ι G} {P : Aster ι G → Prop}
variable {c d : ℝ}

structure Scan (b : Base ι G) (P : Aster ι G → Prop) (c d : ℝ) where
  hp : Habitat b P
  A : Subtype P
  i : ι
  leaf : A.val.Leaf i
  range : Aster.Ctrl c d A.val
  δ : ℝ
  mesh : exp (-(d+c)) ≤ δ

namespace Scan

variable (s : Scan b P c d)

def length : ℕ := ⌈(d+2*c)/s.δ⌉₊ + 4

def x (n : ℕ) : ℝ := -c - 3*s.δ + n * s.δ

lemma pos : 0 < s.δ := (exp_pos _).trans_le s.mesh

lemma xs (n) : s.x (n+1) = s.x n + s.δ := by
  unfold x; push_cast; ring


lemma x_mono : Monotone s.x :=
  monotone_nat_of_le_succ fun n => by rw [xs]; exact le_add_of_nonneg_right s.pos.le

lemma x_last : d+c+s.δ ≤ s.x s.length := by
  have h := (div_le_iff₀ s.pos).mp (Nat.le_ceil ((d+2*c)/s.δ))
  unfold x length; push_cast; linarith

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound in
lemma moderate (hc : 0 ≤ c) {I : Type} {D : I → ℝ} (hD : ∀ i, 0 ≤ D i)
    (s : ∀ i, Scan b P c (D i)) :
    Moderate D (fun i => Fintype.card (Fin (s i).length)) := by
  have hg : Moderate D (fun i => (D i+2*c)*exp (D i+c)+5) :=
    (((Moderate.refl D).add (.const _ _)).mul ((Poly.refl D).add (.const _ _)).exp).add (.const _ _)
  refine hg.of_le' fun i => ?_
  rw [Fintype.card_fin, Nat.abs_cast]
  unfold length; push_cast
  have := hD i
  have := (s i).pos
  have le : (D i+2*c)/(s i).δ ≤ (D i+2*c)*exp (D i+c) := by
    rw [← inv_inv (exp _), ← div_eq_mul_inv, ← exp_neg]
    gcongr
    exact (s i).mesh
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (D i+2*c)/(s i).δ by positivity)]

open Window

def pane (u v : ℝ) (g) := s.A.val.wind s.i g * plateau u v s.δ

lemma pane_le (u v) : s.pane u v ≤ s.A.val.wind s.i :=
  fun _ _ => mul_le_of_le_one_right (nonneg ..) (plateau_le_one ..)


lemma pane_pos {u v g t} (h : 0 < s.pane u v g t) :
    t ∈ Set.Icc (-c) (d+c) ∧ t ∈ Set.Ioo (u-s.δ) (v+s.δ) :=
  ⟨(s.range _ s.leaf g).supp _ (h.trans_le (s.pane_le u v g t)),
    (plateau_pos s.pos).mp (pos_of_mul_pos_right h (nonneg ..))⟩

lemma pane_full {u v g t}
    (h : t ∈ Set.Icc (-c) (d+c) → t ∈ Set.Icc u v) :
    s.pane u v g t = s.A.val.wind s.i g t := by
  rw [pane,mul_apply]
  rcases (nonneg (s.A.val.wind s.i g) t).eq_or_lt with e|p
  · rw [← e, zero_mul]
  rw [plateau_one s.pos (h ((s.range _ s.leaf g).supp _ p)),mul_one]

lemma pane_pair (v u : ℝ) (h : u ≤ v) (g t) :
    let a := s.A.val.wind s.i g t
    let l := s.pane (-c) v g t
    let r := s.pane u (d+c) g t
    let m := s.pane u v g t
    a = max l r ∧ m = min l r := by
  have l := s.pane_le (-c) v g t
  have r := s.pane_le u (d+c) g t
  dsimp only
  rcases (nonneg (s.A.val.wind s.i g) t).eq_or_lt with e|p
  · simp [pane, ← e]
  obtain ⟨lo,hi⟩ := (s.range _ s.leaf g).supp _ p
  rcases le_total t v with ht|ht
  · rw [s.pane_full (u := -c) (v := v) (fun _ => ⟨lo,ht⟩), max_eq_left r, min_eq_right r]
    refine ⟨rfl,?_⟩
    have endcap (z : ℝ) (hz : t ≤ z) :
        smoothTransition ((z+s.δ-t)/s.δ) = 1 :=
      smoothTransition.one_of_one_le ((le_div_iff₀ s.pos).mpr (by linarith))
    simp [pane,plateau_apply s.pos,endcap _ ht,endcap _ hi]
  · rw [s.pane_full (u := u) (v := d+c) (fun _ => ⟨h.trans ht,hi⟩), max_eq_right l, min_eq_left l]
    refine ⟨rfl,?_⟩
    have start (z : ℝ) (hz : z ≤ t) :
        smoothTransition ((t-(z-s.δ))/s.δ) = 1 :=
      smoothTransition.one_of_one_le ((le_div_iff₀ s.pos).mpr (by linarith))
    simp [pane,plateau_apply s.pos,start _ (h.trans ht),start _ lo]

lemma width (v u : ℝ) (h : u+s.δ ≤ v) (g t y)
    (l : s.pane (-c) v g t < s.pane u (d+c) g t)
    (r : s.pane u (d+c) g y < s.pane (-c) v g y) :
    s.δ ≤ |t-y| := by
  have hl : v < t := by
    by_contra! e
    rw [s.pane_full (u := -c) (v := v) (fun h => ⟨h.1,e⟩)] at l
    exact l.not_ge (s.pane_le ..)
  have hr : y < u := by
    by_contra! e
    rw [s.pane_full (u := u) (v := d+c) (fun h => ⟨e,h.2⟩)] at r
    exact r.not_ge (s.pane_le ..)
  exact le_trans (by linarith) (le_abs_self (t-y))

def sub (u v : ℝ) : Subtype P :=
  ⟨_, s.hp.down s.A.property s.leaf
    (b.palette.map ((s.hp.valid _ s.A.property).2 s.i) (· * plateau u v s.δ)) (s.pane_le u v)⟩

lemma sub_wind (u v) : (s.sub u v).val.wind s.i = s.pane u v := Aster.setWind_wind_self ..

lemma trim (u v) : Trim s.A.val (s.sub u v).val := .setWind (s.pane_le u v)

lemma enlarged : Aster.Ctrl (c+1) d s.A.val := s.range.mono (by linarith) (by linarith)

lemma ctrl (hd : 0 ≤ d) (u v) : Aster.Ctrl (c+1) d (s.sub u v).val := by
  intro j hj g
  rcases eq_or_ne j s.i with e|ne
  · rw [e,s.sub_wind]
    exact (s.range _ s.leaf g).cutoff hd _ _ s.mesh
  simp only [sub,Aster.setWind_wind_of_ne _ ne]
  exact s.enlarged j hj g

def left (n : ℕ) := s.sub (-c) (s.x n + s.δ)
def right (n : ℕ) := s.sub (s.x n) (d+c)
def step (n : ℕ) := s.sub (s.x n) (s.x (n+1) + s.δ)

lemma short_of {ε : ℝ} (he : 4*s.δ < ε) (n) : ShortWind ε ((s.step n).val.wind s.i) := by
  rw [step,s.sub_wind]
  refine ⟨_,_,?_, fun _ _ h => Set.Ioo_subset_Icc_self (s.pane_pos h).2⟩
  rw [xs]
  linarith

def cutAux (hd : 0 ≤ d) (v u : ℝ) (h : u+s.δ ≤ v) :
    Cut P (c+1) d where
  parent := s.A.val
  i := s.i
  leaf := s.leaf
  u := s.pane (-c) v
  v := s.pane u (d+c)
  both := s.pane u v
  hi g t := (s.pane_pair v u ((le_add_of_nonneg_right s.pos.le).trans h) g t).1
  lo g t := (s.pane_pair v u ((le_add_of_nonneg_right s.pos.le).trans h) g t).2
  sep := ⟨_,s.pos,s.width v u h⟩
  within := ⟨s.A.property,(s.sub ..).property,(s.sub ..).property,(s.sub ..).property⟩
  ctrl := ⟨s.enlarged,s.ctrl hd _ _,s.ctrl hd _ _,s.ctrl hd _ _⟩

def cut (hd : 0 ≤ d) (n) :=
  s.cutAux hd (s.x n + s.δ) (s.x n) le_rfl

def bridge (hd : 0 ≤ d) (n) :=
  s.cutAux hd (s.x (n+1) + s.δ) (s.x n)
    (add_le_add_left (s.x_mono (Nat.le_succ _)) _)

variable [Group G]

lemma left_zero : (s.left 0).val.mask = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  have h := Aster.wind_pos_of_mem hz (i := s.i) s.leaf
  rw [left,s.sub_wind] at h
  obtain ⟨⟨lo,_⟩,_,hi⟩ := s.pane_pos h
  simp [x] at hi lo
  linarith [s.pos]

lemma right_last : (s.right s.length).val.mask = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  have h := Aster.wind_pos_of_mem hz (i := s.i) s.leaf
  rw [right,s.sub_wind] at h
  obtain ⟨⟨_,hi⟩,lo,_⟩ := s.pane_pos h
  linarith [s.x_last]

lemma left_le (n) : s.left (n+1) ≤ s.left n := by
  have h : s.pane (-c) (s.x n + s.δ) ≤ s.pane (-c) (s.x (n+1) + s.δ) := by
    intro g t
    rcases (nonneg (s.pane (-c) (s.x n + s.δ) g) t).eq_or_lt with e|p
    · rw [← e]
      exact nonneg ..
    · have hi := (s.pane_pos p).2.2
      rw [xs,s.pane_full (v := s.x n + s.δ + s.δ) (fun h => ⟨h.1,hi.le⟩)]
      exact s.pane_le ..
  exact s.A.val.setWind_antitone s.i h

lemma right_le (n) : s.right n ≤ s.right (n+1) := by
  have h : s.pane (s.x (n+1)) (d+c) ≤ s.pane (s.x n) (d+c) := by
    intro g t
    rcases (nonneg (s.pane (s.x (n+1)) (d+c) g) t).eq_or_lt with e|p
    · rw [← e]
      exact nonneg ..
    · have lo := (s.pane_pos p).2.1
      rw [xs, add_sub_cancel_right] at lo
      rw [s.pane_full (u := s.x n) (fun h => ⟨lo.le,h.2⟩)]
      exact s.pane_le ..
  exact s.A.val.setWind_antitone s.i h

end Scan

open Preadditive

variable [Group G]
variable {C : Type*} [Category* C] [Preadditive C] {X : Subtype P ⥤ C}

namespace Scan

private def Via {A B T : C} (f : A ⟶ T) (l : A ⟶ B) : Prop :=
  ∃ g, l ≫ g = f

private lemma Via.sub {A B T : C} {f g : A ⟶ T} {l : A ⟶ B}
    (hf : Via f l) (hg : Via g l) : Via (f-g) l :=
  let ⟨a,ha⟩ := hf
  let ⟨b,hb⟩ := hg
  ⟨a-b,by rw [comp_sub,ha,hb]⟩

omit [Preadditive C] in
private lemma via_of {A B D : Subtype P} {T}
    {f : X.obj A ⟶ T} {l : A ⟶ B} (hf : Via f (X.map l))
    {r : A ⟶ D} (h : D ≤ B) :
    Via f (X.map r) :=
  let ⟨a,ha⟩ := hf
  ⟨X.map (homOfLE h) ≫ a, by rw [← Category.assoc,← X.map_comp]; exact ha⟩

omit [Preadditive C] in
/-- If a map factors both ways in a cartesian square whose diagonal
is split epi, then it factors via the meet by the obvious formula. -/
private lemma factor {A B D E T : C} {l : A ⟶ B} {r : A ⟶ D}
    {v : B ⟶ E} {w : D ⟶ E} (sq : IsPullback l r v w)
    {f : A ⟶ T} (hf : Via f l) (hf' : Via f r)
    (m : A ⟶ E) (hm : l ≫ v = m) (s : E ⟶ A) (hs : s ≫ m = 𝟙 _) :
    m ≫ s ≫ f = f := by
  obtain ⟨z,hl,hr⟩ := sq.exists_lift l (m ≫ s ≫ r) (by
    rw [hm,Category.assoc,Category.assoc,← sq.w,hm,hs,Category.comp_id])
  have zl : z ≫ f = f :=
    let ⟨a,ha⟩ := hf
    by rw [← ha, ← Category.assoc,hl]
  have zr : z ≫ f = m ≫ s ≫ f :=
    let ⟨a,ha⟩ := hf'
    by rw [← ha, ← Category.assoc,hr,Category.assoc,Category.assoc]
  exact zr.symm.trans zl

variable (s : Scan b P c d)

def L (n) : s.A ⟶ s.left n := homOfLE (s.trim _ _).le
def R (n) : s.A ⟶ s.right n := homOfLE (s.trim _ _).le
def M (n) : s.A ⟶ s.step n := homOfLE (s.trim _ _).le

private lemma partition (hd : 0 ≤ d) (hx : Subdivision X)
    (u : ℕ → (X.obj s.A ⟶ X.obj s.A))
    (hl : ∀ n, Via (u n) (X.map (s.L n)))
    (hr : ∀ n, Via (𝟙 _ - u n) (X.map (s.R n)))
    (v : ∀ n, X.obj (s.step n) ⟶ X.obj s.A)
    (hv : ∀ n, v n ≫ X.map (s.M n) = 𝟙 _) :
    ∑ n : Fin s.length, X.map (s.M n) ≫ v n ≫ (u (n+1 : ℕ) - u n) = 𝟙 _ := by
  have h₀ : u 0 = 0 := by
    obtain ⟨a,ha⟩ := hl 0
    rw [← ha,(hx.empty _ s.left_zero).eq_of_src a 0, comp_zero]
  have h₁ : 𝟙 _ = u s.length := by
    obtain ⟨a,ha⟩ := hr s.length
    rw [← sub_eq_zero, ← ha,(hx.empty _ s.right_last).eq_of_src a 0, comp_zero]
  have f (n : ℕ) : X.map (s.M n) ≫ v n ≫ (u (n+1) - u n) = u (n+1)-u n := by
    have l : Via (u (n+1)-u n) (X.map (s.L (n+1))) :=
      (hl (n+1)).sub (via_of (hl n) (s.left_le n))
    have r : Via (u (n+1)-u n) (X.map (s.R n)) := by
      rw [← sub_sub_sub_cancel_left _ _ (𝟙 _)]
      exact (hr n).sub (via_of (hr (n+1)) (s.right_le n))
    exact factor (hx.pullback _ (s.bridge hd n).within) l r _
      (X.map_comp _ _).symm _ (hv n)
  simp_rw [f]
  rw [Fin.sum_univ_eq_sum_range (fun n => u (n+1)-u n), Finset.sum_range_sub,h₀,sub_zero, ← h₁]

end Scan

variable {m : Meter C} [m.Lawful] {bw : ι → ℝ} {p : ℕ} {I : Type}

open Scan in
lemma reconstruct (h : Still m X bw p) (hx : Subdivision X)
    {D : I → ℝ} (hd : ∀ i, 0 ≤ D i) (s : ∀ i, Scan b P c (D i)) :
    ∃ v : ∀ t : I × ℕ, X.obj ((s t.1).step t.2) ⟶ X.obj (s t.1).A,
      m.Good (D ∘ Prod.fst) v ∧
      ∀ i, ∑ n : Fin (s i).length, X.map ((s i).M n) ≫ v (i,n) = 𝟙 _ := by
  have hd' : ∀ t : I × ℕ, 0 ≤ D t.1 := fun _ => hd _
  have hA (t : I × ℕ) := (s t.1).enlarged
  obtain ⟨l,r,hl,-,eqn⟩ := h.join hd' (fun t => (s t.1).cut (hd _) t.2)
  let u (t : I × ℕ) : X.obj (s t.1).A ⟶ X.obj (s t.1).A := X.map ((s t.1).L t.2) ≫ l t
  have hu : m.Good (D ∘ Prod.fst) u :=
    (h.stay hd' hA (fun t => (s t.1).ctrl (hd _) _ _) (fun _ => rfl)
      (fun t => (s t.1).L t.2)).comp hl
  have w (t : I × ℕ) : Subwindows (s t.1).A.val ((s t.1).step t.2).val := by
    exact ⟨rfl,rfl,((s t.1).trim _ _).wind⟩
  obtain ⟨v,gv,hv⟩ := h.split hd' hA (fun t => (s t.1).ctrl (hd _) _ _) w (fun t => (s t.1).M t.2)
  refine ⟨_, gv.comp ((hu.pull (fun t : I × ℕ => (t.1,t.2+1))).sub hu), fun i => ?_⟩
  exact (s i).partition (hd i) hx (fun n => u (i,n)) (fun n => ⟨l (i,n), rfl⟩)
    (fun n => ⟨r (i,n), eq_sub_iff_add_eq'.mpr (eqn (i,n))⟩)
    (fun n => v (i,n)) (fun n => hv (i,n))

end BSD.P3.Telescope

end OAI.NumberTheory.BirchSwinnertonDyer
