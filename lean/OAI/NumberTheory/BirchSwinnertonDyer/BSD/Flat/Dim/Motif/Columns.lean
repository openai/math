module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Motif.Motif
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Arrow.Arrow

/-! # Geometry on tiles and paths

Estimates in a normalized modular metric, to be used to derive the menu
comparisons in the orientation motif. For a tile, compactness/rigidity is
factored out into Arrow. For a path, a direct telescope of the CAT(0)
quad inequality suffices, since the directional distance is much
larger than even the whole path length (we can choose m very large
depending on L; the path here runs between corresponding levels,
using horizontal links and joins). -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


noncomputable section

namespace Motif.Frame

variable {k : ℕ}

theorem pw_pos {n : ℕ} (h : ∃ a, n = 2^a) : 0 < n := by
  obtain ⟨_,rfl⟩ := h
  positivity

variable (F : Frame k)

theorem mp : 0 < (F.m : ℝ) := by exact_mod_cast F.m_pos
theorem mp' : 0 < (F.M : ℝ) := by exact_mod_cast F.m_pos.trans F.m_lt
theorem Dp : 0 < (F.D : ℝ) := by exact_mod_cast pw_pos F.D_pow
theorem rp : 0 < (F.r : ℝ) := by exact_mod_cast pw_pos F.r_pow
theorem Lp : 0 < (F.L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne F.L)

private theorem ray_inj {r : ℝ} (hr : 0 < r) :
    Function.Injective (fun d : Dir k => ray r d.1 d.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  replace h := congrFun h i
  by_cases e : j = i <;> cases b <;> cases c <;> simp [e] at h ⊢ <;> linarith

theorem pos_inj : Function.Injective F.pos := by
  intro x y h
  have e := congrArg (euclid · 0) h
  have hlt := F.m_lt
  have hm := F.m_pos
  cases x <;> cases y <;> simp at e ⊢
  all_goals first | exact ray_inj F.mp h | exact ray_inj F.mp' h | (norm_cast at e; omega)

/-- Use strictly positive costs, including 1 for any vertical self-link,
and small charge for joins even when not dynamic. -/
def rate : Link k → ℝ
  | .inl (_,(x,y)) => if x=y then 1 else euclid (F.pos x) (F.pos y)
  | .inr _ => 1

def joinRate (j : Fin F.L) : ℝ := if j+1 = 0 then 1 else (F.L:ℝ)⁻¹

def rate' : Supply₂ k F.L → ℝ
  | (_, .inl e) => F.rate e
  | (j, .inr _) => F.joinRate j

theorem rate_pos (e) : 0 < F.rate e := by
  rcases e with ⟨b,x,y⟩ | x
  · rw [rate]
    split
    · exact zero_lt_one
    · exact Plane.pos (F.pos_inj.ne ‹_›)
  · exact zero_lt_one

theorem join_pos (j) : 0 < F.joinRate j := by
  unfold joinRate
  split
  · exact zero_lt_one
  · exact inv_pos.mpr F.Lp

theorem rate'_pos (e) : 0 < F.rate' e := by
  rcases e with ⟨_,e|x⟩
  · exact F.rate_pos _
  · exact F.join_pos _

theorem join_le (j) : F.joinRate j ≤ 1 := by
  have h : 1 ≤ (F.L : ℝ) := by linarith [show 2 ≤ (F.L:ℝ) by exact_mod_cast F.L_two]
  unfold joinRate
  split <;> simp [inv_le_one_of_one_le₀ h]

theorem rate_bound (e) :
    F.length₁ e + (if dynamic e then 1 else 0) ≤ F.rate e := by
  rcases e with ⟨_,x,y⟩|x
  · by_cases h : x = y <;> simp [length₁,dynamic,rate,linkLoc,h]
  · simp [length₁,dynamic,rate,linkLoc]

theorem rate'_bound (e) :
    F.length₂ e + (if dynamic₂ e then 1 else 0) ≤ F.rate' e := by
  rcases e with ⟨j,e|x⟩
  · exact F.rate_bound e
  · simp [length₂,sup₂,dynamic₂,rate',joinRate]
    split <;> simp

/-- Coarse cap, only for surcharges. -/
def cap := (2:ℝ)*F.M + 1

theorem cap_one : 1 ≤ F.cap := by unfold cap; linarith [F.mp']

theorem rate_cap (e) : F.rate e ≤ F.cap := by
  rcases e with ⟨_,x,y⟩|x
  · rw [rate]; split
    · exact F.cap_one
    · apply (Plane.triangle _ 0 _).trans
      rw [Plane.comm 0]
      unfold cap
      linarith only [pos_bound F x,pos_bound F y]
  · exact F.cap_one

theorem rate'_cap (e) : F.rate' e ≤ F.cap := by
  rcases e with ⟨_,e|x⟩
  · exact F.rate_cap _
  · exact (F.join_le _).trans F.cap_one

end Motif.Frame

namespace Motif

variable {k : ℕ}

abbrev PairTable (k : ℕ) := Party₁ k → Party₁ k → ℝ

def catSum (d : PairTable k) :=
  ∑ c, d (catLoc c false) (catLoc c true)

def cross (d : PairTable k) (i : Dir k) :=
  d (dirLoc i false) (dirLoc i true)

def base (d : PairTable k) :=
  d (false, center) (true, center)

namespace Frame

/-- Compactness criterion (see Arrow.choose). -/
def Gain (k : ℕ) (m M r ε : ℝ) : Prop :=
  ∀ d : Arrow.Table k, Arrow.Good d → Arrow.Close M d →
    ∃ i b, Arrow.center d + k*m ≤ k * Arrow.arrow m d i b + ε + r * Arrow.deficit M d

def Fast (L m : ℝ) := L * (2^2 + (2*L)^2) ≤ 2*m

variable (F : Frame k)

structure TileMetric (d : PairTable k) : Prop where
  allow : Allowed d
  link (e) : d (linkLoc e false) (linkLoc e true) ≤ F.rate e

namespace TileMetric

variable {F} {d : PairTable k} (h : F.TileMetric d)
include h

theorem vert (a x y) : d (a,x) (a,y) ≤ euclid (F.pos x) (F.pos y) := by
  by_cases e : x = y
  · subst y; simp [h.allow.self]
  simpa [rate,e,linkLoc] using h.link (.inl (a,x,y))

theorem across (x) : d (false,x) (true,x) ≤ 1 := h.link (.inr x)

theorem radial (a i) : d (a,center) (a,inner i) ≤ F.m := by
  apply (h.vert ..).trans
  rw [Plane.comm]
  simp

theorem cat : catSum d ≤ 4*k*F.M := by
  have v (c : CatIdx k) : d (catLoc c false) (catLoc c true) ≤ 2 * F.M :=
    (h.vert ..).trans (by rw [pos_tip,pos_tip,Plane.ray_dist]; simp)
  apply (Finset.sum_le_sum (fun c _ => v c)).trans
  simp [CatIdx]
  exact le_of_eq (by ring)

theorem extend : ∃ e : Arrow.Table k, Arrow.Good e ∧ Arrow.Close F.M e ∧
    ∀ a x b y, e (a,F.pos x) (b,F.pos y) = d (a,x) (b,y) := by
  obtain ⟨X,_,_,_,hx,p,eq⟩ := h.allow.realize
  have : Nonempty X := ⟨p (false, center)⟩
  choose f hf he using fun a =>
    Plane.extend F.pos (fun x => p (a,x)) zero_le_one (by simpa [eq] using h.vert a)
  let g (x : Arrow.Pt k) := f x.1 x.2
  let e (x y) := dist (g x) (g y)
  have r a x b y : e (a,F.pos x) (b,F.pos y) = d (a,x) (b,y) := by simp [e,g,he,eq]
  refine ⟨e, ⟨hx.pull g, ?_, ?_⟩, ?_,r⟩
  · simpa [e,g] using hf
  · exact (r _ center _ center).trans_le (h.across _)
  · exact fun i b => (r _ (tip (i,b)) _ (tip (i,b))).trans_le (h.across _)

theorem oriented {ε} (gain : Gain k F.m F.M F.r ε) :
    ∃ i, F.r * catSum d + base d ≤ k * cross d i +
      (4*k*F.M*F.r - k*F.m + ε : ℝ) := by
  obtain ⟨e,g,cl,r⟩ := h.extend
  obtain ⟨j,b,z⟩ := gain e g cl
  have df : Arrow.deficit F.M e = 4*k*F.M - catSum d := by
    rw [Arrow.deficit,Finset.sum_sub_distrib]
    congr 1
    · simp; ring
    · exact Finset.sum_congr rfl fun p _ =>
        r _ (tip (p.2,false)) _ (tip (p.2,true))
  have c : Arrow.center e = base d := r _ center _ center
  have a : Arrow.arrow F.m e j b = cross d (j,b) := r false center true (inner (j,b))
  rw [df,c,a] at z
  exact ⟨(j,b), by linarith only [z]⟩

end TileMetric

abbrev PathTable := Party₂ k F.L → Party₂ k F.L → ℝ

def edge (d : F.PathTable) (j : Fin F.L) : PairTable k :=
  fun x y => d (j,x) (j,y)

structure PathMetric (d : F.PathTable) : Prop where
  allow : Allowed d
  link (e) : d (sup₂ e false) (sup₂ e true) ≤ F.rate' e

private theorem quad {P : Type} {d : P → P → ℝ} (h : Allowed d) (a b c t : P) :
    d a c ^ 2 ≤ d b c ^ 2 + (d a t ^ 2 - d b t ^ 2) + (d a b ^ 2 + d c t ^ 2) := by
  obtain ⟨X,_,_,_,_,p,e⟩ := h.realize
  have q := CAT.quad_strong (p a) (p b) (p c) (p t)
  rw [dist_comm (p t) (p a)] at q
  simp only [e] at q
  linarith only [q,sq_nonneg (dist (CAT.mid (p a) (p c)) (CAT.mid (p b) (p t)))]

namespace PathMetric

variable {F} {d : F.PathTable} (h : F.PathMetric d)
include h

theorem tile (j) : F.TileMetric (F.edge d j) :=
  ⟨h.allow.pull _,fun e => h.link (j,.inl e)⟩

def start {L : ℕ} (j : Fin L) (x : Level k) : Party₂ k L := (j,false,x)

theorem join (j x) : d (j,true,x) (start (j+1) x) ≤ F.joinRate j :=
  h.link (j,.inr x)

theorem step (j x) : d (start j x) (start (j+1) x) ≤ 2 := by
  have v : d (start j x) (j,true,x) ≤ 1 := (h.tile j).across x
  exact (h.allow.triangle _ (j,true,x) _).trans
    ((add_le_add v ((h.join j x).trans (F.join_le j))).trans (by norm_num))

open scoped Fin.CommRing in
theorem diameter (j x) : d (start j x) (start 0 x) ≤ 2*F.L := by
  rw [h.allow.comm]
  have bd (n : ℕ) : d (start (L:=F.L) 0 x) (start (n : Fin F.L) x) ≤ 2 * n := by
    induction n with
    | zero => simp [h.allow.self]
    | succ n ih =>
      simp only [Nat.cast_succ,mul_add,mul_one]
      exact (h.allow.triangle ..).trans (add_le_add ih (h.step ..))
  have h' := bd j.val
  have hj : (j.val : Fin F.L) = j := by simp
  rw [hj] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt.le) (by norm_num))

/-- The potential telescope for one direction. -/
theorem diagonal (fast : Fast F.L F.m) (i : Dir k) :
    ∑ j : Fin F.L, d (start j center) (start (j+1) (inner i)) ≤ (F.m:ℝ) * F.L + 1 := by
  let φ j := d (start j center) (start 0 (inner i))^2
  let err := 2^2 + (2*(F.L:ℝ))^2
  have one (j) :
      (2*(F.m:ℝ)) * (d (start j center) (start (j+1) (inner i)) - F.m) ≤
      (φ j - φ (j+1)) + err := by
    let a := start j (center (k:=k))
    let b := start (j+1) (center (k:=k))
    let c := start (j+1) (inner i)
    let t := start (L:=F.L) 0 (inner i)
    change _ * (d a c - _) ≤ (d a t ^ 2 - d b t ^ 2) + _
    have qa : d a b ^ 2 ≤ 2 ^ 2 :=
      pow_le_pow_left₀ (h.allow.nonneg ..) (h.step _ _) _
    have qb : d b c ^ 2 ≤ (F.m:ℝ)^2 :=
      pow_le_pow_left₀ (h.allow.nonneg ..) ((h.tile (j+1)).radial false i) _
    have qc : d c t ^ 2 ≤ (2*(F.L:ℝ))^2 :=
      pow_le_pow_left₀ (h.allow.nonneg ..) (h.diameter _ _) _
    unfold err
    linarith only [quad h.allow a b c t,qa,qb,qc,sq_nonneg (d a c - F.m)]
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => one j)
  have cyc : ∑ j, φ (j+1) = ∑ j, φ j := Equiv.sum_comp (Equiv.addRight 1) φ
  rw [← Finset.mul_sum,Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib,cyc] at all
  simp only [sub_self,zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at all
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) F.mp)
  linarith only [all.trans fast]

theorem path (fast : Fast F.L F.m) (i : Dir k) :
    ∑ j, cross (F.edge d j) i ≤ (F.m:ℝ) * F.L + 3 := by
  have local_bd (j) :
      cross (F.edge d j) i ≤ d (start j center) (start (j+1) (inner i)) +
        ((if j+1=0 then (1:ℝ) else 0) + (F.L:ℝ)⁻¹) := by
    change d _ _ ≤ _
    apply (h.allow.triangle _ (start (j+1) (inner i)) _).trans
    apply add_le_add le_rfl
    rw [h.allow.comm]
    apply (h.join j (inner i)).trans
    unfold joinRate
    split
    · apply le_add_of_nonneg_right; positivity
    · simp
  apply (Finset.sum_le_sum (fun j _ => local_bd j)).trans
  have a : ∑ j : Fin F.L, (if j+1 = 0 then (1:ℝ) else 0) = 1 := by
    simp [← eq_neg_iff_add_eq_zero]
  simp [Finset.sum_add_distrib,a,mul_inv_cancel₀ F.Lp.ne']
  linarith only [h.diagonal fast i]

end PathMetric

theorem linkConn : WireConn (linkLoc (k:=k)) := by
  intro f h
  have same a x : f (a,x) = f (false,center) := by
    refine (show f (a,x) = f (a,center) from h (.inl (a,x,center))).trans ?_
    cases a
    · rfl
    · exact (h (.inr center)).symm
  rintro ⟨_,_⟩ ⟨_,_⟩
  exact (same ..).trans (same ..).symm

open scoped Fin.CommRing in
theorem pathConn : WireConn (sup₂ (k:=k) (L:=F.L)) := by
  intro f h
  let v j := f (j,false,center)
  have tile (j) (x) : f (j,x) = v j :=
    linkConn (fun x => f (j,x)) (fun e => h (j,.inl e)) x _
  have step j : v j = v (j+1) :=
    (tile j (true,center)).symm.trans (h (j,.inr center))
  have c (n : ℕ) : v (n:Fin F.L) = v 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← step]; exact ih
  have e (p : Party₂ k F.L) : f p = v 0 := by
    apply (tile p.1 p.2).trans
    simpa using c p.1.val
  exact fun p q => (e p).trans (e q).symm

/-! ## Parameter choices and budgets -/

/-- Allowance for selector storage bits and rounding when spending any
nonnegative budget all on one link. -/
def over (M : ℕ) (S : Type) [Fintype S] :=
  (Fintype.card S + 1) * (2*(M:ℝ)+1)

theorem over_nonneg (M : ℕ) (S : Type) [Fintype S] : 0 ≤ over M S := by
  unfold over
  positivity

def tileBudget (ε : ℝ) := (4*k*F.M*F.r - k*F.m + ε)*F.D

def pathBudget (p : Option F.Profile) : ℝ :=
  (4*k*F.M*F.r) * (F.L:ℝ) * F.D + (∑ i, (F.wt p i : ℝ)) * (F.m*F.L + 3:ℝ)

structure Funded (ε θ : ℝ) : Prop where
  slack : 0 < ε
  combined : F.b₁ + F.b₂ ≤ 8*(k:ℝ)*F.M*F.r + θ
  fast : Fast F.L F.m
  gain : Gain k F.m F.M F.r ε
  tile : F.tileBudget ε + over F.M (Link k) ≤ F.b₁ * F.D
  path (p) : F.pathBudget (some p) + over F.M (Supply₂ k F.L) ≤ F.b₂ * F.L * F.D
  b₂ : 0 ≤ F.b₂

theorem tile_nonneg {ε} (he : 0 < ε) : 0 ≤ F.tileBudget ε := by
  have h : (F.m:ℝ) ≤ F.M := by exact_mod_cast F.m_lt.le
  have r : (1:ℝ) ≤ F.r := by exact_mod_cast pw_pos F.r_pow
  have a : (k:ℝ)*F.m ≤ 4*k*F.M*F.r := by
    calc
      _ = (1:ℝ)*k*F.m*1 := by ring
      _ ≤ _ := by gcongr; norm_num
  unfold tileBudget
  exact mul_nonneg (by linarith) F.Dp.le

theorem path_nonneg (p) : 0 ≤ F.pathBudget p := by
  unfold pathBudget
  exact add_nonneg (by positivity) (mul_nonneg
    (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))

theorem Funded.b₁ {ε θ} (h : F.Funded ε θ) : 0 ≤ F.b₁ := by
  apply le_of_mul_le_mul_right _ F.Dp
  rw [zero_mul]
  exact (add_nonneg (F.tile_nonneg h.slack) (over_nonneg ..)).trans h.tile

section

abbrev Pattern (k D : ℕ) :=
  {f : Dir k → Fin (k*D+1) // (∑ i, (f i).val) ≤ k*D + 2*k}

def weight (D : ℕ) : Option (Pattern k D) → Dir k → ℕ
  | none, _ => k*D
  | some p, i => (p.val i).val

theorem cover_pattern (D : ℕ) {u : ℕ} {w : Dir k → ℕ}
    (h : ∑ i, w i ≤ k * (D*u)) :
    ∃ p, ∀ i, w i ≤ weight D (some p) i * u := by
  rw [← mul_assoc] at h
  have wi (i) : w i ≤ k*D*u :=
    (Finset.single_le_sum (f:=w) (fun _ _ => by omega) (Finset.mem_univ i)).trans h
  by_cases hu : u = 0
  · refine ⟨⟨fun _ => 0, by simp⟩,fun i => ?_⟩
    simpa [hu] using wi i
  have qu := Nat.pos_of_ne_zero hu
  have s : ∑ i, w i/u ≤ k*D := by
    apply le_of_mul_le_mul_right _ qu
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _).trans h
  let v i := min (k*D) (w i/u + 1)
  have cnt : ∑ i, v i ≤ k*D+2*k := by
    apply (Finset.sum_le_sum fun i _ => show v i ≤ w i/u+1 from min_le_right _ _).trans
    simpa [Finset.sum_add_distrib, Dir,mul_comm] using Nat.add_le_add_right s (2*k)
  refine ⟨⟨fun i => ⟨v i,Nat.lt_succ_of_le (min_le_left ..)⟩,cnt⟩,fun i => ?_⟩
  change w i ≤ min (k*D) (w i/u+1) * u
  rcases min_choice (k*D) (w i/u+1) with e|e <;> rw [e]
  · exact wi i
  · exact ((Nat.div_lt_iff_lt_mul qu).mp (Nat.lt_succ_self _)).le

end

private theorem power (b : ℝ) :
    ∃ n : ℕ, b ≤ n ∧ (∃ a, n = 2^a) := by
  obtain ⟨a,h⟩ := pow_unbounded_of_one_lt b (show (1:ℝ) < 2 by norm_num)
  exact ⟨2^a,by simpa using h.le,a,rfl⟩

theorem parameters (hs : Step k) {θ : ℝ} (ht : 0 < θ) :
    ∃ (F : Frame k) (ε : ℝ), F.Funded ε θ := by
  obtain ⟨ε,he,t⟩ : ∃ ε : ℝ, 0 < ε ∧ 4*ε ≤ θ := ⟨θ/4,by positivity,by linarith⟩
  obtain ⟨L,hL,lp⟩ := power (max 2 (3*k/ε))
  obtain ⟨lt,gap⟩ := max_le_iff.mp hL
  replace gap : 3*k ≤ ε*(L:ℝ) := (div_le_iff₀' he).mp gap
  obtain ⟨m,mp,fast⟩ : ∃ m : ℕ, 0 < (m:ℝ) ∧ Fast L m := by
    obtain ⟨m,h⟩ := exists_nat_gt ((L:ℝ) * (2^2 + (2*L)^2))
    have p := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ _) h
    exact ⟨m,p,by unfold Fast; linarith only [p,h]⟩
  obtain ⟨M,hm,g⟩ := Arrow.choose hs mp.le he
  obtain ⟨x,hx⟩ := g.exists_forall_of_atTop
  obtain ⟨r,rh,rp⟩ := power x
  obtain ⟨D,hD,dp⟩ := power (max (over M (Link k)/ε)
    ((2*(k:ℝ)*(m*(L:ℝ)+3)+over M (Supply₂ k L))/ε))
  let F : Frame k := {
    L := L
    m := m
    M := M
    r := r
    D := D
    C := 0
    b₁ := 4*k*M*r - k*m + 2*ε
    b₂ := 4*k*M*r + k*m + 2*ε
    L_two := by exact_mod_cast lt
    L_pow := lp
    r_pow := rp
    D_pow := dp
    m_pos := by exact_mod_cast mp
    m_lt := by exact_mod_cast hm
    Profile := Pattern k D
    wt := weight D
    wt_le := by
      rintro (_|p) i
      · exact le_rfl
      · exact Nat.le_of_lt_succ (p.val i).isLt
    wt_none := fun _ => rfl
    cover := cover_pattern D }
  refine ⟨F, ε, he, by dsimp only [F]; linarith only [t], fast, hx _ rh,
    ?_, ?_, by dsimp only [F]; positivity⟩
  · dsimp only [tileBudget,F]
    linarith only [(div_le_iff₀' he).mp (max_le_iff.mp hD).1]
  · intro p
    dsimp only [pathBudget,F]
    have vol : (∑ i, (weight D (k:=k) (some p) i : ℝ)) ≤ k*(D:ℝ)+2*k := by
      exact_mod_cast p.property
    have t' := (div_le_iff₀' he).mp (max_le_iff.mp hD).2
    have slack : ε*D ≤ ε*D*(L:ℝ) := le_mul_of_one_le_right (by positivity) (by linarith only [lt])
    linarith only [t',slack, mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg D),
      mul_le_mul_of_nonneg_right vol (by positivity : (0:ℝ) ≤ m*(L:ℝ)+3)]

end Frame
end Motif
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
