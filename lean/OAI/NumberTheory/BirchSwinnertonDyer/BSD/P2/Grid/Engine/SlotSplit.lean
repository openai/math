module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine.Fuse


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject SharedCat

universe v u

namespace Engine
open Chassis

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  (G : Engine pens X)

variable [SubobjectComplete C] [DecidableEq K]
  {F : Level} (L : Site F pens) (k : K)
  {a b : K → ℚ} {x y z : ℝ} {d e r : ℚ}

lemma shift_U (hd : 0 ≤ d) : G.Shift L.S (G.U L k d) (mark k d) 0 := by
  have h := G.shift_T L.S (L.valid_u k) (div_nonneg hd (L.span_pos k).le)
  rwa [← mark_smul,div_mul_cancel₀ _ (L.span_pos k).ne'] at h

lemma shift_E (hd : 0 ≤ d) : G.Shift L.S (G.E L k d) (mark k d) 0 := by
  have h := G.shift_T L.S (L.valid_e k) (div_nonneg hd (L.span_pos k).le)
  rwa [← mark_smul,div_mul_cancel₀ _ (L.span_pos k).ne'] at h

namespace Consume

def Filled (f : G.Op) (b : K → ℚ) (z : ℝ) : Prop :=
  ∃ (u e : ℚ) (g : G.Op), 0 ≤ u ∧ 0 ≤ e ∧ z ≤ u+e ∧
    G.Shift L.S g (b-mark k (u+e)) 0 ∧
    f = G.U L k u * G.E L k e * g

variable {G L k} {f g : G.Op}

lemma basic (hf : G.Shift L.S f b 0) : Filled G L k f b 0 :=
  ⟨0,0,f,by simpa⟩

lemma zero (b x) : Filled G L k 0 b x := by
  obtain ⟨u,hu⟩ := exists_rat_gt (max x 0)
  obtain ⟨h,h'⟩ := max_lt_iff.mp hu
  exact ⟨u,0,0,by exact_mod_cast h'.le,le_rfl,by simpa using h.le,fun _ _ ↦ by simp,by simp⟩

lemma mul (hf : Filled G L k f a x) (hg : Filled G L k g b y) :
    Filled G L k (f*g) (a+b) (x+y) := by
  obtain ⟨u,e,f,hu,he,hx,hf,rfl⟩ := hf
  obtain ⟨v,d,g,hv,hd,hy,hg,rfl⟩ := hg
  obtain ⟨c,hc,h⟩ := ((G.U_add L k hu hv).mul (G.E_add L k he hd)).bwd
  refine ⟨u+v,e+d,c*(f*g),add_nonneg hu hv,add_nonneg he hd,by push_cast; linarith,?_,?_⟩
  · rw [add_add_add_comm u,mark_add,add_sub_add_comm]
    simpa using (hc.keep L.S).mul (hf.mul hg)
  · rw [← mul_assoc _ c,← h]
    ring

variable (G L k)

def oneAt : Tilt K :=
  ⟨Pi.single k 1, Pi.single_nonneg.mpr zero_le_one⟩

lemma oneAt_cap (b) : (oneAt k).cap b = b k := by
  simp [Tilt.cap,oneAt,Pi.single_apply]

def forge : G.Forge L 0 (oneAt k) 0 where
  good := Filled G L k
  small := Tilt.small_zero
  μnn := le_rfl
  mono := by
    rintro _ _ _ _ ⟨u,e,f,hu,he,hx,h⟩ le
    exact ⟨_,_,_,hu,he,le.trans hx,h⟩
  zero := zero _ _
  mul := mul
  basic h _ := basic (h.shift (L.S.touch_H _))
  cash hc _ hr := by
    rw [zero_mul,mul_zero]
    apply basic
    simpa [cash] using G.shift_T L.S (Valid.scalar pens hc.2) hr
  U j {d} hd := by
    by_cases h : j = k
    · subst j
      refine ⟨d,0,1,hd,le_rfl,by simp [oneAt],?_,by simp⟩
      simpa using (Cost.one (G := G.toChassis)).keep L.S
    · simpa [oneAt,Pi.single_apply,h] using basic (k := k) (G.shift_U L j hd)
  E j {d} hd := by
    by_cases h : j = k
    · subst j
      refine ⟨0,d,1,le_rfl,hd,by simp [oneAt],?_,by simp⟩
      simpa using (Cost.one (G := G.toChassis)).keep L.S
    · simpa [oneAt,Pi.single_apply,h] using basic (k := k) (G.shift_E L j hd)

end Consume

structure Path (P : ℚ → G.Op) : Prop where
  shift {u} : 0 ≤ u → G.Shift L.S (P u) (mark k u) 0
  add {u v : ℚ} : 0 ≤ u → 0 ≤ v → G.Near (P (u+v)) (P u * P v)

lemma path_U : G.Path L k (G.U L k) := ⟨G.shift_U L k,G.U_add L k⟩
lemma path_E : G.Path L k (G.E L k) := ⟨G.shift_E L k,G.E_add L k⟩

def run (P : ℚ → G.Op) (d : ℚ) (a : K → ℚ) (x : ℝ) :=
  (P d).act (G.D L.S (a-mark k d) x)

variable {G L k}
section
variable {P : ℚ → G.Op} {f : G.Op}

lemma Path.le (h : G.Path L k P) (hd : 0 ≤ d) :
    G.run L k P d a x ≤ G.D L.S a x := (h.shift hd).cut ..

lemma Path.anti (h : G.Path L k P) (hd : 0 ≤ d) (le : d ≤ e) :
    G.run L k P e a x ≤ G.run L k P d a x := by
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le le
  unfold run
  rw [(h.add hd hv).act_D,Op.mul_act,mark_add,← sub_sub]
  exact (P d).mono ((h.shift hv).cut ..)

lemma stable_run (hf : G.Shift L.S f 0 0) :
    f.act (G.run L k P d a x) ≤ G.run L k P d a x := by
  rw [run,Op.comm]
  exact (P d).mono (hf.keeps ..)

namespace Consume

variable (G L k)

def pair (d e a x y) :=
  G.run L k (G.U L k) d a x ⊔ G.run L k (G.E L k) e a x ⊔ G.D L.S a y

variable {G L k}

lemma pair_le (hd : 0 ≤ d) (he : 0 ≤ e) :
    pair G L k d e a x y ≤ G.D L.S a 0 :=
  sup_le ((sup_le ((path_U ..).le hd) ((path_E ..).le he)).trans G.D_bot₀) G.D_bot₀

lemma stable (hf : G.Shift L.S f 0 0) :
    f.act (pair G L k d e a x y) ≤ pair G L k d e a x y := by
  rw [pair,Op.act_sup,Op.act_sup]
  exact sup_le_sup (sup_le_sup (stable_run hf) (stable_run hf)) (hf.keeps ..)

lemma fill (hd : 0 ≤ d) (he : 0 ≤ e) (hf : Filled G L k f b (d+e)) :
    f.act (G.D L.S (a-b) x) ≤ pair G L k d e a x y := by
  obtain ⟨u,v,g,hu,hv,h,hg,rfl⟩ := hf
  norm_cast at h
  rw [Op.mul_act,pair]
  refine ((Op.mono _ (hg.le _ _))).trans ?_
  rw [sub_add_sub_cancel,mark_add]
  apply le_sup_of_le_left
  rcases le_total d u with l|l
  · rw [Op.mul_act,← sub_sub]
    exact le_sup_of_le_left ((Op.mono _ ((G.shift_E L k hv).cut ..)).trans
      ((path_U ..).anti hd l))
  · rw [mul_comm,Op.mul_act,add_comm,← sub_sub]
    exact le_sup_of_le_right ((Op.mono _ ((G.shift_U L k hu).cut ..)).trans
      ((path_E ..).anti he (by linarith)))

omit [SubobjectComplete C] [DecidableEq K] in
lemma act_sums {P : G.Op → Prop} {R S : Subobject X} (h : Sums P f)
    (step : ∀ g, P g → g.act R ≤ S) : f.act R ≤ S := by
  induction h with
  | zero => simp
  | term hg => exact step _ hg
  | add _ _ h₁ h₂ => exact Op.add_act_le h₁ h₂

variable [SubobjectUpper C] {s : Sec pens}

lemma consumed (hd : 0 ≤ d) (he : 0 ≤ e) (hr : 0 < r) (hs : Valid b s) (l : s.AtLevel F)
    (h : d+e < r*b k) :
    (G.T s r).act (G.D L.S (a-r • b) x) ≤ pair G L k d e a x y := by
  have ent : s.Entire := by
    obtain rfl|ne := eq_or_ne s 0
    · simp [Sec.Entire,isIntegral_zero]
    obtain ⟨t,-,rfl⟩ := hs.lift ne; exact t.entire
  obtain ⟨c,q,hc,u,hq,g⟩ := (forge G L k).upgrade hs l (Site.value_integral ent) hr
    (y := d+e) (by rw [oneAt_cap,zero_mul,add_zero]; exact_mod_cast h)
  have cf := G.exact_unit hc u hq
  refine cf.cancel (((G.shift_T L.S hs hr.le).cut _ _).trans G.D_bot₀)
    (pair_le hd he) le_sup_right (stable cf.shift) ?_
  rw [← Op.mul_act]
  exact act_sums g (fun _ hf ↦ fill hd he hf)

lemma iterate (hd : 0 ≤ d) (he : 0 ≤ e) (hr : 0 < r)
    (tiny : r * (pens k).deg < a k - (d+e))
    (n : ℕ) (hs : Valid b s) (l : s.AtLevel F)
    (eqn : a k - r*b k = 2^n*r * (pens k).deg) :
    (G.T s r).act (G.D L.S (a-r • b) x) ≤ pair G L k d e a x y := by
  induction n generalizing b s with
  | zero =>
    rw [pow_zero,one_mul] at eqn
    exact consumed hd he hr hs l (by linarith)
  | succ n ih =>
    let m : ℕ := 2^n
    let B := b + (m:ℚ) • mark k (pens k).deg
    let A := a-r • B
    have eqB : a k - r*B k = 2^n*r * (pens k).deg := by
      simp [B,m,smul_eq_mul]
      rw [pow_succ] at eqn; linarith
    have eqA : (m:ℚ)*r * (pens k).deg = A k := by
      simpa [m,A,smul_eq_mul] using eqB.symm
    have span :
        G.D L.S (a-r • b) x ≤
          (G.T (Sec.X pens k) (m*r)).act (G.D L.S A x) ⊔
          (G.T (Sec.Y pens k) (m*r)).act (G.D L.S A x) := by
      refine G.D_le fun p hp ↦ ?_
      rw [show a-r • b = A + mark k (A k) by
        rw [← eqA,mark_smul,mul_comm _ r,mul_smul]
        simp [A,B,smul_add,← sub_sub]]
      exact (G.double (by positivity) eqA p).trans
        (sup_le_sup (Op.mono _ (G.W_le_D hp)) (Op.mono _ (G.W_le_D hp)))
    have vl := fun k ↦ (L.A k).level
    have step {t : Sec pens} (ht : Valid (mark k (pens k).deg) t) (lt : t.AtLevel F) :
        (G.T s r).act ((G.T t (m*r)).act (G.D L.S A x)) ≤ pair G L k d e a x y := by
      rw [← (G.T_pow ht m hr.le).act_D,← Op.mul_act,
        ← (G.T_mul hs (ht.pow m) hr.le).act_D]
      exact ih (hs.mul (ht.pow m)) (l.mul vl (lt.pow vl m)) eqB
    refine ((G.T s r).mono span).trans ?_
    rw [Op.act_sup]
    exact sup_le (step (.X ..) .X) (step (.Y ..) .Y)

lemma strict (hd : 0 ≤ d) (he : 0 ≤ e) (h : d+e < a k) :
    G.D L.S a x ≤ pair G L k d e a x y := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (a k / (a k - (d+e))) one_lt_two
  rw [div_lt_iff₀ (by linarith)] at hn
  let r := a k / 2^n / (pens k).deg
  have ha : 0 < a k := by linarith
  have dg : (0:ℚ) < (pens k).deg := by exact_mod_cast (pens k).deg_pos
  have hr : 0 < r := by unfold r; positivity
  have e : r * (pens k).deg = a k / 2^n := div_mul_cancel₀ _ dg.ne'
  rw [← Op.one_act (G := G.toChassis) (G.D _ _ _), ← (G.T_one hr.le).act_D]
  simpa using iterate (a := a) (G := G) (L := L) (k := k) (x := x) (y := y) hd he hr
    (by rwa [e,div_lt_iff₀' (by positivity)]) n .one .one
    (by rw [mul_assoc,e,mul_div_cancel₀ _ (by positivity)]; simp)

end Consume

end

section
omit [Fintype K]

structure Part (k : K) (a : K → ℚ) (d e : ℚ) : Prop where
  hd : 0 ≤ d
  he : 0 ≤ e
  eq : d+e = a k

namespace Part

omit [DecidableEq K] in
lemma swap (p : Part k a d e) : Part k a e d :=
  ⟨p.he,p.hd,(add_comm ..).trans p.eq⟩

omit [DecidableEq K] in
lemma le (p : Part k a d e) : d ≤ a k := p.eq ▸ le_add_of_nonneg_right p.he

lemma sub_eq (p : Part k a d e) : (a-Grid.mark k d) k = e := by
  simp [← p.eq]

omit [DecidableEq K] in
lemma half (k : K) (ha : 0 ≤ a k) : Part k a (a k/2) (a k/2) :=
  ⟨div_nonneg (ha) (by decide),div_nonneg (ha) (by decide),add_halves _⟩

lemma add (k : K) (ha : 0 ≤ a k) (hd : 0 ≤ d) :
    Part k (a + Grid.mark k d) d (a k) :=
  ⟨hd,ha,by simp [add_comm]⟩

end Part
end

variable [SubobjectUpper C]

variable (G L k)

structure Partner (f g : ℚ → G.Op) : Prop where
  fst : G.Path L k f
  snd : G.Path L k g
  span {w : K → ℚ} {u v : ℚ} : 0 ≤ u → 0 ≤ v → u+v < w k → ∀ x y,
    G.D L.S w x ≤ G.run L k f u w x ⊔ G.run L k g v w x ⊔ G.D L.S w y

lemma partner : G.Partner L k (G.U L k) (G.E L k) :=
  ⟨path_U ..,path_E ..,fun hd he h _ _ ↦ Consume.strict hd he h⟩

variable {G L k} {f g : ℚ → G.Op}

omit [SubobjectUpper C] in
lemma Partner.swap (h : G.Partner L k f g) : G.Partner L k g f :=
  ⟨h.snd,h.fst,fun he hd lt x y ↦ by
    rw [sup_comm (G.run ..)]; exact h.span hd he (by rwa [add_comm]) x y⟩

namespace Endpoint

variable (G L) in
def vol (x y : ℝ) (a : K → ℚ) := edefect (G.D L.S a x) (G.D L.S a y)

omit [SubobjectUpper C] in
lemma upper (hf : G.Path L k f) (hd : 0 ≤ d) (x y) :
    edefect (G.run L k f d a x) (G.D L.S a y) ≤ vol G L x y (a-mark k d) :=
  (edefect_antitone_right _ ((hf.shift hd).cut _ y)).trans (edefect_push_le (f d).arr _ _)

omit [DecidableEq K] in
lemma fin : vol G L x y a ≠ ⊤ := G.D_fin _ _ _ _

lemma continuous (x y : ℝ) :
    Continuous (fun d ↦ vol G L x y (a-mark k d)) := by
  have h' : Continuous (fun d ↦ area (a-mark k d)) := by
    unfold area
    refine continuous_finsetProd _ (fun j _ ↦ ?_)
    by_cases hj : j = k
    · simp only [hj,side_apply,Pi.sub_apply,mark_self,Rat.cast_sub]
      fun_prop
    · simp [hj]; fun_prop
  simp only [vol,G.edefect_D]
  apply ENNReal.continuous_ofReal.comp
  fun_prop

variable (G L) in
lemma split (p : Part k a d e) (x y : ℝ) :
    vol G L x y a = vol G L x y (a-mark k e) + vol G L x y (a-mark k d) := by
  have nn (b : K → ℚ) : 0 ≤ G.density * area b * L.S.mass * (y⁺-x⁺)⁺ :=
    mul_nonneg (mul_nonneg (mul_nonneg G.density_nonneg (area_nonneg _)) L.S.mass_pos.le)
      (posPart_nonneg _)
  simp only [vol,G.edefect_D]
  rw [← ENNReal.ofReal_add (nn _) (nn _),area_sub p.le,area_sub p.swap.le,
    area_cross k (p.hd.trans p.le),← p.eq,Rat.cast_add]
  congr 1; ring

open Filter Topology

lemma rank (hf : G.Partner L k f g) (p : Part k a d e) (x y : ℝ) :
    edefect (G.run L k f d a x) (G.D L.S a y ⊔ G.run L k g e a x)
      = vol G L x y (a-mark k d) := by
  apply le_antisymm ((edefect_antitone_right _ le_sup_left).trans
    (upper hf.fst p.hd x y))
  rw [← ENNReal.add_le_add_iff_left (show vol G L x y (a-mark k e) ≠ ⊤ from fin),
    ← split G L p x y]
  obtain rfl|he := p.he.eq_or_lt
  · simp only [mark_zero,sub_zero]; exact le_self_add
  apply ge_of_tendsto (Filter.Tendsto.add
    ((continuous x y).continuousWithinAt (s := Set.Iio e)) tendsto_const_nhds)
  filter_upwards [Ioo_mem_nhdsLT he] with e' ⟨he',lt⟩
  have ge := hf.snd.anti (a := a) (x := x) he'.le lt.le
  have lt' : d+e' < a k := by rw [← p.eq]; gcongr
  refine (edefect_mono_left (hf.span p.hd he'.le lt' x y) _).trans ?_
  rw [edefect_sup_of_le _ le_rfl,edefect_sup]
  exact add_le_add (upper hf.snd he'.le x y)
    (edefect_antitone_right _ (sup_le_sup_left ge _))

lemma reflect (hf : G.Partner L k f g) (p : Part k a d e) (x y : ℝ) :
    G.D L.S (a-mark k d) x ⊓ pull (f d).arr (G.D L.S a y ⊔ G.run L k g e a x) ≤
      G.D L.S (a-mark k d) y := by
  have e := rank hf p x y
  rw [run,Op.act,edefect_push] at e
  exact inf_le_of_edefect_le
    (push_le_iff_le_pull.mp ((hf.fst.le (x := y) (a := a) p.hd).trans le_sup_left)) e.ge
    (e.trans_ne fin)

lemma generate (hf : G.Partner L k f g) (p : Part k a d e) (x y) :
    G.D L.S a x ≤ G.run L k f d a x ⊔ G.run L k g e a x ⊔ G.D L.S a y := by
  have le := sup_le (hf.fst.le (x := x) (a := a) p.hd) (hf.snd.le (x := x) (a := a) p.swap.hd)
  refine le_sup_of_edefect_le le ?_
    (ne_top_of_le_ne_top (G.D_fin _ _ _ _) (edefect_mono_left le _))
  rw [edefect_sup,rank hf p x y]
  refine (split G L p x y).le.trans (add_le_add ?_ le_rfl)
  rw [← rank hf.swap p.swap x y]
  exact edefect_antitone_right _ le_sup_left

end Endpoint

variable (G L)

lemma reflect_U (p : Part k a d e) (x y : ℝ) :
    G.D L.S (a-mark k d) x ⊓ pull (G.U L k d).arr
      (G.D L.S a y ⊔ (G.E L k e).act (G.D L.S (a-mark k e) x)) ≤
      G.D L.S (a-mark k d) y :=
  Endpoint.reflect (partner ..) p x y

lemma reflect_E (p : Part k a d e) (x y : ℝ) :
    G.D L.S (a-mark k e) x ⊓ pull (G.E L k e).arr
      (G.D L.S a y ⊔ (G.U L k d).act (G.D L.S (a-mark k d) x)) ≤
      G.D L.S (a-mark k e) y :=
  Endpoint.reflect (partner ..).swap p.swap x y

lemma split_D (p : Part k a d e) (x y) :
    G.D L.S a x ≤
      (G.U L k d).act (G.D L.S (a-mark k d) x) ⊔
      (G.E L k e).act (G.D L.S (a-mark k e) x) ⊔ G.D L.S a y :=
  Endpoint.generate (partner ..) p x y

end Engine

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
