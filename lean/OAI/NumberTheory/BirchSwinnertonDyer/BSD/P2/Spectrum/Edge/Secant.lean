module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Layer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge
open Press Gauss Space

universe u v
variable {d : Type} [Fintype d]
variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
variable {M : Arena Op} {D : Market Op d} {X : Space M D}
variable {P : Page d} {u : Dir d} {x y : X.A}
variable {Y : Layer X}
variable {c t a b r s : ℝ}


namespace Space

def Short (X : Space M D) (P : Page d) (u : Dir d) (x : X.A) : Prop :=
  (∃ a, X.Conf P x ⟨-u,a⟩) ∧ ∃ b, X.Conf P x ⟨u,b⟩

lemma short (hl : X.Conf P x ⟨-u,a⟩) (hr : X.Conf P x ⟨u,b⟩) : X.Short P u x :=
  ⟨⟨_,hl⟩,⟨_,hr⟩⟩

lemma Short.add (hx : X.Short P u x) (hy : X.Short P u y) : X.Short P u (x+y) := by
  obtain ⟨⟨r,h⟩,⟨r',h'⟩⟩ := hx
  obtain ⟨⟨s,g⟩,⟨s',g'⟩⟩ := hy
  exact short ((h.mono (le_max_left _ _)).add (g.mono (le_max_right _ _)))
    ((h'.mono (le_max_left _ _)).add (g'.mono (le_max_right _ _)))

lemma Short.smul (hx : X.Short P u x) (q : ℚ) : X.Short P u (q • x) := by
  obtain ⟨⟨_,h⟩,_,h'⟩ := hx
  exact short (h.smul q) (h'.smul q)

lemma Short.proj (hx : X.Short P u x) (C) : X.Short P u (X.proj P C x) := by
  obtain ⟨⟨_,h⟩,_,h'⟩ := hx
  exact short (h.proj C) (h'.proj C)

lemma Conf.kill_above (hx : X.Conf P x ⟨u,a⟩) (hr : a < r) :
    X.proj P ⟨-u,-r⟩ x = 0 :=
  Conf.kill_lt (by simpa) (neg_lt_neg hr)

end Space

namespace Layer

/-- Lower bound on q_t. -/
structure Weigh (Y : Layer X) (c : ℝ) (P : Page d) (u : Dir d) (t : ℝ) (x : X.A) (a : ℝ) :
    Prop where
  short : X.Short P u x
  tail (r : ℝ) : Y.V c (X.proj P ⟨-u,-r⟩ x) (a+t*r)

lemma V.weigh (hx : Y.V c x a) (ht : 0 ≤ t) (hl : X.Conf P x ⟨-u,r⟩)
    (hr : X.Conf P x ⟨u,s⟩) : Y.Weigh c P u t x (a-t*s) := by
  refine ⟨short hl hr,fun z => ?_⟩
  rcases le_or_gt z s with hz | hz
  · exact (hx.proj ..).mono (by nlinarith)
  rw [hr.kill_above hz]
  exact v_zero

lemma Weigh.mono (hx : Y.Weigh c P u t x a) (h : b ≤ a) :
    Y.Weigh c P u t x b := ⟨hx.short,fun _ => (hx.tail _).mono (by linarith)⟩

local notation "q" => Y.Weigh c P u

lemma Weigh.v (hx : q t x a) (hl : X.Conf P x ⟨-u,-r⟩) : Y.V c x (a+t*r) := by
  simpa only [hl.fix] using hx.tail r

lemma weigh_zero : q t 0 a :=
  ⟨short (a:=0) (b:=0) conf_zero conf_zero, by simp⟩

lemma weigh_one (ht : 0 ≤ t) : q t 1 0 := by
  simpa using (v_one (Y:=Y) (c:=c)).weigh (P:=P) (u:=u) ht (conf_one le_rfl) (conf_one le_rfl)

lemma weigh_low (hx : X.Short P u x) (ht : 0 ≤ t) : ∃ a, q t x a := by
  obtain ⟨⟨_,hl⟩,_,hr⟩ := hx
  obtain ⟨_,hv⟩ := v_low Y c x
  exact ⟨_,hv.weigh ht hl hr⟩

lemma Weigh.add (hx : q t x a) (hy : q t y a) : q t (x+y) a := by
  refine ⟨hx.short.add hy.short,fun _ => ?_⟩
  rw [map_add]
  exact (hx.tail _).add (hy.tail _)

lemma Weigh.smul (hx : q t x a) (p : ℚ) : q t (p • x) a := by
  refine ⟨hx.short.smul p,fun _ => ?_⟩
  rw [map_smul]
  exact (hx.tail _).smul p

lemma Weigh.neg (hx : q t x a) : q t (-x) a := by simpa using hx.smul (-1)
lemma Weigh.sub (hx : q t x a) (hy : q t y a) : q t (x-y) a := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

lemma Weigh.proj (hx : q t x a) (C) : q t (X.proj P C x) a := by
  refine ⟨hx.short.proj C,fun _ => ?_⟩
  rw [proj_comm]
  exact (hx.tail _).proj _ _

lemma weigh_height (h : ∀ b < a, q t x b) : q t x a := by
  refine ⟨(h (a-1) (by linarith)).short,fun r => v_height fun b hb => ?_⟩
  exact ((h (b-t*r) (by linarith)).tail r).mono (by linarith)

lemma Weigh.mid (hx : q (2*t) x a) (hv : Y.V c x b) : q t x ((a+b)/2) := by
  refine ⟨hx.short,fun r => ?_⟩
  rcases le_total (a+2*t*r) b with h|h
  · exact (hv.proj ..).mono (by linarith)
  exact (hx.tail _).mono (by linarith)

lemma Weigh.rise (hx : q t x a) (hr : X.Conf P x ⟨u,r⟩) (hs : 0 ≤ s) :
    q (t+s) x (a-s*r) := by
  refine ⟨hx.short,fun z => ?_⟩
  rcases le_or_gt z r with hz|hz
  · exact (hx.tail _).mono (by nlinarith)
  rw [hr.kill_above hz]
  exact v_zero

lemma Weigh.fall (hx : q (t+s) x a) (hl : X.Conf P x ⟨-u,-r⟩) (ht : 0 ≤ t)
    (hs : 0 ≤ s) : q t x (a+s*r) := by
  refine ⟨hx.short,fun z => ?_⟩
  rcases le_total z r with hz|hz
  · exact ((hx.v hl).proj ..).mono (by nlinarith)
  exact (hx.tail _).mono (by nlinarith)

private lemma Weigh.slice (hx : q t x a) {W : X.A → Prop} {δ : ℝ} (hδ : 0 < δ)
    (hn : ∀ z r, q t z a → X.Conf P z ⟨-u,-r⟩ → X.Conf P z ⟨u,r+δ⟩ → W z)
    (ha : ∀ z z', W z → W z' → W (z+z')) : W x := by
  suffices ∀ (n : ℕ) z r, q t z a → X.Conf P z ⟨-u,-r⟩ →
      X.Conf P z ⟨u,r+n*δ⟩ → W z by
    obtain ⟨⟨r,hl⟩,s,hr⟩ := hx.short
    obtain ⟨n,h⟩ := exists_nat_gt ((s+r)/δ)
    exact this n _ (-r) hx (by simpa) (hr.mono (by linarith [(div_lt_iff₀ hδ).mp h]))
  intro n
  induction n with
  | zero => exact fun z r h hl hr => hn z r h hl (hr.mono (by simpa using hδ.le))
  | succ n ih =>
    intro z r h hl hr
    let C : Cut d := ⟨u,r+δ⟩
    have lo := hn _ r (h.proj C) (hl.proj C) conf_proj
    have hi := ih _ (r+δ) (h.sub (h.proj C)) conf_rest
      ((hr.sub (hr.proj C)).mono (by push_cast; linarith))
    simpa using ha _ _ hi lo

lemma Weigh.mul (hx : q t x a) (hy : q t y b) (ht : 0 ≤ t) : q t (x*y) (a+b) := by
  refine weigh_height fun r hr => ?_
  let δ := (a+b-r)/(2*t+1)
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  have e : δ*(2*t+1) = a+b-r := div_mul_cancel₀ _ (by linarith)
  refine hx.slice (W:=fun z => q t (z*y) r) hδ ?_ (fun _ _ h g => by rw [add_mul]; exact h.add g)
  intro z s h hl hr
  refine hy.slice (W:=fun w => q t (z*w) r) hδ ?_ (fun _ _ h g => by rw [mul_add]; exact h.add g)
  intro w s' g gl gr
  exact (((h.v hl).mul (g.v gl)).weigh ht (hl.mul gl) (hr.mul gr)).mono (by linarith)

lemma Weigh.pow (hx : q t x a) (ht : 0 ≤ t) (n : ℕ) : q t (x^n) (n*a) := by
  induction n with
  | zero => simpa using (weigh_one ht : q t 1 0)
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul hx ht

variable {I : Type*} {l : Finset I} {f : I → X.A} {g : I → ℝ}

lemma weigh_sum (h : ∀ i ∈ l, q t (f i) a) : q t (∑ i ∈ l, f i) a :=
  Finset.sum_induction f (fun x => q t x a) (fun _ _ => Weigh.add) weigh_zero h

lemma weigh_prod (ht : 0 ≤ t) (h : ∀ i ∈ l, q t (f i) (g i)) :
    q t (∏ i ∈ l, f i) (∑ i ∈ l, g i) := by
  classical
  induction l using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact weigh_one ht
  | @insert i l hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2) ht

/-- Lower bound on Q_t via positive powers. -/
def Masses (Y : Layer X) (c : ℝ) (P : Page d) (u : Dir d) (t : ℝ) (x : X.A) (a : ℝ) : Prop :=
  X.Short P u x ∧ ∀ b < a, ∃ n : ℕ, 0 < n ∧ Y.Weigh c P u t (x^n) (n*b)

local notation "Q" => Y.Masses c P u

lemma Weigh.masses (hx : q t x a) : Q t x a :=
  ⟨hx.short,fun b hb => ⟨1,by simp,by simpa using hx.mono hb.le⟩⟩

lemma powered {n : ℕ} (hx : X.Short P u x) (hn : 0 < n) (hp : q t (x^n) (n*a)) :
    Q t x a :=
  ⟨hx,fun b hb => ⟨_,hn,hp.mono (by gcongr)⟩⟩

lemma Masses.linear (hx : Q t x a) (ht : 0 ≤ t) (hb : b < a) :
    ∃ z, ∀ n : ℕ, q t (x^n) (n*b-z) := by
  obtain ⟨m,hm,h⟩ := hx.2 b hb
  obtain ⟨r,hr⟩ := weigh_low (Y:=Y) (c:=c) hx.1 ht
  refine ⟨m*|b-r|,fun n => ?_⟩
  have hl : ((n%m:ℕ):ℝ) ≤ m := by exact_mod_cast (n.mod_lt hm).le
  rw [← Nat.mod_add_div n m,pow_add,pow_mul,Nat.cast_add,Nat.cast_mul]
  exact ((hr.pow ht _).mul (h.pow ht _) ht).mono (by
    linarith [mul_le_mul (le_abs_self (b-r)) hl (by positivity) (abs_nonneg _)])

lemma Masses.add (hx : Q t x a) (hy : Q t y a) (ht : 0 ≤ t) :
    Q t (x+y) a := by
  refine ⟨hx.1.add hy.1,fun b hb => ?_⟩
  obtain ⟨r,hr,hr'⟩ := exists_between hb
  obtain ⟨z,h⟩ := hx.linear ht hr'
  obtain ⟨w,g⟩ := hy.linear ht hr'
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((z+w)/(r-b)))
  obtain ⟨hn,hz⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ (by linarith)] at hz
  refine ⟨_,Nat.cast_pos.mp hn, ?_⟩
  rw [add_pow]
  refine weigh_sum fun k hk => ?_
  have hw : q t (x^k*y^(n-k)) (n*b) :=
    ((h k).mul (g (n-k)) ht).mono (by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      linarith)
  simpa [Algebra.smul_def,mul_comm] using hw.smul (n.choose k)

lemma Masses.neg (hx : Q t x a) : Q t (-x) a := by
  refine ⟨by simpa using hx.1.smul (-1),fun b hb => ?_⟩
  obtain ⟨n,hn,h⟩ := hx.2 b hb
  refine ⟨n,hn,?_⟩
  rw [neg_pow]
  simpa [Algebra.smul_def] using h.smul ((-1)^n)

lemma Masses.sub (hx : Q t x a) (hy : Q t y a) (ht : 0 ≤ t) : Q t (x-y) a := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg ht

lemma Masses.mono (hx : Q t x a) (h : b ≤ a) : Q t x b :=
  ⟨hx.1,fun _ hb => hx.2 _ (hb.trans_le h)⟩

lemma Masses.rise (hx : Q t x a) (hr : X.Conf P x ⟨u,r⟩) (hs : 0 ≤ s) :
    Q (t+s) x (a-s*r) := by
  refine ⟨hx.1,fun b hb => ?_⟩
  obtain ⟨n,hn,h⟩ := hx.2 (b+s*r) (by linarith)
  exact ⟨n,hn,(h.rise (hr.pow n) hs).mono (by linarith)⟩

lemma Masses.fall (hx : Q (t+s) x a) (hl : X.Conf P x ⟨-u,-r⟩)
    (ht : 0 ≤ t) (hs : 0 ≤ s) : Q t x (a+s*r) := by
  refine ⟨hx.1,fun b hb => ?_⟩
  obtain ⟨n,hn,h⟩ := hx.2 (b-s*r) (by linarith)
  exact ⟨n,hn,(h.fall (r:=n*r) (by simpa using hl.pow n) ht hs).mono (by linarith)⟩

lemma Masses.v (hx : Q t x a) (hl : X.Conf P x ⟨-u,-r⟩) : Y.V c x (a+t*r) := by
  refine v_height fun b hb => ?_
  obtain ⟨n,hn,h⟩ := hx.2 (b-t*r) (by linarith)
  exact v_root hn ((h.v (r:=n*r) (by simpa using hl.pow n)).mono (by linarith))

/-- At a gap, Q bounds hold on both sides. -/
lemma Masses.gap (h : Q t (x+y) a) (hy : X.Short P u y)
    (hl : X.Conf P x ⟨u,r⟩) (hr : X.Conf P y ⟨-u,-s⟩) (hrs : r < s)
    (ht : 0 ≤ t) : Q t x a ∧ Q t y a := by
  suffices Q t y a from ⟨by simpa using h.sub this ht,this⟩
  by_contra bad
  let S := {b | Q t y b}
  have hs : S.Nonempty := by
    obtain ⟨b,hb⟩ := weigh_low (Y:=Y) (c:=c) hy ht
    exact ⟨b,hb.masses⟩
  let m := sSup S
  have lt b (hb : Q t y b) : b < a := lt_of_not_ge fun h => bad (hb.mono h)
  have ym : Q t y m := by
    refine ⟨hy,fun b hb => ?_⟩
    obtain ⟨b',hb',g⟩ := exists_lt_of_lt_csSup hs hb
    exact hb'.2 _ g
  have hm := lt m ym
  have xm : Q t x m := by simpa using (h.mono hm.le).sub ym ht
  obtain ⟨U,hU⟩ := h.1.2
  obtain ⟨δ,hδ,e⟩ : ∃ δ : ℝ, 0 < δ ∧ m-δ*r ≤ a-δ*U := by
    rcases le_or_gt U r with h|h
    · exact ⟨1,by norm_num,by linarith⟩
    have h' : 0 < U-r := by linarith
    exact ⟨(a-m)/(U-r), div_pos (by linarith) h',
      by linarith [div_mul_cancel₀ (a-m) h'.ne']⟩
  -- At t+δ the low side secant forces an improved bound on the high side.
  have up : Q (t+δ) y (m-δ*r) := by
    simpa using ((h.rise hU hδ.le).mono e).sub (xm.rise hl hδ.le) (by linarith)
  have : m-δ*r+δ*s ≤ m :=
    le_csSup (s:=S) ⟨a,fun _ h => (lt _ h).le⟩ (up.fall hr ht hδ.le)
  linarith [mul_lt_mul_of_pos_left hrs hδ]

/-- A sieve of high-order strips. Their right edges are below every
point of [L,R] within δ, and widths are arbitrary positive. -/
def Strips (Y : Layer X) (c : ℝ) (P : Page d) (u : Dir d)
    (x : X.A) (L R δ h : ℝ) : Prop :=
  ∀ z ∈ Set.Icc L R, ∃ r s, z - δ ≤ s ∧ s < z ∧ r < s ∧
    Y.V c (X.proj P ⟨-u,-r⟩ (X.proj P ⟨u,s⟩ x)) h

/-- Recover q from Q with narrow mesh error. -/
lemma Masses.sieve {L R δ h : ℝ} (hx : Q t x a)
    (hl : X.Conf P x ⟨-u,-L⟩) (hr : X.Conf P x ⟨u,R⟩)
    (hs : Y.Strips c P u x L R δ h) (hh : a+t*R ≤ h)
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) : q t x (a-t*δ) := by
  refine ⟨hx.1,fun z => ?_⟩
  rcases le_total z L with hz|hz
  · exact ((hx.v hl).proj ..).mono (by nlinarith)
  rcases lt_or_ge R z with hz'|hz'
  · rw [hr.kill_above hz']
    exact v_zero
  obtain ⟨r,s,hs,hs',hrs,hv⟩ := hs z ⟨hz,hz'⟩
  let y := X.proj P ⟨u,s⟩ x
  let strip := X.proj P ⟨-u,-r⟩ y
  have hy : X.Conf P y ⟨u,s⟩ := conf_proj
  have hc : X.Conf P (y-strip) ⟨u,r⟩ := by
    convert (conf_rest (x:=y) (P:=P) (C:=⟨-u,-r⟩)) using 1
    change _ = Cut.mk (- -u) (- -r)
    simp
  have hd : X.Conf P (x-y) ⟨-u,-s⟩ := conf_rest
  have hs'' : s ≤ R := hs'.le.trans hz'
  have small : Q t strip a :=
    (hv.weigh ht conf_proj (hy.proj _)).masses.mono (by nlinarith)
  have hboth : Q t (y-strip+(x-y)) a := by
    rw [show y-strip+(x-y) = x-strip by ring]
    exact hx.sub small ht
  have hi := (hboth.gap (short hd (hr.sub (hy.mono hs''))) hc hd hrs ht).2
  have hv := (hi.v hd).proj P ⟨-u,-z⟩
  rw [map_sub,hy.kill_above hs',sub_zero] at hv
  exact hv.mono (by nlinarith)

end Layer
end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
