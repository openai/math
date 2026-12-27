module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Tonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}
variable {I : Type} [Fintype I]

namespace Chime

/-!
## Region score

Basic box, two total windows, and tails with one free axis.
-/
section

def roof (I : Type) [Fintype I] : ℝ := (Fintype.card I : ℝ) + 1

lemma roof_ge : (1 : ℝ) ≤ roof I := by simp [roof]

structure Score (q : Quartet I) where
  L : ℝ
  L' : ℝ
  H : ℝ
  d : ℝ
  e : ℝ
  floor : L ≤ 0
  lower : L' ≤ L
  tall : 1 < H
  trim : 0 < d ∧ d < 1
  thin : 0 < e ∧ e ≤ 1
  margin : 0 < d - (1 - d) * ((roof I - L) + (roof I - L'))

namespace Score

variable {q : Quartet I} (p : Score q)

def R : ℝ := roof I - p.L
def K : ℝ := p.L' - p.H - roof I - 3

/-- Spectator width. -/
def side (a : I) := if a = q.z then p.e else 1

/-- Basic. -/
def unit : Zone I := rect 0 (fun a => if a = q.i then p.d else p.side a)

/-- One piece of a tail.
Free on one endpoint, prescribed band on the other;
spectators basic, and on the given total window. -/
def tail (e : Edge I) (a r L : ℝ) : Zone I :=
  window e.i (fun i => if i = e.i then L else if i = e.j then a else 0)
    (fun i => if i = e.i then roof I else if i = e.j then a+r else p.side i)

abbrev A := p.tail q.ij 0 1 p.L
abbrev B := p.tail q.ij.rev 0 p.d p.L
abbrev C' := p.tail q.ik.rev 0 p.d p.L'
abbrev D := p.tail q.ik p.K p.H p.L'

abbrev test₁ := p.tail q.ij.rev 0 2 p.L
abbrev test₂ := p.tail q.ik.rev 0 (1 + p.H) p.L'

lemma unit_bdd : p.unit.Bdd := bdd_rect _ _

lemma tail_bdd (e a r L) : (p.tail e a r L).Bdd := bdd_window _ _ _

def Short (v : I → ℝ) : Prop := v q.i ∈ Set.Ico 0 p.d

def Plain (v : I → ℝ) : Prop :=
  ∀ i ≠ q.i, v i ∈ Set.Ico 0 (p.side i)

def Spec (e : Edge I) (v : I → ℝ) : Prop :=
  ∀ i, e.Away i → v i ∈ Set.Ico 0 (p.side i)

lemma side_Ioc (i) : p.side i ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [side]
  split
  · exact p.thin
  · exact ⟨zero_lt_one, le_rfl⟩

lemma one_le_R : 1 ≤ p.R := by
  unfold R
  linarith [p.floor, roof_ge (I := I)]

lemma floor_le : p.L ≤ roof I :=
  p.floor.trans (zero_le_one.trans roof_ge)

variable {v : I → ℝ} {e : Edge I} {a r L : ℝ}

lemma mem_unit : v ∈ p.unit ↔ p.Short v ∧ p.Plain v := by
  rw [unit, mem_rect]
  refine ⟨fun h => ⟨by simpa [Short] using h q.i, fun i hi => by simpa [hi] using h i⟩, ?_⟩
  rintro ⟨h, k⟩ i
  split
  · subst i; exact h
  · exact k i ‹_›

lemma mem_tail :
    v ∈ p.tail e a r L ↔
      total v ∈ Set.Ico L (roof I) ∧
      v e.j ∈ Set.Ico a (a+r) ∧ p.Spec e v := by
  rw [tail, mem_window, _root_.ite_eq_left rfl, _root_.ite_eq_left rfl]
  apply and_congr_right
  intro _
  refine ⟨fun h => ⟨by simpa [e.ne.symm] using h e.j e.ne.symm,
    fun i hi => by simpa [hi.1, hi.2] using h i hi.1⟩, ?_⟩
  rintro ⟨h, k⟩ i hi
  by_cases h' : i = e.j
  · subst i; simpa [hi]
  · simpa [hi, h'] using k i ⟨hi, h'⟩

lemma mem_A :
    v ∈ p.A ↔ total v ∈ Set.Ico p.L (roof I) ∧ p.Plain v := by
  rw [A, p.mem_tail]
  change _ ∧ v q.j ∈ _ ∧ _ ↔ _
  rw [zero_add, ← show p.side q.j = 1 by simp [side, q.ne_jz]]
  apply and_congr_right
  intro _
  refine ⟨?_, fun h => ⟨h _ q.ne_ij.symm, fun i hi => h i hi.1⟩⟩
  rintro ⟨h, k⟩ i hi
  by_cases hij : i = q.j
  · subst i; exact h
  · exact k i ⟨hi, hij⟩

lemma cube (hv : v ∈ p.unit) (i) : v i ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨h, k⟩ := p.mem_unit.mp hv
  by_cases hi : i = q.i
  · subst i
    exact ⟨h.1, h.2.trans p.trim.2⟩
  · exact ⟨(k i hi).1, (k i hi).2.trans_le (p.side_Ioc i).2⟩

private lemma sum_sub (s : Finset I) (hv : ∀ i ∈ s, v i ∈ Set.Ico (0 : ℝ) 1) :
    ∑ i ∈ s, v i ∈ Set.Ico (0 : ℝ) (roof I) := by
  refine ⟨Finset.sum_nonneg (fun i hi => (hv i hi).1), ?_⟩
  calc
    _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun i hi => (hv i hi).2.le)
    _ = s.card := by simp
    _ ≤ (Fintype.card I : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ s)
    _ < _ := by simp [roof]

lemma low_unit (hv : v ∈ p.unit) : total v < roof I := by
  rw [total_apply]
  exact (sum_sub _ (fun i _ => p.cube hv i)).2

lemma sample_short (h : p.Short v) : v q.i ∈ Set.Ico (-p.R) p.R :=
  ⟨(neg_nonpos.mpr (zero_le_one.trans p.one_le_R)).trans h.1,
    (h.2.trans p.trim.2).trans_le p.one_le_R⟩

lemma sample_A (hv : v ∈ p.A) : v q.i ∈ Set.Ico (-p.R) p.R := by
  obtain ⟨⟨hl, hu⟩, h⟩ := p.mem_A.mp hv
  obtain ⟨hn, hb⟩ := sum_sub (v := v) (Finset.univ.erase q.i) (by
    intro i hi
    exact ⟨(h i (Finset.mem_erase.mp hi).1).1,
      (h i (Finset.mem_erase.mp hi).1).2.trans_le (p.side_Ioc i).2⟩)
  rw [total_apply, ← Finset.add_sum_erase _ v (Finset.mem_univ q.i)] at hl hu
  unfold R
  constructor <;> linarith [p.floor]

lemma shift_D (hv : v ∈ p.D) : v q.i ∈ Set.Ico 3 (roof I - p.K) := by
  obtain ⟨⟨hl, hu⟩, hk, h⟩ := p.mem_tail.mp hv
  change v q.k ∈ _ at hk
  obtain ⟨hn, hb⟩ := sum_sub (v := v) ((Finset.univ.erase q.i).erase q.k) (by
    intro i hi
    have hik := (Finset.mem_erase.mp hi).1
    have hii := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    exact ⟨(h i ⟨hii, hik⟩).1, (h i ⟨hii, hik⟩).2.trans_le (p.side_Ioc i).2⟩)
  rw [total_apply, ← Finset.add_sum_erase _ v (Finset.mem_univ q.i),
    ← Finset.add_sum_erase _ v
      (Finset.mem_erase.mpr ⟨q.ne_ik.symm, Finset.mem_univ _⟩)] at hl hu
  have : p.K = p.L' - p.H - roof I - 3 := rfl
  constructor <;> linarith [hk.1, hk.2]

end Score

variable {q : Quartet I} (N : Net I X)

omit [Fintype I] [Length C] in
lemma above_output (x : LM I (End X)) (m : Cell I) :
    ∃ n, ∀ u : Series I X, u.Above m → (x.act u).Above n := by
  obtain ⟨n, h⟩ := x.orthant m
  refine ⟨n, fun u hu i hi => ?_⟩
  rw [LM.act_apply] at hi
  obtain ⟨j, hj⟩ := finsum_witness hi
  exact h _ _ (hu j (by intro h; simp [h] at hj)) (by intro h; simp [h] at hj)

/-- Total floor for masks on all basic boxes. -/
def Land (x : Bool → LM I (End X)) (L : ℝ) : Prop :=
  ∀ b, ∀ ⦃u : Series I X⦄, (∀ᶠ v in N.supp u, (0 : I → ℝ) ≤ v) →
    N.Depth ((x b).act u) L

lemma land (x : Bool → LM I (End X)) (r : ℝ) : ∃ L ≤ r, Land N x L := by
  choose n hn using fun b => above_output (x b) (address N.c 0)
  let t b := total (start N.c (n b))
  refine ⟨min (min (t false) (t true)) r, min_le_right .., fun b u hu =>
    (N.depth_above (hn b u (N.above_of_lower hu))).mono
      ((min_le_left ..).trans (show min _ _ ≤ t b by cases b <;> simp))⟩

/-- Both edge mask pairs and all bounds in place. -/
structure Tune (p : Score q) where
  x : Bool → LM I (End X)
  y : Bool → LM I (End X)
  z : Bool → LM I (End X)
  sound : Sound N q x y z p.H p.R
  landX : Land N x p.L
  landY : Land N y p.L'

open scoped Topology in
private lemma can_trim (A : ℝ) : ∃ d ∈ Set.Ioo 0 1, 0 < d - (1 - d) * A := by
  let f (d : ℝ) := d - (1-d) * A
  have hc : Continuous f := by unfold f; fun_prop
  have : ∀ᶠ d in 𝓝[<] (1 : ℝ), d ∈ Set.Ioo 0 1 ∧ 0 < f d :=
    Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      ((hc.continuousAt.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (show 0 < f 1 by simp [f])))
  exact this.exists

/-- Do this at all thinnesses, with a fixed trim and shift.
The order of choices matters. -/
lemma scores (h : N.Chimes q) :
    ∃ d ∈ Set.Ioo 0 1, ∃ K : ℝ, ∀ e ∈ Set.Ioc 0 1,
      ∃ p : Score q, p.d = d ∧ p.K = K ∧ p.e = e ∧ Nonempty (Tune N p) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨L, hL, landX⟩ := land N x 0
  obtain ⟨H, hH, y, z, sound⟩ := hx (roof I - L)
  obtain ⟨L', hL', landY⟩ := land N y L
  obtain ⟨d, hd, gap⟩ := can_trim ((roof I - L)+(roof I - L'))
  refine ⟨d, hd, L' - H - roof I - 3, fun e he => ?_⟩
  let p : Score q := ⟨L, L', H, d, e, hL, hL', hH, hd, he, gap⟩
  exact ⟨p, rfl, rfl, rfl, ⟨x, y, z, sound, landX, landY⟩⟩

end

/-! ## System and budget -/

variable {N : Net I X} {q : Quartet I}
section
variable {p : Score q}

/-- Mask expression (on the two label inputs). -/
def play (m : Bool → LM I (End X)) (u v : Series I X) : Series I X :=
  (m false).act u + (m true).act v

/-- The simultaneous system. -/
structure Solution (s : Tune N p) where
  u : Series I X
  v : Series I X
  a : Series I X
  b : Series I X
  c : Series I X
  d : Series I X
  hu : ∀ᶠ w in N.supp u, w ∈ p.unit
  hv : ∀ᶠ w in N.supp v, w ∈ p.unit
  ha : ∀ᶠ w in N.supp a, w ∈ p.A
  hb : ∀ᶠ w in N.supp b, w ∈ p.B
  hc : ∀ᶠ w in N.supp c, w ∈ p.C'
  hd : ∀ᶠ w in N.supp d, w ∈ p.D
  gauge : (N.cut p.unit).act a = 0
  test₁ : (N.cut p.test₁).act ((N.wr q.ij 2 0).act (play s.x u v - a + b)) = 0
  test₂ : (N.cut p.test₂).act ((N.wr q.ik (1+p.H) 0).act (play s.y u v - a + c + d)) = 0
  nonzero : u = 0 → v = 0 → a = 0 → b = 0 → c = 0 → d = 0 → False
end

namespace Score

variable (p : Score q)

lemma vol_unit : vol p.unit = p.d * p.e := by
  rw [unit, vol_rect_of_le]
  · calc
      _ = ∏ i, (if i = q.i then p.d else 1) * p.side i := by
        refine Finset.prod_congr rfl ?_
        intro i _
        by_cases h : i = q.i <;> simp [h, side, q.ne_iz]
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [side]
  · intro i
    dsimp
    split
    · exact p.trim.1.le
    · exact (p.side_Ioc i).1.le

lemma vol_tail {e : Edge I} {a r L} (he : e.Away q.z) (hr : 0 ≤ r) (hl : L ≤ roof I) :
    vol (p.tail e a r L) = (roof I - L) * r * p.e := by
  rw [tail, vol_window_of_le]
  · calc
      _ = ∏ i, (if i = e.i then roof I - L else 1) *
            (if i = e.j then r else 1) * p.side i := by
        refine Finset.prod_congr rfl ?_
        intro i _
        by_cases h : i = e.i
        · simp [h, e.ne, side, he.1.symm]
        by_cases k : i = e.j
        · simp [k, e.ne.symm, side, he.2.symm]
        · simp [h, k]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; simp [side]
  · intro i
    dsimp
    split
    · exact hl
    split
    · exact le_add_of_nonneg_right hr
    · exact (p.side_Ioc i).1.le

def vars : Fin 6 → Zone I := ![p.unit, p.unit, p.A, p.B, p.C', p.D]
def eqs : Fin 3 → Zone I := ![p.unit, p.test₁, p.test₂]

lemma vars_bdd (i) : (p.vars i).Bdd := by
  fin_cases i
  · exact p.unit_bdd
  · exact p.unit_bdd
  all_goals exact p.tail_bdd _ _ _ _

lemma eqs_bdd (i) : (p.eqs i).Bdd := by
  fin_cases i
  · exact p.unit_bdd
  all_goals exact p.tail_bdd _ _ _ _

lemma excess : ∑ i, vol (p.eqs i) < ∑ i, vol (p.vars i) := by
  have hj : q.ij.Away q.z := ⟨q.ne_iz.symm, q.ne_jz.symm⟩
  have hk : q.ik.Away q.z := ⟨q.ne_iz.symm, q.ne_kz.symm⟩
  have hH := zero_le_one.trans p.tall.le
  have hl := p.lower.trans p.floor_le
  rw [Fin.sum_univ_six, Fin.sum_univ_three]
  change vol p.unit + vol p.test₁ + vol p.test₂ <
    vol p.unit + vol p.unit + vol p.A + vol p.B + vol p.C' + vol p.D
  rw [p.vol_unit, test₁, test₂, A, B, C', D,
      p.vol_tail (Edge.rev_away.mpr hj) (show 0 ≤ (2 : ℝ) by norm_num) p.floor_le,
      p.vol_tail (Edge.rev_away.mpr hk) (add_nonneg zero_le_one hH) hl,
      p.vol_tail hj zero_le_one p.floor_le,
      p.vol_tail (Edge.rev_away.mpr hj) p.trim.1.le p.floor_le,
      p.vol_tail (Edge.rev_away.mpr hk) p.trim.1.le hl,
      p.vol_tail hk hH hl]
  linarith only [mul_pos p.margin p.thin.1]

end Score

variable {α β : Type} [Fintype α] [Fintype β]

private lemma rank {s : α → Zone I} (hs : ∀ i, (s i).Bdd) :
    RankEq (LinearMap.piMap (fun i => (N.cut (s i)).act)) (N.density * ∑ i, vol (s i)) := by
  rw [Finset.mul_sum]
  exact RankEq.piMap fun i => N.rank_cut (hs i)

lemma solve (N : Net I X) (hX : 0 < len X) {s : α → Zone I} {t : β → Zone I}
    (hs : ∀ i, (s i).Bdd) (ht : ∀ j, (t j).Bdd) (h : ∑ j, vol (t j) < ∑ i, vol (s i))
    (f : β → (α → Series I X) →ₗ[FM.R C] Series I X) :
    ∃ u : α → Series I X, u ≠ 0 ∧ (∀ i, ∀ᶠ w in N.supp (u i), w ∈ s i) ∧
      ∀ j, (N.cut (t j)).act (f j u) = 0 := by
  let P := LinearMap.piMap (fun i => (N.cut (s i)).act)
  let Q := LinearMap.piMap (fun j => (N.cut (t j)).act)
  let g := Q.rangeRestrict ∘ₗ LinearMap.pi f ∘ₗ P.range.subtype
  have : ¬ Function.Injective g := by
    intro inj
    have le := (rank hs).nice.le_injective (rank ht).nice g inj
    rw [(rank hs).eq, (rank ht).eq] at le
    exact le.not_gt (mul_lt_mul_of_pos_left h (N.density_pos hX))
  rw [injective_iff_map_eq_zero] at this
  push Not at this
  obtain ⟨u, hu, ne⟩ := this
  refine ⟨u.val, fun h => ne (Subtype.ext h), fun i => ?_,
    fun j => congrFun (congrArg Subtype.val hu) j⟩
  obtain ⟨x, hx⟩ := u.prop
  rw [← hx]
  exact N.supp_cut (s i) (x i)

variable {p : Score q}

lemma solution (hX : 0 < len X) (s : Tune N p) : Nonempty (Solution s) := by
  let v (i : Fin 6) : (Fin 6 → Series I X) →ₗ[FM.R C] Series I X :=
    LinearMap.proj i
  let m (x : Bool → LM I (End X)) := (x false).act ∘ₗ v 0 + (x true).act ∘ₗ v 1
  obtain ⟨w, n, h, k⟩ := solve N hX p.vars_bdd p.eqs_bdd p.excess
    ![v 2,
      (N.wr q.ij 2 0).act ∘ₗ (m s.x - v 2 + v 3),
      (N.wr q.ik (1+p.H) 0).act ∘ₗ (m s.y - v 2 + v 4 + v 5)]
  refine ⟨w 0, w 1, w 2, w 3, w 4, w 5, h 0, h 1, h 2, h 3, h 4, h 5, k 0, k 1, k 2, ?_⟩
  intro _ _ _ _ _ _
  refine n (funext ?_)
  intro i
  fin_cases i <;> assumption

/-! ## The obstruction -/

/-- Edge window bounds (except total roof). -/
def Rooted (N : Net I X) (p : Score q) (e : Edge I) (L : ℝ) (u : Series I X) : Prop :=
  ∀ᶠ w in N.supp u, L ≤ total w ∧ p.Spec e w

namespace Rooted

variable {e : Edge I} {L : ℝ} {u v : Series I X}

lemma add (h : Rooted N p e L u) (k : Rooted N p e L v) : Rooted N p e L (u+v) :=
  N.ev_add h k
lemma sub (h : Rooted N p e L u) (k : Rooted N p e L v) : Rooted N p e L (u-v) :=
  N.ev_sub h k

lemma rev (h : Rooted N p e L u) : Rooted N p e.rev L u :=
  h.mono (fun _ hw => ⟨hw.1, fun i hi => hw.2 i (Edge.rev_away.mp hi)⟩)

lemma tail {a r} (h : ∀ᶠ w in N.supp u, w ∈ p.tail e a r L) : Rooted N p e L u :=
  h.mono (fun _ hw => ⟨(p.mem_tail.mp hw).1.1, (p.mem_tail.mp hw).2.2⟩)

lemma primitive (h : ∀ᶠ w in N.supp u, w ∈ p.A)
    (he : e.i = q.i) (hl : L ≤ p.L) : Rooted N p e L u := by
  filter_upwards [h] with w hw
  exact ⟨hl.trans (p.mem_A.mp hw).1.1, fun i hi =>
    (p.mem_A.mp hw).2 i (he ▸ hi.1)⟩

lemma action {m : LM I (End X)} (key : ∀ᶠ w in N.supp u, p.Spec e w)
    (k : N.Depth (m.act u) L) (hm : ∀ i, e.Away i → N.Level m (ax i)) :
    Rooted N p e L (m.act u) := by
  refine k.eventually.and ?_
  unfold Score.Spec
  simp only [eventually_all]
  intro i hi
  exact (hm i hi).slab (key.mono (fun _ hw => hw i hi))

lemma mask {m : Bool → LM I (End X)} (hm : MasksAt N e m) (land : Land N m L)
    (he : e.i = q.i) (b) (hu : ∀ᶠ w in N.supp u, w ∈ p.unit) :
    Rooted N p e L ((m b).act u) :=
  action (hu.mono (fun _ hw i hi => (p.mem_unit.mp hw).2 i (he ▸ hi.1)))
    (land b (hu.mono (fun _ hw i => (p.cube hw i).1))) (hm b)

lemma play {m : Bool → LM I (End X)} (hm : MasksAt N e m) (land : Land N m L)
    (he : e.i = q.i) (hu : ∀ᶠ w in N.supp u, w ∈ p.unit)
    (hv : ∀ᶠ w in N.supp v, w ∈ p.unit) : Rooted N p e L (Chime.play m u v) :=
  (mask hm land he _ hu).add (mask hm land he _ hv)

lemma wr (h : Rooted N p e L u) (r a) : Rooted N p e L ((N.wr e r a).act u) :=
  action (h.mono (fun _ hw => hw.2))
    (by simpa using (N.filtered e r a).depth
              (show N.Depth u L from h.mono (fun _ hw => hw.1)))
    (fun i hi => N.spec hi r a)

lemma test (h : Rooted N p e L u) {r}
    (ht : (N.cut (p.tail e.rev 0 r L)).act ((N.wr e r 0).act u) = 0) :
    N.Depth ((N.wr e r 0).act u) (roof I) := by
  have l := (h.wr r 0).rev
  unfold Rooted at l
  filter_upwards [l, N.out e r 0 u, N.outside.mpr ht] with w hw hw' hw''
  by_contra! low
  exact hw'' (p.mem_tail.mpr ⟨⟨hw.1, low⟩, hw', hw.2⟩)

end Rooted

private lemma apply_test {u} {m n : LM I (End X)} (h : N.Depth (m.act u) (roof I))
    (k : n*m = n) (f : N.Raises n total 0) : N.Depth (n.act u) (roof I) := by
  rw [← k, LM.act_mul]
  simpa using f.depth h

namespace Solution

variable {s : Tune N p} (w : Solution s)

/-- The first slot equation below the roof. -/
lemma left :
    N.Depth ((N.wr q.ij 2 0).act (play s.x w.u w.v - w.a + w.b)) (roof I) :=
  (((Rooted.play s.sound.xy s.landX rfl w.hu w.hv).sub
    (Rooted.tail w.ha)).add (Rooted.tail w.hb).rev).test w.test₁

lemma right :
    N.Depth ((N.wr q.ik (1+p.H) 0).act (play s.y w.u w.v - w.a + w.c + w.d)) (roof I) :=
  ((((Rooted.play s.sound.yy s.landY rfl w.hu w.hv).sub
    (Rooted.primitive w.ha rfl p.lower)).add
    (Rooted.tail w.hc).rev).add (Rooted.tail w.hd)).test w.test₂

def Short (N : Net I X) (p : Score q) (u : Series I X) : Prop :=
  ∀ᶠ v in N.supp u, p.Short v

lemma short_u : Short N p w.u := w.hu.mono fun _ h => (p.mem_unit.mp h).1
lemma short_v : Short N p w.v := w.hv.mono fun _ h => (p.mem_unit.mp h).1

lemma short_b : Short N p w.b := by
  filter_upwards [w.hb] with _ h
  unfold Score.Short
  simpa only [zero_add] using! (p.mem_tail.mp h).2.1

lemma short_c : Short N p w.c := by
  filter_upwards [w.hc] with _ h
  unfold Score.Short
  simpa only [zero_add] using! (p.mem_tail.mp h).2.1

lemma Short.fix {e : Edge I} {r} {u} (h : Short N p u)
    (he : e.i = q.i) (hr : 1 ≤ r) : (N.wr e r 0).act u = u :=
  Net.fix_wr (by
    rw [he, zero_add]
    exact h.mono (fun _ hv => ⟨hv.1, (hv.2.trans p.trim.2).trans_le hr⟩))

private lemma read {m n} (h : ∃ S, Hear N q s.y p.H p.R m n S) (hd : w.d = 0) :
    N.Depth (m • w.u + n • w.v - w.a + w.c) (roof I) := by
  obtain ⟨S, t⟩ := h
  have hs := t.filtered w.right
  have fixed {u} (hu : Short N p u) : S u = u :=
    t.band (hu.mono (fun _ => p.sample_short))
  rw [t.viaSlot, hd, add_zero, map_add, map_sub, play, map_add,
    t.left (w.hu.mono (fun _ => p.cube)), t.right (w.hv.mono (fun _ => p.cube)),
    fixed w.short_u, fixed w.short_v, t.band (w.ha.mono (fun _ => p.sample_A)),
    fixed w.short_c] at hs
  exact hs

private lemma zero {u} (h : N.Depth u (roof I)) (k : ∀ᶠ v in N.supp u, total v < roof I) :
    u = 0 :=
  N.eq_zero ((h.eventually.and k).mono (fun _ hv => hv.2.not_ge hv.1))

lemma defect : w.d ≠ 0 := by
  intro hd
  -- No defect would mean agreement of the two vertices.
  have ca : w.c = w.a := sub_eq_zero.mp (zero (by
      simpa [sub_eq_add_neg, add_comm] using w.read s.sound.none hd)
    (N.ev_sub (w.hc.mono fun _ h => (p.mem_tail.mp h).1.2)
      (w.ha.mono fun _ h => (p.mem_tail.mp h).1.2)))
  -- Hence both zero by gauge.
  have ha : w.a = 0 := by
    have sc := w.short_c
    rw [ca] at sc
    exact (N.zone.mp ((w.ha.and sc).mono (fun _ h =>
      p.mem_unit.mpr ⟨h.2, (p.mem_A.mp h.1).2⟩))).symm.trans w.gauge
  have hu : w.u = 0 := zero
    (by simpa [ca] using w.read s.sound.first hd)
    (w.hu.mono (fun _ => p.low_unit))
  have hv : w.v = 0 := zero
    (by simpa [ca] using w.read s.sound.second hd)
    (w.hv.mono (fun _ => p.low_unit))
  -- Then b represented by zero on its slot, though already in the leaf band.
  refine w.nonzero hu hv ha ?_ (ca.trans ha) hd
  exact zero (by
    simpa [play, hu, hv, ha,
      w.short_b.fix (e := q.ij) rfl (show (1 : ℝ) ≤ 2 by norm_num)] using w.left)
    (w.hb.mono fun _ h => (p.mem_tail.mp h).1.2)

/-- Read both slots on the star; cancel the common vertex. -/
lemma star :
    N.Depth ((spokes N q p.H p.K).act (play s.z w.u w.v + w.b - w.c - w.d)) (roof I) := by
  let S := spokes N q p.H p.K
  have f : N.Raises S total 0 :=
    ((N.filtered _ _ _).mul_zero (N.filtered _ _ _)).mul_zero (N.filtered _ _ _)
  have k := (apply_test w.left (spokes_ij ..) f).sub
    (apply_test w.right (spokes_ik ..) f)
  have hz : S.act (play s.x w.u w.v) - S.act (play s.y w.u w.v) =
      S.act (play s.z w.u w.v) := by
    simp only [play, map_add]
    rw [add_sub_add_comm]
    simp only [← LM.act_mul, ← LM.act_sub, ← mul_sub]
    rw [s.sound.cocycle, s.sound.cocycle]
  change N.Depth (S.act _) _
  simp only [map_sub, map_add] at k ⊢
  rw [← hz]
  convert k using 1
  abel

private lemma star_short {u} (h : Short N p u) :
    Short N p ((spokes N q p.H p.K).act u) := by
  have hk := (N.spec (e := q.kz) (k := q.i) ⟨q.ne_ik, q.ne_iz⟩ p.H p.K).slab h
  have hj : Short N p _ :=
    (N.spec (e := q.jz) (k := q.i) ⟨q.ne_ij, q.ne_iz⟩ 1 0).slab hk
  rw [spokes, LM.act_mul, LM.act_mul, hj.fix rfl le_rfl]
  exact hj

lemma star_d :
    (spokes N q p.H p.K).act w.d = (N.wr q.iz 1 0).act w.d := by
  have hk : (N.wr q.kz p.H p.K).act w.d = w.d :=
    Net.fix_wr (w.hd.mono (fun _ h => (p.mem_tail.mp h).2.1))
  have hj : (N.wr q.jz 1 0).act w.d = w.d := by
    refine Net.fix_wr ?_
    change ∀ᶠ v in N.supp w.d, v q.j ∈ _
    rw [zero_add, ← show p.side q.j = 1 by simp [Score.side, q.ne_jz]]
    exact w.hd.mono fun _ h => (p.mem_tail.mp h).2.2 _ ⟨q.ne_ij.symm, q.ne_jk⟩
  rw [spokes, LM.act_mul, LM.act_mul, hk, hj]

/-- The outside tail's rewrite fits in the trimmed strip, below the roof! -/
lemma match_below :
    ∀ᶠ v in N.supp ((N.wr q.iz 1 0).act w.d),
      roof I ≤ total v ∨ p.Short v := by
  have hz : Short N p (play s.z w.u w.v) :=
    N.ev_add ((s.sound.zi false).slab w.short_u) ((s.sound.zi true).slab w.short_v)
  have short := star_short (N.ev_sub (N.ev_add hz w.short_b) w.short_c)
  have k := w.star
  rw [map_sub, w.star_d] at k
  rw [← sub_sub_cancel _ ((N.wr q.iz 1 0).act w.d)]
  exact N.ev_sub (short.mono (fun _ => Or.inr)) (k.eventually.mono (fun _ => Or.inl))

end Solution

end Chime

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
