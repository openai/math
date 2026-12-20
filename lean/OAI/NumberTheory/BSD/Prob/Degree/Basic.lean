module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.Topology.Semicontinuity.Basic
public import OAI.NumberTheory.ShaFiniteness.Flags.Interval

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR Filter Set
open scoped Topology

/-- A (not necessarily upper-semicontinuous) degree on a rank lattice. -/
structure Degree (L : Type*) [RankLat L] where
  reg : L → Prop
  d : L → ℝ
  reg_bot : reg ⊥
  reg_top : reg ⊤
  reg_inf {x y} : reg x → reg y → reg (x ⊓ y)
  reg_sup {x y} : reg x → reg y → reg (x ⊔ y)
  d_bot : d ⊥ = 0
  supermod {x y} : reg x → reg y → d x + d y ≤ d (x ⊓ y) + d (x ⊔ y)
  bdd : ∃ C : ℝ, ∀ x, reg x → d x ≤ C
  d_eq_zero {x} : ¬reg x → d x = 0

namespace Degree

attribute [simp] reg_bot reg_top d_bot

variable {L : Type*} [RankLat L]

open Classical in
/-- Constructor which takes care of the zero mask outside regularity.
Use `d_of` to see through the mask on regular cuts. -/
def of (reg : L → Prop) (d : L → ℝ)
    (rb : reg ⊥) (rt : reg ⊤)
    (ri : ∀ {x y}, reg x → reg y → reg (x ⊓ y))
    (rs : ∀ {x y}, reg x → reg y → reg (x ⊔ y))
    (db : d ⊥ = 0)
    (supm : ∀ {x y}, reg x → reg y → d x + d y ≤ d (x ⊓ y) + d (x ⊔ y))
    (bd : ∃ C : ℝ, ∀ x, reg x → d x ≤ C) :
    Degree L where
  reg := reg
  d x := if reg x then d x else 0
  reg_bot := rb
  reg_top := rt
  reg_inf := ri
  reg_sup := rs
  d_bot := (ite_eq_left rb).trans db
  supermod hx hy := by
    rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left (ri hx hy), ite_eq_left (rs hx hy)]
    exact supm hx hy
  bdd := by
    obtain ⟨C,hC⟩ := bd
    exact ⟨C, fun x hx => (ite_eq_left hx).trans_le (hC x hx)⟩
  d_eq_zero hx := ite_eq_right hx

lemma d_of {reg : L → Prop} {d : L → ℝ} {rb rt}
    {ri : ∀ {x y}, reg x → reg y → reg (x ⊓ y)}
    {rs : ∀ {x y}, reg x → reg y → reg (x ⊔ y)}
    {db} {supm : ∀ {x y}, reg x → reg y → d x + d y ≤ d (x ⊓ y) + d (x ⊔ y)}
    {bd} {x} (hx : reg x) :
    (of reg d rb rt ri rs db supm bd).d x = d x :=
  ite_eq_left hx

variable (D : Degree L) {x y : L}

@[ext] lemma ext (E : Degree L) (reg : ∀ x, D.reg x ↔ E.reg x)
    (d : ∀ x, D.reg x → D.d x = E.d x) : D = E := by
  have hr : D.reg = E.reg := funext fun x => propext (reg x)
  have hd : D.d = E.d := by
    ext x
    by_cases hx : D.reg x
    · exact d x hx
    rw [D.d_eq_zero hx, E.d_eq_zero (hr ▸ hx)]
  cases D
  cases E
  congr

lemma bdd_all : ∃ C : ℝ, ∀ x, D.d x ≤ C := by
  obtain ⟨C,hC⟩ := D.bdd
  refine ⟨C, fun x => ?_⟩
  by_cases hx : D.reg x
  · exact hC _ hx
  rw [D.d_eq_zero hx, ← D.d_bot]
  exact hC _ D.reg_bot

/-! ## Extended degree and closedness -/

open Classical in
def extd (x : L) : WithBot ℝ := if D.reg x then D.d x else (⊥ : WithBot ℝ)

lemma extd_eq (hx : D.reg x) : D.extd x = D.d x := ite_eq_left hx
lemma extd_not (hx : ¬D.reg x) : D.extd x = ⊥ := ite_eq_right hx

@[simp] lemma extd_ne_bot : D.extd x ≠ ⊥ ↔ D.reg x := by
  by_cases hx : D.reg x <;> simp [extd, hx]

@[simp] lemma extd_eq_bot : D.extd x = ⊥ ↔ ¬D.reg x := (not_iff_comm.mp D.extd_ne_bot).symm

lemma coe_le_extd {t : ℝ} : ↑t ≤ D.extd x ↔ D.reg x ∧ t ≤ D.d x := by
  by_cases hx : D.reg x <;> simp [extd, hx]

lemma extd_ext (E : Degree L) (h : ∀ x, D.extd x = E.extd x) : D = E := by
  have hr x : D.reg x ↔ E.reg x := by rw [← extd_ne_bot, ← extd_ne_bot, h]
  exact D.ext E hr fun x hx => WithBot.coe_eq_coe.mp
    (by rw [← D.extd_eq hx, ← E.extd_eq ((hr x).mp hx), h])

@[simp] lemma extd_bot : D.extd ⊥ = 0 := by simp [extd]

@[simp] lemma extd_top : D.extd ⊤ = D.d ⊤ := D.extd_eq D.reg_top

lemma supermod_extd (x y : L) :
    D.extd x + D.extd y ≤ D.extd (x ⊓ y) + D.extd (x ⊔ y) := by
  by_cases hx : D.reg x
  · by_cases hy : D.reg y
    · rw [D.extd_eq hx, D.extd_eq hy, D.extd_eq (D.reg_inf hx hy), D.extd_eq (D.reg_sup hx hy),
        ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
      exact D.supermod hx hy
    · simp [D.extd_not hy]
  · simp [D.extd_not hx]

def hypograph : Set (L × ℝ) := {p | D.reg p.1 ∧ p.2 ≤ D.d p.1}

/-- Upper semicontinuity of the extended degree. -/
def Closed : Prop := IsClosed D.hypograph

variable {D}

lemma Closed.isClosed (h : D.Closed) : IsClosed D.hypograph := h

lemma Closed.limit (h : D.Closed) {ι : Type*} {l : Filter ι} [l.NeBot]
    {X : ι → L} {f : ι → ℝ} {a : ℝ}
    (hX : Tendsto X l (𝓝 x)) (hf : Tendsto f l (𝓝 a))
    (hmem : ∀ᶠ i in l, D.reg (X i) ∧ f i ≤ D.d (X i)) :
    D.reg x ∧ a ≤ D.d x :=
  h.isClosed.mem_of_tendsto (hX.prodMk_nhds hf) hmem

lemma closed_iff_levels :
    D.Closed ↔ ∀ s : ℝ, IsClosed {x | D.reg x ∧ s ≤ D.d x} := by
  refine ⟨fun h s => h.isClosed.preimage (continuous_id'.prodMk continuous_const), fun h => ?_⟩
  have e : D.hypograph = ⋂ s : ℝ,
      Prod.fst ⁻¹' {x | D.reg x ∧ s ≤ D.d x} ∪ Prod.snd ⁻¹' Iic s := by
    ext ⟨x,t⟩
    simp only [hypograph, mem_ofPred, mem_iInter, mem_union, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨hx, ht⟩ s
      exact (le_total s t).imp_left fun hs => ⟨hx, hs.trans ht⟩
    · intro hxt
      have key s (hs : s < t) := (hxt s).resolve_right hs.not_ge
      obtain ⟨s,hs⟩ := exists_lt t
      refine ⟨(key s hs).1, ?_⟩
      by_contra! hlt
      obtain ⟨r,hr,h'⟩ := exists_between hlt
      exact hr.not_ge (key r h').2
  rw [Closed, e]
  exact isClosed_iInter fun s =>
    ((h s).preimage continuous_fst).union (isClosed_Iic.preimage continuous_snd)

lemma closed_iff_usc : D.Closed ↔ UpperSemicontinuous D.extd := by
  rw [upperSemicontinuous_iff_isClosed_preimage, closed_iff_levels]
  simp only [WithBot.forall, Ici_bot, preimage_univ, isClosed_univ, true_and]
  simp only [preimage, mem_Ici, coe_le_extd]

lemma Closed.level (h : D.Closed) (s : ℝ) : IsClosed {x | D.reg x ∧ s ≤ D.d x} :=
  closed_iff_levels.mp h s

lemma Closed.usc (h : D.Closed) : UpperSemicontinuous D.extd := closed_iff_usc.mp h

variable (D)

/-! ## Calls, optimizers and prefixes -/

def callBetween (a b : L) (s : ℝ) : ℝ :=
  sSup ((fun x => D.d x - D.d a - s * (len x - len a)) ''
    {x | D.reg x ∧ a ≤ x ∧ x ≤ b})

def callOn (b : L) : ℝ → ℝ := D.callBetween ⊥ b

def call : ℝ → ℝ := D.callOn ⊤

def putBetween (a b : L) (s : ℝ) : ℝ :=
  D.callBetween a b s - (D.d b - D.d a) + s * (len b - len a)

def putOn (b : L) : ℝ → ℝ := D.putBetween ⊥ b

def put : ℝ → ℝ := D.putOn ⊤

/-- Optimizer at strike `s` on the interval [a,b]. -/
structure OptBetween (a b : L) (s : ℝ) (x : L) : Prop where
  reg : D.reg x
  lo : a ≤ x
  hi : x ≤ b
  eqBetween : D.d x - D.d a - s * (len x - len a) = D.callBetween a b s

abbrev OptOn (b : L) : ℝ → L → Prop := D.OptBetween ⊥ b

abbrev Opt : ℝ → L → Prop := D.OptOn ⊤

def weakBetween (a b : L) (s : ℝ) := sSup {x | D.OptBetween a b s x}
def strictBetween (a b : L) (s : ℝ) := sInf {x | D.OptBetween a b s x}
def weakOn (b : L) : ℝ → L := D.weakBetween ⊥ b
def strictOn (b : L) : ℝ → L := D.strictBetween ⊥ b
def weak : ℝ → L := D.weakOn ⊤
def strict : ℝ → L := D.strictOn ⊤

variable {a b : L} {s : ℝ}

@[simp] lemma callBetween_bot (b : L) : D.callBetween ⊥ b = D.callOn b := rfl
@[simp] lemma callOn_top : D.callOn ⊤ = D.call := rfl

@[simp] lemma putBetween_bot (b : L) : D.putBetween ⊥ b = D.putOn b := rfl
@[simp] lemma putOn_top : D.putOn ⊤ = D.put := rfl

@[simp] lemma weakBetween_bot (b : L) : D.weakBetween ⊥ b = D.weakOn b := rfl
@[simp] lemma weakOn_top : D.weakOn ⊤ = D.weak := rfl

@[simp] lemma strictBetween_bot (b : L) : D.strictBetween ⊥ b = D.strictOn b := rfl
@[simp] lemma strictOn_top : D.strictOn ⊤ = D.strict := rfl

lemma OptBetween_bot (b : L) : D.OptBetween ⊥ b = D.OptOn b := rfl
lemma OptOn_top : D.OptOn ⊤ = D.Opt := rfl

lemma putOn_eq (b : L) (s : ℝ) :
    D.putOn b s = D.callOn b s - D.d b + s * len b := by
  simp [putOn, putBetween]

lemma put_eq (s : ℝ) :
    D.put s = D.call s - D.d ⊤ + s * total L :=
  D.putOn_eq _ _

lemma le_callBetween (hx : D.reg x) (ha : a ≤ x) (hb : x ≤ b) (s : ℝ) :
    D.d x - D.d a - s * (len x - len a) ≤ D.callBetween a b s := by
  refine le_csSup ?_ (mem_image_of_mem _ ⟨hx, ha, hb⟩)
  obtain ⟨C,hC⟩ := D.bdd
  refine ⟨C - D.d a + |s| * total L, ?_⟩
  rintro _ ⟨y,⟨hy,hya,_⟩,rfl⟩
  dsimp only
  rw [sub_eq_add_neg _ (s * _), ← neg_mul]
  exact add_le_add (sub_le_sub (hC y hy) le_rfl)
    (mul_le_mul (neg_le_abs _) ((sub_le_self _ (len_nonneg _)).trans (len_le_total y))
      (sub_nonneg.mpr (len_mono hya)) (abs_nonneg _))

lemma callBetween_le {t : ℝ} (ha : D.reg a) (hab : a ≤ b)
    (h : ∀ x, D.reg x → a ≤ x → x ≤ b →
      D.d x - D.d a - s * (len x - len a) ≤ t) :
    D.callBetween a b s ≤ t := by
  refine csSup_le ⟨_,mem_image_of_mem _ ⟨ha, le_rfl, hab⟩⟩ ?_
  rintro _ ⟨x,⟨hx,hxa,hxb⟩,rfl⟩
  exact h _ hx hxa hxb

lemma le_callOn (hx : D.reg x) (hb : x ≤ b) (s : ℝ) :
    D.d x - s * len x ≤ D.callOn b s := by
  simpa using D.le_callBetween hx bot_le hb s

lemma le_call (hx : D.reg x) (s : ℝ) :
    D.d x - s * len x ≤ D.call s :=
  D.le_callOn hx le_top s

lemma callOn_le {t : ℝ} (h : ∀ x, D.reg x → x ≤ b → D.d x - s * len x ≤ t) :
    D.callOn b s ≤ t := by
  apply D.callBetween_le D.reg_bot bot_le
  simpa using h

lemma call_le {t : ℝ} (h : ∀ x, D.reg x → D.d x - s * len x ≤ t) :
    D.call s ≤ t :=
  D.callOn_le fun _ hx _ => h _ hx

lemma callBetween_nonneg (ha : D.reg a) (hab : a ≤ b) (s : ℝ) :
    0 ≤ D.callBetween a b s := by
  simpa using D.le_callBetween ha le_rfl hab s

lemma callOn_nonneg (b : L) (s : ℝ) : 0 ≤ D.callOn b s :=
  D.callBetween_nonneg D.reg_bot bot_le s

lemma call_nonneg (s : ℝ) : 0 ≤ D.call s := D.callOn_nonneg _ s

lemma putBetween_nonneg (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    0 ≤ D.putBetween a b s := by
  rw [putBetween, sub_add]
  exact sub_nonneg.mpr (D.le_callBetween hb hab le_rfl s)

lemma putOn_nonneg (hb : D.reg b) (s : ℝ) : 0 ≤ D.putOn b s :=
  D.putBetween_nonneg bot_le hb s

lemma put_nonneg (s : ℝ) : 0 ≤ D.put s := D.putOn_nonneg D.reg_top s

lemma optOn_iff : D.OptOn b s x ↔ D.reg x ∧ x ≤ b ∧ D.d x - s * len x = D.callOn b s := by
  constructor
  · intro h
    refine ⟨h.reg, h.hi, ?_⟩
    simpa using h.eqBetween
  · rintro ⟨hx,hxb,h⟩
    exact ⟨hx, bot_le, hxb, by simpa using h⟩

lemma opt_iff : D.Opt s x ↔ D.reg x ∧ D.d x - s * len x = D.call s := by
  simpa using (D.optOn_iff (s := s) (x := x) (b := ⊤))

lemma OptOn.eqOn {D : Degree L} (h : D.OptOn b s x) :
    D.d x - s * len x = D.callOn b s :=
  (D.optOn_iff.mp h).2.2

lemma Opt.eq {D : Degree L} (h : D.Opt s x) :
    D.d x - s * len x = D.call s :=
  (D.opt_iff.mp h).2

/-! ## Operations -/

instance : Zero (Degree L) where
  zero := {
    reg := fun _ => True
    d := fun _ => 0
    reg_bot := trivial
    reg_top := trivial
    reg_inf := by simp
    reg_sup := by simp
    d_bot := rfl
    supermod := by simp
    bdd := ⟨0,by simp⟩
    d_eq_zero := by simp
  }

@[simp] lemma reg_zero (x : L) : (0 : Degree L).reg x := trivial
@[simp] lemma d_zero (x : L) : (0 : Degree L).d x = 0 := rfl

lemma closed_zero : (0 : Degree L).Closed := by
  simp only [Closed, hypograph, reg_zero, true_and, d_zero]
  exact isClosed_le continuous_snd continuous_const

/-- Addition of a real supermodular summand. Preserves regularity predicate. -/
def addRegular (f : L → ℝ) (hb : f ⊥ = 0)
    (hs : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y))
    (hc : ∃ C : ℝ, ∀ x, f x ≤ C) : Degree L :=
  of D.reg (fun x => D.d x + f x) D.reg_bot D.reg_top D.reg_inf D.reg_sup
    (by simp [hb]) (fun hx hy => by
      rw [add_add_add_comm, add_add_add_comm (D.d (_ ⊓ _))]
      exact add_le_add (D.supermod hx hy) (hs ..)) (by
      obtain ⟨C,hC⟩ := D.bdd
      obtain ⟨C',hC'⟩ := hc
      exact ⟨C+C', fun x hx => add_le_add (hC x hx) (hC' x)⟩)

@[simp] lemma reg_addRegular (f hb hs hc) :
    (D.addRegular f hb hs hc).reg = D.reg := rfl

lemma d_addRegular {f hb hs hc} (hx : D.reg x) :
    (D.addRegular f hb hs hc).d x = D.d x + f x :=
  d_of hx

lemma Closed.addRegular {D : Degree L} (h : D.Closed) {f} (hf : Continuous f)
    {hb hs hc} :
    (D.addRegular f hb hs hc).Closed := by
  let g (p : L × ℝ) := (p.1, p.2 - f p.1)
  have e : (D.addRegular f hb hs hc).hypograph = g ⁻¹' D.hypograph := by
    ext ⟨x,t⟩
    simp only [hypograph, mem_ofPred, reg_addRegular, g, mem_preimage, sub_le_iff_le_add]
    exact and_congr_right fun hx => by rw [d_addRegular _ hx]
  rw [Closed, e]
  exact h.isClosed.preimage (continuous_fst.prodMk (continuous_snd.sub (hf.comp continuous_fst)))

/-- Shift all slopes up by `t`. -/
def shift (t : ℝ) : Degree L :=
  D.addRegular (fun x => t * len x) (by simp) (fun x y => by
    simp only [← mul_add, len_val, le_refl]) ⟨|t| * total L, fun x =>
    mul_le_mul (le_abs_self _) (len_le_total x) (len_nonneg _) (abs_nonneg _)⟩

@[simp] lemma reg_shift (t : ℝ) : (D.shift t).reg = D.reg := rfl

lemma d_shift (hx : D.reg x) (t : ℝ) :
    (D.shift t).d x = D.d x + t * len x :=
  D.d_addRegular hx

lemma Closed.shift {D : Degree L} (h : D.Closed) (t : ℝ) :
    (D.shift t).Closed :=
  h.addRegular (continuous_const.mul continuous_len)

/-- Rescale degree by max(c,0), preserving regularity even at zero. -/
def scale (c : ℝ) : Degree L where
  reg := D.reg
  d x := max c 0 * D.d x
  reg_bot := D.reg_bot
  reg_top := D.reg_top
  reg_inf := D.reg_inf
  reg_sup := D.reg_sup
  d_bot := by simp
  supermod hx hy := by
    simp only [← mul_add]
    exact mul_le_mul_of_nonneg_left (D.supermod hx hy) (le_max_right ..)
  bdd := by
    obtain ⟨C,hC⟩ := D.bdd
    exact ⟨max c 0 * C, fun x hx =>
      mul_le_mul_of_nonneg_left (hC _ hx) (le_max_right ..)⟩
  d_eq_zero hx := by rw [D.d_eq_zero hx, mul_zero]

@[simp] lemma reg_scale (c : ℝ) : (D.scale c).reg = D.reg := rfl

lemma d_scale_eq (c : ℝ) (x : L) : (D.scale c).d x = max c 0 * D.d x := rfl

lemma d_scale {c : ℝ} (hc : 0 ≤ c) (x : L) : (D.scale c).d x = c * D.d x :=
  by rw [d_scale_eq, max_eq_left hc]

lemma Closed.scale {D : Degree L} (h : D.Closed) {c : ℝ} (hc : 0 < c) :
    (D.scale c).Closed := by
  rw [closed_iff_levels]
  intro t
  simpa only [reg_scale, d_scale _ hc.le, div_le_iff₀' hc] using h.level (t/c)

variable {L' : Type*} [RankLat L']

/-- Restrict to another lattice via lattice map and regular endpoints, not
necessarily bottom or top. Subtract the value at the bottom. -/
def restrict (f : L' → L) (rb : D.reg (f ⊥)) (rt : D.reg (f ⊤))
    (fi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (fs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) : Degree L' :=
  of (fun x => D.reg (f x)) (fun x => D.d (f x) - D.d (f ⊥)) rb rt
    (fun hx hy => by rw [fi]; exact D.reg_inf hx hy)
    (fun hx hy => by rw [fs]; exact D.reg_sup hx hy)
    (sub_self _) (fun hx hy => by
      rw [fi, fs, sub_add_sub_comm, sub_add_sub_comm (D.d (_ ⊓ _))]
      exact sub_le_sub (D.supermod hx hy) le_rfl) (by
      obtain ⟨C,hC⟩ := D.bdd
      exact ⟨C - D.d (f ⊥), fun _ hx => sub_le_sub (hC _ hx) le_rfl⟩)

@[simp] lemma reg_restrict (f : L' → L) (rb rt fi fs) :
    (D.restrict f rb rt fi fs).reg = fun x => D.reg (f x) := rfl

lemma d_restrict {f : L' → L} {rb rt fi fs} {x} (hx : D.reg (f x)) :
    (D.restrict f rb rt fi fs).d x = D.d (f x) - D.d (f ⊥) :=
  d_of hx

lemma Closed.restrict {D : Degree L} (h : D.Closed) {f : L' → L}
    {rb rt fi fs} (hf : Continuous f) :
    (D.restrict f rb rt fi fs).Closed := by
  rw [closed_iff_levels]
  intro t
  suffices {x | (D.restrict f rb rt fi fs).reg x ∧ t ≤ (D.restrict f rb rt fi fs).d x} =
    f ⁻¹' {x | D.reg x ∧ t + D.d (f ⊥) ≤ D.d x} by
      rw [this]
      exact (h.level _).preimage hf
  ext x
  simp only [reg_restrict, mem_ofPred, mem_preimage]
  exact and_congr_right fun hx => by rw [d_restrict _ hx, le_sub_iff_add_le]

variable [Fact (a ≤ b)]

/-- The degree induced on an interval with regular endpoints. -/
def interval (ha : D.reg a) (hb : D.reg b) : Degree (Icc a b) :=
  D.restrict Subtype.val ha hb (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma reg_interval (ha hb) :
    (D.interval (a := a) (b := b) ha hb).reg = fun x => D.reg x.val := rfl

lemma d_interval {ha hb} {x : Icc a b} (hx : D.reg x.val) :
    (D.interval ha hb).d x = D.d x.val - D.d a :=
  D.d_restrict hx

lemma Closed.interval {D : Degree L} (h : D.Closed) (ha : D.reg a) (hb : D.reg b) :
    (D.interval ha hb).Closed :=
  h.restrict continuous_subtype_val

end Degree
end OAI.NumberTheory.BSD
