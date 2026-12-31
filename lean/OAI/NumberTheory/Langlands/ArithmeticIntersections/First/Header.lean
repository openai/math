module

public import OAI.NumberTheory.Langlands.Mor.MonicOn

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Typebar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.SlotWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WordLength

/-!
# Special slot markings in the disk

On a pure tape of large enough precision we can just read the slot tag.
Push down to any width by dualizing the digit map: the resulting
subobject (`entry`) doesn't depend on the choice.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

open OrdFrame Digit Filter
open scoped Ac

variable {o : OrdFrame} {p : Nat.Primes} {F : GField}

/-- Data for a slot, including the optional vertical factor. -/
structure Header (p : Nat.Primes) (F : GField) where
  ι : F →+* Cp p
  f : Profile F.G
  v : ℕ → ℕ := 0
  t : ℝ := 0

namespace Header
variable (r : Header p F)

structure Good (o : OrdFrame) : Prop where
  step : r.f.Step
  nonneg : 0 ≤ r.t
  trend : o.Trend p (fun i => r.v i) r.t

abbrev I := slotIdeal r.ι r.f r.v

abbrev Exact (W : Width o) (H : ℝ) : Prop := W.Pure p ∧ Precise W (r.I H)

def size (m : Axes o) : ℝ := m.r F * (r.f.mass + r.t)

abbrev ink (m : Axes o) (W : Width o) (H : ℝ) := readInk m W (r.I H)

variable {r}
lemma Exact.shorter {U : Width o} {h H} (e : r.Exact U H) (hk : h ≤ H) :
    r.Exact U h := by
  refine ⟨e.1, ?_⟩
  filter_upwards [e.2,slotIdeal_mono (o:=o) r.ι r.f r.v hk] with i hi h u hu
  exact h u (hi u hu)

lemma Exact.more {U V : Width o} {H} (e : r.Exact U H) (hv : V.Pure p)
    (hd : Divides U V) : r.Exact V H := by
  refine ⟨hv, ?_⟩
  filter_upwards [e.2] with i hi u hu
  exact Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (hd i)) (hi u hu)

lemma Good.larger [BoxBranchAPI] (h : r.Good o) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ U in larger o p, r.Exact U H := by
  obtain ⟨_,C,_⟩ := (eventually_active p r.f).exists
  filter_upwards [larger_pure, larger_tendsto.eventually
    (eventually_gt_atTop (H / Real.exp C.x + C.charge + r.t))] with U hu hw
  refine ⟨hu,C.preciseV _ h.trend hu hH ?_⟩
  rw [← div_lt_iff₀ (Real.exp_pos _)]
  linarith

end Header

lemma common {U V : Width o} (hu : U.Pure p) (hv : V.Pure p) (t : ℝ) :
    ∃ Z : Width o, Z.Pure p ∧ t ≤ Z.w ∧ Divides U Z ∧ Divides V Z := by
  obtain ⟨X,hx,ht⟩ := (larger_pure (o:=o) (p:=p) |>.and
    (larger_tendsto.eventually (eventually_ge_atTop t))).exists
  refine ⟨(U.mul V).mul X, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a,h⟩ := hu i
    obtain ⟨b,k⟩ := hv i
    obtain ⟨c,l⟩ := hx i
    exact ⟨a+b+c, by simp [Width.mul,pow_add,h,k,l]⟩
  · exact ht.trans (le_add_of_nonneg_left (Width.nonneg _))
  · exact fun _ => dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · exact fun _ => dvd_mul_of_dvd_left (dvd_mul_left ..) _

/-- Horizontal header. -/
def bar (ι : F →+* Cp p) (f : Profile F.G) : Header p F := ⟨ι,f,0,0⟩

lemma bar_good {ι : F →+* Cp p} {f : Profile F.G} (hf : f.Step) :
    (bar ι f).Good o :=
  ⟨hf,le_rfl,by simpa [bar] using o.trend_const p 0⟩

lemma bar_size (ι : F →+* Cp p) (f : Profile F.G) (m : Axes o) :
    (bar ι f).size m = m.r F * f.mass := by simp [Header.size,bar]

namespace Disk
variable [Fire] (L : Disk o p) (r : Header p F)
  (m : o.Axes)

abbrev Sheet (F : GField) (m : o.Axes) (W : o.Width) (a b : ℝ) :=
  Sb (L.seg a b (tape F m W))

/-- Raw read. -/
abbrev raw (W : Width o) (a b : ℝ) : L.Sheet F m W a b :=
  L.load (vecRep F m W) (r.ink m W (b-a)) a b

/-- Entry: project from any exact precision. -/
def entry (W : Width o) (a b : ℝ) : L.Sheet F m W a b :=
  Classical.epsilon fun y =>
    ∀ U, r.Exact U (b-a) →
      ((L.seg a b).map (rad F m U W 0)).push (L.raw r m U a b) = y

/-- All needed assumptions to work with an entry family. -/
structure Works : Prop where
  ready : L.Valid
  good : r.Good o

/-- Fit in the given window. -/
def Fits (W : Width o) (a b : ℝ) : Prop :=
  rk (L.entry r m W a b) = (b-a) * r.size m

namespace Works
variable {L r} (e : L.Works r)
    {U V W : Width o} {a b : ℝ}
include e

lemma tag_raw (hu : U.Pure p) (hab : a ≤ b) :
    L.Tag (vecRep F m U) (L.raw r m U a b) (r.ink m U (b-a)) :=
  L.tag_load _ e.ready (hu.vec F m) hab
    (slotV_window _ _ _ _ hu e.good.step (sub_nonneg.mpr hab))

variable [BoxBranchAPI]

lemma rk_raw (hu : r.Exact U (b-a)) (hab : a ≤ b) :
    rk (L.raw r m U a b) = (b-a) * r.size m := by
  refine (e.tag_raw m hu.1 hab).rank.trans ?_
  refine (slotV_gap_std _ _ hu.1 e.good.step (sub_nonneg.mpr hab) (s:=r.t) ?_ hu.2).trans ?_
  · refine (e.good.trend.div_const (logP p)).congr ?_
    intro i
    dsimp only
    rw [div_right_comm,mul_div_cancel_right₀ _ (logP_pos p).ne']
  · rw [Header.size,Axes.r]; ring

lemma raw_push (hu : r.Exact U (b-a)) (hv : r.Exact V (b-a))
    (hd : Divides U V) (hab : a ≤ b) :
    ((L.seg a b).map (rad F m U V 0)).push (L.raw r m U a b) = L.raw r m V a b := by
  rw [rad_zero]
  refine eq_of_le_of_rk_ge
    ((key p F m).sends hd (e.tag_raw m hv.1 hab) (e.tag_raw m hu.1 hab)
      (.of_forall fun _ _ _ _ h => h)) ?_
  rw [e.rk_raw m hv hab, ← e.rk_raw m hu hab]
  have hz := (key p F m).ker_le hd hv.1 hab (e.tag_raw m hu.1 hab)
    (L.tag_empty e.ready hu.1) (.of_forall fun _ _ _ z _ => ⟨z,fun k => by
      simp only [key, LinearMap.id_coe,id_eq,sub_self]; exact Ideal.zero_mem _⟩)
  exact (Mor.MonicOn.rk_push (disjoint_iff.mpr (le_bot_iff.mp hz))).ge

private lemma transfer (hu : r.Exact U (b-a)) (hv : r.Exact V (b-a)) (hd : Divides U V)
    (le : W.w ≤ V.w) (hab : a ≤ b) :
    ((L.seg a b).map (rad F m U W 0)).push (L.raw r m U a b) =
      ((L.seg a b).map (rad F m V W 0)).push (L.raw r m V a b) := by
  rw [← e.raw_push m hu hv hd hab, ← Mor.seq_push, ← AF.map_seq,
    rad_comp _ _ _ _ _ le_rfl le_rfl (by simpa using le), add_zero]

lemma entry_eq (W : Width o) (hu : r.Exact U (b-a)) (hab : a ≤ b) :
    ((L.seg a b).map (rad F m U W 0)).push (L.raw r m U a b) = L.entry r m W a b := by
  let j := fun V => ((L.seg a b).map (rad F m V W 0)).push (L.raw r m V a b)
  suffices s : ∃ y, ∀ V, r.Exact V (b-a) → j V = y from Classical.epsilon_spec s U hu
  refine ⟨j U, fun V hv => ?_⟩
  obtain ⟨Z,hz,hw,h₁,h₂⟩ := common hu.1 hv.1 W.w
  exact (e.transfer m hv (hv.more hz h₂) h₂ hw hab).trans
    (e.transfer m hu (hu.more hz h₁) h₁ hw hab).symm

lemma exact (hu : r.Exact U (b-a)) (hab : a ≤ b) :
    L.entry r m U a b = L.raw r m U a b := by
  rw [← e.entry_eq m U hu hab, rad_id, AF.map_aid, Mor.aid_push]

lemma tag (hu : r.Exact U (b-a)) (hab : a ≤ b) :
    L.Tag (vecRep F m U) (L.entry r m U a b) (r.ink m U (b-a)) :=
  e.exact m hu hab ▸ e.tag_raw m hu.1 hab

lemma send (W : Width o) (hu : r.Exact U (b-a)) (hab : a ≤ b) :
    ((L.seg a b).map (rad F m U W 0)).push (L.entry r m U a b) = L.entry r m W a b := by
  rw [e.exact m hu hab]
  exact e.entry_eq m W hu hab

lemma fit (hu : r.Exact U (b-a)) (hab : a ≤ b) : L.Fits r m U a b := by
  rw [Fits, e.exact m hu hab, e.rk_raw m hu hab]

lemma size_le (W : Width o) (hab : a ≤ b) :
    rk (L.entry r m W a b) ≤ (b-a)*r.size m := by
  obtain ⟨U,hu⟩ := (e.good.larger (sub_nonneg.mpr hab)).exists
  rw [← e.entry_eq m W hu hab, ← e.rk_raw m hu hab]
  exact (len _).sb_push_le ..

lemma monic (hu : r.Exact U (b-a)) (hab : a ≤ b) (hw : L.Fits r m W a b) :
    ((L.seg a b).map (rad F m U W 0)).MonicOn (L.entry r m U a b) := by
  rw [Mor.monicOn_iff_rk,e.send m W hu hab]
  exact hw.trans (e.fit m hu hab).symm

end Works
end Disk
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
