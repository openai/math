module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import OAI.NumberTheory.BirchSwinnertonDyer.Upper


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject SharedCat

universe v u

variable {F : Level}

section
variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
  {X Y : C} {A B C' : Subobject X}

lemma le_sup_of_edefect_le (h : B ≤ A)
    (hle : edefect A C' ≤ edefect B C')
    (fin : edefect B C' ≠ ⊤) :
    A ≤ B ⊔ C' := by
  rw [sup_comm, ← edefect_eq_zero]
  apply nonpos_iff_eq_zero.mp
  rw [← ENNReal.add_le_add_iff_left fin,add_zero,← edefect_sup,sup_eq_left.mpr h]
  exact hle

lemma inf_le_of_edefect_le (h : B ≤ C')
    (hle : edefect A B ≤ edefect A C')
    (fin : edefect A C' ≠ ⊤) :
    A ⊓ C' ≤ B := by
  rw [← edefect_eq_zero]
  apply nonpos_iff_eq_zero.mp
  rw [← ENNReal.add_le_add_iff_left fin,add_zero,← edefect_inf,inf_eq_right.mpr h]
  exact hle

lemma edefect_congr_right (h : A ⊓ B ≤ C') (g : A ⊓ C' ≤ B) :
    edefect A B = edefect A C' := by
  rw [← edefect_inf_of_le B le_rfl,← edefect_inf_of_le C' le_rfl,
    le_antisymm (le_inf inf_le_left h) (le_inf inf_le_left g)]

end


namespace Spot

open Pole

lemma H_off (S : Spot F) {l} (hl : l ∈ S.cell.set) : Pole.H l = 0 := by
  simpa using S.touch_H 1 l hl

lemma Touch.clamped {S : Spot F} {p : Pole} {x} (hp : S.Touch p x) :
    S.Touch (clamp p) x⁺ := by
  intro l hl
  rw [clamp_off _ (S.H_off hl),hp l hl,posPart_def]
  grind

lemma exists_low (S : Spot F) {x} (hx : 0 ≤ x) (y : ℝ) :
    ∃ p, Low p ∧ S.Touch p x ∧ p.width = y := by
  obtain ⟨p,hp,_⟩ := S.exists_touch x y
  exact ⟨_,(low_clamp p).add (.arch (y-(clamp p).width)),posPart_eq_self.mpr hx ▸
    hp.clamped.add_H _, by simp⟩

end Spot

namespace Chassis

variable {K : Type} [Fintype K]
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X : C}
  (G : Chassis K X)

lemma W_esize {p : Pole} (low : Low p) (a) :
    esize (G.W p a) = ENNReal.ofReal (G.density * area a * p.width⁺) := by
  rw [← G.W_rsize low, rsize, ENNReal.ofReal_toReal (G.W_fin p a)]

variable [SubobjectComplete C]
  {p q : Pole} {a b : K → ℚ} {S : Spot F} {x y z : ℝ}

/-- Depth subobject. -/
def D (S : Spot F) (a) (z) :=
  ⨆ p : {p // S.Touch p z}, G.W p a

lemma W_le_D (h : S.Touch p z) : G.W p a ≤ G.D S a z :=
  le_iSup (fun p : {p // S.Touch p z} ↦ G.W p a) ⟨p,h⟩

lemma D_le {R} (h : ∀ p, S.Touch p z → G.W p a ≤ R) : G.D S a z ≤ R :=
  iSup_le fun p ↦ h p p.2

lemma D_mono (ha : a ≤ b) (h : x ≤ y) : G.D S a y ≤ G.D S b x := by
  refine G.D_le fun p hp ↦ (G.W_mono ?_ ha).trans (G.W_le_D (hp.cut x))
  rw [le_sub_iff_add_le]
  exact add_le_of_nonpos_right (smul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) S.cell.pole_nonneg)

lemma D_anti (h : x ≤ y) : G.D S a y ≤ G.D S a x :=
  G.D_mono le_rfl h

lemma act_D_le {f : G.Op} {R} (h : ∀ p, S.Touch p z → f.act (G.W p a) ≤ R) :
    f.act (G.D S a z) ≤ R := by
  rw [D,Op.act_iSup]
  exact iSup_le fun p ↦ h p p.2


lemma D_empty (ha : ¬Wide a) : G.D S a z = ⊥ :=
  le_bot_iff.mp (G.D_le fun _ _ ↦ (G.W_empty ha _).le)

lemma D_bot₀ : G.D S a z ≤ G.D S a 0 :=
  G.D_le fun p hp ↦ (G.W_clamp p a).ge.trans
    ((G.W_le_D hp.clamped).trans (G.D_anti (posPart_nonneg z)))

@[simp] lemma D_clamp (S : Spot F) (a x) : G.D S a x⁺ = G.D S a x := by
  rcases le_total x 0 with h|h
  · rw [posPart_eq_zero.mpr h]
    exact le_antisymm (G.D_anti h) G.D_bot₀
  · rw [posPart_eq_self.mpr h]

lemma D_le_low {R} (hx : 0 ≤ x) (h : ∀ p, Low p → S.Touch p x → G.W p a ≤ R) :
    G.D S a x ≤ R :=
  G.D_le fun p hp ↦ (G.W_clamp p a).ge.trans
    (h _ (low_clamp p) (posPart_eq_self.mpr hx ▸ hp.clamped))

section
variable [SubobjectUpper C]

lemma W_inf_D (hp : S.Touch p x) (h : x ≤ y) :
    G.W p a ⊓ G.D S a y = G.W (p - (y-x) • S.cell.pole) a := by
  apply le_antisymm
  · rw [D, inf_iSup_of_directed]
    · refine iSup_le fun q ↦ ?_
      rw [G.W_inf]
      exact G.W_mono (hp.inf_le_cut q.2) le_rfl
    · exact fun q r ↦ ⟨⟨_,q.2.sup r.2⟩,G.W_mono le_sup_left le_rfl,G.W_mono le_sup_right le_rfl⟩
  · exact le_inf
      (G.W_mono (sub_le_self _ (smul_nonneg (sub_nonneg.mpr h) S.cell.pole_nonneg)) le_rfl)
      (G.W_le_D (hp.cut y))

lemma W_inf_D_bot (hp : S.Touch p x) (h : x ≤ y) (hw : p.width ≤ S.mass * (y-x)) :
    G.W p a ⊓ G.D S a y = ⊥ := by
  rw [G.W_inf_D hp h]
  apply G.W_bot
  simpa [mul_comm (y-x)] using hw

lemma edefect_W_D (low : Low p) (hp : S.Touch p x) (h : x ≤ y) (hw : S.mass * (y-x) ≤ p.width) :
    edefect (G.W p a) (G.D S a y) =
      ENNReal.ofReal (G.density * area a * S.mass * (y-x)) := by
  let q := p - (y-x) • S.cell.pole
  have hq : q.width = p.width - S.mass * (y-x) := by simp [q,mul_comm (y-x)]
  have ht : 0 ≤ y-x := sub_nonneg.mpr h
  have pw := (mul_nonneg S.mass_pos.le ht).trans hw
  have hw' := sub_nonneg.mpr hw
  apply (ENNReal.add_right_inj (G.W_fin q a)).mp
  have e := esize_inf_add_edefect (G.W p a) (G.D S a y)
  rw [G.W_inf_D hp h] at e
  refine e.trans ?_
  have d := G.density_nonneg
  have a0 := area_nonneg a
  have m := S.mass_pos
  have low' : Low q := low.mono (sub_le_self _ (smul_nonneg ht S.cell.pole_nonneg))
  rw [G.W_esize low,G.W_esize low',posPart_def,posPart_def,hq,max_eq_left pw,max_eq_left hw',
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

lemma W_sup_D (hx : 0 ≤ x) (low : Low p) (hp : S.Touch p x) (h : x ≤ y) (hw : S.mass * (y-x) ≤ p.width) :
    G.W p a ⊔ G.D S a y = G.D S a x := by
  refine le_antisymm (sup_le (G.W_le_D hp) (G.D_anti h)) (G.D_le_low hx fun q lowq hq ↦ ?_)
  have hw' : S.mass * (y-x) ≤ (p ⊔ q).width :=
    hw.trans (Pole.width_le_width le_sup_left)
  have lows : Low (p ⊔ q) := fun l hl ↦ max_le (low l hl) (lowq l hl)
  exact (G.W_mono le_sup_right le_rfl).trans (le_sup_of_edefect_le
    (G.W_mono le_sup_left le_rfl)
    (by rw [G.edefect_W_D lows (hp.sup hq) h hw',G.edefect_W_D low hp h hw])
    (by rw [G.edefect_W_D low hp h hw]; exact ENNReal.ofReal_ne_top))

lemma edefect_D_of (hx : 0 ≤ x) (h : x ≤ y) :
    edefect (G.D S a x) (G.D S a y) =
      ENNReal.ofReal (G.density * area a * S.mass * (y-x)) := by
  obtain ⟨p,low,hp,e⟩ := S.exists_low hx (S.mass * (y-x))
  rw [← G.W_sup_D hx low hp h e.ge,edefect_sup_of_le _ le_rfl,G.edefect_W_D low hp h e.ge]

lemma edefect_D (S : Spot F) (a x y) :
    edefect (G.D S a x) (G.D S a y) =
      ENNReal.ofReal (G.density * area a * S.mass * (y⁺-x⁺)⁺) := by
  rcases le_total x y with h|h
  · simpa [posPart_eq_self.mpr (sub_nonneg.mpr (posPart_mono h))] using
      G.edefect_D_of (a := a) (S := S) (posPart_nonneg x) (posPart_mono h)
  · simp [edefect_of_le (G.D_anti h),posPart_eq_zero.mpr (sub_nonpos.mpr (posPart_mono h))]

lemma D_fin (S : Spot F) (a x y) : edefect (G.D S a x) (G.D S a y) ≠ ⊤ := by
  rw [G.edefect_D]; exact ENNReal.ofReal_ne_top

open Filter Topology

lemma D_left {R : Subobject X} (h : ∀ t, t < x → R ≤ G.D S a t) : R ≤ G.D S a x := by
  rw [← edefect_eq_zero, ← nonpos_iff_eq_zero]
  have c : Continuous fun t ↦ edefect (G.D S a t) (G.D S a x) := by
    simp only [G.edefect_D,posPart]
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  rw [← edefect_of_le (le_refl (G.D S a x))]
  exact ge_of_tendsto (c.continuousWithinAt (s := Set.Iio x))
    (Eventually.mono self_mem_nhdsWithin fun _ ht ↦ edefect_mono_left (h _ ht) _)

end

/-- Depth gain at a spot. -/
def Shift (S : Spot F) (f : G.Op) (b : K → ℚ) (z : ℝ) :=
  ∀ a x, f.act (G.D S a x) ≤ G.D S (a+b) (x+z)

variable {G} {f g : G.Op}

lemma Shift.mono (hf : G.Shift S f b z) (hy : y ≤ z) : G.Shift S f b y :=
  fun _ _ ↦ (hf _ _).trans (G.D_anti (by gcongr))

lemma Shift.mul (hf : G.Shift S f a x) (hg : G.Shift S g b y) :
    G.Shift S (f*g) (a+b) (x+y) := by
  intro _ _
  rw [mul_comm,Op.mul_act,← add_assoc,← add_assoc]
  exact (g.mono (hf _ _)).trans (hg _ _)

lemma Cost.shift (hf : G.Cost f b p) (hp : S.Touch p z) : G.Shift S f b z :=
  fun _ _ ↦ G.act_D_le fun q hq ↦ (hf q _).trans (G.W_le_D (hq.add hp))

lemma Cost.keep (hf : G.Cost f 0 0) (S : Spot F) : G.Shift S f 0 0 :=
  hf.shift (by simpa using S.touch_H 0)

lemma Shift.le (hf : G.Shift S f b 0) (a x) : f.act (G.D S a x) ≤ G.D S (a+b) x := by
  simpa using hf a x

lemma Shift.cut (hf : G.Shift S f b 0) (a x) :
    f.act (G.D S (a-b) x) ≤ G.D S a x := by simpa using hf (a-b) x

lemma Shift.keeps (hf : G.Shift S f 0 0) (a x) :
    f.act (G.D S a x) ≤ G.D S a x := by simpa using hf a x

lemma Near.act_D (h : G.Near f g) (S : Spot F) (a x) :
    f.act (G.D S a x) = g.act (G.D S a x) :=
  h.act (fun _ hu ↦ (hu.keep S).keeps ..)

variable (G)

/-- Exact depth shift, including reflection on depth-zero sources. -/
structure Exact (S : Spot F) (f : G.Op) (z : ℝ) : Prop where
  nonneg : 0 ≤ z
  shift : G.Shift S f 0 z
  pull (a : _) (x : _) : G.D S a 0 ⊓ pull f.arr (G.D S a (x+z)) ≤ G.D S a x

variable [SubobjectUpper C]

lemma exact_of (hz : 0 ≤ z) (hs : G.Shift S f 0 z)
    (rank : ∀ a x, 0 ≤ x → G.D S a z ≤ f.act (G.D S a 0) ⊔ G.D S a (x+z)) :
    G.Exact S f z := by
  refine ⟨hz, hs, fun a x ↦ ?_⟩
  rcases le_total x 0 with h|h
  · exact inf_le_of_left_le (G.D_anti h)
  have le : G.D S a x ≤ pull f.arr (G.D S a (x+z)) :=
    push_le_iff_le_pull.mp (by simpa [Op.act] using hs a x)
  refine inf_le_of_edefect_le le ?_
    (ne_top_of_le_ne_top (G.D_fin S a _ _) (edefect_antitone_right _ le))
  rw [← edefect_push]
  nth_rw 2 [← edefect_sup_of_le _ le_rfl]
  refine le_trans ?_ (edefect_mono_left (rank a x h) _)
  rw [G.edefect_D_of le_rfl h,G.edefect_D_of hz (le_add_of_nonneg_left h)]
  simp

variable {G}

/-- Cancel a scalar of local cost zero modulo any fixed deep subobject. -/
lemma Exact.cancel (hf : G.Exact S f 0) {R Q : Subobject X}
    (r : R ≤ G.D S a 0) (q : Q ≤ G.D S a 0) (deep : G.D S a x ≤ Q)
    (stable : f.act Q ≤ Q) (h : f.act R ≤ Q) : R ≤ Q := by
  rw [← sup_eq_right]
  refine le_antisymm ?_ le_sup_right
  nth_rw 2 [← sup_eq_left.mpr deep]
  refine le_sup_of_edefect_le le_sup_right ?_
    (ne_top_of_le_ne_top (G.D_fin S a _ _) (edefect_mono_left q _))
  refine le_trans ?_ (edefect_mono_left (show f.act (R ⊔ Q) ≤ Q by rw [Op.act_sup]; exact sup_le h stable) _)
  rw [Op.act,edefect_push]
  nth_rw 2 [← edefect_inf_of_le _ le_rfl]
  apply edefect_antitone_right
  exact (inf_le_inf_right _ (sup_le r q)).trans (by simpa using hf.pull a x)

end Chassis

namespace Engine
open Chassis

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  (G : Engine pens X)

variable [SubobjectComplete C] {a : K → ℚ}

lemma shift_T (S : Spot F) {s : Sec pens} (hs : Valid a s) {r} (hr : 0 ≤ r) :
    G.Shift S (G.T s r) (r • a) 0 :=
  let ⟨_,h⟩ := G.cost_uniform hs
  (h r hr).shift (S.touch_H _)

open Pole

variable [SubobjectUpper C] {r : ℚ} {c : Qbar}

lemma exact_cash (S : Spot F) (hc : IntAt F c) (ne : c ≠ 0) (hr : 0 ≤ r) :
    G.Exact S (G.cash c r) (r*S.depth c) := by
  have hn : 0 ≤ S.depth c :=
    neg_nonneg.mpr (Real.log_nonpos (S.abs.nonneg c) (S.integral hc.2))
  have h : 0 ≤ (r:ℝ)*S.depth c := by positivity
  have tg := (S.touch_growth hc.1).smul (r:ℝ)
  refine G.exact_of h ((G.cost_cash hc.2 ne hr).shift tg) fun a x hx ↦ ?_
  obtain ⟨p,lp,hp,w⟩ := S.exists_low le_rfl (S.mass*x)
  have low := lp.add (low_growth hc.2 (show 0 ≤ (r:ℝ) by positivity))
  have touch := hp.add tg; rw [zero_add] at touch
  rw [← G.W_sup_D h low touch (le_add_of_nonneg_left hx) (by simp [w])]
  apply sup_le_sup_right
  rw [← G.scalar hc.2 ne hr lp]
  exact Op.mono _ (G.W_le_D hp)

lemma exact_unit {S : Spot F} (hc : IntAt F c) (hu : S.abs c = 1) (hr : 0 ≤ r) :
    G.Exact S (G.cash c r) 0 := by
  simpa [Spot.depth,hu] using G.exact_cash S hc (by rintro rfl; simp at hu) hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine
