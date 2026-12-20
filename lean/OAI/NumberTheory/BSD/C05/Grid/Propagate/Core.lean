module

public import OAI.NumberTheory.BSD.C05.Grid.Propagate.Target
import OAI.NumberTheory.BSD.C05.Grid.Split.Amplify
import OAI.NumberTheory.BSD.C04.Herm.RankOne

noncomputable section

namespace OAI.NumberTheory.BSD.C05.Propagate

/-!
# Blades and thickness doubling

A blade is a point in one color with the other color free.
Two blades of opposite colors have a join (`mix`), a point.
Also bookkeeping for doubling thicknesses.
-/

section BladeGeo

open DFace

set_option maxSynthPendingDepth 2

variable {ι : Bool → Type} {b c : Bool} {x x' y y' p : DFace ι} {w : DWall ι}

/-! ## Blades -/

structure Blade (b : Bool) (x : DFace ι) : Prop where
  dim : (x b).dim = 0
  eq_bot : x (!b) = ⊥

def mix (b : Bool) (x y : DFace ι) : DFace ι := fun c => if c = b then x c else y c

theorem mix_b : mix b x y b = x b := ite_eq_left rfl

theorem mix_not : mix b x y (!b) = y (!b) := ite_eq_right (by cases b <;> decide)

theorem mix_self (b) (x : DFace ι) : mix b x x = x := by
  funext; simp [mix]

theorem either (b c : Bool) : c = b ∨ c = (!b) := by cases b <;> cases c <;> simp

theorem mix_swap (b : Bool) (x y : DFace ι) : mix b x y = mix (!b) y x := by
  cases b <;> apply dpair_ext <;> rfl

theorem Blade.left (hx : Blade b x) (y) : x ≤ mix b x y := by
  intro c
  rcases either b c with rfl | rfl
  · rw [mix_b]
  · rw [hx.eq_bot]; exact bot_le

theorem Blade.right (hy : Blade (!b) y) (x) : y ≤ mix b x y := by
  rw [mix_swap]
  exact hy.left _

theorem mix_mono (b) (hx : x ≤ x') (hy : y ≤ y') : mix b x y ≤ mix b x' y' := by
  intro c; unfold mix; split
  · exact hx c
  · exact hy c

theorem mix_le (b) (hx : x ≤ p) (hy : y ≤ p) : mix b x y ≤ p :=
  (mix_self b p) ▸ mix_mono b hx hy

theorem Blade.point (hx : Blade b x) (hy : Blade (!b) y) : (mix b x y).Point := by
  rw [point_iff]
  intro c
  rcases either b c with rfl | rfl
  · rw [mix_b, hx.dim]
  · rw [mix_not, hy.dim]

def crop (b : Bool) (p : DFace ι) : DFace ι := mix b p ⊥

theorem crop_b : crop b p b = p b := mix_b

theorem crop_not : crop b p (!b) = ⊥ := mix_not

theorem blade_crop_of_dim (h : (p b).dim = 0) : Blade b (crop b p) :=
  ⟨by rwa [crop_b], crop_not⟩

theorem blade_crop (b) (hp : p.Point) : Blade b (crop b p) :=
  blade_crop_of_dim (point_iff.mp hp b)

theorem crop_le (b) (p : DFace ι) : crop b p ≤ p := mix_le b le_rfl bot_le

theorem crop_mono (b) (h : x ≤ x') : crop b x ≤ crop b x' := mix_mono b h le_rfl

theorem Blade.crop_eq (hx : Blade b x) : crop b x = x := by
  funext c
  rcases either b c with rfl | rfl
  · rw [crop_b]
  · rw [crop_not, hx.eq_bot]

theorem blade_of_tiny (hp : p.Tiny) : ∃ b x, Blade b x ∧ x ≤ p := by
  have : ∃ b, (p b).dim = 0 := by
    unfold Tiny dim at hp
    simp only [Bool.exists_bool]
    omega
  obtain ⟨b,hb⟩ := this
  exact ⟨b, _, blade_crop_of_dim hb, crop_le b p⟩

/-! ## Pairing opposite blades -/

/-- Mixed point as a point/curve index. -/
def Blade.pc (hx : Blade b x) (hy : Blade (!b) y) : PCFace ι :=
  ⟨mix b x y, (hx.point hy).tiny⟩

theorem Blade.left_pc (hx : Blade b x) (hy : Blade (!b) y) :
    x ≤ (hx.pc hy).1 := hx.left y

theorem Blade.right_pc (hx : Blade b x) (hy : Blade (!b) y) :
    y ≤ (hx.pc hy).1 := hy.right x

/-! ## Blade equivalence with single-color points -/

/-- Bundled blades. -/
abbrev Blades (ι : Bool → Type) (b : Bool) := {x : DFace ι // Blade b x}

def unit (b : Bool) (p : Face (ι b) ℝ) : DFace ι :=
  Function.update ⊥ b p

theorem unit_b (b : Bool) (p : Face (ι b) ℝ) : unit b p b = p :=
  Function.update_self ..

theorem unit_not (b : Bool) (p : Face (ι b) ℝ) : unit b p (!b) = ⊥ :=
  Function.update_of_ne (by cases b <;> decide : (!b) ≠ b) ..

/-- Given a point in one color, the corresponding blade. -/
def ofPt (b : Bool) (p : Amp.Pt (ι b)) : Blades ι b :=
  ⟨unit b p.val, ⟨by rw [unit_b, p.property], unit_not ..⟩⟩

theorem ofPt_b (p : Amp.Pt (ι b)) : (ofPt b p).val b = p.val :=
  unit_b ..

theorem ofPt_surjective (b : Bool) : Function.Surjective (ofPt (ι := ι) b) := by
  rintro ⟨x,hx⟩
  let p : Amp.Pt (ι b) := ⟨x b, hx.dim⟩
  refine ⟨p, Subtype.ext (show (ofPt b p).val = x from ?_)⟩
  funext c
  rcases either b c with rfl | rfl
  · exact ofPt_b p
  · exact (ofPt b p).property.eq_bot.trans hx.eq_bot.symm

/-! ## Doubling a wall in a point -/

structure Doubled (p p' : DFace ι) (w : DWall ι) (t : ℝ) : Prop where
  pos : 0 < t
  thick : p.thick w = t
  twice : p'.thick w = t + t
  erase : p'.erase w = p.erase w
  le : p' ≤ p

variable {p' : DFace ι} {t : ℝ}

theorem Doubled.mem (h : Doubled p p' w t) : w ∈ p.support :=
  mem_support.mpr (by rw [h.thick]; exact h.pos.ne')

theorem Doubled.twice_pos (h : Doubled p p' w t) : 0 < p'.thick w :=
  h.twice.symm ▸ add_pos h.pos h.pos

theorem Doubled.mem' (h : Doubled p p' w t) : w ∈ p'.support :=
  mem_support.mpr h.twice_pos.ne'

theorem Doubled.cuts (h : Doubled p p' w t) : (p.erase w).Cuts p w t :=
  Cuts.iff_erase.mpr ⟨h.mem,rfl,h.thick⟩

theorem Doubled.cuts' (h : Doubled p p' w t) : (p.erase w).Cuts p' w (t+t) :=
  Cuts.iff_erase.mpr ⟨h.mem',h.erase,h.twice⟩

theorem Blade.le (hx : Blade b x) (hx' : Blade b x') (h : x b ≤ x' b) : x ≤ x' := by
  intro c
  rcases either b c with rfl | rfl
  · exact h
  · rw [hx.eq_bot, hx'.eq_bot]

theorem mix_doubled {w : Wall (ι b)} (h : Amp.Doubled (x b) (x' b) w t) (y : DFace ι) :
    Doubled (mix b x y) (mix b x' y) ⟨b,w⟩ t where
  pos := h.pos
  thick := by rw [thick_mk, mix_b, h.thick]
  twice := by rw [thick_mk, mix_b, h.twice]
  erase := by
    funext c
    rcases either b c with rfl | rfl
    · rw [erase_mk, erase_mk, mix_b, mix_b, h.erase]
    · have hc : (!b) ≠ (DWall.mk b w).1 := by cases b <;> simp
      rw [erase_ne _ hc, erase_ne _ hc, mix_not, mix_not]
  le := by
    intro c
    rcases either b c with rfl | rfl
    · rw [mix_b, mix_b]
      exact h.le
    · rw [mix_not, mix_not]

/-! ## Scaling all thicknesses -/

def scale (x : DFace ι) (r : ℝ) : DFace ι :=
  x.rerate (fun w => r * x.thick w)

variable {r : ℝ}

theorem scale_support (x : DFace ι) (hr : 0 < r) (c) :
    (scale x r c).support = (x c).support := by
  rw [scale, rerate_apply]
  exact Face.support_rerate (fun w hw => mul_pos hr (Face.thick_pos hw))

theorem scale_dim (x : DFace ι) (hr : 0 < r) (c) : (scale x r c).dim = (x c).dim := by
  rw [Face.dim, scale_support x hr, ← Face.dim]

theorem scale_thick (x : DFace ι) (hr : 0 < r) (w) :
    (scale x r).thick w = r * x.thick w := by
  by_cases hw : w ∈ x.support
  · rw [scale, rerate_of_mem _ hw, max_eq_right]
    exact mul_nonneg hr.le (x.nonneg _)
  · rw [scale, rerate_of_notMem _ hw, thick_zero hw, mul_zero]

theorem scale_cost (x : DFace ι) (hr : 0 < r) : (scale x r).cost = r • x.cost := by
  funext c
  rw [Pi.smul_apply, cost_apply, cost_apply, Face.cost, Face.cost, scale_support x hr,
      Finset.smul_sum]
  exact Finset.sum_congr rfl (fun w _ => by rw [smul_smul, show (scale x r c).thick w =
    r * (x c).thick w from scale_thick x hr ⟨c,w⟩])

theorem scale_point (hp : p.Point) (hr : 0 < r) : (scale p r).Point :=
  point_iff.mpr fun c => (scale_dim p hr c).trans (point_iff.mp hp c)

end BladeGeo

section Foundation

open DFace
open ShaFiniteness ShaFiniteness.Stage

set_option maxSynthPendingDepth 2

public structure SectionAPI (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)]
    (C : Stage) (d : GDiag M ι C) : Prop where
  sections : d.HasSections
  injective {f : DFace ι} {p : PCFace ι} {W : DWidth ι} (hp : p.val.Point) (hfp : f ≤ p.val)
    (h : ∀ b, f b = p.val b ∨ (f b = ⊥ ∧ W b ≤ p.val.cost b)) :
    Function.Injective (d.seval p hfp W)
  mono {U V : DWidth ι} (h : U.PD) (le : U ≤ V) :
    d.rvol ⊥ U ≤ d.rvol ⊥ V

public class Foundation : Prop where
  sections {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)] {C : Stage} [C.Full]
    {d : GDiag M ι C} {k : C.Scalars Kalg} {m : ℝ} (h : d.Grid k m) :
    SectionAPI M ι C d
  cap_bot {ι : Type} [Finite ι] (U : Herm ι ℝ) :
    (⊥ : Face ι ℝ).cap U = U.delta
  cap_point {ι : Type} [Finite ι] {x : Face ι ℝ} (h : x.dim = 0) (U : Herm ι ℝ) :
    x.cap U = x.cost.delta
  pd_point {ι : Type} [Finite ι] {x : Face ι ℝ} (h : x.dim = 0) :
    x.cost.PD
  cap_cut {ι : Bool → Type} [∀ b, Finite (ι b)] {x p : DFace ι} {w : DWall ι} {t : ℝ}
    (hp : p.Point) (hc : x.Cuts p w t) {U V : DWidth ι} (hU : U.PD)
    (he : U + t • w.cost = V) :
    x.cap V = x.cap U + p.cap V
  orderUnit {ι : Type} [Finite ι] {U : Herm ι ℝ} (h : U.PD) (A : Herm ι ℝ) :
    ∃ s : ℝ, 0 < s ∧ A ≤ s • U

/-! ## Critical and large blade completions -/

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {C : Stage} [C.Full]
variable {d : GDiag M ι C} {k : C.Scalars Kalg} {m : ℝ} {P : DPairing ι}
variable {b : Bool} {x x' y y' p : DFace ι} {U V W : DWidth ι}
variable [Foundation]

theorem point_pd (hp : p.Point) : p.cost.PD :=
  fun c => Foundation.pd_point (point_iff.mp hp c)

theorem cap_same
    (h : ∀ c, x c = y c ∨ (x c = ⊥ ∧ (y c).dim = 0 ∧ W c = y.cost c)) :
    x.cap W = y.cap W := by
  have (c : Bool) : (x c).cap (W c) = (y c).cap (W c) := by
    rcases h c with he|⟨hx,hy,hw⟩
    · rw [he]
    · rw [hx, Foundation.cap_bot, Foundation.cap_point hy, hw]
      rfl
  rw [cap, cap, this, this]

theorem Blade.cap_mix_left (hx : Blade b x) (hy : Blade (!b) y)
    (h : W (!b) = y.cost (!b)) :
    x.cap W = (mix b x y).cap W := by
  apply cap_same
  intro c
  rcases either b c with rfl|rfl
  · exact Or.inl mix_b.symm
  · right
    rw [cost_apply, mix_not]
    exact ⟨hx.eq_bot, hy.dim, h⟩

theorem Blade.cap_bot (hx : Blade b x) (h : W b = x.cost b) :
    x.cap W = (⊥ : DFace ι).cap W := by
  symm
  apply cap_same
  intro c
  rcases either b c with rfl|rfl
  · exact Or.inr ⟨rfl, hx.dim, h⟩
  · exact Or.inl hx.eq_bot.symm

theorem grid_inj (hg : d.Grid k m) (hx : Blade b x)
    {p : PCFace ι} (hp : p.val.Point) (hle : x ≤ p.val) (he : x b = p.val b)
    (h : W (!b) ≤ p.val.cost (!b)) :
    Function.Injective (d.seval p hle W) := by
  refine (Foundation.sections hg).injective hp hle fun c => ?_
  rcases either b c with rfl|rfl
  · exact Or.inl he
  · exact Or.inr ⟨hx.eq_bot,h⟩

omit [Foundation] in
open HeckeWeil.AR ShaFiniteness.Stage.Obj in
theorem bij {X Y : C.Obj} {f : X ⟶ₒ Y}
    (hi : Function.Injective f) (h : X.vol = Y.vol) : Function.Bijective f := by
  refine ⟨hi, Hom.range_eq_top.mp (eq_of_len_eq le_top ?_)⟩
  rw [← Hom.map_top, Hom.len_map_of_injective hi]; exact h

omit [Foundation] [C.Full] in
theorem blade_full (hd : d.Good k m P) (hx : Blade b x) : d.FullAt m x :=
  hd.ortho x (ortho_of_dim_zero P b hx.dim)

/-- Evaluation at a critical completion of a blade is an isomorphism. -/
theorem crit_bij (hd : d.Good k m P) (hx : Blade b x) (hy : Blade (!b) y)
    (h : W (!b) = y.cost (!b)) :
    Function.Bijective (d.seval (hx.pc hy) (hx.left y) W) := by
  refine bij (grid_inj hd.toGrid hx (hx.point hy) (hx.left y) mix_b.symm ?_) ?_
  · change _ ≤ (mix b x y).cost _
    rw [cost_apply, mix_not]
    exact h.le
  · change d.vol _ _ = _
    rw [blade_full hd hx, hd.vol, hx.cap_mix_left hy h]
    rfl

theorem mix_right_inj (hd : d.Grid k m) (hx : Blade b x) (hy : Blade (!b) y)
    (h : W b ≤ x.cost b) :
    Function.Injective (d.seval (hx.pc hy) (hy.right x) W) := by
  apply grid_inj hd hy (hx.point hy) (hy.right x) mix_not.symm
  change _ ≤ (mix b x y).cost _
  cases b <;> exact h

theorem mix_bot_inj (hd : d.Grid k m) (hx : Blade b x) (hy : Blade (!b) y)
    (h : W b ≤ x.cost b) (h' : W (!b) ≤ y.cost (!b)) :
    Function.Injective (d.seval (hx.pc hy) bot_le W) := by
  refine (Foundation.sections hd).injective (hx.point hy) bot_le fun c => Or.inr ⟨rfl, ?_⟩
  change _ ≤ (mix b x y).cost c
  rcases either b c with rfl|rfl
  · rw [cost_apply, mix_b]; exact h
  · rw [cost_apply, mix_not]; exact h'

/-! ## Vary one width -/

def set (U : DWidth ι) (b : Bool) (A : Herm (ι b) ℝ) : DWidth ι :=
  Function.update U b A

omit [Foundation] [∀ b, Finite (ι b)] in section

variable {A : Herm (ι b) ℝ}

theorem set_same : set U b A b = A :=
  Function.update_self ..

theorem set_not : set U b A (!b) = U (!b) :=
  Function.update_of_ne (show (!b) ≠ b by cases b <;> decide) ..

theorem set_here (U : DWidth ι) (b) : set U b (U b) = U :=
  Function.update_eq_self ..

theorem set_wall (U : DWidth ι) (b) (A : Herm (ι b) ℝ) (t : ℝ) (w : Wall (ι b)) :
    set U b A + t • (DWall.mk b w).cost = set U b (A + t • w.sq ℝ) := by
  funext c
  rw [DWall.cost_mk, Pi.add_apply, Pi.smul_apply]
  rcases either b c with rfl|rfl
  · rw [set_same, set_same, DWidth.single_same]
  · have hc : (!b) ≠ b := by cases b <;> decide
    rw [set_not, set_not, DWidth.single_ne hc, smul_zero, _root_.add_zero]

end

omit [Foundation] in
theorem wall_pd (hU : U.PD) {t : ℝ} (ht : 0 ≤ t) (w : DWall ι) :
    DWidth.PD (U + t • w.cost) :=
  fun c => (hU c).add_nonneg (smul_nonneg ht (w.cost_nonneg c))

/-! ## Dyadic deficit bound -/

theorem cap_bot_eq (W : DWidth ι) : (⊥ : DFace ι).cap W = W.delta := by
  simp [cap, DWidth.delta, Foundation.cap_bot]

omit [Foundation] in
theorem delta_eq (W : DWidth ι) (b : Bool) :
    W.delta = (W b).delta * (W (!b)).delta := by
  cases b
  · rfl
  · exact mul_comm ..

omit [Foundation] in
theorem delta_pos (hW : W.PD) : 0 < W.delta :=
  mul_pos (hW false).delta_pos (hW true).delta_pos

theorem sandwich {α : Type} [Finite α] {D : Herm α ℝ} (hD : D.PD)
    (A B : Herm α ℝ) :
    ∃ n : ℕ, B ≤ A + ((2 : ℝ)^n) • D ∧
      A + ((2 : ℝ)^n) • D ≤ ((2 : ℝ)^n) • ((2 : ℝ) • D) := by
  obtain ⟨s, -, hs⟩ := Foundation.orderUnit hD (B - A)
  obtain ⟨t, -, ht⟩ := Foundation.orderUnit hD A
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max s t) (show (1 : ℝ) < 2 from one_lt_two)
  have hs' := hs.trans (smul_le_smul_of_nonneg_right ((le_max_left _ _).trans hn.le) hD.nonneg)
  have ht' := ht.trans (smul_le_smul_of_nonneg_right ((le_max_right _ _).trans hn.le) hD.nonneg)
  refine ⟨n, sub_le_iff_le_add'.mp hs', ?_⟩
  rw [two_smul ℝ D, smul_add]
  exact add_le_add ht' le_rfl

theorem small_deficit (hd : d.Good k m P) (hW : W.PD)
    (b : Bool) (A D : Herm (ι b) ℝ) (hD : D.PD) (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ,
      (set W b (A + ((2 : ℝ)^n) • D)).PD ∧
      d.deficit m ⊥ (set W b (A + ((2 : ℝ)^n) • D)) <
        ((2 : ℝ)^n) ^ Nat.card (ι b) * r := by
  let R := ((2 : ℝ) • D).delta * (W (!b)).delta
  have hR : 0 < R := mul_pos (hD.smul zero_lt_two).delta_pos (hW _).delta_pos
  obtain ⟨U,hU,eq,lo⟩ := hd.grows W hW b (r/R) (div_pos hr hR)
  obtain ⟨n,l,u⟩ := sandwich hD A (U b)
  let z : ℝ := 2 ^ n
  let V := set W b (A + z • D)
  have hle : U ≤ V := by
    intro c
    unfold V
    rcases either b c with rfl|rfl
    · rw [set_same]
      exact l
    · rw [set_not]
      exact eq.le
  have hV : V.PD := fun c => (hU c).mono (hle c)
  refine ⟨n, hV, ?_⟩
  have cV := delta_pos hV
  have lo' := lo.trans_le ((Foundation.sections hd.toGrid).mono hU hle)
  rw [Rep.rvol, cap_bot_eq, lt_div_iff₀ cV, sub_mul, sub_lt_comm] at lo'
  have hi : V.delta ≤ z ^ Nat.card (ι b) * R := by
    unfold V R
    rw [delta_eq _ b, set_same, set_not, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hW _).delta_pos.le
    rw [← Herm.delta_smul (pow_nonneg zero_le_two n)]
    exact Herm.delta_mono u
  change d.deficit m ⊥ V < z ^ Nat.card (ι b) * r
  rw [Rep.deficit, cap_bot_eq]
  refine lo'.trans_le ((mul_le_mul_of_nonneg_left hi (div_pos hr hR).le).trans ?_)
  rw [← mul_assoc, mul_comm (r/R), mul_assoc, div_mul_cancel₀ _ hR.ne']

end Foundation

section Kernel

open DFace
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

set_option maxSynthPendingDepth 2

open OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {C : Stage}
variable {d : GDiag M ι C} {k : C.Scalars Kalg} {m : ℝ}
variable {f p p' : PCFace ι} {w w' : DWall ι} {t : ℝ}
variable {U V W : DWidth ι}

theorem lexact_lift {X Y Z : C.Obj} {a : X ⟶ₒ Y} {b : Y ⟶ₒ Z}
    (h : a.LExact b) {y} (hy : b y = 0) : ∃ x, a x = y :=
  Hom.mem_range.mp ((show a.range = b.ker from h.2).symm ▸ Hom.mem_ker.mpr hy)

theorem lexact_surj [C.Full] {X Y Z : C.Obj} {a : X ⟶ₒ Y} {b : Y ⟶ₒ Z}
    (h : a.LExact b) (hv : Y.vol = X.vol + Z.vol) :
    Function.Surjective b := by
  refine Hom.range_eq_top.mp (eq_of_len_eq le_top ?_)
  have r := b.rank ⊤
  rw [Hom.map_top, top_inf_eq, ← show a.range = b.ker from h.2,
      ← Hom.map_top a, Hom.len_map_of_injective h.1, add_comm] at r
  exact add_left_cancel (r.trans hv)

theorem cut_surj [C.Full] [Foundation] (hd : d.Grid k m) (hp : p.val.Point)
    (h : f.val.Cuts p.val w t) (hU : U.PD) (e : U + t • w.cost = V) :
    Function.Surjective (d.res (show f ≤ p from h.le) V) := by
  refine lexact_surj (hd.cut f p h e) ?_
  rw [hd.vol, hd.vol, hd.vol, Foundation.cap_cut hp h hU e, mul_add]

/-! ## On the curve -/

theorem half_on_curve
    (hd : d.Reg k) (hle : p' ≤ p)
    (hs : f.val.Cuts p.val w t) (ht : f.val.Cuts p'.val w (t+t))
    (e₁ : U + t • w.cost = V) (e₂ : V + t • w.cost = W)
    (x : d.cell f V)
    (hx : (d.op p' (.wall w t)).run V W
      (d.res (show f ≤ p' from ht.le) V x) = 0) :
    d.res hle V (d.res (show f ≤ p' from ht.le) V x) = 0 := by
  rw [← d.res_op_apply] at hx
  have e : U + (t+t) • w.cost = W := by
    rw [add_smul, ← add_assoc, e₁, e₂]
  obtain ⟨z,hz⟩ := lexact_lift (hd.cut f p' ht e) hx
  have deg : U + (d.op f (.wall w t)).deg = V := by
    rw [Rep.deg_op, FLbl.deg_wall _ hs.pos.le, e₁]
  rw [FLbl.wall_add w hs.pos.le hs.pos.le, Rep.op_mul, GOp.run_mul_right _ _ deg,
    Hom.comp_apply] at hz
  have hx' := (hd.cut f p hs e₂).1 hz
  rw [Rep.res_res, ← hx', d.res_op_apply,
    hd.rels.zero p w (thick_pos hs.mem) hs.thick.le]
  rfl

/-! ## Raise along alternate -/

theorem op_swap (p : PCFace ι) (a b : FLbl M ι)
    (ha : U + a.deg = V) (hb : U + b.deg = W) (T) (x : d.cell p U) :
    (d.op p a).run W T ((d.op p b).run U W x) =
    (d.op p b).run V T ((d.op p a).run U V x) := by
  have ea : U + (d.op p a).deg = V := ha
  have eb : U + (d.op p b).deg = W := hb
  rw [← Hom.comp_apply, ← GOp.run_mul_right _ _ eb, (d.op_commute p a b).eq,
      GOp.run_mul_right _ _ ea, Hom.comp_apply]

variable [C.Full] [Foundation]

/-- Key kernel inclusion, here at a PD source width. -/
theorem doubled_ker (hd : d.Grid k m) (hp : p.val.Point)
    (h : Doubled p.val p'.val w t)
    (hU : U.PD) (e : U + t • w.cost = V) :
    ((d.op p' (.wall w t)).run U V).ker ≤
      (d.res (show p' ≤ p from h.le) U).ker := by
  intro x hx
  rw [Hom.mem_ker] at hx ⊢
  let f : PCFace ι := ⟨p.val.erase w, by
    unfold Tiny
    rw [dim_erase h.mem, hp]⟩
  have hp' : p'.val.Point := by
    have : p'.val.dim + 1 = p.val.dim + 1 := h.cuts'.dim.trans h.cuts.dim.symm
    exact (Nat.add_right_cancel this).trans hp
  obtain ⟨w',ha⟩ := w.exists_alt
  let a : FLbl M ι := .wall w t
  let b : FLbl M ι := .wall w' (t+t)
  let T := V + t • w.cost
  let W := T + t • w.cost
  have e' : U + (t+t) • w.cost = T := by
    rw [add_smul, ← add_assoc, e]
  have ht := h.pos
  have ht' := add_pos ht ht
  have ea : U + a.deg = V := by
    rw [FLbl.deg_wall w ht.le, e]
  have eb : U + b.deg = T := by
    rw [FLbl.deg_wall w' ht'.le, ← ha.cost, e']
  obtain ⟨z,hz⟩ := cut_surj (f := f) hd hp' h.cuts' hU e' ((d.op p' b).run U T x)
  have inj : Function.Injective ((d.op p b).run U T) :=
    (hd.toReg.iso_alt p (thick_pos h.mem) ha ht').1 eb
  apply inj
  rw [map_zero, ← d.res_op_apply, ← hz]
  refine half_on_curve hd.toReg h.le h.cuts h.cuts' (U := V) (W := W) rfl rfl z ?_
  rw [hz, op_swap _ a b ea eb, hx, map_zero]

/-- Doubling length of discrepancy. -/
theorem doubled_len (hd : d.Grid k m) (hp : p.val.Point)
    (h : Doubled p.val p'.val w t)
    (hU : U.PD) (e : U + t • w.cost = V)
    (S : (d.cell p U).Cut) (S' : (d.cell p' U).Cut) (T : (d.cell p' V).Cut)
    (hr : (d.res (show p' ≤ p from h.le) U).map S' = S)
    (ho : ∀ a, ((d.op p' a).run U V).map S' ≤ T) :
    2 * len S ≤ len T := by
  obtain ⟨w',ha⟩ := w.exists_alt
  let l := show p' ≤ p from h.le
  rw [← hr]
  refine Amp.double_len S' T (d.res l U) (d.res l V) _ _ _
    (ho (.wall w t)) (ho (.wall w' t)) ?_ (doubled_ker hd hp h hU e)
    (d.res_op l (.wall w' t) U V) ?_
  · rw [d.res_op, hd.rels.zero p w (thick_pos h.mem) h.thick.le]
    ext; rfl
  · apply (hd.toReg.iso_alt p (thick_pos h.mem) ha h.pos).1
    rw [Rep.deg_op, FLbl.deg_wall _ h.pos.le, ← ha.cost, e]

end Kernel

/-!
# Transport between blades

For sections (with a common source) on two faces, we say they
match if they evaluate the same on all common PC extensions.
For blades x in color b and y in color !b it suffices to compare
at the mixed point.

When y is critical (`W (!b) = y.cost (!b)`), given a section at y,
there is a unique matching section at x. This gives a transport.
It respects all actions (as long as y remains critical), restriction
when x is thinned, and of course global sections.
-/

section Transport

open DFace OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {C : Stage}
variable {d : GDiag M ι C} {k : C.Scalars Kalg} {m : ℝ} {P : DPairing ι}
variable {b : Bool} {x x' y y' p : DFace ι} {U V W : DWidth ι}

variable {Z : C.Obj}

def Match (u : Z ⟶ₒ d.sect x W) (v : Z ⟶ₒ d.sect y W) : Prop :=
  ∀ (p : PCFace ι) (hx : x ≤ p.val) (hy : y ≤ p.val),
    d.seval p hx W ∘ₒ u = d.seval p hy W ∘ₒ v

variable {u : Z ⟶ₒ d.sect x W} {v : Z ⟶ₒ d.sect y W}

theorem Match.symm (h : Match u v) : Match v u :=
  fun p hy hx => (h p hx hy).symm

theorem Match.of_pair
    (p : PCFace ι) (hx : x ≤ p.val) (hy : y ≤ p.val)
    (h : d.seval p hx W ∘ₒ u = d.seval p hy W ∘ₒ v)
    (hub : ∀ z, x ≤ z → y ≤ z → p.val ≤ z) :
    Match u v := by
  intro q hx' hy'
  have le : p ≤ q := hub _ hx' hy'
  rw [← d.res_eval hx le, ← d.res_eval hy le,
      Hom.assoc, h, Hom.assoc]

theorem match_iff (hx : Blade b x) (hy : Blade (!b) y) :
    Match u v ↔
      d.seval (hx.pc hy) (hx.left y) W ∘ₒ u =
      d.seval (hx.pc hy) (hy.right x) W ∘ₒ v :=
  ⟨fun h => h _ _ _, fun h =>
    Match.of_pair (hx.pc hy) (hx.left y) (hy.right x) h (fun _ => mix_le b)⟩

theorem cancel_mono {X Y : C.Obj} {a b : Z ⟶ₒ X}
    {f : X ⟶ₒ Y} (hf : Function.Injective f) (h : f ∘ₒ a = f ∘ₒ b) : a = b := by
  ext z
  exact hf (DFunLike.congr_fun h z)

theorem Match.sres (h : Match u v) (hx : x ≤ x') :
    Match (d.sres hx W ∘ₒ u) v := by
  intro p hx' hy
  rw [← Hom.assoc, Rep.eval_sres, h p _ hy]

/-! ## Vertical transport -/

def invMap {X Y : C.Obj} (f : X ⟶ₒ Y) : Y ⟶ₒ X := by
  classical
  exact if h : Function.Bijective f then (Iso.mk f h).symm.hom else 0

theorem invMap_eq {X Y : C.Obj} (f : X ⟶ₒ Y) (h : Function.Bijective f)
    (g : Z ⟶ₒ Y) : f ∘ₒ (invMap f ∘ₒ g) = g := by
  rw [invMap, dite_eq_left h]
  ext z; exact (Iso.mk f h).apply_symm_apply (g z)

/-- Transport from `y` to `x`, relevant only for critical `y`. -/
def transport (d : GDiag M ι C) (hx : Blade b x) (hy : Blade (!b) y) (W : DWidth ι) :
    d.sect y W ⟶ₒ d.sect x W :=
  invMap (d.seval (hx.pc hy) (hx.left y) W) ∘ₒ
    d.seval (hx.pc hy) (hy.right x) W

variable [C.Full] [Foundation] (hd : d.Good k m P)
include hd

theorem eval_transport (hx : Blade b x) (hy : Blade (!b) y) (hw : W (!b) = y.cost (!b)) :
    d.seval (hx.pc hy) (hx.left y) W ∘ₒ transport d hx hy W =
    d.seval (hx.pc hy) (hy.right x) W :=
  invMap_eq _ (crit_bij hd hx hy hw) _

set_option backward.isDefEq.respectTransparency false in
theorem eval_transport' (hx : Blade b x) (hy : Blade (!b) y) (hw : W (!b) = y.cost (!b))
    (p : PCFace ι) (lx : x ≤ p.val) (ly : y ≤ p.val) :
    d.seval p lx W ∘ₒ transport d hx hy W = d.seval p ly W := by
  have le : hx.pc hy ≤ p := mix_le b lx ly
  rw [← d.res_eval (hx.left y) le, Hom.assoc, eval_transport hd hx hy hw, d.res_eval]

theorem match_transport (hx : Blade b x) (hy : Blade (!b) y) (hw : W (!b) = y.cost (!b))
    (v : Z ⟶ₒ d.sect y W) :
    Match (transport d hx hy W ∘ₒ v) v := by
  rw [match_iff hx hy, ← Hom.assoc, eval_transport hd hx hy hw]

theorem match_eq (hx : Blade b x) (hy : Blade (!b) y) (hw : W (!b) = y.cost (!b))
    {u' : Z ⟶ₒ d.sect x W} (h : Match u v) (h' : Match u' v) :
    u = u' :=
  cancel_mono (crit_bij hd hx hy hw).1 <|
    ((match_iff hx hy).mp h).trans ((match_iff hx hy).mp h').symm

theorem transport_eq (hx : Blade b x) (hy : Blade (!b) y) (hw : W (!b) = y.cost (!b))
    (h : Match u v) :
    transport d hx hy W ∘ₒ v = u :=
  match_eq hd hx hy hw (match_transport hd hx hy hw v) h

set_option backward.isDefEq.respectTransparency false in
theorem sres_transport (hx : Blade b x) (hx' : Blade b x') (hy : Blade (!b) y)
    (hw : W (!b) = y.cost (!b)) (le : x ≤ x') :
    d.sres le W ∘ₒ transport d hx hy W = transport d hx' hy W := by
  apply cancel_mono (crit_bij hd hx' hy hw).1
  rw [← Hom.assoc, Rep.eval_sres, eval_transport hd hx' hy hw]
  exact eval_transport' hd hx hy hw _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem sop_transport (hx : Blade b x) (hy : Blade (!b) y)
    (hU : U (!b) = y.cost (!b)) (hV : V (!b) = y.cost (!b)) (a) :
    (d.sop x a).run U V ∘ₒ transport d hx hy U =
    transport d hx hy V ∘ₒ (d.sop y a).run U V := by
  apply cancel_mono (crit_bij hd hx hy hV).1
  rw [← Hom.assoc, Rep.eval_sop, Hom.assoc, eval_transport hd hx hy hU]
  symm
  rw [← Hom.assoc, eval_transport hd hx hy hV, Rep.eval_sop]

set_option backward.isDefEq.respectTransparency false in
theorem transport_sres (hx : Blade b x) (hy : Blade (!b) y) (hw : W (!b) = y.cost (!b)) :
    transport d hx hy W ∘ₒ d.sres (bot_le (a := y)) W =
    d.sres (bot_le (a := x)) W := by
  apply cancel_mono (crit_bij hd hx hy hw).1
  rw [← Hom.assoc, eval_transport hd hx hy hw, Rep.eval_sres, Rep.eval_sres]

end Transport

/-!
# Propagating matches

Fix vertical blades y*, y (points vertically, horizontally free), with
y* critical for the vertical width. Consider a pair of sections there.
At each horizontal blade x, transport the first section to x. Test that
it matches the second section. If this holds for a collection of x
which is cofinal in cost, then it holds at **all** horizontal blades.

Indeed discrepancy has length at most the full deficit: transport works
for full sections, sitting inside the space at y*, and a sufficiently
large test determines the second section. But a discrepancy at a given x
can be amplified by doubling any of its wall thicknesses while raising
the horizontal width by the corresponding wall cost. In the resulting
discrepancy space one has the two images using that wall and its alternate.
Iterating this on all horizontal walls and comparing to a growth bound
forces length zero.
-/

section Discrepancy

open DFace OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {C : Stage}
variable {b : Bool} {y₀ y : DFace ι}

/-! ## The tests -/

variable (d : GDiag M ι C)
variable (hy₀ : Blade (!b) y₀) (hy : Blade (!b) y)

@[implicit_reducible] def tests (W : DWidth ι) : Amp.Tests C (Blades ι b) where
  X := d.sect y₀ W
  Y := d.sect y W
  Z x := d.cell (x.2.pc hy) W
  a x := d.seval _ (x.2.left_pc hy) W ∘ₒ transport d x.2 hy₀ W
  b x := d.seval _ (x.2.right_pc hy) W

variable (S : Blades ι b → Prop)
variable [C.Full]

def disc (W : DWidth ι) (x : Blades ι b) : (d.cell (x.2.pc hy) W).Cut :=
  (tests d hy₀ hy W).discrepancy S x

variable {d} {m : ℝ} {k : C.Scalars Kalg} {P : DPairing ι}
variable {U V W : DWidth ι} [Foundation]
variable (hd : d.Good k m P)
include hd

/-- Discrepancy bound via a sufficiently large test. -/
theorem bound (hw : W (!b) = y₀.cost (!b))
    (hS : ∃ x, S x ∧ W b ≤ x.val.cost b) (x : Blades ι b) :
    len (disc d hy₀ hy S W x) ≤ d.deficit m ⊥ W := by
  obtain ⟨i,hi,hlarge⟩ := hS
  have cap : d.vol y₀ W = m * (⊥ : DFace ι).cap W := by
    rw [blade_full hd hy₀, hy₀.cap_bot hw]
  rw [Rep.deficit, ← cap]
  refine (tests d hy₀ hy W).len_le S (d.sres bot_le W) (d.sres bot_le W) ?_ ?_ ?_ x
  · have inj := mix_bot_inj hd.toGrid i.2 hy₀ hlarge hw.le
    rw [← Rep.eval_sres d bot_le (i.2.pc hy₀) (i.2.right_pc hy₀) W] at inj
    intro u v h
    apply inj
    rw [Hom.comp_apply, Hom.comp_apply, h]
  · intro j
    dsimp only [tests]
    rw [Hom.assoc, transport_sres hd j.2 hy₀ hw, Rep.eval_sres, Rep.eval_sres]
  · exact ⟨i,hi,mix_right_inj hd.toGrid i.2 hy hlarge⟩

/-! ## Functoriality -/

theorem act (hu : U (!b) = y₀.cost (!b)) (hv : V (!b) = y₀.cost (!b))
    (a : FLbl M ι) (x : Blades ι b) :
    ((d.op (x.2.pc hy) a).run U V).map (disc d hy₀ hy S U x) ≤ disc d hy₀ hy S V x := by
  refine (tests d hy₀ hy U).map_morphism S (tests d hy₀ hy V)
    ((d.sop y₀ a).run U V) ((d.sop y a).run U V)
    (fun i => (d.op (i.2.pc hy) a).run U V) ?_ ?_ x
  · intro i
    dsimp only [tests]
    rw [← Hom.assoc, ← Rep.eval_sop, Hom.assoc, sop_transport hd i.2 hy₀ hu hv, Hom.assoc]
  · intro i
    exact (Rep.eval_sop d a (i.2.pc hy) (i.2.right_pc hy) U V).symm

theorem restrict (hw : W (!b) = y₀.cost (!b))
    {x x' : Blades ι b} (h : x ≤ x') :
    (d.res (show x.2.pc hy ≤ x'.2.pc hy from mix_mono b h le_rfl) W).map
      (disc d hy₀ hy S W x) = disc d hy₀ hy S W x' := by
  refine (tests d hy₀ hy W).map_index S (i := x) (j := x') _ ?_ ?_
  · dsimp only [tests]
    rw [← Hom.assoc, d.res_eval, ← Rep.eval_sres d h _ (x'.2.left_pc hy),
        Hom.assoc, sres_transport hd x.2 x'.2 hy₀ hw h]
  · exact d.res_eval _ _ _

theorem double (hu : U (!b) = y₀.cost (!b)) (hv : V (!b) = y₀.cost (!b))
    {x x' : Blades ι b} {w : Wall (ι b)} {t : ℝ}
    (h : Amp.Doubled (x.val b) (x'.val b) w t)
    (hU : U.PD) (e : U + t • (DWall.mk b w).cost = V) :
    2 * len (disc d hy₀ hy S U x) ≤ len (disc d hy₀ hy S V x') := by
  have hle : x' ≤ x := x'.2.le x.2 h.le
  exact doubled_len hd.toGrid (p := x.2.pc hy) (p' := x'.2.pc hy) (x.2.point hy)
    (mix_doubled h y) hU e _ _ _
    (restrict hy₀ hy S hd hu hle)
    (fun a => act hy₀ hy S hd hu hv a x')

/-! ## Iteration -/

theorem vanishes
    (hS : ∀ A : Herm (ι b) ℝ, ∃ x, S x ∧ A ≤ x.val.cost b)
    (hW : W.PD) (hw : W (!b) = y₀.cost (!b))
    (x : Blades ι b) :
    len (disc d hy₀ hy S W x) ≤ 0 := by
  classical
  obtain ⟨x,rfl⟩ := ofPt_surjective b x
  let D (A : Herm (ι b) ℝ) (p : Amp.Pt (ι b)) :=
    len (disc d hy₀ hy S (set W b A) (ofPt b p))
  let R A p := if (set W b A).PD then D A p else 0
  let B A := if (set W b A).PD then d.deficit m ⊥ (set W b A) else 0
  have v (A) : set W b A (!b) = y₀.cost (!b) := by rw [set_not, hw]
  have pos (A p) : 0 ≤ R A p := by
    unfold R
    split
    · exact Cut.len_nonneg _
    · exact le_rfl
  suffices R (W b) x ≤ 0 by
    unfold R D at this
    rwa [set_here, ite_eq_left hW] at this
  refine Amp.vanish R ?_ B ?_ ?_ (W b) x
  · intro p p' w t h A
    by_cases hA : (set W b A).PD
    · have e := set_wall W b A t w
      have hA' : (set W b (A + t • w.sq ℝ)).PD := by
        rw [← e]
        exact wall_pd hA h.pos.le _
      unfold R
      rw [ite_eq_left hA, ite_eq_left hA']
      exact double hy₀ hy S hd (v _) (v _) (by rw [ofPt_b, ofPt_b]; exact h) hA e
    · have eq : R A p = 0 := ite_eq_right hA
      rw [eq, mul_zero]
      exact pos _ _
  · intro A p
    unfold R B
    split
    · exact bound hy₀ hy S hd (v A) (hS _) _
    · exact le_rfl
  · intro A p r hr
    obtain ⟨n,hpd,h⟩ := small_deficit hd hW b A p.val.cost
      (Foundation.pd_point p.property) r hr
    refine ⟨n,?_⟩
    unfold B
    rwa [ite_eq_left hpd]

include hy in
/-- Propagate a match from cofinally many horizontal blades to all. -/
theorem propagate
    (hS : ∀ A : Herm (ι b) ℝ, ∃ x, S x ∧ A ≤ x.val.cost b)
    (hW : W.PD) (hw : W (!b) = y₀.cost (!b))
    {Z : C.Obj} (f₀ : Z ⟶ₒ d.sect y₀ W) (f : Z ⟶ₒ d.sect y W)
    (match_on : ∀ x : Blades ι b, S x → Match (transport d x.2 hy₀ W ∘ₒ f₀) f)
    (x : Blades ι b) :
    Match (transport d x.2 hy₀ W ∘ₒ f₀) f := by
  rw [match_iff x.2 hy, ← Hom.assoc]
  refine (tests d hy₀ hy W).agree_of_len S f₀ f ?_ x (vanishes hy₀ hy S hd hS hW hw x)
  intro j hj
  dsimp only [tests]
  rw [Hom.assoc]
  exact (match_iff j.2 hy).mp (match_on j hj)

end Discrepancy

/-!
# Gluing sections

If sections on cofinal sets of blades horizontally and vertically
match across colors, including critical blades, then they glue to a
global section. Extend horizontally using propagation, then vertically.
For all blades, the result is immediate since every PC face lies above
some blade.
-/

section Glue

open DFace
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

set_option maxSynthPendingDepth 2

open OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {C : Stage} [C.Full]
variable {d : GDiag M ι C} {k : C.Scalars Kalg} {m : ℝ} {P : DPairing ι}
variable {b : Bool} {x x' y y' p : DFace ι} {U V W : DWidth ι}

variable [Foundation] {Z : C.Obj}
variable (hd : d.Good k m P)
include hd

/-! ## Same color compatibility -/

omit [Foundation] hd [C.Full] [∀ b, Finite (ι b)] in
theorem raise_blade (hx : Blade b x) (le : x ≤ p) :
    Blade b (crop b p) ∧ x ≤ crop b p := by
  constructor
  · apply blade_crop_of_dim
    exact Nat.eq_zero_of_le_zero ((Face.dim_anti (le b)).trans hx.dim.le)
  · rw [← hx.crop_eq]
    exact crop_mono b le

/-- Two sections on blades of the same color also match if both match one
fixed section on a critical blade of the other color. -/
theorem match_same (hx : Blade b x) (hx' : Blade b x') (hy : Blade (!b) y)
    (hw : W (!b) = y.cost (!b))
    {u : Z ⟶ₒ d.sect x W} {u' : Z ⟶ₒ d.sect x' W} {v : Z ⟶ₒ d.sect y W}
    (h : Match u v) (h' : Match u' v) : Match u u' := by
  intro p le le'
  obtain ⟨hp,l⟩ := raise_blade hx le
  obtain ⟨-,l'⟩ := raise_blade hx' le'
  rw [← Rep.eval_sres d l _ (crop_le b p.val), ← Rep.eval_sres d l' _ (crop_le b p.val),
      Hom.assoc, match_eq hd hp hy hw (h.sres l) (h'.sres l'), Hom.assoc]

/-! ## Gluing at all blades -/

theorem glue_compatible
    (s : ∀ b (x : Blades ι b), Z ⟶ₒ d.sect x.val W)
    (hs : ∀ b x c y, Match (s b x) (s c y)) :
    ∃ z : Z ⟶ₒ d.sect ⊥ W,
      ∀ b (x : Blades ι b), d.sres (bot_le (a := x.val)) W ∘ₒ z = s b x := by
  have ex (p : PCFace ι) : ∃ t : Z ⟶ₒ d.cell p W,
      ∀ b (x : Blades ι b) (h : x.val ≤ p.val), t = d.seval p h W ∘ₒ s b x := by
    obtain ⟨b,x,hx,h⟩ := blade_of_tiny p.property
    exact ⟨_, fun c y hy => hs b ⟨x,hx⟩ c y p h hy⟩
  choose t ht using ex
  have compat : d.Compatible (f := ⊥) (fun p _ => t p) := by
    intro p q _ le
    obtain ⟨b,x,hx,h⟩ := blade_of_tiny p.property
    dsimp only
    rw [ht p b ⟨x,hx⟩ h, ht q b ⟨x,hx⟩ (h.trans le), ← Hom.assoc, d.res_eval]
  obtain ⟨z,hz⟩ := (Foundation.sections hd.toGrid).sections.exists_assemble _ compat
  refine ⟨z, fun b x => d.eval_joint ?_⟩
  intro p h
  rw [← Hom.assoc, Rep.eval_sres, hz]
  exact ht p b x h

theorem glue_all
    (sx : ∀ x : Blades ι false, Z ⟶ₒ d.sect x.val W)
    (sy : ∀ y : Blades ι true, Z ⟶ₒ d.sect y.val W)
    (hx : ∃ x : Blades ι false, W false = x.val.cost false)
    (hy : ∃ y : Blades ι true, W true = y.val.cost true)
    (meet : ∀ x y, Match (sx x) (sy y)) :
    ∃ z : Z ⟶ₒ d.sect ⊥ W,
      (∀ x : Blades ι false, d.sres (bot_le (a := x.val)) W ∘ₒ z = sx x) ∧
      (∀ y : Blades ι true, d.sres (bot_le (a := y.val)) W ∘ₒ z = sy y) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  suffices h : ∃ z : Z ⟶ₒ d.sect ⊥ W, ∀ b (x : Blades ι b),
      d.sres (bot_le (a := x.val)) W ∘ₒ z =
        (Bool.rec (motive := fun b => ∀ x : Blades ι b, Z ⟶ₒ d.sect x.val W) sx sy b) x by
    exact ⟨h.choose,h.choose_spec false,h.choose_spec true⟩
  refine glue_compatible hd (dpair sx sy) ?_
  intro b v c w
  cases b <;> cases c
  · exact match_same hd v.2 w.2 y.2 hy (meet v y) (meet w y)
  · exact meet v w
  · exact (meet w v).symm
  · exact match_same hd v.2 w.2 x.2 hx (meet x v).symm (meet x w).symm

/-! ## Extension -/

variable {I J : Type}

def Cofinal (x : I → Blades ι b) : Prop :=
  ∀ A, ∃ i, A ≤ (x i).val.cost b

def HasCrit (x : I → Blades ι b) (W : DWidth ι) : Prop :=
  ∃ i, W b = (x i).val.cost b

theorem extend_one
    (hW : W.PD) {x : I → Blades ι b} {y : J → Blades ι (!b)}
    (hx : Cofinal x) (cy : HasCrit y W)
    (sx : ∀ i, Z ⟶ₒ d.sect (x i).val W)
    (sy : ∀ j, Z ⟶ₒ d.sect (y j).val W)
    (meet : ∀ i j, Match (sx i) (sy j)) :
    ∃ s : (∀ u : Blades ι b, Z ⟶ₒ d.sect u.val W),
      (∀ i, s (x i) = sx i) ∧ (∀ u j, Match (s u) (sy j)) := by
  obtain ⟨j,hj⟩ := cy
  have agree (i) := transport_eq hd (x i).2 (y j).2 hj (meet i j)
  refine ⟨fun u => transport d u.2 (y j).2 W ∘ₒ sy j, agree, fun u j' => ?_⟩
  refine propagate (y j).2 (y j').2 (fun v => ∃ i, x i = v) hd ?_ hW hj (sy j) (sy j') ?_ u
  · intro A
    obtain ⟨i,hi⟩ := hx A
    exact ⟨x i, ⟨i,rfl⟩, hi⟩
  · rintro v ⟨i,rfl⟩
    rw [agree]
    exact meet i j'

/-- Gluing from cofinal collections of blades containing critical blades. -/
theorem glue
    (hW : W.PD) {x : I → Blades ι false} {y : J → Blades ι true}
    (hx : Cofinal x) (hy : Cofinal y) (cx : HasCrit x W) (cy : HasCrit y W)
    (sx : ∀ i, Z ⟶ₒ d.sect (x i).val W)
    (sy : ∀ j, Z ⟶ₒ d.sect (y j).val W)
    (meet : ∀ i j, Match (sx i) (sy j)) :
    ∃ z : Z ⟶ₒ d.sect ⊥ W,
      (∀ i, d.sres (bot_le (a := (x i).val)) W ∘ₒ z = sx i) ∧
      (∀ j, d.sres (bot_le (a := (y j).val)) W ∘ₒ z = sy j) := by
  obtain ⟨s,es,hs⟩ := extend_one hd hW hx cy sx sy meet
  obtain ⟨i,hi⟩ := cx
  obtain ⟨j,hj⟩ := cy
  obtain ⟨t,et,ht⟩ := extend_one hd hW hy (y := id) ⟨x i,hi⟩ sy s
    (fun j u => (hs u j).symm)
  obtain ⟨z,zx,zy⟩ := glue_all hd s t ⟨x i,hi⟩ ⟨y j,hj⟩ (fun u v => (ht v u).symm)
  exact ⟨z, fun i => (zx _).trans (es i), fun j => (zy _).trans (et j)⟩

end Glue

section Split

open DFace
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

set_option maxSynthPendingDepth 2

open OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {M : MarkAlg} {ι κ σ : Bool → Type}
variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
variable {C : Stage} [C.Full]
variable {d : GDiag M σ C} {k : C.Scalars Kalg} {m : ℝ} {P : DPairing σ}
variable {U : DWidth ι} {V : DWidth κ} {W : DWidth σ}
variable {p : DFace ι} {q : DFace κ}
variable {b : Bool}

/-! ## Split blades -/

variable (s : DSplit ι κ σ)

/-- A blade in the full grid from one blade of the same color in each group. -/
def joins (b : Bool) (i : Blades ι b × Blades κ b) : Blades σ b := by
  refine ⟨s.joinFace i.1.val i.2.val, ?_, ?_⟩
  · rw [DIso.joinFace_apply, QIso.dim_joinFace, i.1.2.dim, i.2.2.dim]
  · rw [DIso.joinFace_apply, i.1.2.eq_bot, i.2.2.eq_bot]
    simp

@[expose] public def JoinCost : Prop :=
  ∀ x y, (s.joinFace x y).cost = s.joinWidth x.cost y.cost

variable {s} (hc : JoinCost s)
include hc

theorem cost_crop (b) (hp : p.Point) (hq : q.Point) :
    ∃ i, (joins s b i).val.cost b = s.joinWidth p.cost q.cost b := by
  refine ⟨(⟨_, blade_crop b hp⟩, ⟨_, blade_crop b hq⟩), ?_⟩
  dsimp only [joins]
  rw [hc, DIso.joinWidth_apply, cost_apply, cost_apply, crop_b, crop_b]
  rfl

theorem crit (b) (hp : p.Point) (hq : q.Point)
    (e : s.joinWidth p.cost q.cost = W) : HasCrit (joins s b) W := by
  obtain ⟨i,hi⟩ := cost_crop hc b hp hq
  rw [e] at hi
  exact ⟨i,hi.symm⟩

theorem cofinal [Foundation] (b) (hp : p.Point) (hq : q.Point) :
    Cofinal (joins s b) := by
  intro A
  have pd : (s.joinWidth p.cost q.cost).PD :=
    s.pd_joinWidth.mpr ⟨point_pd hp, point_pd hq⟩
  obtain ⟨r,hr,h⟩ := Foundation.orderUnit (pd b) A
  obtain ⟨i,hi⟩ := cost_crop hc b (scale_point hp hr) (scale_point hq hr)
  refine ⟨i, ?_⟩
  rw [hi, scale_cost p hr, scale_cost q hr, DIso.joinWidth_smul]
  exact h

omit hc

/-! ## Critical completion of a blade -/

structure Completes (x : Blades ι b) (U : DWidth ι) (p : DFace ι) : Prop where
  point : p.Point
  eq : p b = x.val b
  cost : p.cost (!b) = U (!b)

omit [∀ b, Finite (ι b)] in
theorem Completes.le {x : Blades ι b} (h : Completes x U p) : x.val ≤ p := by
  intro c
  rcases either b c with rfl|rfl
  · exact h.eq.ge
  · rw [x.2.eq_bot]; exact bot_le

omit [∀ b, Finite (ι b)] in
theorem exists_completion (x : Blades ι b) (hp : p.Point) (e : p.cost = U) :
    ∃ f : PCFace ι, Completes x U f.val := by
  refine ⟨x.2.pc (blade_crop (!b) hp), x.2.point (blade_crop (!b) hp), mix_b, ?_⟩
  dsimp only [Blade.pc]
  rw [cost_apply, mix_not, crop_b, ← e]; rfl

include hc in
theorem joins_completes (i : Blades ι b × Blades κ b)
    (hp : Completes i.1 U p) (hq : Completes i.2 V q) (e : s.joinWidth U V = W) :
    Completes (joins s b i) W (s.joinFace p q) where
  point := s.point_joinFace.mpr ⟨hp.point, hq.point⟩
  eq := by rw [DIso.joinFace_apply, hp.eq, hq.eq]; rfl
  cost := by rw [hc, DIso.joinWidth_apply, hp.cost, hq.cost, ← e]; rfl

theorem completes_eval_bij [Foundation] (hd : d.Good k m P)
    {x : Blades σ b} {p : PCFace σ} (hp : Completes x W p.val) :
    Function.Bijective (d.seval p hp.le W) := by
  have hy := blade_crop (!b) hp.point
  have hcost : W (!b) = (crop (!b) p.val).cost (!b) := by
    rw [cost_apply, crop_b]
    exact hp.cost.symm
  have eq : x.2.pc hy = p := by
    refine Subtype.ext ?_
    dsimp only [Blade.pc]
    funext c
    rcases either b c with rfl|rfl
    · rw [mix_b, hp.eq]
    · rw [mix_not, crop_b]
  -- Abstract proof binder for rewriting actual point with the mix.
  have aux : ∀ q : PCFace σ, q = x.2.pc hy → (h : x.val ≤ q.val) →
      Function.Bijective (d.seval q h W) := by
    rintro q rfl _
    exact crit_bij hd x.2 hy hcost
  exact aux p eq.symm _

theorem completes_lift [Foundation] (hd : d.Good k m P)
    {x : Blades σ b} {p : DFace σ} (hp : Completes x W p)
    {Z : C.Obj} (t : Z ⟶ₒ d.sect p W) :
    ∃ u, d.sres hp.le W ∘ₒ u = t := by
  let f : PCFace σ := ⟨p, hp.point.tiny⟩
  let e := Iso.mk (d.seval f hp.le W) (completes_eval_bij hd (p := f) hp)
  refine ⟨e.symm.hom ∘ₒ d.seval f le_rfl W ∘ₒ t, ?_⟩
  apply cancel_mono (d.eval_injective_tiny f W)
  rw [← Hom.assoc, Rep.eval_sres]
  ext z
  exact e.apply_symm_apply _

/-! ## Unique determination in one group -/

variable {Z : C.Obj}

def RowCompat {F : PCFace ι → C.Obj}
    (r : ∀ {i j}, i ≤ j → (F i ⟶ₒ F j))
    {x : DFace ι}
    (u : ∀ i, x ≤ i.val → (Z ⟶ₒ F i)) : Prop :=
  ∀ ⦃i j⦄ (h : x ≤ i.val) (l : i ≤ j),
    r l ∘ₒ u i h = u j (h.trans l)

def Determined (U : DWidth ι) (F : PCFace ι → C.Obj)
    (r : ∀ {i j}, i ≤ j → (F i ⟶ₒ F j)) : Prop :=
  ∀ ⦃Z : C.Obj⦄ ⦃b⦄ ⦃x : Blades ι b⦄ ⦃p : PCFace ι⦄ (hp : Completes x U p.val)
    (u v : ∀ i, x.val ≤ i.val → (Z ⟶ₒ F i)),
    RowCompat r u → RowCompat r v → u p hp.le = v p hp.le →
    ∀ i h, u i h = v i h

theorem determined [Foundation] (hd : d.Grid k m) (W) :
    Determined W (fun i => d.cell i W) (fun l => d.res l W) := by
  intro Z b x p hp u v hu hv eq i h
  have api := (Foundation.sections hd).sections
  obtain ⟨s,hs⟩ := api.exists_assemble u hu
  obtain ⟨t,ht⟩ := api.exists_assemble v hv
  rw [← hs, ← ht] at eq ⊢
  have inj := grid_inj hd x.2 hp.point hp.le hp.eq.symm hp.cost.ge
  rw [cancel_mono inj eq]

structure DetSplit (d : GDiag M σ C) (s : DSplit ι κ σ)
    (U : DWidth ι) (V : DWidth κ) (W : DWidth σ) : Prop where
  left (y : PCFace κ) (hy : y.val.Point) :
    Determined U (fun x => d.sect (s.joinFace x.val y.val) W)
      (fun h => d.sres (s.joinFace_mono h le_rfl) W)
  right (x : PCFace ι) (hx : x.val.Point) :
    Determined V (fun y => d.sect (s.joinFace x.val y.val) W)
      (fun h => d.sres (s.joinFace_mono le_rfl h) W)

/-! ## Realize split point data -/

theorem joins_le (i : Blades ι b × Blades κ b)
    {x : DFace ι} {y : DFace κ}
    (hx : i.1.val ≤ x) (hy : i.2.val ≤ y) :
    (joins s b i).val ≤ s.joinFace x y :=
  s.joinFace_mono hx hy

variable (t : ∀ (x : PCFace ι) (y : PCFace κ), Z ⟶ₒ d.sect (s.joinFace x.val y.val) W)

def Coherent : Prop :=
  ∀ ⦃x x' : PCFace ι⦄ ⦃y y' : PCFace κ⦄ (hx : x ≤ x') (hy : y ≤ y'),
    d.sres (s.joinFace_mono hx hy) W ∘ₒ t x y = t x' y'

/-- A section on a blade realizes all split point data of t over that blade. -/
def Realizes (i : Blades ι b × Blades κ b)
    (u : Z ⟶ₒ d.sect (joins s b i).val W) : Prop :=
  ∀ (x : PCFace ι) (y : PCFace κ) (hx : i.1.val ≤ x.val) (hy : i.2.val ≤ y.val),
    x.val.Point → y.val.Point →
    d.sres (joins_le i hx hy) W ∘ₒ u = t x y

omit [C.Full] in
theorem realizes_of_completes (ht : Coherent t) (det : DetSplit d s U V W)
    (i : Blades ι b × Blades κ b)
    {x₀ : PCFace ι} {y₀ : PCFace κ}
    (hx₀ : Completes i.1 U x₀.val) (hy₀ : Completes i.2 V y₀.val)
    (u : Z ⟶ₒ d.sect (joins s b i).val W)
    (hu : d.sres (joins_le i hx₀.le hy₀.le) W ∘ₒ u = t x₀ y₀) :
    Realizes t i u := by
  intro x y hx hy px _
  have hl : d.sres (joins_le i hx hy₀.le) W ∘ₒ u = t x y₀ := by
    refine det.left y₀ hy₀.point hx₀ (fun _ h => d.sres (joins_le i h hy₀.le) W ∘ₒ u)
      (fun x _ => t x y₀) ?_ ?_ hu x hx
    · intro a a' h l
      dsimp only
      rw [← Hom.assoc, ← Rep.sres_trans]
    · exact fun a a' _ l => ht l le_rfl
  refine det.right x px hy₀ (fun _ h => d.sres (joins_le i hx h) W ∘ₒ u)
    (fun y _ => t x y) ?_ ?_ hl y hy
  · intro a a' h l
    dsimp only
    rw [← Hom.assoc, ← Rep.sres_trans]
  · exact fun a a' _ l => ht le_rfl l

include hc in
theorem realize_blade [Foundation] (hd : d.Good k m P) (ht : Coherent t)
    (det : DetSplit d s U V W)
    (hp : p.Point) (hq : q.Point) (ep : p.cost = U) (eq : q.cost = V)
    (e : s.joinWidth U V = W) (i : Blades ι b × Blades κ b) :
    ∃ u, Realizes t i u := by
  obtain ⟨x,hx⟩ := exists_completion i.1 hp ep
  obtain ⟨y,hy⟩ := exists_completion i.2 hq eq
  obtain ⟨u,hu⟩ := completes_lift hd (joins_completes hc i hx hy e) (t x y)
  exact ⟨u,realizes_of_completes t ht det i hx hy u hu⟩

omit [C.Full] in
theorem realizes_match
    (i : Blades ι b × Blades κ b) (j : Blades ι (!b) × Blades κ (!b))
    {u : Z ⟶ₒ d.sect (joins s b i).val W} {v : Z ⟶ₒ d.sect (joins s (!b) j).val W}
    (hu : Realizes t i u) (hv : Realizes t j v) :
    Match u v := by
  let x := i.1.2.pc j.1.2
  let y := i.2.2.pc j.2.2
  have px : x.val.Point := i.1.2.point j.1.2
  have py : y.val.Point := i.2.2.point j.2.2
  have join_mix :
      s.joinFace x.val y.val = mix b (joins s b i).val (joins s (!b) j).val := by
    cases b <;> apply dpair_ext <;> rfl
  have hx := i.1.2.left_pc j.1.2
  have hy := i.2.2.left_pc j.2.2
  have gx := i.1.2.right_pc j.1.2
  have gy := i.2.2.right_pc j.2.2
  intro f hi hj
  have hl : s.joinFace x.val y.val ≤ f.val := by
    rw [join_mix]
    exact mix_le b hi hj
  rw [← Rep.eval_sres d (joins_le i hx hy) f hl, ← Rep.eval_sres d (joins_le j gx gy) f hl,
      Hom.assoc, hu x y hx hy px py, Hom.assoc, hv x y gx gy px py]

include hc in
/-- Compatibility on split faces suffices; point-level conclusion. -/
theorem split [Foundation] (hd : d.Good k m P) (ht : Coherent t)
    (det : DetSplit d s U V W)
    (hp : p.Point) (hq : q.Point) (ep : p.cost = U) (eq : q.cost = V)
    (e : s.joinWidth U V = W) :
    ∃ z : Z ⟶ₒ d.sect ⊥ W, ∀ (x : PCFace ι) (y : PCFace κ), x.val.Point → y.val.Point →
      d.sres bot_le W ∘ₒ z = t x y := by
  have ew : s.joinWidth p.cost q.cost = W := by rw [ep,eq,e]
  have hW : W.PD := ew ▸ s.pd_joinWidth.mpr ⟨point_pd hp, point_pd hq⟩
  choose u hu using (realize_blade hc (b := false) t hd ht det hp hq ep eq e)
  choose v hv using (realize_blade hc (b := true) t hd ht det hp hq ep eq e)
  obtain ⟨z,hz,-⟩ := glue hd hW (cofinal hc false hp hq) (cofinal hc true hp hq)
    (crit hc false hp hq ew) (crit hc true hp hq ew)
    u v (fun i j => realizes_match t i j (hu i) (hv j))
  refine ⟨z, fun x y hx hy => ?_⟩
  let i : Blades ι false × Blades κ false :=
    (⟨_,blade_crop false hx⟩, ⟨_,blade_crop false hy⟩)
  rw [← hu i x y (crop_le false _) (crop_le false _) hx hy, ← hz, ← Hom.assoc, ← Rep.sres_trans]

end Split

section Reduce

public theorem reduce [Foundation]
    (hc : ∀ {ι κ σ : Bool → Type}
      [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
      (s : DSplit ι κ σ), JoinCost s) :
    SplitCompatible where
  extend := by
    intro M ι κ σ fi fk fs C full k m P d hd s U V W left right p q hp hq ep eq e Z t ht
    subst W
    refine split (hc s) t hd ht ⟨?_,?_⟩ hp hq ep eq rfl
    · intro y hy
      obtain ⟨m',h⟩ := left y.val hy
      simpa only [Rep.res_splitLeft] using! determined h U
    · intro x hx
      obtain ⟨m',h⟩ := right x.val hx
      simpa only [Rep.res_splitRight] using! determined h V

end Reduce

end OAI.NumberTheory.BSD.C05.Propagate
