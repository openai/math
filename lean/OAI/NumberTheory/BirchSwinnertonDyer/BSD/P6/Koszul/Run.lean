module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RM.Tails
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Setup

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Read
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Detection

/-!
# Realized detectors

We now specialize the abstract detection lemma to the rapid-matrix data.
`Run` abstracts realization of matrices and static transitions (later by
the growth germ module). Here we build the scanner and show its read
properties, given monicity for identity minus flat, and a hypothesis on
solvability for the detector by itself.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
open _root_.CategoryTheory CategoryTheory Limits
open P3.Vol SharedCat FM
open scoped Topology ENNReal

/-- A realization, additive on matrices and natural on coefficients. -/
structure Run (P : Probe) [P.Saturated] (C : Type*) [Category C] [Abelian C] where
  obj : Ban ℝ P → RList → C
  act {W X Y} : RM W X Y →+ (obj W X ⟶ obj W Y)
  one {W X} : act (1 : RM W X X) = 𝟙 _
  mul {W X Y Z} (f : RM W X Y) (g : RM W Y Z) :
    act (g*f) = act f ≫ act g
  sta {W W'} (X) (a : W ⟶ W') : Tame a → (obj W X ⟶ obj W' X)
  inter {W W' X Y} {a : W ⟶ W'} {ha} {f : RM W X Y} {g : RM W' X Y} :
    RM.Inter a f g → act f ≫ sta Y a ha = sta X a ha ≫ act g
  sta_id {W X h} : sta X (𝟙 W) h = 𝟙 _
  sta_comp {W W' W'' X} (a : W ⟶ W') (b : W' ⟶ W'') (ha hb) :
    sta X a ha ≫ sta X b hb = sta X (a ≫ b) (Tame.comp ha hb)

namespace Run

variable {P : Probe} [P.Saturated] {W W' : Ban ℝ P}
variable {C : Type*} [Category C] [Abelian C] (r : Run P C)
variable {X Y Z : RList}

/-- Flatness consequences needed by detection. -/
structure Flat (L : Len C ℝ≥0∞) : Prop where
  mono {W : Ban ℝ P} {X : RList} {f : RM W X X} : W.rank ≠ ⊤ → f.Flat → Mono (miss (r.act f))
  tail {W : ℕ → Ban ℝ P} {X : RList} {f : ∀ n, RM (W n) X X} :
    (∃ s : ℝ, ∀ n, (W n).rank ≤ ENNReal.ofReal s) → (∀ n, (f n).Flat) → RM.Fades f →
    Filter.Tendsto (fun n => L (cokernel (miss (r.act (f n))))) Filter.atTop (𝓝 0)

/-- Target win condition: every projected cycle is a boundary. -/
@[expose] def Win (J : Target W) : Prop :=
  ∀ x, ap (r.act J.e) x = 0 → ∃ b, ap (r.act J.d) b = ap (r.act J.P₂) x

/-- The coefficients lost by the transition solve the probe. -/
@[expose] def Solves (q : Detector W) (a : W ⟶ W') (ha : Tame a) : Prop :=
  ∀ x, ap (r.sta 1 a ha) x = 0 →
    ap (r.act (RM.diag _ q.p q.tame)) x = x ∧
      ∃ y, ap (miss (r.act q.T)) y = ap (r.act q.h) x

/-- Realized test. -/
@[expose] def test (J : Target W) : Test C where
  X₁ := r.obj W J.X₁
  X₂ := r.obj W J.X₂
  X₃ := r.obj W J.X₃
  d := r.act J.d
  e := r.act J.e
  P₁ := r.act J.P₁
  P₂ := r.act J.P₂
  P₃ := r.act J.P₃
  H := r.act J.H
  K := r.act J.K
  zero := by rw [← r.mul, J.zero, map_zero]
  comm_d := by rw [← r.mul, ← r.mul, J.comm_d]
  comm_e := by rw [← r.mul, ← r.mul, J.comm_e]
  idem := by rw [← r.mul, ← map_sub, J.idem, map_add, r.mul, r.mul]

/-- With spectator. -/
@[expose] def watch (J : Target W) (X : RList) : Test C where
  X₁ := r.obj W (X * J.X₁)
  X₂ := r.obj W (X * J.X₂)
  X₃ := r.obj W (X * J.X₃)
  d := r.act (J.d.R X)
  e := r.act (J.e.R X)
  P₁ := r.act (J.P₁.R X)
  P₂ := r.act (J.P₂.R X)
  P₃ := r.act (J.P₃.R X)
  H := r.act (J.H.R X)
  K := r.act (J.K.R X)
  zero := by rw [← r.mul, ← RM.mul_R, J.zero, RM.zero_R, map_zero]
  comm_d := by rw [← r.mul, ← r.mul, ← RM.mul_R, ← RM.mul_R, J.comm_d]
  comm_e := by rw [← r.mul, ← r.mul, ← RM.mul_R, ← RM.mul_R, J.comm_e]
  idem := by rw [← r.mul, ← map_sub, ← RM.mul_R, ← RM.sub_R, J.idem, RM.add_R,
    RM.mul_R, RM.mul_R, map_add, r.mul, r.mul]

theorem square {T : RList} {f : RM W X Y} {g : RM W Y Z} {f' : RM W X T} {g' : RM W T Z}
    (e : g*f = g'*f') : r.act f ≫ r.act g = r.act f' ≫ r.act g' := by
  rw [← r.mul, ← r.mul, e]

theorem miss_act (f : RM W X X) :
    miss (r.act f) = r.act (1 - f) := by rw [map_sub, r.one]; rfl

section
variable {A B : Set (End W)} {J : Target W} (hj : J.Supported B) (hc : CommuteAll A B)

@[expose] def scanL {a : RM W X Y} (ha : a.Supported A) :
    (r.watch J X).Hom (r.watch J Y) where
  f₁ := r.act (a.L J.X₁)
  f₂ := r.act (a.L J.X₂)
  f₃ := r.act (a.L J.X₃)
  naturality_d := r.square (ha.comm hj.d hc).exchange
  naturality_e := r.square (ha.comm hj.e hc).exchange
  naturality_P₂ := r.square (ha.comm hj.P₂ hc).exchange
  naturality_P₁ := r.square (ha.comm hj.P₁ hc).exchange
  naturality_H := r.square (ha.comm hj.H hc).exchange

@[expose] def scanU {a : RM W 1 Y} (ha : a.Supported A) :
    (r.test J).Hom (r.watch J Y) where
  f₁ := r.act (a.LUnit J.X₁)
  f₂ := r.act (a.LUnit J.X₂)
  f₃ := r.act (a.LUnit J.X₃)
  naturality_d := r.square (ha.comm hj.d hc).exchangeUnit
  naturality_e := r.square (ha.comm hj.e hc).exchangeUnit
  naturality_P₂ := r.square (ha.comm hj.P₂ hc).exchangeUnit
  naturality_P₁ := r.square (ha.comm hj.P₁ hc).exchangeUnit
  naturality_H := r.square (ha.comm hj.H hc).exchangeUnit

@[expose] def scanD {a : End W} (ht : Tame a) (ha : a ∈ A) :
    (r.test J).Hom (r.test J) where
  f₁ := r.act (RM.diag J.X₁ a ht)
  f₂ := r.act (RM.diag J.X₂ a ht)
  f₃ := r.act (RM.diag J.X₃ a ht)
  naturality_d := r.square (RM.diag_comm a ht _ (fun i j n => hc _ ha _ (hj.d i j n)))
  naturality_e := r.square (RM.diag_comm a ht _ (fun i j n => hc _ ha _ (hj.e i j n)))
  naturality_P₂ := r.square (RM.diag_comm a ht _ (fun i j n => hc _ ha _ (hj.P₂ i j n)))
  naturality_P₁ := r.square (RM.diag_comm a ht _ (fun i j n => hc _ ha _ (hj.P₁ i j n)))
  naturality_H := r.square (RM.diag_comm a ht _ (fun i j n => hc _ ha _ (hj.H i j n)))

variable {q : Detector W} (hq : q.Supported A)

/-- The detector operating on the tests. -/
@[expose] def scanner : Scanner (r.test J) where
  S := r.watch J q.S
  R := r.watch J q.R
  T := r.scanL hj hc hq.T
  U := r.act (q.U.L J.X₂)
  h := r.scanU hj hc hq.h
  Δ := r.scanL hj hc hq.Δ
  α := r.scanU hj hc hq.α
  p := r.scanD hj hc q.tame hq.p
  comm := r.square (by rw [← RM.mul_L, ← RM.mul_L, q.comm])
  delta_h := by
    simp only [scanU, scanL, test, watch]
    rw [r.miss_act, ← RM.one_L, ← RM.sub_L]
    exact r.square (by rw [← RM.mul_LUnit, ← RM.mul_LUnit, q.delta_h])

theorem certified (c : Cert q J) : (r.scanner hj hc hq).Certified := by
  refine ⟨r.act c.r,r.act c.H,r.act c.K,r.act c.L,r.act c.M,?_,?_⟩
  · simp only [scanner, watch, test, scanD, scanU]
    erw [← r.mul, ← r.mul, ← r.mul, ← r.mul, ← map_sub, ← map_add, c.alpha]
  · simp only [scanner, watch, test, scanL]
    erw [← r.mul, ← r.mul, ← r.mul, ← map_add, c.delta]

end

/-! ### Reading finite coordinates -/
private theorem flat_L_one {f : RM W X X} (hf : f.Flat) : (f.L 1).Flat := by
  have h := (hf.mul_left (RM.runitorInv W X)).mul_right (RM.runitorInv W X).t
  rwa [← RM.L_mul_runitorInv, RM.mul_assoc, RM.runitorInv_right, RM.mul_one] at h

variable {r} {L : Len C ℝ≥0∞} {q : Detector W}
    {a : W ⟶ W'} {ha : Tame a}
    (hf : r.Flat L) (hw : W.rank ≠ ⊤) (hq : r.Solves q a ha)
include hf hw hq

/-- Reading the probe equation extended by a singleton spectator is
like reading it without one. -/
private theorem reads_one :
    Reads (r.sta 1 a ha)
      (r.act ((1 - q.T).L 1)) (r.act (q.h.LUnit 1)) (r.act (RM.diag 1 q.p q.tame))
      (r.act (q.Δ.L 1)) (r.act (q.α.LUnit 1)) := by
  apply reads (r.act ((1 - q.U).L 1))
  · rw [RM.sub_L, RM.one_L, ← miss_act]
    exact hf.mono hw (flat_L_one q.flat_T)
  · rw [RM.sub_L, RM.one_L, ← miss_act]
    exact hf.mono hw (flat_L_one q.flat_U)
  · apply r.square
    rw [← RM.mul_L, ← RM.mul_L, RM.mul_sub, RM.sub_mul, RM.mul_one, RM.one_mul, q.comm]
  · apply r.square
    rw [← RM.mul_LUnit, ← RM.mul_LUnit, q.delta_h]
  · intro x hx
    obtain ⟨hp, y, hy⟩ := hq x hx
    refine ⟨hp, ap (r.act (RM.runitorInv ..)) y, ?_⟩
    rw [← ap_comp, ← r.mul, RM.L_mul_runitorInv, r.mul,
      ← miss_act, ap_comp, hy, ← ap_comp, ← r.mul, RM.runitorInv_mul]

/-- Response at a finite mask. -/
theorem responds (X : RList) (l : ℕ) :
    Responds (r.sta X a ha)
      (miss (r.act (q.T.L X))) (r.act (q.h.LUnit X)) (r.act (RM.diag X q.p q.tame))
      (r.act (q.Δ.L X)) (r.act (q.α.LUnit X))
      (r.act (RM.trim W X l)) := by
  rw [RM.trim_eq_sum, map_sum, r.miss_act, ← RM.one_L, ← RM.sub_L]
  apply responds_sum
  intro i _
  rw [r.mul]
  have h := RM.fill_bits W i
  intro Z
  exact (reads_one hf hw hq).responds
    (r.act (RM.pick W i)) (r.act (RM.pick W' i)) (r.act (RM.fill W i))
    (r.act ((RM.fill W i).R q.S)) (r.act ((RM.fill W i).R q.R))
    (r.inter (.pick a i)) (r.square (h.diag_comm ..))
    (r.square (h.comm _).symm.exchangeUnit) (r.square (h.comm _).symm.exchangeUnit)
    (r.square (h.comm _).symm.exchange) (r.square (h.comm _).symm.exchange)

/-- Prediction at a finite mask. -/
theorem predicts (X : RList) (l : ℕ) :
    Predicts (r.sta X a ha)
      (miss (r.act (q.T.L X))) (r.act (q.h.LUnit X))
      (r.act ((RM.trim W X l).R q.S)) := by
  rw [RM.trim_eq_sum, RM.sum_R, map_sum, r.miss_act, ← RM.one_L, ← RM.sub_L]
  apply predicts_sum
  intro i _
  rw [RM.mul_R, r.mul]
  exact (reads_one hf hw hq).predicts (r.act (RM.pick W i)) (r.act (RM.pick W' i))
    _ _ (r.inter (.pick a i))
    (r.square ((RM.pick_bits W i).comm _).symm.exchangeUnit)
    (r.square ((RM.pick_bits W i).comm _).symm.exchange)
    (r.square ((RM.fill_bits W i).comm _).symm.exchange)

/-! ### Detection for a quotient step -/

omit hq
open Filter

private theorem mono_miss_mask {f : RM W X X} (ff : f.Flat) (m : RM W X X) :
    Mono (miss (miss (r.act m) ≫ r.act f)) := by
  rw [miss_act, ← r.mul]
  exact hf.mono hw (ff.mul_right _)

private theorem tail_mask {f : RM W X X} (ff : f.Flat) (m : ℕ → RM W X X)
    (h : RM.Fades (fun n => f * (1 - m n))) :
    Tendsto (fun n => L (cokernel (miss (miss (r.act (m n)) ≫ r.act f)))) atTop (𝓝 0) := by
  simp_rw [miss_act r (m _), ← r.mul]
  exact hf.tail ⟨_, fun _ => (ENNReal.ofReal_toReal hw).symm.le⟩
    (fun _ => ff.mul_right _) h

private theorem mono_two {f : RM W X X} (ff : f.Flat) {g : RM W Y Y} (gg : g.Flat) :
    Mono (miss (r.act (g.R X) ≫ r.act (f.L Y))) := by
  rw [← r.mul]
  exact hf.mono hw (ff.both gg)

private theorem mono_paired {f : RM W X X} (ff : f.Flat) {g : RM W Y Y} (gg : g.Flat)
    (m : RM W (X*Y) (X*Y)) :
    Mono (miss (miss (r.act m) ≫ r.act (g.R X) ≫ r.act (f.L Y))) := by
  rw [← r.mul]
  exact mono_miss_mask hf hw (ff.both gg) _

private theorem tail_paired {f : RM W X X} (ff : f.Flat) {g : RM W Y Y} (gg : g.Flat) :
    Tendsto (fun n => L (cokernel (miss (miss (r.act ((RM.trim W Y n).R X)) ≫
      r.act (g.R X) ≫ r.act (f.L Y))))) atTop (𝓝 0) := by
  simp_rw [← r.mul]
  exact tail_mask hf hw (ff.both gg) _ (ff.both gg).fades_trim_R

omit hf hw

/-- The target over W' agrees in lists and intertwines by a. -/
inductive Link (a : W ⟶ W') (J : Target W) : Target W' → Prop where
| mk {d : RM W' J.X₁ J.X₂} {e : RM W' J.X₂ J.X₃}
    {p₁ p₂ p₃ H K z cd ce i f₁ f₂ f₃} (hd : RM.Inter a J.d d) (he : RM.Inter a J.e e)
    (hp₁ : RM.Inter a J.P₁ p₁) (hp₂ : RM.Inter a J.P₂ p₂) (hH : RM.Inter a J.H H) :
    Link a J ⟨J.X₁, J.X₂, J.X₃, d, e, p₁, p₂, p₃, H, K, z, cd, ce, i, f₁, f₂, f₃⟩

variable {J : Target W} {J' : Target W'}

/-- Detection inequality. -/
theorem compare
    (hf : r.Flat L) (hL : L.Faithful)
    (fw : W.rank ≠ ⊤) (fw' : W'.rank ≠ ⊤)
    (link : Link a J J')
    (epi : Epi (r.sta J.X₁ a ha))
    (q : Detector W) (A B : Set (End W)) (solve : r.Solves q a ha)
    (hj : J.Supported B) (hq : q.Supported A) (hc : CommuteAll A B) (c : Cert q J) :
    (r.test J).mass L ≤ (r.test J').mass L := by
  cases link with
  | @mk d e p₁ p₂ p₃ H K z cd ce i f₁ f₂ f₃ hd he hp₁ hp₂ hH =>
    let J' : Target W' := ⟨_, _, _, d, e, p₁, p₂, p₃, H, K, z, cd, ce, i, f₁, f₂, f₃⟩
    let g : (r.test J).Hom (r.test J') :=
      ⟨r.sta J.X₁ a ha, r.sta J.X₂ a ha, r.sta J.X₃ a ha,
        r.inter hd, r.inter he, r.inter hp₂, r.inter hp₁, r.inter hH⟩
    have d : Setup L (r.scanner hj hc hq) g := {
      epi_f₁ := epi
      certified := r.certified hj hc hq c
      mono_X := hf.mono fw J.flat₂
      mono_S := mono_two hf fw q.flat_T J.flat₃
      mono_R := mono_two hf fw q.flat_U J.flat₂
      m l := r.act (RM.trim W J.X₁ l)
      m' l := r.act (RM.trim W' J.X₁ l)
      naturality_m l := r.inter (ha := ha)
        (RM.Inter.mask a (fun i => J.X₁.r i ≤ l))
      responds l := responds hf fw solve J.X₁ l
      mono_m' l := mono_miss_mask hf fw' J'.flat₁ (RM.trim W' J.X₁ l)
      tail_X := tail_mask hf fw J.flat₁ (RM.trim W J.X₁)
        J.flat₁.fades_trim
      n l := r.act ((RM.trim W J.X₂ l).R q.S)
      comm_n l := r.square
        ((RM.mask_bits (W := W) (fun i => J.X₂.r i ≤ l)).comm q.T).symm.exchange
      predicts l := predicts hf fw solve J.X₂ l
      mono_n l := mono_paired hf fw q.flat_T J.flat₂
        ((RM.trim W J.X₂ l).R q.S)
      tail_S := tail_paired hf fw q.flat_T J.flat₂
    }
    exact d.detection hL

theorem link_further {V V' : W.Space} (h : V ≤ V')
    (hv : J.Supported (preserves V)) (hv' : J.Supported (preserves V')) :
    Link (further h) (J.quotient hv) (J.quotient hv') :=
  .mk (RM.inter_further h hv.d hv'.d) (RM.inter_further h hv.e hv'.e)
    (RM.inter_further h hv.P₁ hv'.P₁) (RM.inter_further h hv.P₂ hv'.P₂)
    (RM.inter_further h hv.H hv'.H)

theorem budget (hf : r.Flat L) (fw : W.rank ≠ ⊤) (J : Target W) :
    (r.test J).mass L ≤ L (cokernel (miss (r.act J.P₁))) :=
  (r.test J).mass_le (hf.mono fw J.flat₂)

theorem win_iff (hL : L.Faithful) :
    r.Win J ↔ (r.test J).mass L = 0 :=
  ((r.test J).mass_eq_zero_iff hL).symm

end Run
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
