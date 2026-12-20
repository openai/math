module
public import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Prefix
public import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Project
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Fold
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-!
# Retention by a finite staircase

Given a decomposition D of the local reduction of L, and for each
summand an input test on A, we form a retention in the reduction
of A⊗L. On each block we join rectangles
(specialization of the test cut of score b+s) ⊛
(block ∩ prefix of duration s), over 0 ≤ s ≤ h.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Folding

open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C14.Beacon Set

local instance : Nonempty Levels :=
  ⟨⟨0, fun _ => 0, fun _ _ h => by omega⟩⟩

section Mesh
variable {C : Sheet} [C.Length] [C.Complete]

structure Mesh (x : C.NFlag) (a b : ℝ) (g : Levels) : Prop where
  supports : g.Supports x.val
  lo : g.lo = a
  hi : g.hi = b

theorem exists_mesh {x : C.NFlag} {a b : ℝ}
    (hx : x.Simple) (l : a ≤ b) (cap : x.InCap a b) :
    ∃ g, Mesh x a b g := by
  obtain ⟨g,hg⟩ := Simple.levels hx
  let S := insert a (insert b (range g ∩ Icc a b))
  have ha : a ∈ S := mem_insert _ _
  have hb : b ∈ S := mem_insert_of_mem _ (mem_insert _ _)
  have hs : S ⊆ Icc a b := by
    rintro z (rfl|rfl|⟨_,z⟩)
    exacts [left_mem_Icc.mpr l, right_mem_Icc.mpr l, z]
  obtain ⟨k,hk⟩ := Levels.exists_range
    ((((finite_range g).inter_of_left _).insert b).insert a) ⟨a,ha⟩
  change range k = S at hk
  obtain ⟨i,hi⟩ := hk.symm ▸ ha
  obtain ⟨j,hj⟩ := hk.symm ▸ hb
  have bound (n) := hs (hk ▸ mem_range_self n)
  refine ⟨k, ?_, ((k.lo_le i).trans_eq hi).antisymm (bound 0).1,
    (bound (.last _)).2.antisymm (hj.ge.trans (k.le_hi j))⟩
  intro s t e
  have ea : s ≤ a ↔ t ≤ a := hi ▸ e i
  have eb : s ≤ b ↔ t ≤ b := hj ▸ e j
  by_cases sa : s ≤ a
  · exact NC.ext ((cap.cut_top sa).trans (cap.cut_top (ea.mp sa)).symm)
  by_cases sb : s ≤ b
  · apply hg
    intro d
    rcases lt_or_ge (g d) a with lt|ge
    · exact iff_of_false (lt.trans (not_le.mp sa)).not_ge
        (lt.trans (not_le.mp (ea.not.mp sa))).not_ge
    rcases le_or_gt (g d) b with le|gt
    · have hu : g d ∈ S := .inr (.inr ⟨mem_range_self d, ge, le⟩)
      obtain ⟨m,hm⟩ := hk.symm ▸ hu
      exact hm ▸ e m
    · exact iff_of_true (sb.trans gt.le) ((eb.mp sb).trans gt.le)
  · exact NC.ext ((cap.cut_bot (not_le.mp sb)).trans
      (cap.cut_bot (not_le.mp (eb.not.mp sb))).symm)

def grid (x : C.NFlag) (a b : ℝ) : Levels := Classical.epsilon (Mesh x a b)

namespace Mesh
variable {x : C.NFlag} {a b : ℝ} {g : Levels}
    (m : Mesh x a b g)
include m

theorem mem (i) : g i ∈ Icc a b :=
  ⟨m.lo.ge.trans (g.lo_le i), (g.le_hi i).trans m.hi.le⟩

theorem snap {s : ℝ} (hs : s ∈ Icc a b) :
    ∃ i, s ≤ g i ∧ x.cut s = x.cut (g i) := by
  rcases hs.1.eq_or_lt with rfl|lt
  · exact ⟨0,m.lo.ge, congrArg _ m.lo.symm⟩
  obtain ⟨i,l,r⟩ := g.exists_Ioc (m.lo.le.trans_lt lt) (hs.2.trans m.hi.ge)
  exact ⟨_,r, congrArg NC.val (m.supports.gap i l r)⟩

theorem sum (h : 0 < x.host.rk) :
    ∑ i, g.jump i * len (x.cut (g i.succ)) = x.host.rk * (x.mean - a) := by
  change _ = _ * (len x.val - a)
  rw [m.supports.len_eq, NC.rate_one h, mul_one, m.lo, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm x.host.rk]
  exact congrArg _ (NC.len_val_mul _)

end Mesh
end Mesh

variable {W : Coh} [W.Metric] {ι : Type} [Fintype ι]

structure Recipe (v : W.Place) (b h : ℝ) (A L : W.C.Ob)
    (D : ι → W.C.Back.Cut) (x : ι → Fl W) : Prop
    extends Family W A x where
  n : v.Normal
  pos : 0 < h
  regL : W.Register L
  direct : Direct (v.bred h L) D
  cap (i) : (x i).InCap b (b+h)

section
variable (v : W.Place) (b h : ℝ) (A L : W.C.Ob)
  (D : ι → W.C.Back.Cut) (x : ι → Fl W)

def term (i : ι) (s : ℝ) : W.C.Back.Cut :=
  v.bar h A ((x i).cut s) ⊛ (D i ⊓ v.pfx h L (s-b))

def stair (i : ι) : W.C.Back.Cut :=
  Finset.univ.sup (fun j => term v b h A L D x i (grid (x i) b (b+h) j))

def retain : W.C.Back.Cut := Finset.univ.sup (stair v b h A L D x)

end

namespace Recipe

-- Operations bundled under the recipe hypothesis for convenient dot notation
set_option linter.unusedSectionVars false

variable {v : W.Place} {b h s : ℝ} {A L : W.C.Ob} {D : ι → W.C.Back.Cut}
  {x : ι → Fl W} (r : Recipe v b h A L D x)
include r

local notation "T" => term v b h A L D x
local notation "S" => stair v b h A L D x
local notation "R" => retain v b h A L D x
local notation:max "G" i:max => grid (x i) b (b+h)
local notation "red" => v.bred h
local notation "full" => Ob.full (red (A*L))

theorem mesh (i) : Mesh (x i) b (b+h) (G i) :=
  Classical.epsilon_spec
    (exists_mesh (r.test i).simple (by linarith only [r.pos]) (r.cap i))

theorem block (i) : D i ≤ (red L).full := r.direct.le i

theorem cut_host (i) (s) : W.BHost A ((x i).cut s) :=
  ((r.test i).regular s).toBHost

theorem nonneg : 0 ≤ h := r.pos.le

variable [BackAPI]

theorem term_cyl (i) (s) : T i s ≤ (red A).full ⊛ D i :=
  rmul_mono (by wt) inf_le_left

theorem stair_cyl (i) : S i ≤ (red A).full ⊛ D i :=
  Finset.sup_le fun _ _ => r.term_cyl i _

variable [W.Strict] [BackLocal]

theorem cyl_le (i) : (red A).full ⊛ D i ≤ full := by
  rw [v.bred_mul r.nonneg]
  exact rmul_le_full le_rfl (r.block i)

theorem term_le (i) (s) : T i s ≤ full :=
  (r.term_cyl i s).trans (r.cyl_le i)

theorem le : R ≤ full :=
  Finset.sup_le fun i _ => (r.stair_cyl i).trans (r.cyl_le i)

theorem induction {P : W.C.Back.Cut → Prop} (bot : P ⊥)
    (sup : ∀ ⦃u v⦄, u ≤ full → v ≤ full → P u → P v → P (u ⊔ v))
    (one : ∀ i s, s ∈ Icc b (b+h) → P (T i s)) :
    P R := by
  let Q u := u ≤ full ∧ P u
  have q : Q ⊥ := ⟨bot_le,bot⟩
  have f u (a : Q u) v (c : Q v) : Q (u ⊔ v) :=
    ⟨sup_le a.1 c.1, sup a.1 c.1 a.2 c.2⟩
  suffices Q R from this.2
  exact Finset.sup_induction q f (fun i _ => Finset.sup_induction q f
    (fun j _ => ⟨r.term_le _ _, one i _ ((r.mesh i).mem j)⟩))

theorem retain_le {U} (one : ∀ i s, s ∈ Icc b (b+h) → T i s ≤ U) : R ≤ U :=
  r.induction (P := (· ≤ U)) bot_le (fun _ _ _ _ => sup_le) one

theorem le_retain (i) (hs : s ∈ Icc b (b+h)) : T i s ≤ R := by
  obtain ⟨j,p,e⟩ := (r.mesh i).snap hs
  have l : G i j - b ≤ h := by linarith only [((r.mesh i).mem j).2]
  have f : T i s ≤ T i (G i j) := by
    rw [term, term, e]
    exact rmul_mono le_rfl (inf_le_inf le_rfl
      (v.pfx_mono (sub_nonneg.mpr hs.1) (sub_le_sub_right p _) l L))
  have g : T i (G i j) ≤ S i :=
    Finset.le_sup (f := fun j => T i (G i j)) (Finset.mem_univ j)
  exact (f.trans g).trans (Finset.le_sup (Finset.mem_univ i))

theorem term_mass (i) (hs : s ∈ Icc b (b+h)) (t) :
    W.bmass (v.bar h A ((x i).cut t) ⊛ (D i ⊓ v.pfx h L (s-b))) =
      len ((x i).cut t) * ((s-b) * (W.bmass (D i) / h)) := by
  rw [r.n.toExtended.bmass_bar_rmul r.nonneg (r.cut_host i t) r.regL.bundle
    (inf_le_left.trans (r.block i))]
  congr 1
  rw [← mul_div_assoc, eq_div_iff (ne_of_gt r.pos), mul_comm _ h]
  exact v.bmass_inf_pfx_direct (sub_nonneg.mpr hs.1)
    (by linarith only [hs.2]) r.regL.bundle r.direct i

/-- On each block the staircase join can be measured by increments:
each new rectangle meets the previous stairs exactly in the rectangle
with new score cut but previous prefix. -/
theorem stair_mass (i) :
    W.bmass (S i) =
      W.r A * ((x i).mean - b) * (W.bmass (D i) / h) := by
  let g := G i
  have m : Mesh (x i) b (b+h) g := r.mesh i
  let C j := v.bar h A ((x i).cut (g j))
  let d j := D i ⊓ v.pfx h L (g j - b)
  let u j := C j ⊛ d j
  have cle j : C j ≤ (red A).full := v.bar_le ..
  have dle j : d j ≤ (red L).full := inf_le_left.trans (r.block i)
  have ca : Antitone C := fun j k le =>
    r.n.toExtended.bar_mono r.nonneg (r.cut_host i _) ((x i).anti (g.strictMono.monotone le))
  have dm : Monotone d := fun j k le =>
    inf_le_inf le_rfl (v.pfx_mono (sub_nonneg.mpr (m.mem j).1)
      (sub_le_sub_right (g.strictMono.monotone le) _)
      (by linarith only [(m.mem k).2]) L)
  let f j := (Finset.Iic j).sup u
  have overlap {j k} (le : j ≤ k) : u k ⊓ f j = C k ⊛ d j := by
    have hi : f j ≤ (red A).full ⊛ d j :=
      Finset.sup_le fun l hl => rmul_mono (cle l) (dm (Finset.mem_Iic.mp hl))
    have lo : u j ≤ f j := Finset.le_sup (Finset.mem_Iic.mpr le_rfl)
    apply le_antisymm
    · refine (inf_le_inf le_rfl hi).trans ?_
      unfold u
      rw [rmul_inf_rmul (cle k) (dle k) le_rfl (dle j)]
      exact rmul_mono inf_le_left inf_le_right
    · exact le_inf (rmul_mono le_rfl (dm le)) ((rmul_mono (ca le) le_rfl).trans lo)
  let w := W.bmass (D i) / h
  have mass j k : W.bmass (C k ⊛ d j) =
      len ((x i).cut (g k)) * ((g j - b) * w) :=
    r.term_mass i (m.mem j) _
  have rise (j : Fin g.n) :
      W.bmass (f j.succ) - W.bmass (f j.castSucc) =
        g.jump j * len ((x i).cut (g j.succ)) * w := by
    have e1 : j.succ.val = j.castSucc.val + 1 := rfl
    have step : f j.succ = u j.succ ⊔ f j.castSucc := by
      have e : Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
        ext; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      unfold f; rw [e, Finset.sup_insert]
    have le := W.bmass.val (u j.succ) (f j.castSucc)
    rw [← step, overlap (by omega), mass, show u j.succ = C _ ⊛ d _ from rfl, mass] at le
    rw [Levels.jump]
    linarith only [le]
  have fend : f (.last _) = S i := by
    unfold f
    rw [show Finset.Iic (Fin.last g.n) = Finset.univ from Finset.Iic_top]
    rfl
  have start : W.bmass (f 0) = 0 := by
    unfold f u
    rw [show Finset.Iic (0 : Fin (g.n+1)) = {0} from Finset.Iic_bot,
      Finset.sup_singleton, mass, show g 0 = b from m.lo, sub_self, zero_mul, mul_zero]
  have sum := sum_rises (fun j => W.bmass (f j))
  simp only [rise, ← Finset.sum_mul] at sum
  have hr : (x i).host.rk = W.r A := by rw [(r.test i).host, rk_H]
  rw [m.sum (by rw [hr]; exact r.reg.pos), hr, fend, start, sub_zero] at sum
  exact sum.symm

theorem stair_indep : Finset.univ.SupIndep S := by
  have d : Finset.univ.SupIndep (fun i => (red A).full ⊛ D i) := by
    apply r.direct.indep.map_below ((red A).full ⊛ ·) r.direct.sup_eq.le
      (rmul_bot _) _ (fun _ _ => rmul_inf le_rfl)
    rw [← v.bar_full r.nonneg r.reg.bundle]
    exact fun _ _ => r.n.toExtended.bar_rmul_sup r.nonneg ⟨r.reg.bundle, le_rfl⟩ r.regL.bundle
  exact d.mono (fun i _ => r.stair_cyl i)

theorem sum_weights :
    ∑ i, W.bmass (D i) / h = W.r L := by
  rw [← Finset.sum_div, ← r.direct.indep.charge_sup, r.direct.sup_eq,
    r.n.bmass_bred r.nonneg r.regL.bundle, mul_div_cancel_left₀ _ r.pos.ne']

theorem weight_nn (i) : 0 ≤ W.bmass (D i) / h :=
  div_nonneg ((v.strict_bred r.nonneg L).nonneg (r.block i)) r.nonneg

theorem mass :
    W.bmass R =
      W.r A * ((∑ i, (x i).mean * (W.bmass (D i) / h)) - b * W.r L) := by
  rw [retain, r.stair_indep.charge_sup, ← r.sum_weights, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [r.stair_mass, ← sub_mul, mul_assoc]

variable [W.TensorCompat]

theorem target : Target v h (A*L) R :=
  ⟨r.n, r.nonneg, r.reg.mul r.regL, r.le⟩

theorem mean :
    (project v b h (A*L) R).mean * W.r L =
      ∑ i, (x i).mean * (W.bmass (D i) / h) := by
  have e := r.target.mean (b:=b)
  rw [r.mass, r_mul] at e
  apply mul_left_cancel₀ r.reg.pos.ne'
  linear_combination e

theorem mean_le {a : ℝ} (m : ∀ i, (x i).mean ≤ a) :
    (project v b h (A*L) R).mean ≤ a := by
  rw [← mul_le_mul_iff_left₀ r.regL.pos, r.mean, ← r.sum_weights, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (m i) (r.weight_nn i)

end Recipe

end OAI.NumberTheory.BSD.RADCOM.Coh.Folding
