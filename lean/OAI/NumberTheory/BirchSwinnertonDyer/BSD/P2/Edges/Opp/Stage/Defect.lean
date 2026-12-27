module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Horizontal

/-!
# Slot defects

Defects vanish on distant shifts. This gives surjectivity on triangles
(single projection). For double projection it will give arbitrarily small
defect on a slot prescription, after translating the slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Edges.Opp.Stage

open SharedCat

variable {O : H.Arith}

section Budget

variable {S : Stage O}

structure Wire (S : Stage O) where
  room : ℝ → Glass O
  factor : ℝ
  cyl {w} : Cut (S.T w) → Cut (room w)
  rad {w w' : ℝ} : w ≤ w' → Drop (room w') (room w)
  top (w) : cyl (⊤ : Cut (S.T w)) = ⊤
  bot (w) : cyl (⊥ : Cut (S.T w)) = ⊥
  sup {w} (x y : Cut (S.T w)) : cyl (x ⊔ y) = cyl x ⊔ cyl y
  sz {w} (x : Cut (S.T w)) : size (cyl x) = size x * factor
  natural {w w' : ℝ} (e : w ≤ w') (x) : pre (rad e) (cyl x) = cyl (pre (S.rad e) x)

namespace Wire

def bare (S : Stage O) : Wire S :=
  ⟨S.T,1,fun x => x,fun e => S.rad e, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ => (mul_one _).symm, fun _ _ => rfl⟩

def west (S : Stage O) [S.Laws] (b : ℝ) : Wire S where
  room w := S.T w ⧓ S.T b
  factor := dim (S.T b)
  cyl x := lc x _
  rad e := S.rad e ⧓ₑ S.rad le_rfl
  top _ := lc_top
  bot _ := lc_bot
  sup _ _ := lc_sup ..
  sz _ := size_lc ..
  natural _ _ := by simp [lc,pre_pair_plus]

def east (S : Stage O) [S.Laws] (b : ℝ) : Wire S where
  room w := S.T b ⧓ S.T w
  factor := dim (S.T b)
  cyl x := rc _ x
  rad e := S.rad le_rfl ⧓ₑ S.rad e
  top _ := rc_top
  bot _ := rc_bot
  sup _ _ := rc_sup ..
  sz _ := (size_rc ..).trans (mul_comm ..)
  natural _ _ := by simp [rc,pre_pair_plus]

variable (u : Wire S)

lemma fin {w} (f : ℕ → Cut (S.T w)) (n : ℕ) :
    u.cyl ((Finset.range n).sup f) = (Finset.range n).sup fun i => u.cyl (f i) := by
  induction n with
  | zero => simp [u.bot]
  | succ n ih => rw [Finset.range_add_one,Finset.sup_insert, Finset.sup_insert, u.sup,ih]

abbrev atSlot (w : ℝ) (p : Profile) := u.cyl (S.slot w p)

variable [S.Laws]

lemma pre_at {w w' : ℝ} (e : w ≤ w') {p} (h : 0 ≤ p) :
    pre (u.rad e) (u.atSlot w p) = u.atSlot w' p ⊔ pre (u.rad e) ⊥ := by
  rw [← u.bot,atSlot,u.natural,u.natural,S.pre_slot e h,u.sup]

lemma width {w} (hw : 0 < w) : dim (u.room w) = w * u.factor := by
  simpa [u.top,hw.le] using u.sz (⊤ : Cut (S.T w))

end Wire

variable [S.Laws] [Gigs O]

structure Meter (S : Stage O) [S.Laws] [Gigs O] (c : ℝ) where
  x : Wire S
  y : Wire S
  L {w a} : Split w a c → Link (x.room w) (y.room a) (Gigs.limit O)
  sends {w a} (s : Split w a c) {p : Profile} (hp : p.Phase S.F) :
    (L s).Sends (x.atSlot w p) (y.atSlot a p)
  square {w a w' a'} (s : Split w a c) (s' : Split w' a' c)
    (hw : w ≤ w') (ha : a ≤ a') :
    (L s).Square (L s') (x.rad hw) (y.rad ha)

namespace Meter
variable {w a c : ℝ} (M : Meter S c) (s : Split w a c)

def loss (p) := (M.L s).defc (M.x.atSlot w p) (M.y.atSlot a p)

lemma loss_eq {p : Profile} (hp : p.Phase S.F) (e : p.mu ≤ a) :
    M.loss s p = p.mu * M.y.factor - (M.L s).img (M.x.atSlot w p) := by
  rw [loss,(M.sends s hp).defc]
  congr 1
  exact (M.y.sz _).trans (by rw [S.size_slot_of_le hp.nonneg e])

lemma same {w' a'} (s' : Split w' a' c) (hw : w ≤ w') (ha : a ≤ a')
    {p : Profile} (hp : p.Phase S.F) (e : p.mu ≤ a) :
    M.loss s p = M.loss s' p := by
  refine (M.square s s' hw ha).defc (M.sends s hp) (M.sends s' hp)
    (M.x.pre_at _ hp.nonneg) (M.y.pre_at _ hp.nonneg) ?_
  simp only [Wire.atSlot,M.y.sz,S.size_slot_of_le hp.nonneg e,
    S.size_slot_of_le hp.nonneg (e.trans ha)]

lemma budget (p : ℕ → Profile) (hp : ∀ i, (p i).Phase S.F) {t : ℝ}
    (hm : ∀ i, (p i).mu = t) (apart : ∀ i j, i < j → p i ⊓ p j = 0)
    (tp : 0 < t) (ta : t ≤ a) (k : ℕ) :
    ∑ i ∈ Finset.range k, M.loss s (p i) ≤ c * M.y.factor := by
  obtain ⟨n,kn,hw⟩ := ((eventually_ge_atTop k).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const tp).eventually
      (eventually_ge_atTop w))).exists
  let u := n*t
  change w ≤ u at hw
  have ha : a ≤ u-c := le_sub_iff_add_le.mpr (s.eq.ge.trans hw)
  have s' := Split.make (sub_add_cancel u c).symm (s.left.trans_le ha) s.right
  have bound := (M.L s').img_fin (Finset.range n) (fun i => M.x.atSlot u (p i))
  rw [show (Finset.range n).sup (fun i => M.x.atSlot u (p i)) = ⊤ by
    unfold Wire.atSlot
    rw [← M.x.fin,S.spans_range p (fun i => (hp i).nonneg)
      hm apart n le_rfl, M.x.top],
    Link.img_top,M.y.width s'.left] at bound
  calc
    _ ≤ ∑ i ∈ Finset.range n, M.loss s (p i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono kn)
        (fun _ _ _ => Link.defc_nonneg ..)
    _ = ∑ i ∈ Finset.range n, (t * M.y.factor - (M.L s').img (M.x.atSlot u (p i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have e := (hm i).le.trans ta
      rw [M.same s s' hw ha (hp i) e,M.loss_eq s' (hp i) (e.trans ha),hm i]
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      unfold u at bound ⊢
      linarith only [bound]

end Meter

def band (n : ℕ) := zz (-((n:ℝ)^2))

lemma Meter.summable {w a c} (M : Meter S c) (s : Split w a c)
    {p : Profile} (hp : p.Phase S.F) (e : p.mu ≤ a) :
    Summable fun j => M.loss s (p.right (band j)) := by
  rcases hp.mu_nonneg.eq_or_lt with z|z
  · convert summable_zero with n
    refine le_antisymm ?_ (Link.defc_nonneg ..)
    rw [M.loss_eq s (hp.right _) (by simpa),Profile.mu_right, ← z,
      zero_mul,sub_nonpos]
    exact Link.img_nonneg ..
  obtain ⟨B,g⟩ := hp.compact
  obtain ⟨N,hN⟩ := exists_nat_gt B
  refine (summable_nat_add_iff N).mp (summable_of_sum_range_le
    (fun _ => Link.defc_nonneg ..) (M.budget s _ (fun i => hp.right _) (fun _ => Profile.mu_right ..)
      ?_ z e))
  intro i j h
  refine le_antisymm ?_ (le_inf (hp.right _).nonneg (hp.right _).nonneg)
  intro x
  change _ ⊓ _ ≤ (0:ℝ)
  by_contra! k
  rw [lt_inf_iff] at k
  have a := (abs_le.mp (g _ k.1.ne')).1
  have b := (abs_le.mp (g _ k.2.ne')).2
  simp only [TimeType.mul_t,TimeType.inv_t,band,t_zz,Nat.cast_add] at a b
  have h' : (i:ℝ) + N + 1 ≤ j + (N:ℝ) :=
    by exact_mod_cast show i + N + 1 ≤ j + N from by omega
  linarith only [a,b,hN,pow_le_pow_left₀ (by positivity) h' 2, Nat.cast_nonneg (α := ℝ) i]

end Budget

variable {w v a b c e : ℝ}
variable {S : Stage O} [S.Laws] [S.Local] {p : Profile}

omit [S.Local] in
theorem Shift.fin_sup {U : Glass O} {ι : Type*} {z : TimeAxis}
    (f g : ι → Cut U) (h : ∀ i, S.Shift z (f i) (g i)) (s : Finset ι) :
    S.Shift z (s.sup f) (s.sup g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.shift_bot z (U := U)
  | insert _ _ _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert]
    exact (h _).sup ih

variable [Gigs O]

namespace Horizontal

variable (H : S.Horizontal c) (s : Split w a c)

def meter : Meter S c :=
  ⟨.bare S,.bare S,H.L,fun s => H.sends_slot s,fun s s' => H.square s s'⟩

variable {r : ℝ}

private theorem panel_defect (ha : r ≤ a) (v) (i : S.Panel p r) :
    Tendsto (fun n => (H.W s (S.T v)).defc
      (S.panel v w (i.right (band n))) (S.panel v a (i.right (band n)))) atTop (𝓝 0) := by
  have h := (H.meter.summable s i.hg (i.small_g.le.trans ha)).tendsto_atTop_zero.const_mul
    (dim (S.T v))
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => Link.defc_nonneg ..) ?_ h
  intro n
  rw [panel,panel,(H.spect s _).rect_defc _ (H.sends_slot s (i.right _).hg)]
  exact mul_le_mul_of_nonneg_right (size_le _) (Link.defc_nonneg ..)

variable (hp : p.Phase S.F)
include hp

private theorem fin_bound (ha : r ≤ a) (g : Finset (S.Panel p r)) :
    (H.W s (S.T v)).defc (S.tri v w p) (S.tri v a p) ≤
      dirDist (S.tri v a p) (g.sup (S.panel v a)) := by
  let f t u (i : S.Panel p r) := S.panel v u (i.right (band t))
  have h := (tendsto_finsetSum g (fun i _ => H.panel_defect s ha v i)).const_add
    (dirDist (S.tri v a p) (g.sup (S.panel v a)))
  rw [Finset.sum_const_zero,add_zero] at h
  refine ge_of_tendsto' h fun t => ?_
  let L := H.W s (S.T v)
  apply (L.defc_right _ _ (g.sup (f t a))).trans
  have sh := Shift.fin_sup _ (f t a) (fun i => S.shift_panel v a i (band t)) g
  rw [(S.shift_free _ (S.free_tri _ _ hp.nonneg)).dirDist_eq sh]
  have hl : g.sup (f t w) ≤ S.tri v w p :=
    Finset.sup_le fun i _ => (i.right (band t)).le v w
  exact add_le_add le_rfl ((L.defc_anti hl _).trans (L.defc_fin_sup ..))

theorem onto_tri (hv : 0 < v) :
    (H.W s (S.T v)).Onto (S.tri v w p) (S.tri v a p) := by
  rw [(H.sends_tri s hv hp).onto_iff]
  apply le_antisymm _ (Link.defc_nonneg ..)
  let r := min a v
  have b := tendsto_finset_sup (fun i : S.Panel p r => S.panel v a i)
  rw [S.panel_gen hp (lt_min s.left hv)] at b
  have b' := continuous_dirDist.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := S.tri v a p)).prodMk_nhds b)
  exact (ge_of_tendsto' b' (fun g => H.fin_bound s hp (min_le_left ..) g)).trans_eq
    (dirDist_self _)
end Horizontal

namespace Two

variable (s : Split w a c) (t : Split v b e)
variable (H : S.Two c e)
def west : Meter S c :=
  ⟨.west S v,.west S b, fun s => H.L s t, fun s => H.left s t,
    fun s s' hw ha => H.square s t s' t hw le_rfl ha le_rfl⟩

def east : Meter S e :=
  ⟨.east S w,.east S a, fun t => H.L s t, fun t => H.right s t,
    fun t t' hv hb => H.square s t s t' le_rfl hv le_rfl hb⟩

variable {f g : Profile}

theorem sends (hf : f.Phase S.F) (hg : g.Phase S.F) :
    (H.L s t).Sends (S.slot w f ⊞ₑ S.slot v g) (S.slot a f ⊞ₑ S.slot b g) := by
  rw [plus_cyl,plus_cyl]
  exact (H.left s t hf).sup (H.right s t hg)

theorem defect (hf : f.Phase S.F) (hg : g.Phase S.F) (ha : f.mu ≤ a) (hb : g.mu ≤ b) :
    Tendsto (fun r => (H.L s t).defc (S.slot w (f.right (band r)) ⊞ₑ S.slot v (g.right (band r)))
      (S.slot a (f.right (band r)) ⊞ₑ S.slot b (g.right (band r)))) atTop (𝓝 0) := by
  have h := ((H.west t).summable s hf ha).tendsto_atTop_zero.add
    ((H.east s).summable t hg hb).tendsto_atTop_zero
  rw [zero_add] at h
  refine squeeze_zero (fun _ => Link.defc_nonneg ..) ?_ h
  intro r
  rw [plus_cyl,plus_cyl]
  exact Link.defc_sup ..

end Two
end BSD.P2.Edges.Opp.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
