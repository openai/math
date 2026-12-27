module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Generate


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Edges.Opp

open SharedCat

variable {O : H.Arith}

namespace Stage

variable {S : Stage O} {w a c : ℝ}

/-- Positive width split. -/
abbrev Split (w a c : ℝ) := Spread 1 w a c

namespace Split

theorem eq (s : Split w a c) : w = a+c := by simpa using s.total

theorem make (e : w = a+c) (ha : 0 < a) (hc : 0 < c) : Split w a c :=
  ⟨ha,hc,by simpa⟩

end Split

variable (S) [S.Laws] [S.Local] [Gigs O]

/-- Item-by-item duplication constraint. -/
def Fan (s : Split w a c)
    (x : Cut (S.T w)) (y : Cut (S.T a)) (z : Cut (S.T c)) : Prop :=
  ∀ N : S.Needle 1, (N.dup s).chart x ≤
    (N.frame a c).cap (fun _ => y) (fun _ => z)

abbrev Family (S : Stage O) := (w : ℝ) → Cut (S.T w)

structure Stable (X : S.Family) : Prop where
  sync {w : ℝ} (hw : 0 < w) : S.Sync (X w)
  left {w a c : ℝ} (s : Split w a c) : S.Fan s (X w) (X a) ⊥
  right {w a c : ℝ} (s : Split w a c) : S.Fan s (X w) ⊥ (X c)
  bound : ∃ M : ℝ, ∀ w, 0 < w → size (X w) ≤ M

def slots (S : Stage O) (p : Profile) : S.Family := fun w => S.slot w p

def above (S : Stage O) (p : Profile) (d : ℝ) : S.Family :=
  fun w => high (S.slot w p) d

variable {S}

namespace Fan
variable {s : Split w a c}
variable {x x' : Cut (S.T w)} {y y' : Cut (S.T a)} {z z' : Cut (S.T c)}
variable (h : S.Fan s x y z)
include h

theorem mono (hx : x' ≤ x) (hy : y ≤ y') (hz : z ≤ z') : S.Fan s x' y' z' :=
  fun N => ((N.dup s).chart.mono hx).trans ((h N).trans
    (Frame.cap_mono _ (Eventually.of_forall fun _ => ⟨hy,hz⟩)))

theorem inf_left (g : S.Fan s x' y' z) : S.Fan s (x ⊓ x') (y ⊓ y') z := by
  intro N
  simpa only [Lens.inf,Frame.cap,inf_plus,res_inf] using inf_le_inf (h N) (g N)

theorem inf_right (g : S.Fan s x' y z') : S.Fan s (x ⊓ x') y (z ⊓ z') := by
  intro N
  simpa only [Lens.inf,Frame.cap,plus_inf,res_inf] using inf_le_inf (h N) (g N)

theorem sup (g : S.Fan s x' y' z') : S.Fan s (x ⊔ x') (y ⊔ y') (z ⊔ z') := by
  intro N
  rw [Lens.sup]
  exact sup_le (h.mono le_rfl le_sup_left le_sup_left N)
    (g.mono le_rfl le_sup_right le_sup_right N)

end Fan

namespace Sync

variable {x y : Cut (S.T w)}

theorem inf (hx : S.Sync x) (hy : S.Sync y) : S.Sync (x ⊓ y) :=
  fun N => (hx N).inf (hy N)

theorem sup (hx : S.Sync x) (hy : S.Sync y) (hw : 0 < w) :
    S.Sync (x ⊔ y) :=
  fun N => (N.twin hw).sup (hx N) (hy N)

end Sync

namespace Stable
variable {X Y : S.Family} (hx : S.Stable X) (hy : S.Stable Y)
include hx hy

theorem inf : S.Stable (X ⊓ Y) where
  sync hw := (hx.sync hw).inf (hy.sync hw)
  left s := (hx.left s).inf_left (hy.left s)
  right s := (hx.right s).inf_right (hy.right s)
  bound :=
    let ⟨M,hM⟩ := hx.bound
    ⟨M, fun w hw => (size_mono inf_le_left).trans (hM w hw)⟩

theorem sup : S.Stable (X ⊔ Y) where
  sync hw := (hx.sync hw).sup (hy.sync hw) hw
  left s := by simpa only [sup_idem] using! (hx.left s).sup (hy.left s)
  right s := by simpa only [sup_idem] using! (hx.right s).sup (hy.right s)
  bound :=
    let ⟨M,hM⟩ := hx.bound
    let ⟨N,hN⟩ := hy.bound
    ⟨M+N, fun w hw => (size_sup_le ..).trans (add_le_add (hM w hw) (hN w hw))⟩

end Stable

section Slot

variable (S)
variable {p : Profile} (hp : p.Phase S.F)
include hp

theorem slot_left (s : Split w a c) : S.Fan s (S.slot w p) (S.slot a p) ⊥ := by
  exact fun N => N.chart_left s hp

theorem slot_right (s : Split w a c) : S.Fan s (S.slot w p) ⊥ (S.slot c p) := by
  exact fun N => N.chart_right s hp

theorem stable_slots : S.Stable (S.slots p) where
  sync := S.sync_slot hp
  left := S.slot_left hp
  right := S.slot_right hp
  bound := ⟨p.mu, fun w _ => (S.size_slot w hp.nonneg).trans_le (min_le_right ..)⟩

end Slot

section High

private lemma tangent {f : ℝ → ℝ} (conc : ∀ d, ∃ m, ∀ a, f a ≤ f d + (a-d)*m)
    {d r} (h : HasDerivWithinAt f r (Set.Ioi d) d) (a) :
    f a ≤ f d + (a-d)*r := by
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi] at h
  change Tendsto (fun t => slope f d t) _ _ at h
  simp_rw [slope_def_field] at h
  apply ge_of_tendsto ((h.const_mul (a-d)).const_add (f d))
  rcases le_or_gt a d with e|e
  · obtain ⟨m,g⟩ := conc d
    filter_upwards [self_mem_nhdsWithin] with t ht
    have s : (f t - f d)/(t-d) ≤ m :=
      (div_le_iff₀' (sub_pos.mpr ht)).mpr (sub_le_iff_le_add'.mpr (g t))
    exact (g a).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left s (sub_nonpos.mpr e)))
  · filter_upwards [Ioo_mem_nhdsGT e] with t ht
    obtain ⟨m,g⟩ := conc t
    rw [← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr ht.1)]
    have : 0 < t-d := sub_pos.mpr ht.1
    have : 0 < a-t := sub_pos.mpr ht.2
    linear_combination (t-d) * g a + (a-t) * g d

variable (S)

/-- Rank of triangle, with affine/product conventions for signed widths. -/
def num (p : Profile) (b a : ℝ) := a*b - cod (S.tri a b p)

omit [S.Local] [Gigs O] in
lemma num_size (p : Profile) {b : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) :
    S.num p b a = size (S.tri a b p) := by simp [num,cod,ha,hb]

variable {p : Profile} {d : ℝ} (hp : p.Phase S.F)
include hp

omit [Gigs O] in
lemma deriv (hw : 0 ≤ w) (d : ℝ) :
    HasDerivWithinAt (S.num p w) (size (S.above p d w)) (Set.Ioi d) d := by
  unfold num
  simp only [S.cod_tri _ _ hp.nonneg]
  have hx := S.rat_slot w hp
  have h := (((hasDerivAt_id d).hasDerivWithinAt).mul_const w).sub (hx.band_top.deriv d)
  rw [one_mul,high_tail hx,cod,S.dim_T,posPart_of_nonneg hw,sub_sub_cancel] at h
  exact h

omit [Gigs O] in
theorem above_support (d a : ℝ) (hw : 0 ≤ w) :
    S.num p w a ≤ S.num p w d + (a-d)*size (S.above p d w) := by
  refine tangent ?_ (S.deriv hp hw d) a
  intro d
  obtain ⟨r,g⟩ := S.ξ_support hp.nonneg w d
  unfold ξ at g
  refine ⟨r+p.mu,fun x => ?_⟩
  unfold num
  linear_combination g x

omit [Gigs O] in
theorem size_above (hd : p.nu < d) (hw : 0 ≤ w) :
    size (S.above p d w) ≤ p.mu + S.E p / (d-p.nu) := by
  rcases lt_or_ge p.mu w with e | h
  · rw [← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr hd)]
    have g := high_markov (S.rat_slot w hp) p.nu d (S.put_slot_nu w hp)
    rw [S.size_slot_of_le hp.nonneg e.le,S.cod_slot w hp.nonneg,
        posPart_of_nonneg (sub_nonneg.mpr e.le)] at g
    have h := S.fee_le hp e
    unfold fee at h
    unfold above
    linear_combination g + h
  · have hs : size (S.above p d w) ≤ dim (S.T w) := size_le _
    rw [S.dim_T, posPart_of_nonneg hw] at hs
    exact (hs.trans h).trans
      (le_add_of_nonneg_right (div_nonneg (S.E_nonneg hp) (sub_nonneg.mpr hd.le)))

theorem stable_above [H.TensorSlope O] (hd : p.nu < d) : S.Stable (S.above p d) := by
  have rat (w) := S.rat_slot w hp
  refine ⟨?_,?_,?_,⟨_, fun _ hw => S.size_above hp hd hw.le⟩⟩
  · intro w hw N
    exact (N.twin hw).high (S.sync_slot hp hw N) (rat _) d
  · intro w a c s N
    exact ceiling_res _ _ (fun _ => (ceiling_high (S.slot a p) d).plus free_bot)
      ((N.dup s).pure.upper (upper_high (rat _) d))
      ((S.slot_left hp s).mono le_rfl (le_high ..) le_rfl N)
  · intro w a c s N
    exact ceiling_res _ _ (fun _ => (ceiling_high (S.slot c p) d).plus' free_bot)
      ((N.dup s).pure.upper (upper_high (rat _) d))
      ((S.slot_right hp s).mono le_rfl le_rfl (le_high ..) N)

end High

/-! ### Double twin comparison -/

namespace Needle
variable (N : S.Needle 1)

variable {v b e : ℝ}

abbrev double (w v c e : ℝ) :=
  (N.frame w c).pair (N.frame v e)

abbrev rr (c e : ℝ) := pairPlus (N.k c) (N.k e)

theorem double_twin (hc : 0 < c) (he : 0 < e) :
    (N.double c e c e).Twin (N.rr c e) :=
  (N.twin hc).pair (N.twin he)

theorem double_compat_rect (hc : 0 < c) (he : 0 < e)
    {x : Cut (S.T c)} {y : Cut (S.T e)} (hx : S.Sync x) (hy : S.Sync y) :
    (N.double c e c e).Compatible (N.rr c e) (x ⊠ y) :=
  ((hx N).pair (N.twin he).bot).inf
    ((N.twin hc).bot.pair (hy N))

theorem double_compat_tri (hc : 0 < c) (he : 0 < e)
    {p : Profile} (hp : p.Phase S.F) :
    (N.double c e c e).Compatible (N.rr c e) (S.tri c e p) := by
  rw [← S.panel_gen hp hc]
  apply (N.double_twin hc he).iSup
  exact fun i => N.double_compat_rect hc he (S.sync_slot i.hf hc) (S.sync_slot i.hg he)

end Needle

end Stage
end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
