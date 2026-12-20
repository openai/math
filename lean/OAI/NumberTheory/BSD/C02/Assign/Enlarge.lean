module
public import OAI.NumberTheory.BSD.C02.Assign.Result
import OAI.NumberTheory.BSD.C02.Assign.Split
import OAI.NumberTheory.BSD.C02.Backup.Pairs
import OAI.NumberTheory.HeckeWeil.AR.Tits

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Assign
open HeckeWeil AR Filter
open scoped Topology

section
variable {X Y : Type*} [WBT X] [WBT Y]

/-- Measure directional clipping loss in coordinates, possibly after a
change of base point. -/
private theorem tends_clip (f : X → Y) (isom : Isometry f)
    (fi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (fs : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (ft : ∀ x r, f (shift x r) = shift (f x) r)
    (x : ℝ → X) {b : Tits Y} (h : Heads (fun r => f (x r)) b) (M : ℝ) :
    Tendsto (fun r => dist (x r) (clip (x r) (-(M*r)) (M*r)) / r) atTop
      (𝓝 (dist b (clip b (-M) M))) := by
  have z := heads_const (f 0)
  refine (h.dist ((h.inf (z.shift M)).sup (z.shift (-M)))).congr (fun r => ?_)
  rw [← isom.dist_eq (x r)]
  unfold clip anchor
  rw [fs, fi, ft, ft, mul_neg, mul_comm M]

private theorem clip_approx (x : Tits X) {M ε : ℝ} (hM : 0 < M)
    (h : dist x (clip x (-M) M) ≤ ε) :
    ∃ z, anchor (-M) ≤ z ∧ z ≤ anchor M ∧ dist (x 1) z ≤ ε := by
  have hm := inCap_clip x ((neg_nonpos.mpr hM.le).trans hM.le)
  refine ⟨clip x (-M) M 1, ?_, ?_, ?_⟩
  · simpa only [Tits.anchor_apply _ zero_le_one, one_mul] using Tits.le_iff.mp hm.1 1
  · simpa only [Tits.anchor_apply _ zero_le_one, one_mul] using Tits.le_iff.mp hm.2 1
  · simpa only [one_mul] using Tits.dist_le_iff.mp h 1 zero_lt_one

end

open G Profile Stamp RowWeb

variable {Site : Type} {C : Catalog Site} {L : C.kind → Slot}
  {I : Type} [Nonempty I] {ρ : Roster I}
  {A : palette C ρ}

namespace System.Voucher
variable {Ω : Type*} {W : Ω → RowWeb I C}
  [∀ ω, (W ω).TrayData] [∀ ω, (W ω).Trays]
  {S : System W ρ L} {X : S.Family A} {c : ℝ} (v : S.Voucher X c)

def raw : Paths W (v.q.D * v.q.tail.row) :=
  fun ω r => (W ω).ltensor (v.x ω r) (v.k ω r)

theorem raw_ok : ρ.allows (v.q.D * v.q.tail.row) :=
  ρ.mul v.q.allow (ρ.slot _)

theorem raw_vow : S.vow v.raw c := by
  have h := S.hv.tensor v.q.allow (ρ.slot _) v.vow
    (S.hv.of_test (ρ.slot _) v.dull.test)
  rw [add_zero] at h
  exact h

def insert (ω : Ω) (x : W ω 1 (v.q.D * v.q.tail.row)) :
    (front L A).Raw (W ω) :=
  (W ω).reindex v.q.fit ((W ω).pad _ x)

def target (ω : Ω) : Tits ((front L A).Raw (W ω)) where
  path r := v.insert ω (v.raw ω r)
  isRay := (W ω).isRay_move _ _ ((W ω).isRay_pad _ (S.hv.isRay v.raw_ok v.raw_vow ω))
  nonpos r hr := by
    unfold insert reindex
    rw [S.hv.nonpos v.raw_ok v.raw_vow ω r hr, pad_zero, move_zero]

theorem target_eq (ω : Ω) (r : ℝ) :
    v.target ω r = v.q.body (v.x ω r) (v.k ω r) := rfl

theorem heads_target (ω : Ω) :
    Heads (fun r => val (X ω r)) (v.target ω) := by
  obtain ⟨b,hb⟩ := v.near ω
  exact (v.target ω).heads.of_bounded
    ((eventually_ge_atTop (0 : ℝ)).mono (fun r hr => hb r hr))

theorem size_target (ω : Ω) (r : ℝ) :
    size (v.target ω r) = size (v.raw ω r) :=
  (size_move ..).trans (size_pad ..)

theorem len_target (ω : Ω) :
    len (X ω 1) = len (v.raw ω 1) := by
  let z := len ((front L A).form (S.P ω) 0)
  have h := (v.heads_target ω).len.sub
    ((tendsto_const_nhds (x := z)).div_atTop tendsto_id)
  rw [sub_zero] at h

  calc
    len (X ω 1) = len (v.target ω) :=
      tendsto_nhds_unique_of_eventuallyEq (Tits.heads (X ω)).len h
        (.of_forall fun r => sub_div _ z r)
    _ = len (v.raw ω 1) := (len_move ..).trans (len_pad ..)

include v in
theorem len_eq (ω ω' : Ω) : len (X ω 1) = len (X ω' 1) := by
  rw [v.len_target, v.len_target]
  exact S.hv.len_eq v.raw_ok v.raw_vow _ _ _

theorem raw_loss (ω : Ω) (M : ℝ) :
    Tendsto (fun r => dist (v.raw ω r) (clip (v.raw ω r) (-(M*r)) (M*r)) / r) atTop
      (𝓝 (dist (v.target ω) (clip (v.target ω) (-M) M))) := by
  refine tends_clip (v.insert ω) (Isometry.of_dist_eq fun _ _ =>
    (dist_move ..).trans (dist_pad ..)) ?_ ?_ ?_ (v.raw ω) (v.target ω).heads M
  · intro x y; unfold insert reindex; rw [pad_inf, move_inf]
  · intro x y; unfold insert reindex; rw [pad_sup, move_sup]
  · intro x r; unfold insert reindex; rw [pad_shift, move_shift]

include v in
theorem approx {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ ω, ∃ z, anchor (-M) ≤ z ∧ z ≤ anchor M ∧ dist (X ω 1) z ≤ ε := by
  obtain ⟨M,hM,h⟩ := S.hv.tight v.raw_ok v.raw_vow ε hε
  refine ⟨M, fun ω => ?_⟩
  let x : Tits ((S.P ω).Point A) := X ω
  have e : dist x (clip x (-M) M) = dist (v.target ω) (clip (v.target ω) (-M) M) :=
    tendsto_nhds_unique
      (tends_clip id isometry_id (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) x x.heads M)
      (tends_clip val isometry_val (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        x (v.heads_target ω) M)
  refine clip_approx x hM (e.trans_le (le_of_tendsto (v.raw_loss ω M) ?_))
  exact (eventually_gt_atTop (0 : ℝ)).mono fun r hr => (div_le_iff₀ hr).mpr (h ω r hr)

/-! ## Busemann correction -/

def correction (ω : Ω) : ℝ :=
  rayPair (v.target ω) ((front L A).form (S.P ω) 0)

theorem rayPair_eq (ω : Ω) (z : S.U ω A) :
    -rayPair (X ω) z = -rayPair (v.target ω) (val z) + v.correction ω := by
  let x : Tits ((S.P ω).Point A) := X ω
  have h := Heads.cocycle isometry_val x.heads (v.heads_target ω) z 0
  rw [rayPair_origin, sub_zero] at h
  change -rayPair x z = _
  rw [← h, sub_eq_add_neg, neg_add, neg_neg]
  rfl

theorem rayPair_form (ω : Ω) (z : W ω 1 (front L A).bill) :
    rayPair (v.target ω) ((front L A).form (S.P ω) z) =
      rayPair (fun r => source (W ω) (front L A).n.rack (v.x ω r) (v.k ω r))
        ((W ω).ltensor ((W ω).reindex v.q.iso.symm z) ((S.P ω).y (front L A).n)) := by
  have h : (v.target ω).path = _ := funext fun r =>
    (v.target_eq ω r).trans (v.q.body_source _ _)
  rw [h, v.q.form_seat]
  exact rayPair_move ..

def tail (ω : Ω) (r : ℝ) : W ω (front L A).n.rack v.q.tail.row :=
  (W ω).pad _ (v.k ω r)

abbrev root (ω : Ω) :=
  v.q.root (S.P ω)

theorem common_tail (r : ℝ) :
    S.common (K := v.q.tail) (fun ω => v.tail ω r) :=
  S.common_pad (v.dull.common r) _

theorem common_root :
    S.common (K := v.q.tail) v.root :=
  S.common_ltensor (S.hc.zero 1 v.q.K) (S.common_y _)

variable [∀ ω, (W ω).Orthogonal]

theorem sq_root (ω : Ω) (r : ℝ) :
    dist (v.target ω r) ((front L A).form (S.P ω) 0) ^ 2 =
      size (v.x ω r) ^ 2 + dist (v.tail ω r) (v.root ω) ^ 2 +
      2 * len (v.x ω r) * (len (v.tail ω r) - len (v.root ω)) := by
  rw [v.target_eq, v.q.form_root, v.q.body_eq]
  unfold reindex ltensor o
  rw [dist_move, dist_move, Orthogonal.sq, len_zero, sub_zero]
  rfl

theorem correction_eq (ω ω' : Ω) :
    v.correction ω = v.correction ω' := by
  unfold correction rayPair
  refine congrArg (limUnder atTop) (funext fun r => ?_)
  rw [v.size_target, v.size_target, v.sq_root, v.sq_root]
  rw [S.hv.size_eq v.raw_ok v.raw_vow ω ω',
    S.hv.size_eq v.q.allow v.vow ω ω', S.hv.len_eq v.q.allow v.vow ω ω',
    S.hc.dist_eq (v.common_tail r) v.common_root ω ω',
    S.hc.len_eq (v.common_tail r) ω ω', S.hc.len_eq v.common_root ω ω']

end System.Voucher

/-! ## Comparison and assembly -/

namespace System
open Sync

variable {P₀ : Type} [Fintype P₀] [Nonempty P₀] {ν : P₀ → ℝ} {M : Mesh ν}
  {W : M.Ω → RowWeb I C} [∀ ω, (W ω).TrayData] [∀ ω, (W ω).Trays]
  [∀ ω, (W ω).Orthogonal] (S : System W ρ L)

theorem compare (hc : Comparison W ρ S.common S.test S.vow M.Compare)
    {X : S.Family A} {c} (h : S.Quote X c) (m : Test A) :
    M.Compare (fun ω => -rayPair (X ω) (S.ray m ω 1)) c := by
  obtain ⟨v⟩ := h
  obtain ⟨z,hz,ze⟩ := S.tested_ray m
  let N := (front L A).n
  have raw := hc N.rack v.q.allow v.q.K N.slot v.x c
    (fun ω r => (W ω).reindex v.q.iso.symm (z ω r)) v.k
    (fun ω => (S.P ω).y N) v.vow
    (S.ht.reindex (front L A).allow (ρ.mul v.q.allow (ρ.slot _)) v.q.iso.symm hz)
    v.dull.test (S.common_y N)
  let ω₀ : M.Ω := ⟨0, Classical.ofNonempty, Classical.ofNonempty⟩
  have add := (M.compare_add_const_iff _ (v.correction ω₀) _).mpr raw
  refine (congrArg (fun f => M.Compare f c) (funext fun ω => ?_)).mpr add
  rw [v.rayPair_eq, v.correction_eq ω ω₀, (val_rep _).same (ze ω 1), v.rayPair_form]

omit [Fintype P₀] [Nonempty P₀] in
@[implicit_reducible]
def persona : Persona M (palette C ρ) where
  W := S.U
  Quote := S.Quote

theorem valid (hc : Comparison W ρ S.common S.test S.vow M.Compare) :
    S.persona.Valid where
  test := S.quote_ray
  ten h j := Quote.tensor (S := S) h j
  dilation := Quote.dilation
  nonneg := Quote.nonneg
  len_eq := by
    rintro A X c ⟨v⟩
    exact v.len_eq
  approx := by
    rintro A X c ⟨v⟩
    exact v.approx
  compare := S.compare hc

theorem issued [∀ ω, (W ω).Windowed]
    (hc : Comparison W ρ S.common S.test S.vow M.Compare)
    (Y : ∀ k ω, W ω (.single k) (L k).row)
    (hy : ∀ ω k, (S.P ω).y (.single L k) = Y k ω) :
    Issued W S.common S.test S.vow L Y S.persona
      (fun ω => (S.P ω).reads ρ (fun k => Y k ω) (hy ω)) where
  valid := S.valid hc
  windows ω := inferInstanceAs (Windows (S.U ω))
  plain h _ _ := quote_plain (S := S) h
  solo j K Z _ ht hk := quote_solo (S := S) j K Z ⟨ht,hk⟩

end System

end OAI.NumberTheory.BSD.C02.Assign

namespace OAI.NumberTheory.BSD.C02.Assign

public theorem enlarge : Enlarge where
  obtain_system W _ _ _ _ ρ common test vow hc ht hv hcmp L Y hy := by
    obtain ⟨P,hP,hY⟩ := exists_profiles (L := L) W common hc Y hy
    let S : System W ρ L := ⟨common, test, vow, P, hc, ht, hv, hP⟩
    exact ⟨_, _, S.issued hcmp Y (fun ω k => hY k ω)⟩

end OAI.NumberTheory.BSD.C02.Assign
