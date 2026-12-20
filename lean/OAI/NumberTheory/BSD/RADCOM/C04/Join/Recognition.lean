module
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Paired
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Join.FlagConeMetric
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeExist
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.StrictCutAPI

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Join
open Lift OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

section MomentComparison

variable [StrikeAPI] {X Y : Type*} [BTCone X] [BTCone Y] [LawTheory X] [LawTheory Y]
variable {x y : X} {x' y' : Y}

omit [StrikeAPI] in
private lemma sq_eq (h : displ x' y' = displ x y) :
    dist x' y' ^ 2 = dist x y ^ 2 := by
  rw [← area_bt, ← area_bt, ← displ_area, ← displ_area, h]

omit [StrikeAPI] in
private lemma norm_eq (h : displ 0 x' = displ 0 x) :
    size x' ^ 2 = size x ^ 2 := by
  rw [← dist_origin_left, ← dist_origin_left]
  exact sq_eq h

omit [StrikeAPI] in
private lemma len_eq (h : displ 0 x' = displ 0 x) :
    len x' = len x := by
  have g : len x' - len (0:Y) = len x - len (0:X) := by
    rw [← displ_mean, ← displ_mean, h]
  simpa using g

private lemma dominance (hr : rate Y = rate X)
    (hm : len y' - len x' = len y - len x) (hc : ∀ t, call x' y' t ≤ call x y t) :
    displ x' y' = displ x y ∨ dist x' y' ^ 2 < dist x y ^ 2 := by
  rw [← area_bt, ← area_bt, ← displ_area, ← displ_area]
  exact strike_dominance (displ_sq ..) (displ_sq ..)
    (by rw [displ_mass, displ_mass, hr])
    (by rw [displ_mean, displ_mean, hm])
    (fun t => by rw [displ_call, displ_call]; exact hc t)

private lemma recognize (hx : displ 0 x' = displ 0 x) (hy : displ 0 y' = displ 0 y)
    (hs : ∀ t, call 0 (cadd x' y') t ≤ call 0 (cadd x y) t)
    (hj : ∀ t, len (shift x' t ⊔ y') ≤ len (shift x t ⊔ y)) :
    len (x' ⊔ y') = len (x ⊔ y) := by
  have hr : rate Y = rate X := by rw [← displ_mass 0 x', ← displ_mass 0 x, hx]
  have hs' : size (cadd x' y') ^ 2 ≤ size (cadd x y) ^ 2 := by
    rw [← dist_origin_left, ← dist_origin_left]
    rcases dominance hr (by simp [len_eq hx, len_eq hy]) hs with h|h
    · exact (sq_eq h).le
    · exact h.le
  rw [size_sq_cadd, size_sq_cadd, norm_eq hx, norm_eq hy] at hs'
  have hsq : dist x y ^ 2 ≤ dist x' y' ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq, norm_eq hx, norm_eq hy]
    exact sub_le_sub le_rfl (le_of_add_le_add_left hs')
  have hc (t) : call x' y' t ≤ call x y t := by
    rw [call, call, gap_eq_sup, gap_eq_sup, len_shift, len_shift, len_eq hx, hr,
      sup_comm, sup_comm y]
    exact sub_le_sub_right (hj t) _
  have hd := (dominance hr (by rw [len_eq hx, len_eq hy]) hc).resolve_right hsq.not_gt
  have h : call x' y' 0 = call x y 0 := by rw [← displ_call, ← displ_call, hd]
  rw [call_zero, call_zero, gap_eq_sup, gap_eq_sup, len_eq hx, sup_comm, sup_comm y] at h
  exact sub_left_inj.mp h

end MomentComparison

namespace Trial

variable {ι κ : Type} [FlagTheory.{1}]
variable {l : Filter ι} {k : ι → κ} {T : Trial l k}

/-- Limit setting. -/
structure Model (T : Trial l k) where
  sound : T.Sound
  L : Type 1
  R : Type 1
  [rankL : RankLat L]
  [rankR : RankLat R]
  c : T.LeftCone L
  d : T.RightCone R

attribute [instance] Model.rankL Model.rankR

namespace Model

variable (M : Model T)

abbrev B (x : T.Test) : Prop := RankCone.Uniform l (fun i => x (k i))

abbrev F (x : T.Test) := T.left M.c x

def S (x : T.Test) : OAI.NumberTheory.ShaFiniteness.F M.R :=
  Classical.epsilon fun z => ∀ ⦃a b : ℝ⦄, T.bounds x a b → T.right M.d x a b = z

variable [l.NeBot] {x y : T.Test} {a b a' b' : ℝ}

include M in
lemma roll_uniform (h : T.bounds x a b) : RankCone.Uniform l (T.roll x a b) :=
  ⟨_, _, .of_forall (T.bounds_roll (M.sound.le h))⟩

lemma le_of_ALE {x y : ∀ i, OAI.NumberTheory.ShaFiniteness.F (T.R' i)} (hx : RankCone.Uniform l x) (hy : RankCone.Uniform l y)
    (h : (fun i => gap (x i) (y i) / len (T.C i)) ≤ᵃ[l] (fun _ => 0)) :
    M.d.limF x ≤ M.d.limF y := by
  rw [← gap_eq_zero]
  apply le_antisymm _ (gap_nonneg ..)
  simp_rw [div_eq_inv_mul] at h
  exact h.le (M.d.tendsto_gap_limF hx hy) tendsto_const_nhds

lemma unique (h : T.bounds x a b) (h' : T.bounds x a' b') :
    T.right M.d x a b ≤ T.right M.d x a' b' :=
  M.le_of_ALE (M.roll_uniform h) (M.roll_uniform h') (M.sound.gap_roll h h')

lemma S_eq (h : T.bounds x a b) : M.S x = M.d.limF (T.roll x a b) :=
  (Classical.epsilon_spec
    (p := fun z => ∀ ⦃a b : ℝ⦄, T.bounds x a b → T.right M.d x a b = z)
    ⟨_, fun _ _ h' => (M.unique h' h).antisymm (M.unique h h')⟩ h).symm

lemma cap (h : T.bounds x a b) : InCap a b (M.S x) := by
  rw [M.S_eq h]
  exact M.d.inCap_limF (.of_forall (T.bounds_roll (M.sound.le h)))

lemma len_le (hx : B x) : len (M.S x) ≤ len (M.F x) := by
  obtain ⟨_,_,h⟩ := hx
  rw [M.S_eq h]
  have hle := M.sound.len_bound h
  simp_rw [div_eq_inv_mul] at hle
  exact hle.le (M.d.tendsto_len_limF (M.roll_uniform h)) (M.c.tendsto_len_limF' ⟨_,_,h⟩)

lemma call_le (hx : B x) (t : ℝ) : call 0 (M.S x) t ≤ call 0 (M.F x) t := by
  obtain ⟨_,_,h⟩ := hx
  rw [M.S_eq h, ← M.c.limF_zero, ← M.d.limF_zero]
  have hle := M.sound.call_bound h t
  simp_rw [div_eq_inv_mul] at hle
  exact hle.le (M.d.tendsto_call_limF RankCone.uniform_zero (M.roll_uniform h) t)
    (M.c.tendsto_call_limF' RankCone.uniform_zero ⟨_,_,h⟩ t)

lemma S_super (hx : B x) (hy : B y) :
    cadd (M.S x) (M.S y) ≤ M.S (fun n => cadd (x n) (y n)) := by
  obtain ⟨_,_,h⟩ := hx
  obtain ⟨_,_,g⟩ := hy
  rw [M.S_eq h, M.S_eq g, M.S_eq (bounds.sum h g),
    ← M.d.limF_cadd (M.roll_uniform h) (M.roll_uniform g)]
  exact M.le_of_ALE ((M.roll_uniform h).cadd (M.roll_uniform g))
    (M.roll_uniform (bounds.sum h g)) (M.sound.roll_super h g)

lemma S_anchor (t : ℝ) : M.S (fun _ => anchor t) = anchor t :=
  let h := M.cap (T.bounds_anchor (t := t) le_rfl le_rfl)
  h.2.antisymm h.1

lemma S_shift_le (hx : B x) (t : ℝ) :
    shift (M.S x) t ≤ M.S (fun n => shift (x n) t) := by
  simpa only [M.S_anchor, cadd_anchor] using
    M.S_super hx (y := fun _ => anchor t) (RankCone.uniform_anchor t)

lemma S_shift (hx : B x) (t : ℝ) :
    M.S (fun n => shift (x n) t) = shift (M.S x) t := by
  refine le_antisymm ?_ (M.S_shift_le hx t)
  simpa using shift_mono t (M.S_shift_le (x := fun n => shift (x n) t) (hx.shift t) (-t))

lemma S_dil (hx : B x) {t : ℝ} (ht : 0 ≤ t) :
    M.S (fun n => dil t (x n)) = dil t (M.S x) := by
  obtain ⟨_,_,h⟩ := hx
  rw [M.S_eq (bounds.rescale h ht), M.S_eq h, ← M.d.limF_dil (M.roll_uniform h)]
  apply M.d.limF_congr
  filter_upwards [M.sound.lift] with i hi
  unfold roll raw
  rw [similarity_dil (c := 1) hi.2 (fun _ _ => by rw [one_mul, hi.1.dist_eq]),
    dil_clip ht, dil_comm _ t, restr_dil]

lemma good_order (hx : T.Good x) (hy : B y) (h : ∀ᶠ i in l, x (k i) ≤ y (k i)) :
    M.S x ≤ M.S y := by
  obtain ⟨_,_,_,p,q⟩ := (show B x from hx.bounded).common hy
  rw [M.S_eq p, M.S_eq q, M.d.limF_le_iff (M.roll_uniform p) (M.roll_uniform q)]
  simpa only [div_eq_inv_mul] using hx.order p q h

lemma tendsto_sub (h : T.bounds x a b) (t : ℝ) :
    Tendsto (fun i =>
      gap (T.roll x a b i) (anchor t) / len (T.C i) - gap (x (k i)) (anchor t)) l
      (𝓝 (call 0 (M.S x) t - call 0 (M.F x) t)) := by
  simp_rw [div_eq_inv_mul]
  rw [M.S_eq h, ← M.c.limF_zero, ← M.d.limF_zero]
  exact (M.d.tendsto_call_limF RankCone.uniform_zero (M.roll_uniform h) t).sub
    (M.c.tendsto_call_limF' RankCone.uniform_zero ⟨_,_,h⟩ t)

variable [StrikeAPI]

lemma law (hx : T.Good x) :
    displ 0 (M.S x) = displ 0 (M.F x) := by
  apply displ_unique (displ_int ..)
  obtain ⟨_,_,h⟩ := hx.bounded
  intro t
  rw [displ_call]
  exact sub_eq_zero.mp (tendsto_nhds_unique (M.tendsto_sub h t) (hx.law h t))

omit [StrikeAPI] in
lemma good (hx : B x)
    (law : ∀ t, call 0 (M.S x) t = call 0 (M.F x) t)
    (order : ∀ y : T.Test, B y → (∀ᶠ i in l, x (k i) ≤ y (k i)) → M.S x ≤ M.S y) :
    T.Good x where
  bounded := hx
  law h t := by simpa only [law, sub_self] using M.tendsto_sub h t
  order h g hle := by
    have e := order _ ⟨_,_,g⟩ hle
    simp_rw [div_eq_inv_mul]
    rwa [M.S_eq h, M.S_eq g, M.d.limF_le_iff (M.roll_uniform h) (M.roll_uniform g)] at e

omit [StrikeAPI] in
lemma total_eq : rate (OAI.NumberTheory.ShaFiniteness.F M.R) = rate (OAI.NumberTheory.ShaFiniteness.F M.L) := by
  rw [rate_F, rate_F]
  apply tendsto_nhds_unique M.d.tendsto_total
  apply M.c.tendsto_total'.congr'
  filter_upwards [M.sound.mass, M.sound.rank] with i hi gi
  exact hi.trans (inv_mul_cancel₀ gi.ne').symm

include M

omit [StrikeAPI] in
lemma good_anchor (t : ℝ) : T.Good (fun _ => anchor t) := by
  apply M.good (RankCone.uniform_anchor _)
  · intro s
    unfold F left
    rw [M.S_anchor, M.c.limF_anchor, ← displ_call, ← displ_call]
    simp only [anchor, displ_shift_right, displ_self, M.total_eq]
  · intro y hy h
    obtain ⟨_,b,g⟩ := hy
    have k : T.bounds y t b := (h.and g).mono fun _ hi => ⟨hi.1, hi.2.2⟩
    rw [M.S_anchor]
    exact (M.cap k).1

lemma good_shift (hx : T.Good x) (t : ℝ) :
    T.Good (fun n => shift (x n) t) := by
  have hb : B x := hx.bounded
  apply M.good (hb.shift t)
  · intro s
    unfold F left
    rw [M.S_shift hb, M.c.limF_shift hb, ← displ_call, ← displ_call, displ_shift_right,
      displ_shift_right, M.law hx]
    rfl
  · intro y hy h
    have e := M.good_order (y := fun n => shift (y n) (-t)) hx (hy.shift (-t))
      (h.mono fun _ hi => by simpa using shift_mono (-t) hi)
    rw [M.S_shift hy] at e
    rw [M.S_shift hb]
    simpa using shift_mono t e

lemma good_dil (hx : T.Good x) {t : ℝ} (ht : 0 < t) :
    T.Good (fun n => dil t (x n)) := by
  have hb : B x := hx.bounded
  apply M.good (hb.dil t)
  · intro s
    have e : call 0 (M.S x) (s/t) = call 0 (M.F x) (s/t) := by
      rw [← displ_call, ← displ_call, M.law hx]
    unfold F left
    rw [M.S_dil hb ht.le, M.c.limF_dil hb]
    rw [← mul_div_cancel₀ s ht.ne', ← dil_zero t, ← dil_zero (X := OAI.NumberTheory.ShaFiniteness.F M.L) t,
      call_dil _ _ ht.le, call_dil _ _ ht.le, e]
    rfl
  · intro y hy h
    have e := M.good_order (y := fun n => dil t⁻¹ (y n)) hx (hy.dil t⁻¹)
      (h.mono fun _ hi => (dil_le_dil_iff ht).mp (by rw [dil_inv_dil ht]; exact hi))
    rw [M.S_dil hy (inv_nonneg.mpr ht.le), ← dil_le_dil_iff ht, dil_inv_dil ht] at e
    rwa [M.S_dil hb ht.le]

omit [StrikeAPI] in
lemma sup_S_le (hx : T.Good x) (hy : T.Good y) :
    M.S x ⊔ M.S y ≤ M.S (fun n => x n ⊔ y n) :=
  sup_le
    (M.good_order hx (RankCone.Uniform.sup hx.bounded hy.bounded) (.of_forall fun _ => le_sup_left))
    (M.good_order hy (RankCone.Uniform.sup hx.bounded hy.bounded) (.of_forall fun _ => le_sup_right))

omit [StrikeAPI] in
lemma F_sup (hx : T.Good x) (hy : T.Good y) :
    M.F (fun n => x n ⊔ y n) = M.F x ⊔ M.F y :=
  M.c.limF_sup hx.bounded hy.bounded

omit [StrikeAPI] in
lemma len_S_sup_le (hx : T.Good x) (hy : T.Good y) :
    len (M.S (fun n => x n ⊔ y n)) ≤ len (M.F x ⊔ M.F y) := by
  rw [← M.F_sup hx hy]
  exact M.len_le (RankCone.Uniform.sup hx.bounded hy.bounded)

lemma len_sup_S (hx : T.Good x) (hy : T.Good y) :
    len (M.S x ⊔ M.S y) = len (M.F x ⊔ M.F y) := by
  apply recognize (M.law hx) (M.law hy)
  · intro t
    have e : cadd (M.F x) (M.F y) = M.F (fun n => cadd (x n) (y n)) :=
      (M.c.limF_cadd hx.bounded hy.bounded).symm
    rw [e]
    refine le_trans ?_ (M.call_le (RankCone.Uniform.cadd hx.bounded hy.bounded) _)
    exact gap_mono (M.S_super hx.bounded hy.bounded) le_rfl
  · intro t
    have e : shift (M.F x) t = M.F (fun n => shift (x n) t) :=
      (M.c.limF_shift hx.bounded _).symm
    rw [e, ← M.S_shift hx.bounded t]
    exact (len_mono (M.sup_S_le (M.good_shift hx t) hy)).trans
      (M.len_S_sup_le (M.good_shift hx t) hy)

lemma S_sup (hx : T.Good x) (hy : T.Good y) :
    M.S (fun n => x n ⊔ y n) = M.S x ⊔ M.S y := by
  refine le_antisymm (gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg ..))) (M.sup_S_le hx hy)
  rw [gap_of_ge (M.sup_S_le hx hy), M.len_sup_S hx hy]
  exact sub_nonpos.mpr (M.len_S_sup_le hx hy)

lemma good_sup_of_call (hx : T.Good x) (hy : T.Good y)
    (h : ∀ t, call 0 (M.S x ⊔ M.S y) t = call 0 (M.F x ⊔ M.F y) t) :
    T.Good (fun n => x n ⊔ y n) := by
  apply M.good (RankCone.Uniform.sup hx.bounded hy.bounded)
  · rw [M.S_sup hx hy, M.F_sup hx hy]
    exact h
  · intro z hz e
    rw [M.S_sup hx hy]
    exact sup_le (M.good_order hx hz (e.mono fun _ hi => le_sup_left.trans hi))
      (M.good_order hy hz (e.mono fun _ hi => le_sup_right.trans hi))

omit [StrikeAPI] in
lemma F_anchor (t : ℝ) : M.F (fun _ => anchor t) = anchor t := M.c.limF_anchor t

lemma good_sup_anchor (hx : T.Good x) (t : ℝ) :
    T.Good (fun n => x n ⊔ anchor t) := by
  apply M.good_sup_of_call hx (M.good_anchor t)
  intro s
  rw [← displ_call, ← displ_call, M.F_anchor, M.S_anchor]
  simp only [anchor, displ_sup, M.law hx]

lemma good_sup (hx : T.Good x) (hy : T.Good y) :
    T.Good (fun n => x n ⊔ y n) := by
  apply M.good_sup_of_call hx hy
  intro t
  have e := M.len_sup_S hx (M.good_sup_anchor hy t)
  rw [M.S_sup hy (M.good_anchor t), M.F_sup hy (M.good_anchor t), M.S_anchor, M.F_anchor] at e
  change gap _ (anchor t) = gap _ (anchor t)
  rw [gap_eq_sup, gap_eq_sup, sup_assoc, sup_assoc, e, len_anchor, len_anchor, M.total_eq]

omit [StrikeAPI] in
lemma two (hx : B x) (hy : B y) :
    len (M.S x ⊓ 0) + len (M.S y ⊔ 0) ≤ len (M.F x ⊔ M.F y) := by
  obtain ⟨a,b,_,h,g⟩ := hx.common hy
  have h' := bounds.mono h (min_le_left a 0) (le_max_left b 0)
  have g' := bounds.mono g (min_le_left a 0) (le_max_left b 0)
  have p := M.roll_uniform h'
  have q := M.roll_uniform g'
  rw [M.S_eq h', M.S_eq g', ← M.d.limF_zero,
    ← M.d.limF_inf p RankCone.uniform_zero, ← M.d.limF_sup q RankCone.uniform_zero]
  unfold F left
  rw [← M.c.limF_sup hx hy]
  refine ALE.le ?_ ((M.d.tendsto_len_limF (p.inf RankCone.uniform_zero)).add
    (M.d.tendsto_len_limF (q.sup RankCone.uniform_zero))) (M.c.tendsto_len_limF' (hx.sup hy))
  intro ε hε
  simpa only [anchor_zero, gap_eq_sup, len_zero, sub_zero, div_eq_inv_mul, mul_add] using
    M.sound.two h' g' (min_le_right ..) (le_max_right ..) ε hε

def pairing : Pairing M.L M.R where
  Rel f g := ∃ x, T.Good x ∧ M.F x = f ∧ M.S x = g
  bounded := by
    rintro _ _ ⟨_, hx, rfl, rfl⟩
    obtain ⟨_,_,h⟩ := hx.bounded
    exact ⟨⟨_, _, M.c.inCap_limF h⟩, ⟨_, _, M.cap h⟩⟩
  law := by
    rintro _ _ ⟨_, hx, rfl, rfl⟩
    apply (len_strictCut_eq_iff_gap ..).mpr
    intro t
    change call 0 _ t = call 0 _ t
    rw [← displ_call, ← displ_call, M.law hx]
  const t := ⟨_, M.good_anchor t, M.F_anchor t, M.S_anchor t⟩
  rel_shift := by
    rintro _ _ ⟨_, hx, rfl, rfl⟩ t
    exact ⟨_, M.good_shift hx t, M.c.limF_shift hx.bounded t, M.S_shift hx.bounded t⟩
  rel_dil := by
    rintro _ _ _ ⟨_, hx, rfl, rfl⟩ ht
    exact ⟨_, M.good_dil hx ht, M.c.limF_dil hx.bounded _, M.S_dil hx.bounded ht.le⟩
  rel_sup := by
    rintro _ _ _ _ ⟨_, hx, rfl, rfl⟩ ⟨_, hy, rfl, rfl⟩
    exact ⟨_, M.good_sup hx hy, M.F_sup hx hy, M.S_sup hx hy⟩

lemma paired : T.Paired M.c M.d M.pairing where
  rel h := ⟨_, _, h, rfl, rfl⟩
  witness := by
    rintro _ _ ⟨_, hx, rfl, rfl⟩
    obtain ⟨a,b,h⟩ := hx.bounded
    have g := h.mono (neg_le.mp ((le_max_left (-a) b).trans (le_max_right 0 _)))
      ((le_max_right (-a) b).trans (le_max_right 0 _))
    exact ⟨_, _, le_max_left .., g, rfl, (M.S_eq g).symm⟩
  witness_nonneg := by
    rintro _ _ ⟨x, hx, rfl, rfl⟩ hp hq
    obtain ⟨a,b,h⟩ := hx.bounded
    have g : T.bounds (fun n => x n ⊔ anchor 0) 0 (max 0 b) := by
      filter_upwards [h] with i hi
      exact ⟨le_sup_right, sup_le (hi.2.trans (anchor_mono (le_max_right ..)))
        (anchor_mono (le_max_left ..))⟩
    refine ⟨_,_,le_max_left ..,g, (M.F_sup hx (M.good_anchor 0)).trans ?_,
      (M.S_eq g).symm.trans ((M.S_sup hx (M.good_anchor 0)).trans ?_)⟩
    · rw [M.F_anchor, anchor_zero, sup_eq_left.mpr hp]
    · rw [M.S_anchor, anchor_zero, sup_eq_left.mpr hq]
  one h := by
    unfold right
    rw [← M.S_eq h]
    simpa only [call_zero, gap_eq_sup, len_zero, sub_zero] using M.call_le ⟨_,_,h⟩ 0
  two := by
    rintro _ _ _ h _ _ ⟨_,hx,rfl,rfl⟩
    unfold right
    rw [← M.S_eq h]
    exact M.two ⟨_,_,h⟩ hx.bounded

end Model

public theorem Sound.exists_pairing [l.NeBot] [StrikeAPI]
    (S : T.Sound) {L R : Type 1} [RankLat L] [RankLat R] (c : T.LeftCone L) (d : T.RightCone R) :
    ∃ p, T.Paired c d p :=
  ⟨_, Model.paired ⟨S,L,R,c,d⟩⟩

namespace Sound
variable {U : Ultrafilter ι} [FreeUl U] {T : Trial U k}
variable (S : T.Sound)
include S

public theorem exists_left :
    ∃ (L : Type 1) (_ : RankLat L) (c : T.LeftCone L), Function.Surjective c.lim :=
  RankCone.exists_surjective' ⟨1, S.mass.mono fun _ h => h.le⟩

public theorem exists_right :
    ∃ (R : Type 1) (_ : RankLat R) (c : T.RightCone R), Function.Surjective c.lim :=
  RankCone.exists_surjective_rank
    (S.rank.mono fun _ h => inv_nonneg.mpr h.le)
    ⟨1, S.rank.mono fun _ h => (inv_mul_cancel₀ h.ne').le⟩

lemma model : Nonempty (Model T) :=
  let ⟨_,_,c,_⟩ := S.exists_left
  let ⟨_,_,d,_⟩ := S.exists_right
  ⟨⟨S,_,_,c,d⟩⟩

public theorem good_anchor (t : ℝ) :
    T.Good (fun _ => anchor t) := S.model.some.good_anchor t

variable [StrikeAPI] {x y : T.Test}

public theorem good_shift (hx : T.Good x) (t : ℝ) :
    T.Good (fun n => shift (x n) t) := S.model.some.good_shift hx t

public theorem good_dil (hx : T.Good x) {t : ℝ} (ht : 0 < t) :
    T.Good (fun n => dil t (x n)) := S.model.some.good_dil hx ht

public theorem good_sup (hx : T.Good x) (hy : T.Good y) :
    T.Good (fun n => x n ⊔ y n) := S.model.some.good_sup hx hy

end Sound

end Trial
end OAI.NumberTheory.BSD.RADCOM.C04.Join
