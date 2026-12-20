module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Calibration
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Rows

/-!
# Propagation of ray inclusions and contact
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Tape First Set OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {A B : Box} {w s t z : ℝ}

private lemma step {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (P : ℝ → Prop) (h0 : P 0)
    (h : ∀ c b, 0 ≤ c → c < b → b ≤ a → b - c ≤ δ → P c → P b) : P a := by
  obtain ⟨n,hn⟩ := exists_nat_ge (a / δ)
  suffices ∀ n : ℕ, ∀ b ∈ Icc 0 a, b ≤ n * δ → P b from
    this n a ⟨ha,le_rfl⟩ ((div_le_iff₀ hδ).mp hn)
  intro n
  induction n with
  | zero =>
    rintro b ⟨hb,-⟩ h
    rw [le_antisymm (by simpa using h) hb]
    exact h0
  | succ n ih =>
    rintro b ⟨hb,hba⟩ h'
    rcases le_or_gt b (n * δ) with hle|hlt
    · exact ih b ⟨hb,hba⟩ hle
    · apply h _ b (by positivity) hlt hba
      · rw [Nat.cast_succ] at h'
        linarith
      · exact ih _ ⟨by positivity,hlt.le.trans hba⟩ le_rfl

private lemma mesh {a d r ν τ : ℝ} (hr : 0 < r) (hν : 0 < ν) (hτ : r ≤ τ) (hz : z < ν * (τ*d)) :
    ∃ δ > 0, ∀ c b, b ≤ a → b - c ≤ δ →
      ∃ u < τ * (d+a-b), z < ν * (u - r * (a-c)) := by
  rw [← div_lt_iff₀' hν] at hz
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (div_pos (sub_pos.mpr hz) hr)
  refine ⟨δ,hδ,fun c b hb hbc => ?_⟩
  have : z / ν + r * (a-c) < τ * (d+a-b) := by
    linarith [(lt_div_iff₀ hr).mp (hbc.trans_lt hδ'),
      mul_le_mul_of_nonneg_right hτ (sub_nonneg.mpr hb)]
  obtain ⟨u,hu,hu'⟩ := exists_between this
  exact ⟨u,hu',(div_lt_iff₀' hν).mp (lt_sub_iff_add_lt.mpr hu)⟩

section
variable {M : WeightPlan} {d : Dim M}

open scoped Classical in
/-- Keep selected columns. -/
def columns (D : IMat d d) (S : ∀ k, Set (d.idx k)) : IMat d d :=
  fun k => Matrix.of fun i j => if j ∈ S k then D k i j else 0

lemma columns_univ (D : IMat d d) : columns D (fun _ => univ) = D := by
  ext; simp [columns]

lemma columns_int {D : IMat d d} {K : NF} {q} (h : D.IntegralAt K q) (S) :
    (columns D S).IntegralAt K q := by
  refine IMat.Covers.integralAt (.of_forall fun k i j => ?_) h
    ((IMat.integral_zero (d := d) (e := d)).integralAt _)
  rw [columns,Matrix.of_apply]
  split
  · exact .inl ⟨_,_,rfl⟩
  · exact .inr ⟨i,j,rfl⟩

end

namespace Page

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : Page T E ι} {v : T.Place}

lemma columns_slice (D : IMat p.dim p.dim) (r I Q S R) :
    (columns D S).mul (p.slice r I Q R) = (columns D (S ⊓ R)).mul (p.frame r I Q) := by
  ext k x y
  simp only [IMat.mul, Matrix.mul_apply, columns, slice, Matrix.of_apply, mask_apply,
    Pi.inf_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ S k <;> by_cases h' : j ∈ R k <;> simp [h,h']

variable {P Q : ι → E.Point KB} {i : ι}

/-- One-axis transition. -/
def turn (p : Page T E ι) (q : Nat.Primes) (P Q : ι → E.Point KB) (S : ∀ k, Set (p.dim.idx k)) :=
  (p.slice q Finset.univ P S).mul (p.unframe q Finset.univ Q)

lemma turn_cases (p : Page T E ι) (q) (e : ∀ j ≠ i, P j = Q j) (S k)
    (x y : (p.slot k).idx) (h : p.turn q P Q S k x y ≠ 0) :
    x ∈ S k ∧ (∀ j ≠ i, x.2 j = y.2 j) ∧
    p.turn q P Q S k x y =
      (jets T.K (P i) (p.deg k i) q * (jets T.K (Q i) (p.deg k i) q)⁻¹) (x.2 i) (y.2 i) := by
  simp only [turn, IMat.mul, slice, mask_mul, unframe, frame,
    Slot.inv_prod _ (p.ops_unit q _ Q k), ← Slot.prod_mul,
    ops, Finset.mem_univ, ↓reduceIte, mask_apply] at h ⊢
  by_cases hx : x ∈ S k
  swap; · simp [hx] at h
  rw [ite_eq_left hx, Slot.prod_apply] at h ⊢
  split at h
  case isFalse => contradiction
  rename_i he
  have aux (j) (hj : j ≠ i) (m) :
      jets T.K (P j) m q * (jets T.K (Q j) m q)⁻¹ = 1 := by
    rw [e j hj]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (jets_unit ..))
  have eq (j) (hj : j ≠ i) : x.2 j = y.2 j := by
    by_contra hn
    refine h (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    rw [aux j hj,Matrix.one_apply_ne hn]
  refine ⟨hx,eq,?_⟩
  rw [ite_eq_left he, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rfl
  intro j _ hj
  rw [aux j hj, eq j hj, Matrix.one_apply_eq]

variable {a b l : ℝ} {c : ι → ℝ}

omit [DecidableEq ι] in
private lemma position (hc : 0 < c i)
    {x y : ι → ℝ} (h : ∀ j ≠ i, x j = y j)
    (hx : (a,x) ∈ levelTest c s) (hy : (b,y) ∉ levelTest c t) :
    (t-s+a-b) / c i ≤ y i - x i := by
  simp only [mem_levelTest, not_lt] at hx hy
  rw [div_le_iff₀' hc, mul_sub, ← Finset.sum_eq_single_of_mem
    (f := fun j => c j * y j - c j * x j) i (Finset.mem_univ _), Finset.sum_sub_distrib]
  · linarith
  · intro j _ hj
    rw [h j hj, sub_self]

private lemma index {M d : ℝ} (hM : 0 < M) {m : ℕ} {j k : Fin m}
    (h : d ≤ Slot.mid M k - Slot.mid M j) :
    d * ((m : ℝ) / M) ≤ ((k.val - j.val : ℕ) : ℝ) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast j.pos
  rw [Slot.mid,Slot.mid, ← sub_div, le_div_iff₀ hm] at h
  refine le_trans ?_ (show (k.val : ℝ) - (j.val : ℝ) ≤ ((k.val - j.val : ℕ) : ℝ) by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show k.val ≤ k.val - j.val + j.val by omega))
  rw [← mul_div_assoc, div_le_iff₀ hM]
  linarith

lemma Germ.turn_bound [RowContact] (h : p.Germ v) (hP : ∀ j, P j ∈ E.rational T.K)
    (hQ : ∀ j, Q j ∈ E.rational T.K) (e : ∀ j ≠ i, P j = Q j)
    (hc : 0 < c i) {σ : Emb KB (some v.1)}
    (contact : E.contact (Emb.av σ) (P i - Q i) = l) (hl : 0 ≤ l)
    {u} (hu : u < (l / c i) * (t-s+a-b)) :
    ∀ᶠ k in limFilter, ∀ x y, y ∉ p.pick (levelTest c t) b k →
      ‖σ (p.turn v.1 P Q (p.pick (levelTest c s) a) k x y)‖ ≤ Real.exp (-u * n k) := by
  let d := (t-s+a-b) / c i
  have hd : u < l*d := hu.trans_eq (by unfold d; ring)
  have ht := (((h.tendsto i).div_const (p.span i)).const_mul d).const_mul l
  rw [div_self (h.pos i).ne', mul_one] at ht
  filter_upwards [ht.eventually (le_mem_nhds hd)] with k hk x y hy
  by_cases he : p.turn v.1 P Q (p.pick (levelTest c s) a) k x y = 0
  · simp [he,Real.exp_nonneg]
  obtain ⟨hx,hxy,eq⟩ := p.turn_cases v.1 e _ k x y he
  rw [eq]
  apply (RowContact.entry E (hP i) (hQ i) h.good (by simp) (Emb.av σ) ..).trans
  rw [Real.exp_le_exp, contact, neg_mul, neg_mul, neg_le_neg_iff]
  rw [div_right_comm, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (n_pos_real k)] at hk
  apply hk.trans
  apply mul_le_mul_of_nonneg_left (index (h.pos i) _) hl
  exact position hc (x := (p.slot k).ages x) (y := (p.slot k).ages y)
    (fun j hj => congrArg _ (hxy j hj)) hx hy

namespace Germ

variable [T.Valid] (h : p.Germ v)
include h

variable {g : T.Color}

lemma beta_zero [AngleAPI.{1,0}] (hw : 0 ≤ w) (I g z) :
    T.beta p.dim w (Band.box I 0) g v z = ⊥ := by
  have m : (I.box 0).mass = 0 := by simp [Box.mass]
  apply le_bot_iff.mp
  refine (T.beta_le p.dim hw (I.box 0) g v h.unram z).trans ?_
  rw [le_bot_iff, ← len_eq_zero, Arith.len_red', T.len_slot _ (m.trans_le hw), m, mul_zero, mul_zero]

local notation:max "act" M:arg => Pull.map (T.radial M w v z)
local notation "β" => (fun b => T.beta p.dim w (B.band.box b) g v z)

/-- Mesh argument: an input matrix D with the property that keeping columns
still excluded by the target at age b maps rays into a strictly earlier age
(b−δ or zero). Feeding through target frame lands in accumulated target rays. -/
lemma sweep [AngleAPI.{1,0}] (hw : Wide v.1 z w B) (ha : a ∈ Icc 0 B.h)
    (Q : ι → E.Point KB) {D : IMat p.dim p.dim} (hd : D.IntegralAt T.K v.1)
    (R : ℝ → ∀ k, Set (p.dim.idx k)) {δ} (hδ : 0 < δ)
    (exc : ∀ b c, 0 ≤ c → c < b → b ≤ a → b-c ≤ δ →
      ∀ S, act (columns D (S ⊓ (R b)ᶜ)) (β a) ≤ β c) :
    act (p.frame v.1 Finset.univ Q) (act D (β a)) ≤
      ⨆ b ∈ Ioc 0 B.h, p.ray w (B.band.box b) g v z Finset.univ Q (R b) := by
  let Y := ⨆ b ∈ Ioc 0 B.h, p.ray w (B.band.box b) g v z Finset.univ Q (R b)
  let P b := ∀ S, act (columns D S) (β a) ≤ β b →
    act (p.frame v.1 Finset.univ Q) (act (columns D S) (β a)) ≤ Y
  suffices H : P a by
    specialize H (fun _ => univ)
    rw [columns_univ] at H
    exact H (T.radial_beta v h.unram (hw.shrink ha.2).gt hd g)
  apply step ha.1 hδ P
  · intro S hS
    have eq0 : β 0 = ⊥ := h.beta_zero (B.mass_nonneg.trans hw.fit) ..
    rw [le_bot_iff.mp (hS.trans eq0.le), Pull.map_bot]
    exact bot_le
  intro c b hc hcb hb hbc ih S hS
  rw [← p.slice_add _ _ _ (R b)]
  refine (T.radial_add v (p.slice_int ..) (p.slice_int ..) ..).trans (sup_le ?_ ?_)
  · exact ((T.radial ..).map_mono hS).trans
      (le_iSup₂_of_le b ⟨hc.trans_lt hcb,hb.trans ha.2⟩ le_rfl)
  · rw [← T.radial_mul v (columns_int hd S) (p.slice_int ..), columns_slice,
      T.radial_mul v (columns_int hd _) (p.frame_int ..)]
    exact ih _ (exc b c hc hcb hb hbc S)

variable [AngleAPI.{1,0}]

lemma contact_ray [RowContact] (hw : Wide v.1 z w B)
    (ha : a ∈ Icc 0 B.h)
    (hP : ∀ j, P j ∈ E.rational T.K) (hQ : ∀ j, Q j ∈ E.rational T.K)
    (e : ∀ j ≠ i, P j = Q j)
    {σ : Emb KB (some v.1)} (ext : T.Extends v g σ)
    (contact : E.contact σ.av (P i - Q i) = l)
    (hc : 0 < c i) (price : logPrime v.1 ≤ l / c i)
    (hz : z < B.nuLo * ((l / c i) * (t - s))) :
    p.ray w (B.band.box a) g v z Finset.univ P (p.pick (levelTest c s) a) ≤
      ⨆ b ∈ Ioc 0 B.h, p.ray w (B.band.box b) g v z Finset.univ Q (p.pick (levelTest c t) b) := by
  let M := p.turn v.1 P Q (p.pick (levelTest c s) a)
  have hm : M.IntegralAt T.K v.1 :=
    (p.slice_int ..).mul (p.unframe_int h.good ..)
  have eq : M.mul (p.frame v.1 Finset.univ Q) =
      p.slice v.1 Finset.univ P (p.pick (levelTest c s) a) := by
    unfold M turn
    rw [IMat.mul_assoc, unframe_mul, IMat.mul_one]
  rw [ray, ← eq, T.radial_mul v hm (p.frame_int ..)]
  obtain ⟨δ,hδ,H⟩ := mesh (a := a) (logPrime_pos _) B.nuLo_pos price hz
  apply h.sweep hw ha _ hm _ hδ
  intro b d hd hdb hb hbd S
  obtain ⟨u,hu,hu'⟩ := H d b hb hbd
  refine T.radial_beta_deep v h.unram (hw.shrink ha.2).gt (B' := B.band.box d) rfl
    (max_le_max (hdb.le.trans hb) le_rfl) (columns_int hm _) ext (s := u) ?_ ?_
  · have hl : 0 ≤ l := contact ▸ E.contact_nonneg ..
    filter_upwards [h.turn_bound hP hQ e hc contact hl hu] with k hk x y
    rw [columns,Matrix.of_apply]
    split
    · rename_i hy
      exact hk x y hy.2
    · simp [Real.exp_nonneg]
  · rw [Band.h_box,Band.h_box,max_eq_left ha.1,max_eq_left hd]
    exact hu'

omit [AngleAPI] in
lemma ray_after (hc : 0 ≤ c) (hs : s ≤ a) (P g w B z) :
    p.ray w B g v z Finset.univ P (p.pick (levelTest c s) a) = ⊥ := by
  have none (k) : p.pick (levelTest c s) a k = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx =>
      (mem_levelTest.mp hx).not_ge (hs.trans (le_add_of_nonneg_right
        (bill_nonneg hc (fun j => ((p.slot k).ages_indoor h.pos x j).1.le))))
  have e : p.slice v.1 Finset.univ P (p.pick (levelTest c s) a) = 0 := by
    funext k
    rw [slice, none, mask_empty]
    rfl
  rw [ray,e,T.radial_zero]

lemma cross_ray (hA : Wide v.1 z w A) (hB : Wide v.1 z w B)
    (ha : a ∈ Ioc 0 A.h) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ B.h)
    {k : ℤ} (e : A.band.translate (k * logPrime v.1) = B.band)
    (hz : z ≤ logPrime v.1 * min A.nuLo B.nuLo * (t - s))
    (P) (c : ι → ℝ) (g) :
    p.ray w (A.band.box a) g v z Finset.univ P (p.pick (levelTest c s) a) ≤
      ⨆ b ∈ Ioc 0 B.h, p.ray w (B.band.box b) (T.frob v ^ (-k) * g) v z
        Finset.univ P (p.pick (levelTest c t) b) := by
  let b := a + (t - s)
  have ab : a ≤ b := le_add_of_nonneg_right (sub_nonneg.mpr hst)
  have hb : b ∈ Ioc 0 B.h := ⟨ha.1.trans_le ab, by unfold b; linarith⟩
  refine le_iSup₂_of_le b hb ?_
  have pick : p.pick (levelTest c s) a = p.pick (levelTest c t) b := by
    ext
    simp only [Page.pick, mem_ofPred_eq, mem_levelTest, b]
    constructor <;> intro <;> linarith
  rw [pick]
  apply (T.radial ..).map_mono
  rw [← T.red_slot _ v h.unram (hA.shrink ha.2).active,
    ← T.red_slot _ v h.unram (hB.shrink hb.2).active]
  apply T.red_slot_cross _ v h.unram (hB.shrink hb.2).active _ (max_le_max ab le_rfl)
  · rw [Band.h_box,Band.h_box,max_eq_left hb.1.le,max_eq_left ha.1.le,
      show b - a = t-s by unfold b; ring]
    exact hz
  · exact e

variable [JetRowThm] {P Q : Labels T E ι} {C D : Set T.Color}

lemma compare (hwA : A.h * logPrime v.1 ≤ w) (hwB : B.h * logPrime v.1 ≤ w)
    (hP : Named T P) (hQ : Named T Q) (hc : 0 ≤ c)
    (hyp : ∀ Z, Z < z → ∀ W, Wide v.1 Z W A → Wide v.1 Z W B → ∀ g ∈ C,
      ∀ a ∈ Ioc 0 A.h, a < s → ∃ g' ∈ D,
        p.ray W (A.band.box a) g v Z Finset.univ (P g) (p.pick (levelTest c s) a) ≤
        ⨆ b ∈ Ioc 0 B.h, p.ray W (B.band.box b) g' v Z Finset.univ
          (Q g') (p.pick (levelTest c t) b)) :
    (p.A w).red v z (p.level w A C P c s) ≤
      (p.A w).red v z (p.level w B D Q c t) := by
  apply Arith.red_le_endpoint
  intro Z h0 hZ
  obtain ⟨W,hW,hA,hB⟩ := ((eventually_ge_atTop w).and
    ((wide v.1 h0.le A).and (wide v.1 h0.le B))).exists
  have hu := lower_levelTest hc s
  have hv := lower_levelTest hc t
  rw [level,level, ← h.drop_red_event hwA hW C hP (desc hu),
    ← h.drop_red_event hwB hW D hQ (desc hv)]
  apply Pull.map_mono
  rw [h.red_rays hA C hP hu (readsOnly_all _), h.red_rays hB D hQ hv (readsOnly_all _)]
  refine iSup₂_le fun g hg => iSup₂_le fun a ha => ?_
  rcases le_or_gt s a with hsa|has
  · rw [h.ray_after hc hsa]
    exact bot_le
  obtain ⟨g',m,r⟩ := hyp Z hZ W hA hB g hg a ha has
  exact le_iSup₂_of_le g' m r

lemma cross (hwA : A.h * logPrime v.1 ≤ w) (hwB : B.h * logPrime v.1 ≤ w)
    (hP : Named T P) (hQ : Named T Q) (hc : 0 ≤ c) (hst : s ≤ t) (ht : t ≤ B.h)
    {k : ℤ} (e : A.band.translate (k * logPrime v.1) = B.band)
    (maps : ∀ g ∈ C, T.frob v ^ (-k) * g ∈ D)
    (same : ∀ g ∈ C, P g = Q (T.frob v ^ (-k) * g))
    (hz : 0 < s → z ≤ logPrime v.1 * min A.nuLo B.nuLo * (t - s)) :
    (p.A w).red v z (p.level w A C P c s) ≤
      (p.A w).red v z (p.level w B D Q c t) := by
  refine h.compare hwA hwB hP hQ hc fun Z hZ W hA hB g hg a ha hs =>
    ⟨_,maps g hg,?_⟩
  rw [same g hg]
  exact h.cross_ray hA hB ha hs.le hst ht e
    (hZ.le.trans (hz (ha.1.trans hs))) _ c g

lemma contact [RowContact] (hwA : A.h * logPrime v.1 ≤ w) (hwB : B.h * logPrime v.1 ≤ w)
    (e : A.band = B.band)
    (hP : Named T P) (hQ : Named T Q) (hc : 0 ≤ c) (hs : s ≤ B.h)
    (same : ∀ g ∈ C, ∀ j ≠ i, P g j = Q g j)
    (ct : ∀ g ∈ C, ∃ σ : Emb KB (some v.1),
      T.Extends v g σ ∧ E.contact σ.av (P g i - Q g i) = l)
    (hi : 0 < c i) (price : logPrime v.1 ≤ l / c i)
    (hz : 0 < s → z ≤ B.nuLo * ((l / c i) * (t - s))) :
    (p.A w).red v z (p.level w A C P c s) ≤
      (p.A w).red v z (p.level w B C Q c t) := by
  refine h.compare hwA hwB hP hQ hc fun Z hZ W _ hB g hg a ha has => ⟨g,hg,?_⟩
  obtain ⟨σ,hσ,hc⟩ := ct g hg
  rw [e]
  exact h.contact_ray hB ⟨ha.1.le,has.le.trans hs⟩ (hP g) (hQ g) (same g hg)
    hσ hc hi price (hZ.trans_le (hz (ha.1.trans has)))

end Germ
end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
