module
public import OAI.NumberTheory.BSD.C04.E.Vertical
public import OAI.NumberTheory.BSD.C04.E.JetAlg
import OAI.NumberTheory.BSD.C02.Entropy.PageOps
import OAI.NumberTheory.BSD.C02.Tape.HubOps
import OAI.NumberTheory.BSD.C04.Down.Flag

/-!
# Vertical jet specialization and pricing

Includes the generic construction, cost and crossing parts of `VDownAPI`.
For independence and contact we prepare the formula `Hub.spec_vdown`
for specialization in active widths.

The mechanism is an exactness lemma about specialization. For an increasing
family of cuts, take parts cut out by projections; suppose the projections
are commuting idempotents preserving the cuts. The sup of the parts specializes
as the sup of the corresponding parts of the specializations.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02
open Filter ShaFiniteness Stage.Obj HeckeWeil.Ent HeckeWeil.AR


private lemma Pages.spec_iSup_mask {s : HeckeWeil.Ent.Scale} {ι : Type} {ν : ι → ℝ}
    (P : Pages s ν) (v : ι) (d : ℝ) {A : Reg s}
    {T : Type} [LinearOrder T] {U : T → P.G.Cut A} (hu : Monotone U)
    (f : T → Value A A) (hq : ∀ i, Quasi (f i))
    (hf : ∀ i j, (P.G.map (f i)).map (U j) ≤ U j)
    (hc : ∀ i j, (P.G.map (f i)).comp (P.G.map (f j)) =
      (P.G.map (f j)).comp (P.G.map (f i)))
    (hi : ∀ i, (P.G.map (f i)).comp (P.G.map (f i)) = P.G.map (f i)) :
    P.spec v d (⨆ i, (P.G.map (f i)).map (U i)) =
      ⨆ i, ((P.L v d).map (f i)).map (P.spec v d (U i)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ P.spec_map_le v d _ (le_iSup_of_le i le_rfl))
  let S (t : Finset T) := ⨆ i ∈ t, (P.G.map (f i)).map (U i)
  have hS : Monotone S := fun _ _ h ↦ iSup_mono fun _ ↦ iSup_mono' fun h' ↦ ⟨h h',le_rfl⟩
  rw [iSup_eq_iSup_finset]
  refine le_of_tendsto' (((P.continuous_spec v d A).tendsto _).comp
    (tendsto_atTop_iSup hS)) ?_
  intro t
  change P.spec v d (S t) ≤ _
  induction t using Finset.induction_on_max with
  | empty => simp [S]
  | insert i t hit ih =>
    have h₁ : S (insert i t) ≤ U i := by
      refine iSup₂_le fun j hj ↦ (hf j j).trans (hu ?_)
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact le_rfl
      · exact (hit j hj).le
    have h₂ : ((P.L v d).map (Value.id A - f i)).map
        (P.spec v d (S (insert i t))) ≤ P.spec v d (S t) := by
      refine P.spec_map_le v d _ ?_
      rw [P.G.map_sub .id (hq i), P.G.map_id, Hom.gc]
      refine iSup₂_le fun j hj ↦ ?_
      rintro _ ⟨x,hx,rfl⟩
      change P.G.map (f j) x - ((P.G.map (f i)).comp (P.G.map (f j))) x ∈ S t
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [hi,sub_self]; exact (S t).zero_mem
      rw [hc, Hom.comp_apply, ← map_sub]
      have hix : P.G.map (f i) x ∈ U j := hf i j ((P.G.map _).map_mem hx)
      have hjS : (P.G.map (f j)).map (U j) ≤ S t := le_iSup₂_of_le j hj le_rfl
      exact hjS ((P.G.map _).map_mem ((U j).sub_mem hx hix))
    rw [(P.L v d).map_sub .id (hq i), (P.L v d).map_id] at h₂
    intro x hx
    rw [← sub_add_cancel x ((P.L v d).map (f i) x)]
    refine Cut.add_mem _ (ih (h₂ (Hom.map_mem _ hx))) ?_
    exact le_iSup (fun j ↦ ((P.L v d).map (f j)).map (P.spec v d (U j))) i
      (((P.L v d).map _).map_mem (P.spec_mono v d h₁ hx))

open RankCircuits

variable {s : Scale} {X : Coord s}

namespace Tbl

lemma price_diag_self (K : NF) (w : ℝ) (p : ∀ n, X n → Prop) :
    (diag X ℂ p).Price K (w - w) := by
  rw [sub_self]; exact price_diag K p

lemma diag_mul_diag (p q : ∀ n, X n → Prop) :
    (diag X ℂ p).mul (diag X ℂ q) = diag X ℂ (fun n i ↦ p n i ∧ q n i) := by
  classical
  ext n i j
  rw [diag_mul_apply]
  simp [diag_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all

end Tbl

end OAI.NumberTheory.BSD.C02

namespace OAI.NumberTheory.BSD.Box
open RankCircuits C02

abbrev subHeight (B : Box) (t : Set.Ioo 0 B.h) : Box := ⟨B.band,t,t.prop.1⟩

variable (B : Box)

lemma subHeight_mono : Monotone B.subHeight := fun _ _ h ↦ ⟨le_rfl,h⟩

lemma subHeight_le (t : Set.Ioo 0 B.h) : B.subHeight t ≤ B := ⟨le_rfl,t.prop.2.le⟩

lemma subHeight_enough (t : Set.Ioo 0 B.h)
    {p : Nat.Primes} {k : ℕ} {d : ℝ} (he : Enough p k B d) :
    Enough p k (B.subHeight t) d :=
  lt_of_le_of_lt (add_le_add_left t.prop.2.le _) he

end OAI.NumberTheory.BSD.Box

namespace OAI.NumberTheory.BSD.C02.Hub
open Filter ShaFiniteness Stage.Obj HeckeWeil.AR RankCircuits

variable [CellAPI] [RepAPI] {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K)
  {X : Coord s} {w : ℝ} {B : Box} {c : Tint}

omit [CellAPI] [RepAPI] in
private lemma act_diag_mul (w : ℝ) (p q : ∀ n, X n → Prop) :
    (H.act w w (Tbl.diag X ℂ q)).comp (H.act w w (Tbl.diag X ℂ p)) =
      H.act w w (Tbl.diag X ℂ (fun n i ↦ p n i ∧ q n i)) := by
  rw [← H.act_mul w (Tbl.price_diag K p).intg (Tbl.price_diag_self K w q),
    Tbl.diag_mul_diag]

private lemma spec_diagonal
    (hw : B.m ≤ w) (hc : c.F ≤ K)
    (p : ℝ → ∀ n, X n → Prop) (hp : Antitone p)
    (v : K.Pl) (d : ℝ) :
    ∃ U : (H.T X w).Cut, H.Represents B c U (fun u n x ↦ ∀ i, p u n i → x i = 0) ∧
    H.spec v d U = ⨆ t : Set.Ioo 0 B.h,
      (H.actL v d w w (Tbl.diag X ℂ (p t))).map
        (H.spec v d (H.cell X w (B.subHeight t) c)) := by
  classical
  have hwt (t) : (B.subHeight t).m ≤ w := (Box.m_mono (B.subHeight_le t)).trans hw
  have hrep t u := (H.represents_cell X hc (hwt t)).map
    (hwt t) (Tbl.price_diag_self K w (p u))
  refine ⟨⨆ t : Set.Ioo 0 B.h, (H.act w w (Tbl.diag X ℂ (p t))).map
      (H.cell X w (B.subHeight t) c), ?_, ?_⟩
  · refine H.represents_strip hc hw ?_ (fun t ↦ (hrep t t).congr ?_)
    · intro u _ u' _ hl
      exact .of_forall fun n _ hx i hi ↦ hx i (hp hl n i hi)
    · exact fun _ _ ↦ .of_forall fun n x ↦ by
        simp [Tbl.diag_apply, funext_iff, Matrix.mulVec_diagonal]
  refine H.spec_iSup_mask v d
    (fun _ _ h ↦ H.cell_mono X w hc (B.subHeight_mono h))
    (fun t ↦ (Tbl.diag X ℂ (p t)).write K w w)
    (fun _ ↦ H.quasi_write ..)
    (fun t t' ↦ (hrep t' t).le_cell) ?_ ?_
  · intro t t'
    exact (H.act_diag_mul w _ _).trans ((by simp [and_comm] : _ =
      H.act w w (Tbl.diag X ℂ (fun n i ↦ p t n i ∧ p t' n i))).trans
      (H.act_diag_mul w _ _).symm)
  · intro t
    exact (H.act_diag_mul w _ _).trans (by simp)

variable {v : K.Pl} {d : ℝ} {k : ℕ}

omit [RepAPI] in
private lemma spec_act_active
    (hc : c.F ≤ K) (ha : B.h * logp v.1 ≤ w)
    (he : Enough v.1 k B d)
    {W : ℝ} {U : (H.T X W).Cut} (hu : U ≤ H.cell X W B c)
    {J I : Tbl X X ℂ} (hJ : J.Price K (W - w))
    (hj : J.DefinedAt v (c.colors hc))
    (hi : I.DefinedAt v (c.colors hc))
    (hm : J.mul I = Tbl.ident X ℂ) :
    H.spec v d ((H.act W w J).map U) =
      (H.actL v d W w J).map (H.spec v d U) := by
  have ha' := ha.trans (sub_nonneg.mp hJ.nonneg)
  have hk : H.spec v d U ⊓ (H.actL v d W w J).ker = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro x ⟨hx,hxk⟩
    have hx' := H.spec_mono v d hu hx
    rw [← H.send_slot_eq X hc he ha'] at hx'
    obtain ⟨y,hy,rfl⟩ := hx'
    have hz : H.onD v d k J y = 0 := by
      change H.onD v d k J y ∈ (⊥ : (H.D v d k X).Cut)
      rw [← H.send_slot_inj X (c.colors hc) he ha]
      refine ⟨H.maps_slot _ _ he (Hom.map_mem _ hy), Hom.mem_ker.mpr ?_⟩
      rw [← Hom.comp_apply, H.send_comp_onD v d k hJ]
      exact hxk
    have hy₀ := H.onD_mul_slot he hj hi hy
    rw [hm,H.onD_ident,hz,map_zero] at hy₀
    change y = 0 at hy₀
    rw [hy₀,map_zero]
    rfl
  refine (eq_of_len (H.map_spec_le v d _ U) ?_).symm
  rw [Hom.len_map, gap_eq, hk, len_bot, sub_zero, H.len_spec, H.len_spec,
    Hom.len_map, gap_eq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (len_nonneg _)) (le_max_right ..)

/-- Strip slot for the family of row sets `p`. -/
@[expose] def rowSlot (v : K.Pl) (d : ℝ) (k : ℕ) (B : Box) (A : Finset K.Gal)
    (J : Tbl X X ℂ) (p : ℝ → ∀ n, X n → Prop) : (H.D v d k X).Cut :=
  ⨆ t : Set.Ioo 0 B.h, (H.onD v d k ((Tbl.diag X ℂ (p t)).mul J)).map
    (H.slot v d k X (B.subHeight t) A)

omit [CellAPI] [RepAPI] in
lemma rowSlot_le_slot (he : Enough v.1 k B d) (A : Finset K.Gal)
    (J : Tbl X X ℂ) (p : ℝ → ∀ n, X n → Prop) :
    H.rowSlot v d k B A J p ≤ H.slot v d k X B A :=
  iSup_le fun t ↦ (H.maps_slot A _ (B.subHeight_enough t he)).trans
    (H.slot_mono X he (B.subHeight_le t) le_rfl)

/-- Exact specialization of the row cut at active width. `J` has to have
a right inverse only locally at the prime in question (on the colors of `c`). -/
lemma spec_eq_send_rowSlot
    (ha : B.h * logp v.1 ≤ w) (he : Enough v.1 k B d)
    {J I : Tbl X X ℂ} {p : ℝ → ∀ n, X n → Prop} (hp : Antitone p)
    {U : (H.T X w).Cut}
    (hr : H.Represents B c U (fun u n x ↦ ∀ i, p u n i → (J n).mulVec x i = 0))
    {s : ℝ} (hJ : J.Price K s)
    (hj : J.DefinedAt v (c.colors hr.field))
    (hi : I.DefinedAt v (c.colors hr.field))
    (hm : J.mul I = Tbl.ident X ℂ) :
    H.spec v d U =
      (H.send v d k X w).map (H.rowSlot v d k B (c.colors hr.field) J p) := by
  obtain ⟨W,rfl⟩ : ∃ W, s = W - w := ⟨s + w,(add_sub_cancel_right ..).symm⟩
  have hle := sub_nonneg.mp hJ.nonneg
  obtain ⟨V,hV,eq⟩ := H.spec_diagonal (hr.usable.trans hle) hr.field p hp v d
  have hc := hr.field
  change H.spec v d U = (H.send v d k X w).map (H.rowSlot v d k B (c.colors hc) J p)
  rw [hr.eq (hV.map hr.usable hJ), H.spec_act_active hc ha he hV.le_cell hJ hj hi hm,
      eq,rowSlot, (H.actL v d W w J).gc.l_iSup, (H.send v d k X w).gc.l_iSup]
  refine iSup_congr fun t ↦ ?_
  have ht : (B.subHeight t).h * logp v.1 ≤ W :=
    (mul_le_mul_of_nonneg_right t.prop.2.le (logp_pos _).le).trans (ha.trans hle)
  rw [← H.send_slot_eq X hc (B.subHeight_enough t he) ht,
    H.onD_mul v d k (Tbl.price_diag K (p t)).intg hJ.intg, Hom.comp_map,
    ← Hom.comp_map (H.send ..), H.send_comp_onD _ _ _ hJ, Hom.comp_map,
    ← Hom.comp_map (H.send ..), H.send_comp_onD _ _ _ (Tbl.price_diag_self K W (p t)),
    Hom.comp_map]

end OAI.NumberTheory.BSD.C02.Hub

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR ShaFiniteness RankCircuits RankCircuits.EC C04 C02

lemma Box.usable_active (B : Box) {p : Nat.Primes} {w : ℝ}
    (ha : B.h * logp p ≤ w) : B.m ≤ w := by
  refine le_trans (mul_le_mul_of_nonneg_left (B.band.ell_le.trans ?_) B.pos.le) ha
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  exact le_trans (by norm_num) (Real.log_two_gt_d9.le.trans (Real.log_le_log (by norm_num) hp))

namespace C02.Hub

/-! ## Vertical representation -/

variable {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K) {E : Geo}
    {X : Coord s} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
    {w : ℝ} {B B' : Box} {c : Tint} {P : ι → Pt}

section Generic

variable [AG.JetMatAPI] [DownAPI] (hw : B.m ≤ w) (hc : c.F ≤ K)
    (hP : ∀ i, P i ∈ Defined E K.field)
include hw hc hP

lemma vdown_rep_proof (D) :
    H.Represents B c ((H.vdown E l w B c P).cut D) (l.ann (l.jet E K P) D) :=
  H.down_repr l hw hc (.of_forall (l.jet_mulVec_injective hP _)) ⟨_, l.jet_price hP _⟩ D

lemma vdown_repr'_proof {F : NF} (hF : ∀ i, P i ∈ Defined E F.field)
    (p : Nat.Primes) (D) :
    H.Represents B c ((H.vdown E l w B c P).cut D) (l.ann (l.jet E F P p) D) := by
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  rw [← l.ann_jet hP q hF]
  exact H.vdown_rep_proof l hw hc hP D

lemma vdown_top_proof [RepAPI] :
    (H.vdown E l w B c P).cut ⊤ = H.cell X w B c :=
  H.down_cut_top l hw hc (.of_forall (l.jet_mulVec_injective hP _)) ⟨_, l.jet_price hP _⟩

lemma vdown_select_proof [RepAPI] {κ : Type} [Fintype κ] (e : κ ↪ ι) :
    H.vdown E (l.select e) w B c (P ∘ e) = (H.vdown E l w B c P).res e := by
  have hPe : ∀ i, (P ∘ e) i ∈ Defined E K.field := fun i ↦ hP _
  refine DownRep.ext (funext fun D ↦ eq_of_len ?_ ?_)
  · rw [DownRep.res_cut]
    exact (H.vdown_rep_proof _ hw hc hPe D).le (H.vdown_rep_proof _ hw hc hP _)
      (fun u _ ↦ .of_forall fun n x ↦ l.ann_jet_select hP _ e D u n x)
  · rw [DownRep.len_cut _ D, DownRep.len_cut _ D, DownRep.res_cut,
        H.vdown_top_proof _ hw hc hPe, show agePull (⇑e) ⊤ = ⊤ from rfl,
        H.vdown_top_proof _ hw hc hP]

omit [AG.JetMatAPI] [DownAPI] hw hc hP in
private lemma ageBound_aux {u : ℝ} (hu : 0 < u) {d : ι → ℝ}
    (hd : 0 ≤ d) (ha : d ≤ a) :
    B.band.avg * (w + jetShift E a P d + Box.tax ⟨B.band,u,hu⟩ C c.F) ≤
      ageBound E (jetBound C E) w B.band u c.F.field a P d := by
  have had : 0 ≤ ∑ i, jetPenalty (a i) (d i) :=
    Finset.sum_nonneg fun i _ ↦ jetPenalty_nonneg (hd i) (ha i)
  have hr : 0 ≤ c.F.R + Real.log (2 / B.band.ell) :=
    add_nonneg (rdLog_nonneg c.F.field) B.band.log_pos.le
  have hC : C ≤ jetBound C E := (le_max_left ..).trans (le_max_left ..)
  have hJ : AG.jetCost E ≤ jetBound C E := (le_max_right ..).trans (le_max_left ..)
  unfold ageBound
  apply mul_le_mul_of_nonneg_left _ B.band.avg_pos.le
  rw [jetShift, Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc,
    add_assoc (_ + _), mul_add (jetBound C E)]
  apply add_le_add_right
  rw [add_comm _ (Box.tax ..)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hJ had)
  rw [mul_left_comm (jetBound C E), add_comm (Real.log _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hr) hu.le

lemma vdown_cost_proof (hC : 0 ≤ C) :
    (H.vdown E l w B c P).CostBound H.cost
      (fun u ↦ ageBound E (jetBound C E) w B.band u c.F.field a P) := by
  classical
  intro u d hu hd D hD
  have hd₀ : 0 ≤ d := fun i ↦ (hd i).1.le
  have hd₁ : d ≤ a := fun i ↦ (hd i).2
  refine le_trans (H.cost_down l hw hc (.of_forall (l.jet_mulVec_injective hP _))
    ⟨_,l.jet_price hP _⟩ hC hu.1 D (fun x hx hx' ↦ (hD x hx hx').1.le)
    ⟨_,l.price_mask_jet hP ⟨2,Nat.prime_two⟩ hd₀ hd₁, ?_⟩) ?_
  · intro t ht
    refine .of_forall fun n j hj k ↦ ?_
    have hym := (hD (t,l.y n j) hj (mem_ageBox.mpr ⟨ht,l.y_mem n j⟩)).2
    rw [Tbl.diag_mul_apply, ite_eq_left (show l.y n j ≤ d from fun i ↦ (hym i).le)]
  · exact WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (ageBound_aux (c := c) hu.1 hd₀ hd₁) (len_nonneg _))

end Generic

section Exact

variable [AG.JetMatAPI] [DownAPI] [CellAPI] [RepAPI]

lemma spec_vdown (hc : c.F ≤ K) {v : K.Pl} {d k}
    (ha : B.h * logp v.1 ≤ w) (he : Enough v.1 k B d)
    (hP : ∀ i, P i ∈ Defined E K.field) (D : LowerSet (Age ι)) :
    H.spec v d ((H.vdown E l w B c P).cut D) =
      (H.send v d k X w).map (H.rowSlot v d k B (c.colors hc) (l.jet E K P v.1)
        (fun t n j ↦ (t,l.y n j) ∈ D)) := by
  classical
  refine H.spec_eq_send_rowSlot ha he (p := fun t n j ↦ (t,l.y n j) ∈ D)
    (J := l.jet E K P v.1) (c := c) (U := (H.vdown E l w B c P).cut D)
    (fun _ _ h _ _ ↦ D.lower ⟨h, le_rfl⟩)
    (H.vdown_repr'_proof l (B.usable_active ha) hc hP hP v.1 D)
    (l.jet_price hP _) (fun _ _ ↦ l.jet_local hP _ _)
    (I := l.jetInv E K P v.1) (fun _ _ ↦ l.jetInv_local hP _) (funext fun n ↦ ?_)
  rw [Tbl.mul_apply, Tbl.ident_apply, l.jet_mul_jetInv hP]
end Exact

/-! ## Comparing profile supports -/

lemma spec_le_nonpos {v : K.Pl} {d : ℝ} (hd : d ≤ 0) (U : (H.T X w).Cut) (V) :
    H.spec v d U ≤ V := by
  have he : (⊥ : (H.TL v d X w).Cut) = H.spec v d U :=
    eq_of_len bot_le (by rw [H.len_spec, max_eq_right hd, zero_mul, len_bot])
  rw [← he]
  exact bot_le

abbrev gate (q : ℝ) (β : ι → ℝ) (t : ℝ) (n) (j : X n) : Prop :=
  (t,l.y n j) ∈ profileSupport q β

lemma gate_lt {q : ℝ} {β : ι → ℝ} {t : ℝ} {n} {j}
    (h : gate l q β t n j) : t < q :=
  lt_of_le_of_lt (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (le_max_right (β i) 0) (l.y_mem n j i).1.le))
    (mem_profileSupport.mp h)

lemma rowSlot_le_gate {v : K.Pl} {d k} {A : Finset K.Gal} {J : Tbl X X ℂ}
    {q : ℝ} {β : ι → ℝ} {V : (H.D v d k X).Cut}
    (h : ∀ t : Set.Ioo 0 B.h, (t : ℝ) < q →
      (H.onD v d k ((Tbl.diag X ℂ (gate l q β t)).mul J)).map
        (H.slot v d k X (B.subHeight t) A) ≤ V) :
    H.rowSlot v d k B A J (gate l q β) ≤ V := by
  classical
  refine iSup_le fun t ↦ ?_
  by_cases ht : (t : ℝ) < q
  · exact h t ht
  have he : (Tbl.diag X ℂ (gate l q β t)).mul J = 0 := by
    ext n i j
    rw [Tbl.diag_mul_apply, ite_eq_right (fun hi ↦ ht (gate_lt l hi))]
    rfl
  rw [he,H.onD_zero]
  rintro _ ⟨x,_,rfl⟩
  exact V.zero_mem

lemma vdown_cross_proof [AG.JetMatAPI] [DownAPI] [RepAPI] [CellAPI]
    (hc : c.F ≤ K) {v : K.Pl} (ha : B.h * logp v.1 ≤ w) (ha' : B'.h * logp v.1 ≤ w)
    (hu : Unram c.F.field v.1)
    (i : ℤ) (hb : B'.band = B.band.shift (i * logp v.1))
    (hP : ∀ j, P j ∈ Defined E K.field)
    (β : ι → ℝ) {q q' : ℝ} (_hq : q ≤ B.h) (hq' : q' ≤ B'.h)
    {d : ℝ} (hd : d ≤ logp v.1 * min B.band.lower B'.band.lower * (q' - q)) :
    H.spec v d ((H.vdown E l w B c P).cut (profileSupport q β)) ≤
      H.spec v d ((H.vdown E l w B'
        ⟨c.F, frobeniusAt (v.restrict hc).2 ^ (-i) * c.g⟩ P).cut (profileSupport q' β)) := by
  by_cases hn : d ≤ 0
  · exact H.spec_le_nonpos hn _ _
  have hqq : 0 < q' - q := pos_of_mul_pos_right ((not_le.mp hn).trans_le hd) (mul_pos
    (logp_pos _) (lt_min B.band.lower_pos B'.band.lower_pos)).le
  obtain ⟨k,he,he'⟩ := ((eventually_enough v.1 B d).and (eventually_enough v.1 B' d)).exists
  let c' : Tint := ⟨c.F,frobeniusAt (v.restrict hc).2 ^ (-i) * c.g⟩
  have hc' : c'.F ≤ K := hc
  rw [H.spec_vdown l hc ha he hP, H.spec_vdown l hc' ha' he' hP]
  apply (H.send v d k X w).map_mono
  refine H.rowSlot_le_gate l (q := q) (β := β) fun t ht ↦ ?_
  let t' : Set.Ioo 0 B'.h := ⟨t + (q' - q), add_pos t.prop.1 hqq,
    (add_lt_add_left ht _).trans_le (by rw [add_sub_cancel]; exact hq')⟩
  have hg : gate l q β t = gate l q' β t' := by
    funext n j
    refine propext ?_
    rw [gate, gate, mem_profileSupport, mem_profileSupport]
    dsimp only [t']
    symm
    rw [add_right_comm _ (q'-q), ← lt_sub_iff_add_lt, sub_sub_cancel]
  rw [hg]
  unfold rowSlot
  refine le_iSup_of_le t' (Stage.Obj.Hom.map_mono _ ?_)
  exact H.slot_cross (F := c.F) X (B.subHeight_enough _ he)
    (B'.subHeight_enough _ he') hc hu c.g i hb (by
      change d ≤ logp v.1 * min B.band.lower B'.band.lower * ((t : ℝ) + (q'-q) - t)
      rwa [add_sub_cancel_left])

end C02.Hub
end OAI.NumberTheory.BSD
