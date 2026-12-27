module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Bin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Bridge.BridgeMasks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MasksFresh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.BridgeGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.TameAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Round

/-!
# Masks in the unary spine

At unit gate: every admissible mask table gives a bin on the spine;
a bridge with clouds gives contrast pairs with cooling estimates.
The latter use the low-rank coupling-loss bound at final depth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory P2 P3 P3.Vol Log Hol P5.Lie Filter
open scoped ENNReal

variable {I : Type} {n : I → ℕ}

section Rank

variable {R : Realization}

/-- On integral arithmetic maps, closed-image rank in Ops agrees
with the arithmetic matrix rank. -/
lemma am_rank (p) {X Y : Raw R.A} (f : X ⟶ Y) :
    (R.lie p).rank (am f) = ENNReal.ofReal (R.rankA.raw f) := by
  change Ban.rk (Ban.vecMat (f.matrix.map R.W.actArchA)) =
    ENNReal.ofReal (Ban.evalMatRank R.W.actArchA f.matrix)
  rw [Ban.evalMatRank_matrix _ R.W.finite]
  have hx := Ban.finite_evalRaw R.W.actArchA R.W.finite X
  rw [Ban.arrowRank, ← Ban.rk_toReal_eq_dim_image hx,
    ENNReal.ofReal_toReal (Ban.rk_ne_top hx _)]
  apply le_antisymm
  · rw [Ban.vecMat_map]
    exact (Ban.rk_comp_le_right ..).trans (Ban.rk_comp_le_left ..)
  · exact Ban.rk_le_of_ocost_le (Ban.ocost_eval_le_vecMat _ f)

lemma am_shrink (p) {X Y : Raw R.A} (f : X ⟶ Y) (s t : ℝ) :
    (R.lie p).cost (am f) s ≤ (R.lie p).cost (am f) t +
      ENNReal.ofReal (1 + (t-s)) * ENNReal.ofReal (R.rankA.raw f) := by
  rw [← am_rank p, mul_comm]
  simpa only [sub_sub_cancel] using
    Ops.Laws.cost_shrink (O := R.lie p) (am f) t (t-s)

lemma ultra_rank {p} {X Y : I → Raw R.A} {f : ∀ i, X i ⟶ Y i}
    (ht : (R.lie p).Heavy n (fun i => am (f i)))
    (hr : Negligible n (fun i => ENNReal.ofReal (R.rankA.raw (f i)))) :
    (R.lie p).Ultra n (fun i => am (f i)) := by
  apply Ops.ultra_of_rank ht
  simp_rw [am_rank]
  exact hr

end Rank

lemma thin {x : I → ℝ} (K : ℝ)
    (h : ∀ᶠ i in comap n atTop, x i ≤ K / (Hol.D (n i))^2) :
    Negligible n (fun i => ENNReal.ofReal (x i)) := by
  refine ⟨1,zero_lt_one, ?_⟩
  filter_upwards [h,tendsto_comap.eventually (tendsto_D.eventually
    (eventually_ge_atTop K))] with i hi ge
  rw [neg_one_mul, Real.exp_neg]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ K / (Hol.D (n i))^2 := hi
    _ ≤ Hol.D (n i) / (Hol.D (n i))^2 := by gcongr
    _ = (Hol.D (n i))⁻¹ := by have := D_pos (n i); field_simp

section Gate

variable (F : Finset (Place ℚ))

def tollWidth : Width := ∑ v ∈ F, Finsupp.single v 1

open Classical in
lemma tollWidth_apply (v) : tollWidth F v = if v ∈ F then 1 else 0 := by
  simp [tollWidth,Finsupp.single_apply]

lemma tollWidth_nn : 0 ≤ tollWidth F := by
  classical
  intro v; rw [tollWidth_apply]; split <;> simp

lemma tollWidth_le (v) : tollWidth F v ≤ 1 := by
  classical
  rw [tollWidth_apply]; split <;> simp

lemma gate_eq : gate F = totalPole (tollWidth F) := by
  classical
  induction F using Finset.induction_on <;>
    simp_all [gate,totalPole,tollWidth]

lemma toll_pin : (gate F).IsPin := by
  rw [gate_eq]; exact Pole.isPin_uniform _

lemma toll_le (y : PlaceOver infinity) : gate F y.lab ≤ 1 := by
  rw [gate_eq,total_lab]; exact tollWidth_le ..

end Gate

lemma can_move {g h : ℝ} {e : Pole}
    (le : ∀ y : PlaceOver infinity, e y.lab ≤ h-g) (j) :
    (pane g j).CanMove e (pane h j) := by
  rw [Pane.canMove_iff]
  exact ⟨le_rfl,fun y _ => by rw [pane_room]; exact le y⟩

lemma pane_depth (g j) (y : PlaceOver infinity) :
    (pane g j).depth y.lab = j := by
  simp [Pane.depth, pane]

variable {C : Context} (B : Bead C) {τ : ℕ} {F : Finset (Place ℚ)}

lemma steady_mask (s : PencilSlot) {T : Masks.Table s.P s.a I} [Fintype I]
    (hs : s.P.Fit) (hT : T.Valid) (U : Set I) : C.R.mask B.axis s T U ∈ B.steadyRing := by
  obtain ⟨_,h⟩ := hT
  exact ⟨.of_pin h.pin (C.R.mask_admits B.axis s hs h U),
    C.R.tidy_mask (fun _ => B.axis) (fun _ => s) (fun _ => hs)
      (fun _ => h) (.const ..) (fun _ => U)⟩

structure Wax (F : Finset (Place ℚ)) (a : Type) [Fintype a] where
  s : PencilSlot
  fit : s.P.Fit
  T : Masks.Table s.P s.a a
  adm : T.Admissible (gate F)

namespace Wax

open P5.Lie.Swatch
variable {a : Type} [Fintype a] (w : Wax F a)

abbrev raw (U : Set a) : B.Move :=
  C.R.mask B.axis w.s w.T U

lemma admits (U) : (w.raw B U).Admits (gate F) :=
  C.R.mask_admits B.axis w.s w.fit w.adm U

lemma steady (U) : w.raw B U ∈ B.steadyRing :=
  B.steady_mask w.s w.fit w.adm.valid U

def mask (U : Set a) : B.steadyRing := ⟨w.raw B U,w.steady B U⟩

variable [DecidableEq a]

def box : Bin B.steadyRing a where
  at' i := w.mask B {i}
  mul i j := by
    split
    · subst j
      exact Subtype.ext (C.R.mask_mul_subset B.axis w.s w.fit w.adm.valid
        (show ({i} : Set a) ⊆ _ from .rfl))
    · exact Subtype.ext (C.R.mask_mul_of_disjoint B.axis w.s w.fit w.adm.valid
        (Set.disjoint_singleton.mpr ‹i ≠ j›))

lemma box_one : ∑ i, (w.box B).at' i = 1 := by
  refine (show Function.Injective B.steadyRing.subtype from Subtype.val_injective) ?_
  rw [map_sum,map_one]
  exact C.R.mask_sum_eq_one B.axis w.s w.fit w.adm.valid

lemma bit {x : Cards a ℤ} (h : Bit x) (γ) :
    B.flow ((w.box B).ink x) γ = w.raw B {i | x i γ = 1} := by
  rw [flow_apply, Bin.ink_apply]
  change B.steadyRing.subtype _ = _
  simp only [map_sum,map_zsmul]
  let U := Finset.univ.filter (fun i => x i γ = 1)
  have e : (U : Set a) = {i | x i γ = 1} := by ext; simp [U]
  rw [← e, raw, ← C.R.mask_sum B.axis w.s w.fit w.adm.valid]
  unfold U
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i γ with k | k
  · simp [k]
  · rw [ite_eq_left k,k,one_smul]; rfl

end Wax

namespace Rail

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P5.Lie.Swatch
variable {B} (r : B.Rail τ) (p : Nat.Primes)
  {A : I → Type} [∀ i, Fintype (A i)] (w : ∀ i, Wax F (A i))

lemma pace_mask_local {d : ℕ} {f : I → B.Blend}
    (s : I → PencilSlot) (hs : ∀ i, (s i).P.Fit)
    (hf : ∀ i γ, ∃ T : Masks.Table (s i).P (s i).a (A i), ∃ U,
      T.FitsAt (ArchSector.toPlace γ).val d ∧
      B.flow (f i) γ = C.R.mask B.axis (s i) T U) :
    (r.spine p).Pace 0 d f := by
  refine r.pace_nice p ?_ (fun k l le => ?_)
  · intro i γ
    obtain ⟨T,U,h,e⟩ := hf i γ
    rw [e]
    exact C.R.mask_atFee B.axis _ (hs i) h U
  · let q : Pole := (d:ℝ) • Pole.atBase infinity
    have nn : 0 ≤ q := smul_nonneg (by positivity) (Pole.atBase_nonneg _)
    have eq (y : PlaceOver infinity) : q y.lab = d := by simp [q]
    have hr := runs_paced (0 : I → ℝ)
    refine (C.R.good_transport_mask_local (fun _ => B.axis)
      (a := fun z : I × ℕ => airmail (B.flow (f z.1)))
      (ScaledModerate.add hr (.const _ _ d))
      (hr.depth (r.height k)) (hr.depth (r.height l)) ?_).2
    intro z
    refine ⟨s z.1,A z.1,inferInstance,q,hs _,nn,
      can_move (fun y => (eq y).le.trans (r.diff le)) _, fun y _ => ⟨?_,?_⟩⟩
    · rw [pane_depth,eq]
    · rw [eq]
      obtain ⟨T,U,h,e⟩ := hf z.1 (ArchSector.toPlace.symm y)
      rw [Homeomorph.apply_symm_apply] at h
      exact ⟨T,U,h,e⟩

lemma pace_wax {f : I → B.Blend}
    (hf : ∀ i γ, ∃ U, B.flow (f i) γ = (w i).raw B U) :
    (r.spine p).Pace 0 1 f := by
  refine r.pace_mask_local p (A := A) (fun i => (w i).s) (fun i => (w i).fit) (fun i γ => ?_)
  obtain ⟨U,e⟩ := hf i γ
  rw [Nat.cast_one]
  exact ⟨_,U,((w i).adm.fitsAt _).mono (toll_le F _),e⟩

lemma cool [∀ i, DecidableEq (A i)] :
    (r.spine p).Cool 1 (fun i => ((w i).box B).dye (r.spine p)) := by
  constructor
  refine r.pace_wax p (A := fun z => A z.1) (fun z => w z.1) fun z γ => ?_
  exact ⟨_,(w z.1).bit B z.2.property γ⟩

lemma pace_mask (U : ∀ i, Set (A i)) :
    (r.spine p).Pace 0 1 (fun i => .const _ ((w i).mask B (U i))) :=
  r.pace_wax p w (fun _ _ => ⟨_, rfl⟩)

end Rail

structure WickPlay (F : Finset (Place ℚ)) (L : Bridge) where
  pl : L.Player C.R B.axis
  pay : L.fee ≤ gate F

namespace WickPlay

variable {B} {L : Bridge} (w : B.WickPlay F L) (σ : Bool)

def a : Wax F (L.I σ) :=
  ⟨w.pl.slot, w.pl.fit, L.A σ, (L.admA σ).mono w.pay (toll_pin F)⟩

def b : Wax F L.J :=
  ⟨w.pl.slot, w.pl.fit, L.B, L.admB.mono w.pay (toll_pin F)⟩

def c : Wax F L.K :=
  ⟨w.pl.slot, w.pl.fit, L.C, L.admC.mono w.pay (toll_pin F)⟩

def pair : Dyad B.steadyRing L σ :=
  ⟨(w.a σ).box B, w.b.box B, w.b.box_one B,
   w.c.mask B {k | L.select k = σ}⟩

lemma pair_a (i) : ((w.pair σ).a.at' i).val = w.pl.a σ i := rfl

lemma pair_b (j) : ((w.pair σ).b.at' j).val = w.pl.b j := rfl

lemma pair_c : (w.pair σ).c.val = w.pl.c σ := rfl

end WickPlay

lemma over_sector (y : PlaceOver infinity) :
    Hol.Over y.val (ArchSector.toPlace.symm y) :=
  fun z => (ArchSector.symm_norm_emb y z).symm

lemma depth_duration (g n) (y : PlaceOver infinity) :
    (pane g (Hol.N n)).depth y.lab ≤ duration n := by
  rw [pane_depth,duration]
  linarith [Nat.cast_nonneg (α := ℝ) (Hol.N n)]

lemma loss_width {n} {η : Pole} (hw : η.width ≤ ((Hol.D n)^3)⁻¹) :
    (((Hol.N n : ℝ) + 1) • η).width ≤ 3 / (Hol.D n)^2 := by
  have hp := D_pos n
  rw [Pole.width_smul]
  calc
    _ ≤ ((Hol.N n : ℝ)+1) * ((Hol.D n)^3)⁻¹ := by gcongr
    _ ≤ (3*Hol.D n) * ((Hol.D n)^3)⁻¹ := by
      gcongr; linarith [N_le n,one_le_D n]
    _ = _ := by field_simp

lemma contrast_rank {L : Bridge} (w : B.WickPlay F L)
    {σ : Bool} {n} (v : L.Cloud n σ) {f : B.Stream}
    (hf : ∀ γ, ∃ A : Set v.tag, f γ =
              (w.a σ).raw B {i | v.tagA i γ ∈ A} -
              w.b.raw B {j | v.tagB j γ ∈ A})
    {g h : ℝ} (le : 1 ≤ h-g) :
    C.R.rankA.raw (B.skim g h (Hol.N n) f) ≤ (3 / C.R.b) / (Hol.D n)^2 := by
  obtain ⟨η,hη,hw,hc⟩ := v.loss
  have em := can_move (fun y => (toll_le F y).trans le) (Hol.N n)
  have en : 0 ≤ ((Hol.N n : ℝ)+1) • η := smul_nonneg (by positivity) hη
  refine le_trans (C.R.mask_coupled B.axis w.pl.slot (a := airmail f)
    w.pl.fit (T := L.A σ) (T' := L.B) (w.a σ).adm w.b.adm em en ?_).2 ?_
  · intro y _
    obtain ⟨A,e⟩ := hf (ArchSector.toPlace.symm y)
    refine ⟨_,_,_,e,
      (hc _ _ (over_sector y) A).mono (depth_duration g n y) (toll_le F y) le_rfl,?_⟩
    rw [pane_depth,Pole.smul_apply,mul_comm _ (η y.lab)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (toll_le F y)) (hη y.lab)
  · rw [div_right_comm 3]
    exact div_le_div_of_nonneg_right (loss_width hw) C.R.b_pos.le

namespace Rail

open P5.Lie.Swatch

variable {B} (r : B.Rail τ) (p : Nat.Primes)

lemma dark {d} {f : I → B.Blend} (hf : (r.spine p).Base n d f)
    (K : ℝ)
    (rk : ∀ (k l : ℕ), k+d ≤ l → ∀ᶠ i in comap n atTop,
      C.R.rankA.raw (r.slip k l (Hol.N (n i)) (f i)) ≤ K / (Hol.D (n i))^2) :
    (r.spine p).Dark n d f :=
  ⟨hf, fun k l le =>
    ultra_rank (f := fun i => r.slip k l (Hol.N (n i)) (f i))
      (hf.heavy k l le) (thin K (rk k l le))⟩

lemma contrast_bit {L : Bridge} (w : B.WickPlay F L)
    {σ : Bool} {n} (v : L.Cloud n σ) (x : Bits v.tag ℤ) (γ) :
    ∃ A : Set v.tag, B.flow (((w.pair σ).contrast (r.spine p) v).ink x.val) γ =
              (w.a σ).raw B {i | v.tagA i γ ∈ A} -
              w.b.raw B {j | v.tagB j γ ∈ A} := by
  have ha : Bit (tag v.tagA x.val) := fun _ _ => x.property _ _
  have hb : Bit (tag v.tagB x.val) := fun _ _ => x.property _ _
  exact ⟨{j | x.val j γ = 1}, congrArg₂ (· - ·) ((w.a σ).bit B ha γ) (w.b.bit B hb γ)⟩

lemma chill {L : I → Bridge} (w : ∀ i, B.WickPlay F (L i))
    {σ : Bool} (v : ∀ i, (L i).Cloud (n i) σ) :
    (r.spine p).Chill v (fun i => (w i).pair σ) := by
  have ha := r.cool p (fun i => (w i).a σ)
  have hb := r.cool p (fun i => (w i).b)
  have hc : (r.spine p).Cool 1 (fun i => ((w i).pair σ).contrast (r.spine p) (v i)) :=
    (ha.tagged (fun i => (v i).tagA)).sub (hb.tagged (fun i => (v i).tagB))
  refine ⟨ha,hb,r.pace_mask p (fun i => (w i).c) (fun i => {k | (L i).select k = σ}),hc,?_⟩
  refine r.dark p (hc.bit.mono (.const _ 0)) (3/C.R.b) (fun k l le =>
    Eventually.of_forall fun z => ?_)
  exact contrast_rank B (w z.1) (v z.1)
    (r.contrast_bit p (w z.1) (v z.1) z.2)
    (g := r.height k) (h := r.height l) (by simpa using r.diff le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
