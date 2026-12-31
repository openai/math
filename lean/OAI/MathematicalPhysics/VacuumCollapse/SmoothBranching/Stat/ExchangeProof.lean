module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Exchange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra

/-!
# Pricing products from vertex prices

Proves `ExchangeAPI` and a more general estimate, used in the
division: for arbitrary rates, a product can be priced at output
frequency `r` in the sense that there is a field of the stated
cost, agreeing up to beyond any prescribed multiple of that frequency.
This permits the price to be used when any compact spacetime band
symbol is applied after the product.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Micro
open scoped FastInstances FastInstances.Elementwise Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {I J K : Hy Type} {n : ℕ}
variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
variable {p q r A B C : Hy ℝ}

/-! ## Dust rules -/

namespace Rate.Valid
variable [Freq] {t : Rate I}

theorem of_dust (v : t.Valid) {x y : Family (I → ℝ → FSeq 3 ι)}
    (hx : t.Cost x A) (he : ∀ (i : Family I) (s : Hy ℝ), Dust (y i s - x i s)) :
    t.Cost y A :=
  v.congr (v.add (v.tiny (x := y-x) (v.tame hx) he) hx) (.of_forall (sub_add_cancel ..))

theorem field_fuzz [PacketAPI] (v : t.Valid) {f g : Family (I → V 4 → ι → ℂ)}
    (h : t.Field f A) (hf : ∀ i : Family I, TReg (f i)) (hg : ∀ i : Family I, TReg (g i))
    (he : ∀ i : Family I, f i ≋ g i) :
    t.Field g A := by
  refine v.of_dust h fun i s => ?_
  simp only [snapshots_apply]
  exact (((hg i).slice s).fuzz_dist ((hf i).slice s)).mp (fun x => (he i).symm (tx s x))

end Rate.Valid

/-! ## Sliced rates -/

namespace ExchangeProof

open Tariff

variable [Freq]
local notation "N" => Freq.N

theorem scale_top : Scale (N^10) :=
  ⟨Freq.huge.pos.mono (pow_pos · _), by fgrow [Freq.large], .rfl⟩

theorem finHard (x : Hy (FSeq n ι)) : Ev (FinSupp (hard capFreq x)) := by
  simp only [hard_eq]
  exact .of_forall (.proj_of_finite (portBox_finite _) _)

theorem peak_iff {x : Hy (FSeq n ι)} :
    Peak subpow (hard capFreq x) A ↔
    ∀ y : Hy (V n), ‖vsynth (hard capFreq x) y‖ ≲ₛ A := by
  constructor
  · intro h y
    obtain ⟨R,hR,pos,he⟩ := h.out
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hR
    exact (pos.and he).mono fun ⟨a,b⟩ => (pi_norm_le_iff_of_nonneg a).mpr (b _)
  · intro h
    exact ⟨finHard x, fun y i =>
      .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm _ _))) (h y)⟩

theorem peak_dust [PacketAPI] {x : Hy (FSeq n ι)} (hx : Dust x) (ha : Tame A) :
    Peak subpow (hard capFreq x) A := by
  have h : Dust (hard capFreq x) := by
    simp only [hard_eq]
    exact hx.proj _
  have g : VSoft (hard capFreq x) := by
    refine fun i => .of_supported (fun k => ?_) (fun k hk => ?_)
    · simpa [pr_apply] using ((h.pay (b := poly) .one).coord (k,i))
    · refine .trans (.of_le (.of_forall (norm_nonneg _)) (hk.mono ?_)) capFreq_tame.1
      intro _ hne
      by_contra h
      exact hne (by simp only [pr_apply, hard_eq]; exact projOp_notMem _ (show (k,i) ∉ portBox _ from h))
  have e := g.reg_vsynth.fuzz_vector.mpr (h.congr (g.vanalyze_vsynth.mono Eq.symm))
  exact peak_iff.mpr fun y => (Fuzz.zero_iff.mp e y).small ha

theorem sup_iff [PacketAPI] {f : Hy (V n → ι → ℂ)}
    (hf : Low (N^10) f) (ha : Tame A) :
    Peak subpow (hard capFreq (vanalyze f)) A ↔
      ∀ y : Hy (V n), ‖f y‖ ≲ₛ A := by
  rw [peak_iff]
  have e := (hf.safe scale_top).fuzz_hard
  simp only [realize_apply] at e
  refine forall_congr' fun y => ?_
  have go (x z : Hy (ι → ℂ)) (hx : Tiny ‖x-z‖) (hz : ‖z‖ ≲ₛ A) : ‖x‖ ≲ₛ A :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_norm_sub_add _ _)))
      ((hx.small ha).add hz)
  exact ⟨go _ _ (e.symm.norm_sub y), go _ _ (e.norm_sub y)⟩

theorem peakField [PacketAPI]
    {t : Tariff subpow I} {a : Prop} {f : Family (I → V 4 → ι → ℂ)}
    (low : ∀ i : Family I, Low (N^10) (f i)) :
    (t.slicedPeak a).Field f A ↔
     Tame A ∧ t.SliceCost f A ∧ (a → ∀ (i : Family I) (x : Hy (V 4)), ‖f i x‖ ≲ₛ A) := by
  simp only [Rate.Field, slicedPeak, snapshots_apply]
  constructor
  · intro h
    refine ⟨h.1, fun s => (h.2 s).1, fun ha i x => ?_⟩
    simpa only [tx_sp] using (sup_iff ((low i).slice (x 0)) h.1).mp ((h.2 _).2 ha i) (sp x)
  · intro h
    exact ⟨h.1, fun s => ⟨h.2.1 s, fun ha i =>
      (sup_iff ((low i).slice s) h.1).mpr (fun x => h.2.2 ha i _)⟩⟩

theorem peakValid [PacketAPI] [HardAPI] [SymbolAPI] [Testable I]
    (t : Tariff subpow I) (a : Prop) : (t.slicedPeak a).Valid where
  tame h := h.1
  congr h e :=
    ⟨h.1, fun s => ⟨(h.2 s).1.congr (e.mono fun b => by simp only [b]),
      fun ha i => ((h.2 s).2 ha i).congr (e.mono fun b => by simp only [b])⟩⟩
  tiny ha h :=
    ⟨ha, fun _ => ⟨.free ha (h · _), fun _ i => peak_dust (h i _) ha⟩⟩
  mono h hb le := ⟨hb, fun s => ⟨(h.2 s).1.trans le, fun ha i => ((h.2 s).2 ha i).trans le⟩⟩
  smul h hb hc := by
    refine ⟨hb.mul h.1, fun s => ⟨(h.2 s).1.smul hc hb.nz, fun ha i => ?_⟩⟩
    simp only [Pi.smul_apply, map_smul]
    exact ((h.2 s).2 ha i).smul hc
  add h g := by
    refine ⟨h.1, fun s => ⟨(h.2 s).1.add (g.2 s).1, fun ha i => ?_⟩⟩
    simp only [Pi.add_apply, map_add]
    exact ((h.2 s).2 ha i).add ((g.2 s).2 ha i)
  sum {ι _ L _ x S A} ha hs h := by
    refine ⟨ha, fun s => ⟨(Tariff.Cost.hsum₁ (f := fun l i => x l i s) ha.nz hs
      (fun l hl => ((h l hl).2 s).1)).congr
        (.of_forall (funext fun _ => by simp only [Finset.sum_apply])), fun b i => ?_⟩⟩
    refine peak_iff.mpr fun y => ?_
    simp only [Finset.sum_apply, map_sum]
    exact (GRel.norm_hsum_const (f := fun l => vsynth (hard capFreq (x l i s)) y)
      (fun l hl => peak_iff.mp (((h l hl).2 s).2 b i) y)).trans (by fgrow [hs])
  act_left low h hp hb hg := by
    have hs := hg.ballSym
    have reg := hs.reg hp.scale .one hb
    obtain ⟨ha,hc,hv⟩ := (peakField low).mp h
    rw [peakField]
    swap
    · exact fun i => reg.act_low .one scale_top.lower 0 (low i)
    exact
      ⟨hb.mul ha, hs.left_slice hp.scale .one hb le_rfl (fun i => (low i).reg) ha hc,
        fun b i _ => hs.left_point hp.scale .one hb le_rfl (low i).reg ha (fun _ _ => hv b i _)⟩

theorem slicedReal [PacketAPI] {t : Tariff subpow I} (h : t.IsReal) : t.sliced.IsReal := by
  intro _ _ _ _ _
  rw [t.sliced_field, t.sliced_field]
  exact fun g => ⟨g.1, g.2.star h⟩

end ExchangeProof

/-! ## A spatial multiplier -/

namespace ExchangeProof

def shutter (m : V 3 → ℂ) : FOp 3 ι ι := diagOp fun k => m (freq k.1)

omit [Fintype ι] in
theorem shutter_apply (m : V 3 → ℂ) (x : FSeq 3 ι) (k : Port ι) :
    shutter m x k = m (freq k.1) * x k := by
  rw [shutter, diagOp_apply]

def crop (m : V 3 → ℂ) (f : V 4 → ι → ℂ) (x : V 4) :=
  vsynth (shutter m (snapshots ι f (x 0))) (sp x)

def Shut (K : ℝ) (m : V 3 → ℂ) : Prop :=
  ∀ ξ, m ξ ≠ 0 → ‖ξ‖ ≤ K

section
variable {K' : ℝ} {m : V 3 → ℂ}

omit [Fintype ι] in
theorem Shut.box (h : Shut K' m) :
    Box (portBox K') (portBox K') (shutter (ι := ι) m) :=
  box_diagOp fun _ hk => by_contra fun hn => hk (h _ hn)

theorem Shut.fin (h : Shut K' m) (x : FSeq 3 ι) : FinSupp (shutter m x) :=
  (h.box.2.write x).finSupp (portBox_finite K')

theorem Shut.crop (h : Shut K' m) (f : V 4 → ι → ℂ) (s : ℝ) :
    snapshots ι (ExchangeProof.crop m f) s = shutter m (snapshots ι f s) := by
  rw [snapshots_apply]
  simp only [ExchangeProof.crop, tx_zero, sp_tx]
  exact vanalyze_vsynth_finite (h.fin _)

end

variable [Freq]
local notation "N" => Freq.N

/-- A soft-width spatial multiplier. -/
structure Lens (p : Hy ℝ) (m : Hy (V 3 → ℂ)) : Prop where
  scale : Scale p
  soft : Nice subpow p⁻¹ 1 m
  supp (ξ : Hy (V 3)) : Ev (m ξ ≠ 0) → ‖ξ‖ ≲ₛ p

namespace Lens
variable {m : Hy (V 3 → ℂ)}

theorem make [SymbolAPI] (hp : Scale p) {D : Hy ℝ} (hD : D ≲ₛ p) :
    ∃ m : Hy (V 3 → ℂ), Lens p m ∧ Ev (∀ ξ, ‖ξ‖ ≤ D → m ξ = 1) := by
  obtain ⟨χ,hn,hc,_⟩ := SymbolAPI.neighborhood {ξ : V 3 | ‖ξ‖ ≤ D} hp.pos
  refine ⟨fun ξ => (χ ξ : ℂ), ⟨hp, (hn.mono_budget ?_).map Complex.ofRealCLM, ?_⟩,
    hc.mono fun h ξ hξ => by simp [(h ξ).1 hξ]⟩
  · exact Budget.base_le _
  intro ξ hξ
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hD.add (.refl _))
  exact (hc.and hξ).mono fun ⟨h,e⟩ =>
    let ⟨_,hy,hy'⟩ := (h _).2 (Complex.ofReal_ne_zero.mp e)
    (norm_le_insert' ξ _).trans (add_le_add hy hy'.le)

theorem shut (h : Lens p m) : Ev (Shut capFreq m) := by
  refine Testable.ev_all fun ξ => ev_imp.mpr fun hξ => ?_
  have le : ‖ξ‖ ≺ₛ capFreq := by fgrow [h.supp ξ hξ, h.scale.cap]
  filter_upwards [le.strict.lt, capFreq_pos] with _ a b
  exact (le_abs_self _).trans (a.le.trans_eq (abs_of_pos b))

theorem lensSym [DecidableEq ι] (h : Lens p m) :
    BallSym subpow p 1 1 (fun z => m z.2 • (1 : Matrix ι ι ℂ)) := by
  refine ⟨.of_forall (fun _ _ _ => rfl), fun x ξ => ?_, fun _ ξ e => h.supp ξ ?_⟩
  · refine .of_ξ ((h.soft.map
      ((ContinuousLinearMap.id ℝ ℂ).smulRight (1 : Matrix ι ι ℂ))) ξ)
  exact e.mono fun he eq => he (by rw [eq, zero_smul])

theorem op [DecidableEq ι] (h : Lens p m) :
    Ev (op capFreq 0 (fun z => m z.2 • (1 : Matrix ι ι ℂ)) = shutter m) :=
  h.shut.mono (op_diag_of_supported _)

theorem priced [SymbolAPI] (h : Lens p m) :
    OBd subpow 1 1 (shutter (ι := ι) m) 1 ∧ PeakBd subpow (shutter (ι := ι) m) 1 := by
  classical
  exact ⟨(h.lensSym.left_op h.scale .one .one le_rfl).congr h.op,
    (h.lensSym.left_peak h.scale .one .one le_rfl).congr h.op⟩

variable [HardAPI] [PacketAPI] {f : Hy (V 4 → ι → ℂ)}

theorem low (h : Lens p m) (hq : Scale q) (hf : Low q f) : Low q (crop m f) := by
  classical
  have hr : SymReg 1 (asJoint (fun _ z => m z.2 • (1 : Matrix ι ι ℂ))) := by
    exact symReg_asJoint_iff.mpr
      ⟨.of_forall (fun _ => rfl), .of_forall (fun _ _ _ _ => rfl), 1, .one,
        fun _ x ξ _ => ((h.lensSym.good x ξ).rescale h.scale.tame.nz
          (.of_forall one_ne_zero) h.scale.lower .rfl).extend⟩
  refine (hr.act_joint_low .one hq.lower hq.cap 0 hf).congr ?_
  exact (h.op (ι := ι)).mono fun e => funext fun _ => by
    rw [act, LinearMap.comp_apply, e, realize_apply, crop, snapshots_apply]

/-- If the change by cropping has a frequency, the input has that
spatial frequency (on a slice), and the multiplier is not one
there (or at its opposite). -/
theorem spect_change (h : Lens p m) (hq : Scale q) (hf : Low q f)
    {D : Hy ℝ} (hm : Ev (∀ ξ, ‖ξ‖ ≤ D → m ξ = 1))
    {k : Hy (Λ 4)} (hk : Spect (crop m f - f) k) :
    Ev (D < ‖freq k‖) ∧ ∃ l : Hy (Λ 4), Spect f l ∧ Ev (D < ‖freq l‖) := by
  obtain ⟨t,ht⟩ := hk.slice ((h.low hq hf).reg.sub hf.reg)
  obtain ⟨i,hi⟩ := spect_vector.mp ht
  obtain ⟨w,hw,hn⟩ :
      ∃ w : Hy (Λ 3), Ev (‖freq w‖ ≤ ‖freq k‖) ∧
        ¬Tiny ‖snapshots ι (crop m f - f) t (w,i)‖ := by
    simp only [snapshots_apply]
    rcases hi with a|b
    · exact ⟨_,.of_forall (norm_freq_tail k),a⟩
    · exact ⟨_,.of_forall (by intro; rw [freq_neg,norm_neg]; exact norm_freq_tail k),b⟩
  have hn' : ¬ Tiny (‖m (freq w) - 1‖ * ‖snapshots ι f t (w,i)‖) :=
    fun e => hn (e.of_eq (h.shut.mono fun g => by
      simp only [map_sub, Pi.sub_apply, g.crop, shutter_apply]
      rw [← norm_mul, sub_mul, one_mul]))

  have ha : Ev (D < ‖freq w‖) := by
    by_contra he
    apply hn' ∘ Tiny.of_zero
    filter_upwards [hm, ev_not.mpr he] with _ a b
    rw [a _ (not_lt.mp b), sub_self, norm_zero, zero_mul]
  have hb : ‖m (freq w) - 1‖ ≲[poly] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le _ _)))
      (((h.soft (freq w)).val.mono subpow_le_poly).add (.const _))
  have hc : Spect (fun x => f (tx t x)) w := by
    simp only [snapshots_apply] at hn'
    exact spect_vector.mpr ⟨i,.inl (fun e => hn' (e.mul_left hb))⟩
  obtain ⟨a,hs⟩ := hc.of_slice hf.reg
  refine ⟨(ha.and hw).mono (fun ⟨a,b⟩ => a.trans_le b), _,hs, ha.mono fun b => b.trans_le ?_⟩
  simpa only [Fin.tail_cons] using norm_freq_tail (Fin.cons a w)

theorem fit [SymbolAPI] [Testable I] {f : Family (I → V 4 → ι → ℂ)}
    (hp : Scale p) (hf : ∀ i : Family I, Low p (f i)) :
    ∃ m : Hy (V 3 → ℂ), Lens p m ∧ ∀ i : Family I, crop m (f i) ≋ f i := by
  obtain ⟨R,_,hR,he⟩ := PacketAPI.width_low hp hf
  obtain ⟨m,h,hm⟩ := make hp (D := p*R) (by fgrow [hR])

  refine ⟨m,h,fun i => Fuzz.sub_zero_iff.mp
    (((h.low hp (hf i)).reg.sub (hf i).reg).fuzz_iff.mpr fun k hk => ?_)⟩
  obtain ⟨l,hl,hg⟩ := (h.spect_change hp (hf i) hm hk).2
  obtain ⟨_,a,b⟩ := ((he i l hl).and hg).exists
  exact not_le.mpr b a

end Lens

end ExchangeProof

/-! ## The product gate -/

namespace ExchangeProof

abbrev Operation (ι κ σ : Type) [Fintype ι] [Fintype κ] [Fintype σ] :=
  (ι → ℂ) →L[ℂ] (κ → ℂ) →L[ℂ] σ → ℂ

variable (L : Operation ι κ σ)

section

def duet (m n o : V 3 → ℂ) : FireMap (Port ι) (Port κ) (Port σ) :=
  LinearMap.mk₂ ℂ (fun u v =>
    shutter o (vanalyze (fun x => L (vsynth (shutter m u) x) (vsynth (shutter n v) x))))
    (by intro _ _ _; simp only [map_add, Pi.add_apply, add_apply]; rw [← map_add, ← map_add]; rfl)
    (by intro _ _ _; simp only [map_smul, Pi.smul_apply, smul_apply]; rw [← map_smul, ← map_smul]; rfl)
    (by intro _ _ _; simp only [map_add, Pi.add_apply]; rw [← map_add, ← map_add]; rfl)
    (by intro _ _ _; simp only [map_smul, Pi.smul_apply]; rw [← map_smul, ← map_smul]; rfl)

theorem duet_apply (m n o : V 3 → ℂ) (u : FSeq 3 ι) (v : FSeq 3 κ) :
    duet L m n o u v =
     shutter o (vanalyze (fun x => L (vsynth (shutter m u) x) (vsynth (shutter n v) x))) := rfl

def gate (m n o : V 3 → ℂ) : FVertex ι κ σ :=
  joint (duet L m n o)

variable {c : ℝ} {m n o : V 3 → ℂ}

theorem boxed_gate (hm : Shut c m) (hn : Shut c n) (ho : Shut c o) :
    Box (portBox c ×ˢ portBox c) (portBox c) (gate L m n o) ∧
    fire (gate L m n o) = duet L m n o := by
  have e (u : FSeq 3 ι) (v : FSeq 3 κ) :
      duet L m n o (projOp (portBox c) u) (projOp (portBox c) v) =
        duet L m n o u v := by
    simp only [duet_apply, hm.box.1.proj, hn.box.1.proj]
  exact ⟨⟨inSupp_joint e, outSupp_joint (fun _ _ => ho.box.2.write _)⟩,
    fire_joint e (portBox_finite _) (portBox_finite _)⟩

omit [Fintype ι] in
theorem shutter_unit (m : V 3 → ℂ) (i : Port ι) (x : V 3) :
    vsynth (shutter m (unit i)) x = (m (freq i.1) * osc i.1 x) • unit i.2 := by
  obtain ⟨k,i⟩ := i
  rw [shutter, diagOp_unit, map_smul]
  funext j
  simp only [Pi.smul_apply, vsynth_apply, pr_unit, map_smul, synth_unit, smul_eq_mul]
  rw [mul_assoc, mul_comm (unit _ _)]

theorem mat_gate (i : Port ι) (j : Port κ) (k : Port σ) :
    mat (gate L m n o) k (i,j) =
      o (freq k.1) *
      (m (freq i.1) * n (freq j.1) * L (unit i.2) (unit j.2) k.2 * unit (i.1+j.1) k.1) := by
  rw [gate, mat_joint, duet_apply, shutter_apply, vanalyze_apply]
  have e : (fun x => L (vsynth (shutter m (unit i)) x) (vsynth (shutter n (unit j)) x) k.2) =
      (m (freq i.1) * n (freq j.1) * L (unit i.2) (unit j.2) k.2) • osc (i.1+j.1) := by
    funext x
    simp only [shutter_unit, map_smul, smul_apply, Pi.smul_apply, smul_eq_mul, osc_add]
    ac_rfl
  rw [e, map_smul, analyze_osc]
  rfl

end

attribute [irreducible] gate

variable [Freq] [VertexAPI]
variable {m n o : Hy (V 3 → ℂ)}

theorem mask_gate (hm : Lens p m) (hn : Lens q n) (ho : Lens r o) :
    MaskPrice subpow p q r (gate L m n o) 1 := by
  refine VertexAPI.mask_of_mat (hm.scale.pos.mono le_of_lt) (hn.scale.pos.mono le_of_lt) (ho.scale.pos.mono le_of_lt)
    (((hm.shut.and hn.shut).and ho.shut).mono fun ⟨⟨a,b⟩,c⟩ =>
      (boxed_gate L a b c).1.boxed ((portBox_finite _).prod (portBox_finite _)) (portBox_finite _))
    (fun i j k h => ?_)

  classical
  simp only [mat_gate, ne_eq, mul_eq_zero, not_or, ev_and] at h
  obtain ⟨ho', ⟨⟨hm',hn'⟩,_⟩,e⟩ := h
  have e' : Ev (k.1 = i.1 + j.1) := e.mono fun h => by_contra (fun a => h (unit_of_ne a))
  have aux {p : Hy ℝ} {m : Hy (V 3 → ℂ)} (h : Lens p m) {ξ : Hy (V 3)} (he : Ev (m ξ ≠ 0)) :
      brk ξ ≲ₛ p :=
    .trans (.of_le (.of_forall (brk_nonneg _)) (.of_forall (brk_le _)))
      (h.scale.lower.add (.mul_left (.const _) (h.supp ξ he)))
  refine ⟨aux hm hm',aux hn hn',aux ho ho',?_⟩
  have cost : ‖L (unit i.2) (unit j.2) k.2‖ ≲ₛ 1 := by
    obtain ⟨R,hr⟩ := (Set.finite_range (fun d : ι × κ × σ => ‖L (unit d.1) (unit d.2.1) d.2.2‖)).bddAbove
    exact .trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (hr (Set.mem_range_self (i.2,j.2,k.2))))) (.const _)
  have h₁ : Ev (‖unit (i.1+j.1) k.1‖ = 1) := e'.mono fun h => by rw [h,unit_self,norm_one]
  have h₂ : Ev (brk (freq (k.1-i.1-j.1)) = 1) :=
    e'.mono fun h => by rw [h,add_sub_cancel_left,sub_self,freq_zero,brk_zero]

  simp only [mat_gate, norm_mul]
  fgrow [(hm.soft (freq i.1)).val, (hn.soft (freq j.1)).val, (ho.soft (freq k.1)).val, cost, h₁, h₂]

variable [PacketAPI]

omit [VertexAPI] in
theorem one_product {u : Hy (FSeq 3 ι)} {v : Hy (FSeq 3 κ)} (hu : Peak subpow u 1)
    (hv : OBall subpow 1 v 1) (fin : Ev (FinSupp v)) :
    OBall subpow 1 (vanalyze (fun x => L (vsynth u x) (vsynth v x))) 1 := by
  have h : (Tariff.basic subpow Unit).FieldCost (fun _ => vsynth v) 1 :=
    Tariff.fieldCost_basic.mpr ⟨.of_forall one_ne_zero, fun _ =>
      hv.congr (fin.mono fun a => (vanalyze_vsynth_finite a).symm)⟩
  have hc := h.clm (m := fun x => L (vsynth u x)) (.of_forall one_ne_zero)
    (fun _ => fin.mono fun a => continuous_vsynth a.summable)
    (hu.fin.mono fun a => L.continuous.comp (continuous_vsynth a.summable)) (fun x => by
      refine Pay.map (L.restrictScalars ℝ) ?_
      obtain ⟨_,ha,hp,he⟩ := hu.out
      refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) ha
      exact (hp.and he).mono fun ⟨a,b⟩ => (pi_norm_le_iff_of_nonneg a).mpr (b _))
  simpa only [one_mul] using (Tariff.fieldCost_basic.mp hc).2 ()

variable [SymbolAPI]

theorem fee_gate (hm : Lens p m) (hn : Lens q n) (ho : Lens r o) :
    Fee subpow p q r (gate L m n o) 1 := by
  have H := mask_gate L hm hn ho
  refine ⟨H, VertexAPI.of_test H.boxed ?_⟩
  intro u v w _ _ _ huv hw
  have fin := hm.shut.mono (fun h => h.fin u)
  have fin' := hn.shut.mono (fun h => h.fin v)
  have h : OBall subpow 1
      (vanalyze (fun x => L (vsynth (shutter m u) x) (vsynth (shutter n v) x))) 1 := by
    rcases huv with a|a
    · exact one_product L (by simpa using hm.priced.2 a.1) (by simpa using hn.priced.1.ap a.2) fin'
    · exact one_product L.flip (by simpa using hn.priced.2 a.2) (by simpa using hm.priced.1.ap a.1) fin
  have b := (ho.priced.1.ap h).congr (y := fire (gate L m n o) u v)
    (((hm.shut.and hn.shut).and ho.shut).mono fun ⟨⟨a,b⟩,c⟩ => by
      rw [(boxed_gate L a b c).2, duet_apply])
  have w' : OBall subpow 1⁻¹ (star w) 1 := by simpa using hw.star
  simpa only [one_mul,testArr_eq] using w'.pair b

end ExchangeProof

/-! ## Local range estimate -/

namespace Rate

variable [Freq]
local notation "N" => Freq.N

/-- A field is priced on a frequency range: it agrees through every
given soft multiple of the frequency with some field at that cost.
We don't require one choice uniform in the multiple. -/
structure Range (t : Rate I) (p : Hy ℝ) (f : Family (I → V 4 → ι → ℂ))
    (A : Hy ℝ) : Prop where
  low (i : Family I) : Low (N^10) (f i)
  tame : Tame A
  mimic (D : Hy ℝ) : D ≲ₛ p →
    ∃ g : Family (I → V 4 → ι → ℂ),
      (∀ i : Family I, Low (N^10) (g i)) ∧ t.Field g A ∧
      ∀ (i : Family I) (k : Hy (Λ 4)), Spect (g i - f i) k → Ev (D < ‖freq k‖)

end Rate

namespace ExchangeProof

variable [Freq]
local notation "N" => Freq.N

section

variable [PacketAPI] [HardAPI] [SymbolAPI] [VertexAPI]
variable [Testable I] [Testable J]
variable {t : Rate I} {u : Rate J} {v : Rate K}
variable {l : Family (K → I)} {h : Family (K → J)}
variable {f : Family (I → V 4 → ι → ℂ)} {g : Family (J → V 4 → κ → ℂ)}

def asReal (L : Operation ι κ σ) :
    (ι → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] σ → ℂ :=
  (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).comp (L.restrictScalars ℝ)

omit [PacketAPI] [HardAPI] [SymbolAPI] [VertexAPI] in
theorem fuzz_bilinear {X E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) {u u' : Hy (X → E)} {v v' : Hy (X → F)}
    (e : u ≋ u') (d : v ≋ v') (hu : ∀ x : Hy X, ‖u' x‖ ≲[poly] 1) (hv : ∀ x : Hy X, ‖v x‖ ≲[poly] 1) :
    (fun x => L (u x) (v x)) ≋ (fun x => L (u' x) (v' x)) := by
  refine .trans (g := fun x => L (u' x) (v x)) (fun x => ?_) (fun x => ?_)
  · simp only [dist_eq_norm, ← sub_apply, ← map_sub]
    exact (((e.norm_sub x).mul_left (.const _)).mul_right (hv x)).of_bound
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm₂ _ _)))
  · simp only [dist_eq_norm, ← map_sub]
    exact ((d.norm_sub x).mul_left (.mul_left (.const _) (hu x))).of_bound
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm₂ _ _)))

theorem cropCost (hp : Scale p) (hq : Scale q) {o : Hy (V 3 → ℂ)} (ho : Lens r o)
    (mix : Rate.Pairs p q r t u v l h C) (vv : v.Valid)
    (lf : ∀ i : Family I, Low p (f i)) (lg : ∀ i : Family J, Low q (g i))
    (hf : t.Field f A) (hg : u.Field g B) (L : Operation ι κ σ) :
    v.Field (fun k => crop o (fun y => L (f (l k) y) (g (h k) y))) (C*A*B) := by
  obtain ⟨m,hm,ef⟩ := Lens.fit hp lf
  obtain ⟨n,hn,eg⟩ := Lens.fit hq lg
  have deeds := ((hm.shut.and hn.shut).and ho.shut).mono fun ⟨⟨a,b⟩,c⟩ => boxed_gate L a b c
  have money := mix.cost (T := fun _ => gate L m n o) .one hf hg
    (fun _ => deeds.mono (fun a => a.1.1))
    (fun _ => fee_gate L hm hn ho)
  simp only [mul_one] at money
  refine vv.of_dust money fun k t => ?_
  have rf := (lf (l k)).reg
  have rg := (lg (h k)).reg
  have cf := (hm.low hp (lf (l k))).reg
  have cg := (hn.low hq (lg (h k))).reg
  have e := fuzz_bilinear (asReal L) (ef (l k)).symm (eg (h k)).symm cf.val rg.val
  have d := (((rf.bilinear (asReal L) rg).slice t).fuzz_dist
    ((cf.bilinear (asReal L) cg).slice t)).mp (fun x => e (tx t x))

  have d' := (ho.priced.1.mono subpow_le_poly).ap_right d
  simp only [one_mul, map_sub] at d'
  refine d'.congr ((deeds.and ho.shut).mono ?_)
  intro _ b
  rw [b.1.2, duet_apply, b.2.crop]
  simp only [snapshots_apply, crop, tx_zero, sp_tx]
  rfl

theorem range (hp : Scale p) (hq : Scale q) (hr : Scale r)
    (mix : Rate.Pairs p q r t u v l h C) (vv : v.Valid)
    (lf : ∀ i : Family I, Low p (f i)) (lg : ∀ i : Family J, Low q (g i))
    (hf : t.Field f A) (hg : u.Field g B) (L : Operation ι κ σ) :
    v.Range r (fun k y => L (f (l k) y) (g (h k) y)) (C*A*B) := by
  have hw (k : Family K) :=
    ((lf (l k)).mono hp.upper).bilinear (asReal L) ((lg (h k)).mono hq.upper)
  refine ⟨hw, ?_, fun D hD => ?_⟩
  · obtain ⟨_,ho,_⟩ := Lens.make hr (.refl _)
    exact vv.field_tame (cropCost hp hq ho mix vv lf lg hf hg L)
  obtain ⟨_,ho,e⟩ := Lens.make hr hD
  exact ⟨_,fun k => ho.low scale_top (hw k), cropCost hp hq ho mix vv lf lg hf hg L,
    fun k _ hs => (ho.spect_change scale_top (hw k) e hs).1⟩

end

def promote (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) →ₗ[ℂ] σ → ℂ) : Operation ι κ σ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)

section

variable [PacketAPI] [HardAPI] [SymbolAPI] [VertexAPI]
variable [Testable I] [Testable J] [Testable K]
variable {t : Tariff subpow I} {u : Tariff subpow J} {v : Tariff subpow K}
variable {l : Family (K → I)} {h : Family (K → J)}
variable {f : Family (I → V 4 → ι → ℂ)} {g : Family (J → V 4 → κ → ℂ)}
variable {a b c : Prop}

omit [VertexAPI] in
theorem of_cropCost {y : Family (K → V 4 → σ → ℂ)}
    (hr : Scale r) (hw : ∀ k : Family K, Bundle c r (y k))
    (hy : ∀ {o : Hy (V 3 → ℂ)}, Lens r o → v.sliced.Field (fun k => crop o (y k)) C) :
    v.Bill c r y C := by
  obtain ⟨_,ho,e⟩ := Lens.fit (f := y) hr (fun k => (hw k).low)
  obtain ⟨ha,hb⟩ := v.sliced_field.mp
    ((peakValid v False).field_fuzz (hy ho)
      (fun k => (ho.low hr (hw k).low).reg) (fun k => (hw k).low.reg) e)
  exact ⟨hr,ha,hw,hb⟩

theorem bill
    (mix : Tariff.Pairs p q r t u v l h C) (w : BandMix a p b q c r)
    (hf : t.Bill a p f A) (hg : u.Bill b q g B) (L : Operation ι κ σ) :
    v.Bill c r (fun k y => L (f (l k) y) (g (h k) y)) (C*A*B) := by
  have hw (k : Family K) : Bundle c r (fun x => L (f (l k) x) (g (h k) x)) :=
    (hf.bundle (l k)).bilinear (asReal L) (hg.bundle (h k)) w
  apply of_cropCost w.scale hw
  intro o ho
  have vv := peakValid v False
  exact cropCost hf.scale hg.scale ho mix.sliced vv hf.low hg.low
    ((t.sliced_field).mpr ⟨hf.tame,hf.cost⟩) ((u.sliced_field).mpr ⟨hg.tame,hg.cost⟩) L

open Cyl

theorem cbill [Later] [BridgeAPI]
    (mix : Tariff.Pairs p q r t u v l h C) (w : BandMix a p b q c r)
    (hf : t.CBill a p f A) (hg : u.CBill b q g B) (L : Operation ι κ σ) :
    v.CBill c r (fun k y => L (f (l k) y) (g (h k) y)) (C*A*B) := by
  refine .of_spot
    (fun k => (hg.bundle (h k)).at_zero.mono fun e => by rw [e,map_zero]) (fun j => ?_)
  obtain ⟨_,hm,he⟩ := nest_mask (mask_spotIn (n := 4))
  exact (bill mix w (hf.look hm j) (hg.spot j) L).congr
    (.of_forall (funext fun _ => (look_bilinear (asReal L) he ..).symm))

end

omit [Freq] in
theorem provider [PacketAPI] [HardAPI] [SymbolAPI] [VertexAPI] [BridgeAPI] :
    ExchangeAPI where
  bill mix w hf hg L := bill mix w hf hg (promote L)
  cbill mix w hf hg L := cbill mix w hf hg (promote L)
  slicedPeak_valid := peakValid
  sliced_real := slicedReal
  slicedPeak_field := peakField

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.ExchangeProof.provider

end ExchangeProof

/-! ## Recording a principal symbol and acting within the range

For use in the division, we also give a simple single-frequency
principal-symbol calculus for operators built from compact band
symbols and more general band symbols, applied to fields with
frequency bounded by `N^10`. Nonzero-frequency identities and
composition only have to be checked to principal order.

Call the expression *focused* if a compact band operator occurs
(in each summand). In this case we can act on a field priced in the
sense of `Rate.Range` and obtain full price. If the principal
expression vanishes this is improved by one power of frequency.
-/

namespace ExchangeProof

abbrev Row (ι : Type) := V 4 → ι → ℂ

variable [Freq]
local notation "N" => Freq.N

structure Principal (focus : Prop) (p : Hy ℝ) (T : Hy (Row ι → Row κ))
    (a : Hy (MSym 4 ι κ)) (A : Hy ℝ) : Prop where
  high : High p
  tame : Tame A
  data : ∃ m : Hy (MSym 4 ι κ),
    Band p 1 A m ∧ Band p 1 (A/p) (m-a) ∧
    (focus → Concentrated p m) ∧
    ∀ {f : Hy (Row ι)}, Low (N^10) f →
      Low (N^10) (T f) ∧ T f ≋ act capFreq 0 m f

namespace Principal

variable {F G : Prop} {a b : Hy (MSym 4 ι κ)} {T U : Hy (Row ι → Row κ)}

theorem low (h : Principal F p T a A) {f : Hy (Row ι)} (hf : Low (N^10) f) :
    Low (N^10) (T f) :=
  let ⟨_,_,_,_,h⟩ := h.data; (h hf).1

theorem mono (h : Principal F p T a A) (le : A ≲ₛ B) (hb : Tame B) :
    Principal F p T a B :=
  let ⟨_,m,e,j,k⟩ := h.data
  ⟨h.high,hb,_,m.mono le,e.mono (by fgrow [le]),j,k⟩

theorem price (h : Principal F p T a A) (he : A ≐ₛ B) :
    Principal F p T a B :=
  h.mono he.1 (by fgrow [h.tame, he, subpow_le_poly])

theorem focus (h : Principal F p T a A) (le : G → F) :
    Principal G p T a A :=
  let ⟨_,m,e,j,k⟩ := h.data
  ⟨h.high,h.tame,_,m,e,j ∘ le,k⟩

theorem set (h : Principal F p T a A) (d : Band p 1 (A/p) (a-b)) :
    Principal F p T b A :=
  let ⟨_,m,e,j,k⟩ := h.data
  ⟨h.high,h.tame,_,m,by simpa only [sub_add_sub_cancel] using e.add d,j,k⟩

theorem symbol (h : Principal F p T a A) (he : Ev (a = b)) :
    Principal F p T b A :=
  h.set (.congr .zero (he.mono fun e => by rw [e,sub_self]; rfl))

theorem congr (h : Principal F p T a A)
    (e : ∀ {f : Hy (Row ι)}, Low (N^10) f → Ev (T f = U f)) :
    Principal F p U a A :=
  let ⟨_,m,d,j,k⟩ := h.data
  ⟨h.high,h.tame,_,m,d,j, fun hf =>
    ⟨(k hf).1.congr (e hf), (Fuzz.of_eq (e hf)).symm.trans (k hf).2⟩⟩

theorem add (h : Principal F p T a A) (g : Principal F p U b A) :
    Principal F p (fun f => T f + U f) (a+b) A := by
  obtain ⟨_,m,d,j,k⟩ := h.data
  obtain ⟨_,n,d',j',k'⟩ := g.data
  refine ⟨h.high,h.tame,_,m.add n, (d.add d').congr (.of_forall (sub_add_sub_comm ..)),
    fun f => (j f).add (j' f), fun hf => ⟨(k hf).1.add (k' hf).1,?_⟩⟩
  simp only [map_add, LinearMap.add_apply]
  exact (k hf).2.add (k' hf).2

theorem neg (h : Principal F p T a A) :
    Principal F p (fun f => - T f) (-a) A := by
  obtain ⟨_,m,d,j,k⟩ := h.data
  refine ⟨h.high,h.tame,_,m.neg,d.neg.congr (.of_forall (by intro; abel)),
    fun f => (j f).neg, fun hf => ⟨(k hf).1.neg,?_⟩⟩
  simp only [map_neg, LinearMap.neg_apply]
  exact (k hf).2.neg

theorem sub (h : Principal F p T a A) (g : Principal F p U b A) :
    Principal F p (fun f => T f - U f) (a-b) A := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem zero (hp : High p) (ha : Tame A) :
    Principal (ι := ι) (κ := κ) F p (fun _ => 0) 0 A :=
  ⟨hp,ha,0,.zero,by simp only [sub_self]; exact .zero, fun _ => .zero,
    fun _ => ⟨.zero, by simp only [map_zero,LinearMap.zero_apply]; exact .refl _⟩⟩

theorem sum {X : Type} {s : Finset X}
    {T : Hy (X → Row ι → Row κ)} {a : Hy (X → MSym 4 ι κ)}
    (hp : High p) (ha : Tame A)
    (h : ∀ i ∈ s, Principal F p (T i) (a i) A) :
    Principal F p (fun f => ∑ i ∈ s, T i f) (∑ i ∈ s, a i) A := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero hp ha
  | insert _ _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

theorem band (h : Principal F p T a A) : Band p 1 A a := by
  obtain ⟨_,m,d,_,_⟩ := h.data
  simpa only [sub_sub_cancel] using m.sub (d.mono (by fgrow [h.high.large]))

variable [PacketAPI] [HardAPI]

theorem fuzz (h : Principal F p T a A) {f g : Hy (Row ι)}
    (hf : Low (N^10) f) (hg : Low (N^10) g) (e : f ≋ g) :
    T f ≋ T g := by
  obtain ⟨_,m,_,_,k⟩ := h.data
  exact (k hf).2.trans ((m.reg.act_fuzz .one _ hf.reg hg.reg e).trans (k hg).2.symm)

theorem comp {S : Hy (Row σ → Row ι)} {c : Hy (MSym 4 σ ι)}
    (h : Principal F p T a A) (g : Principal G p S c B) :
    Principal (F ∨ G) p (fun f => T (S f)) (fun z => a z * c z) (A * B) := by
  obtain ⟨_,m,d,j,k⟩ := h.data
  obtain ⟨_,n,d',j',k'⟩ := g.data
  refine ⟨h.high,h.tame.mul g.tame,_,
    m.mixed n h.high.gap h.tame g.tame (.comp 0 0 0), ?_,
    fun f => m.reg.mixed_concentrated n.reg h.high.gap (f.imp j j') _,?_⟩
  · have e := m.mixError n h.high.gap h.tame g.tame (.comp 0 0 0) 1
    simp only [mixError, mixTaylor_one, pow_one, ← mul_div_assoc, mul_one] at e
    refine (e.add (((m.mat_mul d').mono (by fgrow [])).add ((d.mat_mul g.band).mono
      (by fgrow [])))).congr (.of_forall ?_)
    intro
    funext z
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.mul_sub, Matrix.sub_mul,
      sub_add_sub_cancel]
  · intro f hf
    obtain ⟨l,v⟩ := k' hf
    refine ⟨(k l).1,(k l).2.trans ((m.reg.act_fuzz .one _ l.reg
      (n.reg.act_reg .one _ hf.reg) v).trans ?_)⟩
    exact m.reg.act_comp n.reg .one _ _ _ (hf.safe scale_top)

omit [PacketAPI] [HardAPI] in
/-- Cancellation of the principal symbol: restart with a cheaper symbol. -/
theorem cancel (h : Principal F p T a A) (he : Ev (a = 0)) :
    ∃ b : Hy (MSym 4 ι κ), Principal F p T b (A/p) := by
  obtain ⟨_,_,d,j,k⟩ := (h.symbol he).data
  simp only [sub_zero] at d
  exact ⟨_,h.high,h.tame.div h.high.scale.tame,_,d,
    Band.zero.congr (.of_forall (sub_self _).symm),j,k⟩

omit [PacketAPI] in
theorem action (hp : High p) (ha : Tame A) (h : Band p 1 A a)
    (hc : F → Concentrated p a) (θ : ℝ) :
    Principal F p (fun f => act capFreq θ a f) a A := by
  classical
  refine ⟨hp,ha,_,h.reorder hp.gap ha (0-θ),
    by simpa only [← mul_div_assoc,mul_one] using h.reorder_sub hp.gap ha (0-θ),
    fun f => h.reg.reorder_concentrated hp.gap (hc f) _,
    fun hf => ⟨h.reg.act_low .one scale_top.lower θ hf,?_⟩⟩
  simp only [act_reorder]
  exact .refl _

omit [PacketAPI] in
theorem compact (hp : High p) (ha : Tame A) (h : CompactBand p 1 A a)
    (θ : ℝ) :
    Principal True p (fun f => act capFreq θ a f) a A :=
  action hp ha (h.band hp.scale .one ha) (fun _ => h.concentrated) θ

omit [PacketAPI] [HardAPI] in
theorem direct (hp : High p) (ha : Tame A) (h : Band p 1 A a)
    (he : ∀ {f : Hy (Row ι)}, Low (N^10) f →
      Low (N^10) (T f) ∧ T f ≋ act capFreq 0 a f) :
    Principal False p T a A :=
  ⟨hp,ha,_,h,by simp only [sub_self]; exact .zero,False.elim,he⟩

def matVec : Matrix κ ι ℂ →L[ℝ] (ι → ℂ) →L[ℝ] κ → ℂ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

theorem position {m : Hy (V 4 → Matrix κ ι ℂ)}
    (hp : High p) (ha : Tame A) (h : Nice subpow 1 A m) (per : Ev (TPer m)) :
    Principal False p (fun f x => m x *ᵥ f x) (fun z => m z.1) A := by
  have lo := h.low .one ha.1 per
  exact direct hp ha (h.band_position per ha) fun hf =>
    ⟨(lo.mono scale_top.lower).bilinear matVec hf,
      (act_position lo .one 0 (hf.safe scale_top)).symm⟩

protected theorem pd [DecidableEq ι] (hp : High p) (d : Fin 4) :
    Principal (ι := ι) (κ := ι) False p (pd d)
      (fun z => (Complex.I * z.2 d) • 1) p := by
  let L : V 4 →L[ℝ] Matrix ι ι ℂ :=
    (ContinuousLinearMap.proj d).smulRight (Complex.I • 1)
  refine direct hp hp.scale.tame ((Band.snd.map L).congr ?_) fun hf =>
    ⟨hf.pd _,(act_diff _ (hf.safe scale_top) d).symm⟩
  simp [L]
  refine .of_forall (funext fun z => ?_)
  rw [← smul_assoc, Complex.real_smul, mul_comm]

theorem smul (h : Principal F p T a A) {c : Hy ℂ} (hc : ‖c‖ ≲ₛ B) (hb : Tame B) :
    Principal F p (fun f => c • T f) (c • a) (B*A) := by
  classical
  have h' : Nice subpow 1 B (fun _ : V 4 => c • (1 : Matrix κ κ ℂ)) := by
    apply Nice.const
    simp only [norm_smul]; exact .mul_right hc (.const _)
  refine (((position h.high hb h' (.of_forall (.const _))).comp h).focus Or.inr).symbol ?_ |>.congr ?_
  · exact .of_forall (funext fun _ => by rw [Matrix.smul_mul, Matrix.one_mul]; rfl)
  · exact fun _ => .of_forall (funext fun _ => by rw [Matrix.smul_mulVec, Matrix.one_mulVec]; rfl)

theorem spatial {v : Hy (ℝ → MSym 3 ι κ)}
    (hp : High p) (ha : Tame A) (h : Band p 1 A (asJoint v)) (θ : ℝ) :
    Principal False p (fun f y => act capFreq θ (v (y 0)) (fun x => f (tx (y 0) x)) (sp y))
      (asJoint v) A :=
  let ⟨_,m,d,_,k⟩ := (action hp ha h False.elim θ).data
  ⟨hp,ha,_,m,d,False.elim,fun hf =>
    ⟨h.reg.act_joint_low .one scale_top.lower scale_top.cap θ hf,
      (h.reg.act_joint .one θ (hf.safe scale_top)).symm.trans (k hf).2⟩⟩

theorem low_q (h : Principal F p T a A) {f : Hy (Row ι)}
    (hq : Scale q) (hf : Low q f) : Low q (T f) :=
  let ⟨_,m,_,_,k⟩ := h.data
  let ⟨l,e⟩ := k (hf.mono hq.upper)
  (m.reg.act_low .one hq.lower _ hf).fuzz l.reg e.symm

theorem packet_q (h : Principal F p T a A) {f : Hy (Row ι)}
    (hq : High q) (hf : Packet q f) : Packet q (T f) :=
  let ⟨_,m,_,_,k⟩ := h.data
  let ⟨l,e⟩ := k (hf.low.mono hq.upper)
  (m.reg.act_packet hq.gap _ hf).fuzz l.reg e.symm

theorem packet (h : Principal F p T a A) (focus : F) {f : Hy (Row ι)}
    (hf : Low (N^10) f) : Packet p (T f) :=
  let ⟨_,m,_,j,k⟩ := h.data
  let ⟨l,e⟩ := k hf
  (m.reg.act_packet_of_concentrated h.high.gap (j focus) _ hf.reg).fuzz l.reg e.symm

theorem tiny (h : Principal F p T a A) {f : Hy (Row ι)}
    (hf : Low (N^10) f) (ef : f ≋ 0) : T f ≋ 0 := by
  obtain ⟨_,m,_,_,k⟩ := h.data
  simpa only [map_zero] using (k hf).2.trans (m.reg.act_fuzz .one _ hf.reg .zero ef)

end Principal

/-- A packet priced for a rate. -/
structure Deposit (t : Rate I) (p : Hy ℝ) (f : Family (I → Row ι)) (A : Hy ℝ) : Prop where
  valid : t.Valid
  high : High p
  packet (i : Family I) : Packet p (f i)
  field : t.Field f A

namespace Deposit

variable {t : Rate I} {f g : Family (I → Row ι)}

theorem low (h : Deposit t p f A) (i : Family I) : Low p (f i) :=
  (h.packet i).low

theorem top (h : Deposit t p f A) (i : Family I) : Low (N^10) (f i) :=
  (h.low i).mono h.high.upper

theorem reg (h : Deposit t p f A) (i : Family I) : TReg (f i) :=
  (h.packet i).reg

theorem tame (h : Deposit t p f A) : Tame A :=
  h.valid.field_tame h.field

theorem congr (h : Deposit t p f A) (he : Ev (f = g)) : Deposit t p g A :=
  ⟨h.valid,h.high,fun i => (h.packet i).congr (he.mono (congrFun · _)),h.valid.field_congr h.field he⟩

theorem fuzz [PacketAPI] (h : Deposit t p f A) (rg : ∀ i : Family I, TReg (g i))
    (he : ∀ i : Family I, f i ≋ g i) : Deposit t p g A :=
  ⟨h.valid,h.high,fun i => (h.packet i).fuzz (rg i) (he i), h.valid.field_fuzz h.field h.reg rg he⟩

theorem mono (h : Deposit t p f A) (le : A ≲ₛ B) (hb : Tame B) : Deposit t p f B :=
  ⟨h.valid,h.high,h.packet,h.valid.field_mono h.field hb le⟩

theorem price (h : Deposit t p f A) (he : A ≐ₛ B) : Deposit t p f B :=
  h.mono he.1 (by fgrow [he,h.tame,subpow_le_poly])

theorem relax {u : Rate I} (h : Deposit t p f A) (e : t.Relax u) (vu : u.Valid) :
    Deposit u p f A :=
  ⟨vu,h.high,h.packet,e.field h.field⟩

theorem tune (h : Deposit t p f A) (hq : High q) (he : p ≐ₛ q) : Deposit t q f A :=
  ⟨h.valid,hq,fun i => (h.packet i).mono he,h.field⟩

theorem add (h : Deposit t p f A) (d : Deposit t p g A) : Deposit t p (f+g) A :=
  ⟨h.valid,h.high,fun i => (h.packet i).add (d.packet i),h.valid.field_add h.field d.field⟩

theorem neg (h : Deposit t p f A) : Deposit t p (-f) A :=
  ⟨h.valid,h.high,fun i => (h.packet i).neg,h.valid.field_neg h.field⟩

theorem sub (h : Deposit t p f A) (d : Deposit t p g A) : Deposit t p (f-g) A := by
  simp only [sub_eq_add_neg]
  exact h.add d.neg

theorem zero (vt : t.Valid) (hp : High p) (ha : Tame A) : Deposit (ι := ι) t p 0 A :=
  ⟨vt,hp,fun _ => .zero,vt.tiny ha fun i s => by simp; exact .zero⟩

theorem tiny [PacketAPI] (vt : t.Valid) (hp : High p) (ha : Tame A)
    (r : ∀ i : Family I, TReg (f i)) (e : ∀ i : Family I, f i ≋ 0) : Deposit t p f A :=
  (zero vt hp ha).fuzz r fun i => (e i).symm

theorem hsum {X : Hy Type} [Testable X] {s : Family (Finset X)}
    {f : Family (X → I → Row ι)} (vt : t.Valid) (hp : High p) (ha : Tame A)
    (hs : (fun [UIdx] => (s.card : ℝ)) ≲ₛ 1) (h : ∀ x : Family X, Ev (x ∈ s) → Deposit t p (f x) A) :
    Deposit t p (fun i => ∑ x ∈ s, f x i) A :=
  ⟨vt,hp,fun i => .hsum (hs.mono subpow_le_poly) (fun x hx => (h x hx).packet i),
    vt.field_congr (vt.field_sum ha hs (fun x hx => (h x hx).field))
      (.of_forall (funext fun _ => Finset.sum_apply ..))⟩

theorem sum {X : Type} {s : Finset X} {f : Family (X → I → Row ι)}
    (vt : t.Valid) (hp : High p) (ha : Tame A)
    (h : ∀ x ∈ s, Deposit t p (f x) A) :
    Deposit t p (fun i => ∑ x ∈ s, f x i) A := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero vt hp ha
  | insert _ _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

protected theorem star (h : Deposit t p f A) (r : t.IsReal) : Deposit t p (star f) A :=
  ⟨h.valid,h.high,fun i => (h.packet i).map (.pi fun i =>
    Complex.conjCLE.toContinuousLinearMap.comp (.proj i)), r h.top h.field⟩

theorem smul_std (h : Deposit t p f A) (z : ℂ) : Deposit t p (z • f) A :=
  ⟨h.valid,h.high,fun i => (h.packet i).map (z • ContinuousLinearMap.id ℝ _),
    h.valid.field_smul₁ h.field (.const _)⟩

theorem smul (h : Deposit t p f A) (c : Hy ℝ) (hc : c ≲ₛ B) (hb : Tame B) :
    Deposit t p (c • f) (B*A) := by
  refine ⟨h.valid,h.high,fun i => (h.packet i).const_smul (by fgrow [hc,hb,subpow_le_poly]),?_⟩
  simpa using h.valid.field_smul (c := (fun [UIdx] => (c:ℂ))) h.field hb (by simpa using hc.abs)

theorem real (h : Deposit t p f A) (r : t.IsReal) :
    Deposit t p (fun i x k => ((f i x k).re : ℂ)) A := by
  refine ((h.add (h.star r)).smul_std 2⁻¹).congr (.of_forall (funext fun i => funext fun x =>
    funext fun k => ?_))
  change (2:ℂ)⁻¹ * (_ + star _) = _
  rw [Complex.re_eq_add_conj, div_eq_inv_mul]; rfl

end Deposit

end ExchangeProof

namespace Rate

variable [Freq]
local notation "N" => Freq.N

theorem Range.of_field {t : Rate I} {f : Family (I → V 4 → ι → ℂ)}
    (v : t.Valid) (low : ∀ i : Family I, Low (N^10) (f i))
    (h : t.Field f A) : t.Range p f A := by
  refine ⟨low,v.field_tame h, fun _ _ => ⟨_,low,h,fun i k hs => ?_⟩⟩
  simp only [sub_self] at hs
  exact (Spect.zero hs).elim

/-- A trivial rate. It can be used to get packet assertions when
no price assertion is needed; or as a weakening. -/
def free (I : Hy Type) : Rate I where
  Cost _ A := Tame A

theorem free_valid : (free I).Valid where
  tame h := h
  congr h _ := h
  tiny h _ := h
  mono _ h _ := h
  smul h g _ := g.mul h
  add h _ := h
  sum h _ _ := h
  act_left _ h _ g _ := g.mul h

theorem free_real : (free I).IsReal :=
  fun _ h => h

theorem Valid.relax {t : Rate I} (v : t.Valid) : t.Relax (free I) :=
  fun h => v.tame h

theorem Pairs.free {t : Rate I} {u : Rate J}
    {l : Family (K → I)} {h : Family (K → J)}
    (vt : t.Valid) (vu : u.Valid) (hc : Tame C) :
    Pairs p q r t u (Rate.free K) l h C :=
  ⟨hc,fun hd x y _ _ => (((hc.mul hd).mul (vt.tame x)).mul (vu.tame y))⟩

end Rate

namespace ExchangeProof.Principal

variable [Freq] [PacketAPI] [HardAPI] [SymbolAPI]
variable {t : Rate I} {f : Family (I → Row ι)}
variable {F : Prop} {a : Hy (MSym 4 ι κ)} {T : Hy (Row ι → Row κ)}
local notation "N" => Freq.N

theorem apply (h : Principal F p T a A) (focus : F)
    (v : t.Valid) (hf : t.Range p f B) :
    Deposit t p (fun i => T (f i)) (A*B) := by
  obtain ⟨_,m,_,j,k⟩ := h.data
  obtain ⟨a,ha,ae⟩ := m.trim h.high.gap h.tame (j focus)
  obtain ⟨D,hd,_,he⟩ := ha.ballSym.radius h.high.pos
  obtain ⟨g,gl,gc,ge⟩ := hf.mimic D hd.1
  have reg := ha.ballSym.reg h.high.scale .one h.tame
  refine ⟨v,h.high,fun i => h.packet focus (hf.low i),v.field_fuzz
    (v.act_left gl gc h.high h.tame ha)
    (fun i => reg.act_reg .one _ (gl i).reg)
    (fun i => (k (hf.low i)).1.reg)
    (fun i => .trans ?_ ((k (hf.low i)).2.trans
      (m.reg.act_fuzz_near reg .one _ (hf.low i).reg
        (fun _ _ x ξ hc _ => ae x ξ hc))).symm)⟩
  apply Fuzz.sub_zero_iff.mp
  simp only [← map_sub]
  exact reg.act_left_zero .one ((gl i).sub (hf.low i)).reg fun l hl _ x =>
    .of_zero ((he.and (ge i l hl)).mono fun ⟨s,e⟩ => norm_eq_zero.mpr
      (by_contra fun c => not_le.mpr e (s x _ c)))

omit [HardAPI] in
theorem buffer_symbol [DecidableEq ι] [Testable I] (hp : High p)
    (hf : ∀ i : Family I, Packet p (f i)) :
    ∃ m : Hy (MSym 4 ι ι), CompactBand p 1 1 m ∧
      ∀ (i : Family I) (k : Hy (Λ 4)), Spect (f i) k →
        Ev (∀ x, m (x, freq k) = 1) := by
  obtain ⟨R,hr,hu,hw⟩ := width_packet hp.scale hf
  have hd : Ev (0 < p/R/2) := (hp.pos.and hr).mono fun ⟨a,b⟩ =>
    half_pos (div_pos a (zero_lt_one.trans_le b))
  obtain ⟨χ,hχ,e,_⟩ := SymbolAPI.neighborhood {ξ : V 4 | p/R ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ p*R} hd
  have he : p/R/2 ≐ₛ p := by fgrow [hr,hu]
  have h' : Nice subpow p⁻¹ 1 χ := (hχ.mono_budget (Budget.base_le _)).mono_freq
    (hd.mono fun g => inv_ne_zero g.ne') (by fgrow [he,hp.pos])
  refine ⟨fun z => χ z.2 • 1,⟨.of_forall (fun _ _ _ => rfl),
    fun _ ξ => .of_ξ ((h'.map ((ContinuousLinearMap.id ℝ ℝ).smulRight 1)) ξ),?_⟩,
    fun i k hk => (e.and (hw i k hk)).mono fun ⟨a,b⟩ _ => by simp only [(a _).1 b, one_smul]⟩
  intro x ξ h
  have est : Ev (p/R/2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ p*R + p/R/2) := by

    filter_upwards [e,h] with _ he hn
    obtain ⟨y,⟨hy,hy'⟩,hy''⟩ := (he ξ).2 (fun e => hn (by rw [e,zero_smul]))
    refine ⟨?_, (norm_le_insert' ξ y).trans (add_le_add hy' hy''.le)⟩
    rw [norm_sub_rev] at hy''
    linarith only [hy,hy'',norm_le_insert' y ξ]
  refine ⟨.trans (.of_le (.of_forall (norm_nonneg _)) (est.mono And.right)) (.add ?_ he.1),
    he.2.trans (.of_le (hd.mono le_of_lt) (est.mono And.left))⟩
  exact .mul_right .rfl hu

theorem buffer [Testable I] (hp : High p) (hf : ∀ i : Family I, Packet p (f i)) :
    ∃ m : Hy (MSym 4 ι ι), CompactBand p 1 1 m ∧
      ∀ i : Family I, act capFreq 0 m (f i) ≋ f i := by
  classical
  obtain ⟨m,h,e⟩ := buffer_symbol hp hf
  refine ⟨m,h,fun i => ?_⟩
  have low : Low 1 (fun _ : V 4 => (1 : Matrix ι ι ℂ)) := .const .one (.const _)
  refine ((h.ballSym.reg hp.scale .one .one).act_left_fuzz (low.symReg .one)
    .one (hf i).reg (fun k hk _ x => .of_zero ((e i k hk).mono fun e => by
      rw [e,sub_self,norm_zero]))).trans ?_
  simpa only [Matrix.one_mulVec] using act_position low .one 0 ((hf i).low.safe hp.scale)

theorem push [Testable I] (h : Principal F p T a A) (hf : Deposit t p f B) :
    Deposit t p (fun i => T (f i)) (A*B) := by
  have hout (i : Family I) := h.packet_q h.high (hf.packet i)
  obtain ⟨m,hm,e⟩ := buffer (f := fun i => T (f i)) h.high hout
  have out := ((compact h.high .one hm 0).comp h).apply (.inl trivial)
    hf.valid (.of_field hf.valid hf.top hf.field)
  simp only [one_mul] at out
  exact out.fuzz (fun i => (hout i).reg) e

end ExchangeProof.Principal

namespace Rate.Pairs

variable [Freq] {t : Rate I} {u : Rate J} {v : Rate K}
variable {l : Family (K → I)} {h : Family (K → J)}

theorem swap (e : Pairs p q r t u v l h C) : Pairs q p r u t v h l C := by
  refine ⟨e.tame, ?_⟩
  intro _ _ _ _ _ _ _ _ T _ _ _ d x y cap fee
  have hc (s : Hy ℝ) : CapReads (swapV (T s)) := by
    simp only [swapV_def]
    exact (cap s).mono fun a => .of_read fun _ _ e => a.read fun _ hw => e ⟨hw.2,hw.1⟩
  simpa only [fire_swapV, mul_right_comm] using
    e.cost (T := fun s => swapV (T s)) d y x hc (fun s => (fee s).swap)

theorem narrow (e : Pairs p q r t u v l h C) {p' q' : Hy ℝ}
    (hp : Scale p) (hq : Scale q) (hr : Scale r) (hp' : Scale p') (hq' : Scale q')
    (i : p' ≲ₛ p) (j : q' ≲ₛ q) : Pairs p' q' r t u v l h C :=
  ⟨e.tame, fun d x y cap fee => e.cost d x y cap fun s => (fee s).widen
    (hp'.pos.mono le_of_lt) (hq'.pos.mono le_of_lt) (hr.pos.mono le_of_lt)
    (hp.pos.mono le_of_lt) (hq.pos.mono le_of_lt) (hr.pos.mono le_of_lt) i j .rfl⟩

end Rate.Pairs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
