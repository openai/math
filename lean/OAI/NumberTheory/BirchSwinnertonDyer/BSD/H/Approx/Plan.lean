module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Angular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Closure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap.Joint

/-!
# Financing the transfer for boxes

Build tape witnesses from the local comparison paid at angular packets,
and verify the tariff asymptotics giving `Pass`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open _root_.Filter Filter MeasureTheory Topology Packet P2 Model Row Reel Transfer
open scoped RealInnerProductSpace NumberField NNReal
open BSD.P2.Count (Scale)

variable {F : Level} {σ : Scale} {s : Finset (FPlace F)}
  {t : Tariff} {R : Shape Tick} {y : Wagon s R}

structure Plan (t : Tariff) (σ : Scale) (y : Wagon s R) where
  award : Award t
  D : Shade F
  h : ℝ
  gen : Generators D.K h
  c : Count.Coords σ
  B : FreqBox
  P : ℕ+ → Ramp B
  sharp : Sharpens P
  M : Radix σ
  deep : DeepBox s B M
  tape : BoxTape D c P M y
  ξ : ℝ
  pos : 0 < ξ

namespace Plan
variable (p : Plan t σ y)

abbrev k (σ : Scale) (i : Shot) : ℝ := σ.k i.n

lemma kpos (σ : Scale) (i : Shot) : 0 < k σ i := Model.Radix.k_pos ..

def len (j : ℝ) := p.ξ * j^3
def reach (j : ℝ) (i : Shot) := k σ i * p.len j
def span (σ : Scale) (j : ℝ) (i : Shot) := U σ i * j^4
def order (i : Shot) := rounds σ p.B.h i.n
def wall (j : ℝ) (i : Shot) := (1+3*j⁻¹) * p.reach j i / span σ j i

variable {j : ℝ}

@[instance_reducible]
def gap (hj : 2 ≤ j) (i : Shot) (Q : Frame) : Gap F where
  D := p.D
  e := Q.turn north
  z := Q.turn east
  ortho := (Q.inner_map_map ..).trans north_east
  d := span σ j i
  d_pos := mul_pos (U_pos ..) (pow_pos (by linarith) _)
  L := p.reach j i
  L_pos := mul_pos (kpos ..) (mul_pos p.pos (pow_pos (by linarith) _))
  ε := j⁻¹
  ε_pos := inv_pos.mpr (by linarith)
  ε_le := by simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hj
  B := p.B
  P := p.P i.R
  m := p.order i
  M := p.M i.n
  Mpos := p.M.pos _

abbrev Λ (i : Shot) := Letter p.D.K (p.M i.n)

def slots (i : Shot) : ℝ := (i.N:ℝ)*p.c.card i.n

variable (hj : 2 ≤ j) (i : Shot)

lemma walls (Q : Frame) :
    (p.gap hj i Q).right - (p.gap hj i Q).left = p.wall j i := by
  simp only [gap,Gap.left,Gap.right,wall]
  ring

lemma space : (p.gap hj i 1).slab.share ≤ p.wall j i / 2 := by
  rw [← p.walls hj i 1]
  let g := p.gap hj i 1
  exact Sector.share_slab_le g.ortho (g.left_neg.trans g.right_pos).le

lemma share (Q : Frame) : (p.gap hj i Q).slab.share = (p.gap hj i 1).slab.share :=
  (Sector.share_slab (p.gap hj i Q).ortho ..).trans (Sector.share_slab (p.gap hj i 1).ortho _ _).symm

lemma images (Q : Frame) :
    ∃ e : ∀ t, row i R t ≃ (Fin i.N → p.c i.n → p.Λ i),
      ∀ (d : ℝ≥0), 0 < (d:ℝ) → ∃ W : World s (p.Λ i),
        (∀ v : s, (p.gap hj i Q).Film v.val d (W v)) ∧
        EmitsTape σ j Q d e (y.dil p.ξ) ((W.reps (p.c i.n)).reps (Fin i.N)) := by
  obtain ⟨e,he⟩ := p.tape i
  refine ⟨e,fun d hd => ?_⟩
  have pos : 0 < p.ξ * (d*horizon j) :=
    mul_pos p.pos (mul_pos hd (pow_pos (by linarith) _))
  choose Y op realize using he _ pos
  let g := p.gap hj i Q
  let r (v : s) := Reel.shift (fun _ => (d:ℝ) • g.A)
    (Reel.map (fun _ => Space.map Q) (Y v))
  let W : World s (p.Λ i) := fun v => reindex DeskZoom.t (r v)
  refine ⟨W, fun v => ⟨r v, ?_,rfl⟩, ?_⟩
  · let stain := Stain.branch fun q =>
      k σ i * (p.ξ * (d*horizon j)) * (p.P i.R).ψ (horizontal g.e q)
    have f : BoxOp (g.box v.val) g.decode (Reel.map (fun _ => Space.map Q) (Y v)) 0 stain :=
      op v Q
    have eq : stain.shift ((d:ℝ) • g.A) = g.primary d := by
      ext q
      · simp [stain,Gap.primary]
      · simp only [stain,Gap.primary,Gap.J,Stain.shift_j,Stain.branch_j,pitch_smul,
          horizon,g,gap,reach,len]
        ring
    have out := f.shift ((d:ℝ) • g.A)
    rw [zero_add,eq] at out
    exact out
  · intro v a
    obtain ⟨b,h⟩ := realize v a.2
    refine ⟨b, ?_⟩
    simp only [Wagon.dil,h,map_mul,Factor.map_cash, map_prod,World.reps,reps_def,
      Finset.prod_apply, Reel.pull_apply,Factor.pull_pull,W,reindex_apply,
      DeskZoom.t_eq,r,Reel.shift_apply, Reel.map_apply, Factor.map_map]
    simp only [Factor.pull_map]
    rw [Finset.prod_comm]
    rfl

lemma ticket (Q : Frame) (c : ℝ≥0) (hc : 0 < (c:ℝ)) (cost : ℝ) (q : Quote)
    (pack : Possible (p.gap hj i Q).basis p.D.τ (p.gap hj i Q).req q)
    (price : (p.gap hj i Q).req.price p.D.deg (2*p.reach j i*World.mass s) q ≤ cost) :
    Ticket σ i j Q c (y.dil p.ξ) (p.slots i * (cost + (p.gap hj i 1).overhead s)) := by
  obtain ⟨e,h⟩ := p.images hj i Q
  obtain ⟨L,f,l⟩ := h c hc
  obtain ⟨S,g,r⟩ := h (short j) (tiny_pos (by linarith))
  have k := (p.gap hj i Q).cert c q pack
    (fun v => ⟨p.M.pos _, p.deep v _⟩) (L := L) (S := S) f g price
  have ov : (p.gap hj i Q).overhead s = (p.gap hj i 1).overhead s := by
    unfold Gap.overhead
    rw [share]
    rfl
  classical
  apply Ticket.tape e _ l r
  have rep := (k.reps (p.c i.n)).reps (Fin i.N)
  rw [Fintype.card_fin,ov,← mul_assoc] at rep
  exact rep

def mark (i : Shot) : Stamp := ⟨p.B.asBand,p.order i⟩
def bank (i : Shot) := (p.mark i).mass *
  (Real.log (p.M i.n) + p.order i * t.error p.D p.h p.B)

def extra (j : ℝ) (i : Shot) :=
  World.mass s * p.reach j i *
    (2*p.D.deg*Real.log 2 + p.order i * j⁻¹ * loss (p.P i.R))

lemma mass_nonneg (s : Finset (FPlace F)) : 0 ≤ World.mass s :=
  Finset.sum_nonneg fun _ _ => (wf_pos _).le

lemma slots_nonneg : 0 ≤ p.slots i := by unfold slots; positivity

lemma bank_nonneg : 0 ≤ p.bank i := by
  have err : 0 < t.error p.D p.h p.B := t.error_pos _ p.gen
  apply mul_nonneg (p.mark i).mass_nonneg
  exact add_nonneg (Real.log_nonneg (by exact_mod_cast p.M.pos _)) (by positivity)

include hj in
lemma extra_nonneg : 0 ≤ p.extra j i := by
  have r : 0 < p.reach j i := (p.gap hj i 1).L_pos
  have jp : 0 < j := by linarith
  have := loss_nonneg (p.P i.R)
  have l := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have m := mass_nonneg s
  unfold extra
  positivity

/-- The market can finance each rotation, at controlled average price. -/
def Provided (hj : 2 ≤ j) (i : Shot) : Prop :=
  Funded (p.gap hj i 1).basis p.D.τ (fun Q => (p.gap hj i Q).req)
    (2*p.reach j i*World.mass s) ((p.gap hj i 1).slab.share * p.bank i)

lemma buy (prov : p.Provided hj i) (c : ℝ≥0) (hc : 0 < (c:ℝ)) :
    ∃ f, Integrable f Packet.haar ∧
      (∫ Q, f Q ∂Packet.haar) ≤ p.slots i * (p.wall j i / 2 * (p.bank i + p.extra j i)) ∧
      ∀ Q, Ticket σ i j Q c (y.dil p.ξ) (f Q) := by
  obtain ⟨f,int,budget,pack⟩ := prov
  refine ⟨fun Q => p.slots i * (f Q + (p.gap hj i 1).overhead s),
    (int.add (integrable_const _)).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul,integral_add int (integrable_const _),integral_const,
      probReal_univ,one_smul]
    apply mul_le_mul_of_nonneg_left _ (p.slots_nonneg i)
    exact ((add_le_add budget le_rfl).trans_eq
      (mul_add _ _ (p.extra j i)).symm).trans (mul_le_mul_of_nonneg_right (p.space hj i)
        (add_nonneg (p.bank_nonneg i) (p.extra_nonneg hj i)))
  · intro Q
    obtain ⟨q,hq,hp⟩ := pack Q
    exact p.ticket hj i Q c hc _ q hq hp

private lemma band_ratio (B : FreqBox) : B.b / B.a ≤ 1.85 := by
  rw [FreqBox.a,FreqBox.b,← Real.exp_sub, neg_sub_neg]
  apply (Real.exp_le_exp.mpr B.len_le).trans
  rw [show (0.54:ℝ) = (3:ℕ) * (0.18:ℝ) by norm_num,Real.exp_nat_mul]
  have h := Real.exp_bound_div_one_sub_of_interval (x := 0.18) (by norm_num) (by norm_num)
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h 3).trans (by norm_num)

lemma order_ratio : Tendsto (fun i => p.order i / k σ i) (shot σ) (𝓝 p.B.h) :=
  (rounds_tendsto σ p.B.pos.le).comp (tendsto_shot_n σ)

lemma log_ratio : Tendsto (fun i : Shot => Real.log (p.M i.n) / k σ i)
    (shot σ) (𝓝 p.M.width) :=
  p.M.tendsto.comp (tendsto_shot_n σ)

lemma k_top (σ : Scale) : Tendsto (k σ) (shot σ) atTop :=
  σ.k_real.comp (tendsto_shot_n σ)

lemma mass_ratio : Tendsto (fun i => (p.mark i).mass / k σ i) (shot σ) (𝓝 p.B.ν) := by
  rw [p.B.band_ν]
  apply (p.order_ratio.mul_const p.B.asBand.mass).congr
  intro i
  exact div_mul_eq_mul_div _ _ _

lemma order_top : Tendsto (fun i => (p.order i : ℝ)) (shot σ) atTop :=
  (p.order_ratio.pos_mul_atTop p.B.pos (k_top σ)).congr fun _ =>
    div_mul_cancel₀ _ (kpos _ _).ne'

include hj in
lemma wall_limit : Tendsto (p.wall j) (shot σ) (𝓝 0) := by
  intro S hS
  apply eventually_shot.mpr
  refine .of_forall fun n => .of_forall fun R => ?_
  have jp : 0 < j := by linarith
  have lim : Tendsto (fun N => p.wall j ⟨n,R,N⟩) uMany (𝓝 0) :=
    (tendsto_const_nhds (x := (1+3*j⁻¹) * (σ.k n * p.len j))).div_atTop
      ((tendsto_U_N σ n R).atTop_mul_const (pow_pos jp 4))
  exact lim hS

lemma provided : ∀ᶠ i in (shot σ).toFilter, p.Provided hj i := by
  obtain ⟨M,m,lo,hi⟩ : ∃ M : ℝ, 1 ≤ M ∧ p.M.width < M*p.B.h ∧
      2*p.len j*World.mass s < M*p.B.ν := by
    apply Filter.Eventually.exists (f := atTop)
    simp_rw [← div_lt_iff₀ p.B.pos,← div_lt_iff₀ p.B.ν_pos]
    exact (eventually_ge_atTop _).and ((eventually_gt_atTop _).and (eventually_gt_atTop _))
  obtain ⟨δ,hδ,K,give⟩ :=
    p.award (NumberField.RingOfIntegers.basis p.D.K) p.D.τ p.gen north_east
      (one_lt_div p.B.a_pos |>.mpr p.B.a_lt_b) (band_ratio _) m
  filter_upwards [p.log_ratio.eventually_lt (p.order_ratio.const_mul M) lo,
    (p.mass_ratio.const_mul M).eventually_const_lt hi,
    (p.wall_limit hj).eventually_le_const hδ, p.order_top.eventually (eventually_ge_atTop (K:ℝ))]
    with i log mass wall order
  let g := p.gap hj i 1
  have cheap : 2*p.reach j i * World.mass s ≤ M * (p.mark i).mass := by
    rw [← mul_div_assoc,lt_div_iff₀ (kpos _ _)] at mass
    apply le_trans _ mass.le
    unfold reach; apply le_of_eq; ring
  have rp : 0 < p.reach j i := g.L_pos
  have paid := give (p.mark i) (by exact_mod_cast order) rfl _ (p.M.pos i.n)
    (by rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (kpos _ _)] at log; exact log.le)
    _ (mul_nonneg (by positivity) (mass_nonneg s)) cheap _ _ g.left_neg.le g.right_pos.le
    (g.left_neg.trans g.right_pos) ((p.walls hj i 1).trans_le wall)
  rw [show (p.mark i).band.len = p.B.len from p.B.band_len,mul_assoc (Sector.share _)] at paid
  exact paid

lemma norm_bill :
    Tendsto (fun i => p.bank i / k σ i ^ 2) (shot σ)
      (𝓝 (p.B.ν * (p.M.width + p.B.h * t.error p.D p.h p.B))) := by
  apply (p.mass_ratio.mul (p.log_ratio.add
    (p.order_ratio.mul_const (t.error p.D p.h p.B)))).congr
  intro i
  rw [bank]
  ring

lemma norm_extra (j : ℝ) :
    Tendsto (fun i => p.extra j i / k σ i ^ 2) (shot σ) (𝓝 0) := by
  have l : Tendsto (fun i : Shot => loss (p.P i.R)) (shot σ) (𝓝 0) :=
    (loss_limit p.sharp).comp ((tendsto_shot_R _).mono_right uMany_top)
  have h := (((k_top σ).const_div_atTop (2*p.D.deg*Real.log 2)).add
    ((p.order_ratio.mul_const (j⁻¹)).mul l)).const_mul (World.mass s * p.len j)
  simp only [mul_zero,add_zero] at h
  apply h.congr
  intro i
  have := kpos σ i
  unfold extra reach
  field_simp

lemma unit_sq (σ : Scale) (i : Shot) :
    (U σ i)^2 = k σ i^2 * (σ.s i.n * i.N / 2) := by
  have h := σ.s_pos i.n
  rw [U,mul_pow,Real.sq_sqrt (by positivity)]

def total (j : ℝ) (i : Shot) :=
  j / U σ i * (p.slots i * (p.wall j i / 2 * (p.bank i + p.extra j i)))

def price := t.price p.D p.h p.B p.c.volume p.M.width

include hj in
lemma total_limit : Tendsto (p.total j) (shot σ) (𝓝 ((1+3*j⁻¹) * p.ξ * p.price)) := by
  have vol : Tendsto (fun i => k σ i * p.c.card i.n / σ.s i.n) (shot σ) (𝓝 p.c.volume) :=
    p.c.tendsto.comp (tendsto_shot_n _)
  have h := (vol.mul (p.norm_bill.add (p.norm_extra j))).const_mul ((1+3*j⁻¹)*p.ξ)
  rw [add_zero, ← mul_assoc p.c.volume] at h
  apply h.congr
  intro i
  unfold total slots wall reach span len
  have uk := U_pos σ i
  have sk := σ.s_pos i.n
  have kk := kpos σ i
  have jp : 0 < j := by linarith
  field_simp
  rw [unit_sq]
  ring

lemma under (c : ℝ≥0) (hc : 0 < (c:ℝ)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in (shot σ).toFilter,
      ∃ f, Integrable f Packet.haar ∧
        j / U σ i * (∫ Q, f Q ∂Packet.haar) ≤ p.ξ*p.price + ε ∧
        ∀ Q, Ticket σ i j Q c (y.dil p.ξ) (f Q) := by
  have h : Tendsto (fun j => (1+3*j⁻¹)*p.ξ*p.price) atTop (𝓝 (p.ξ*p.price)) := by
    simpa using (((tendsto_inv_atTop_zero.const_mul (3:ℝ)).const_add 1).mul_const p.ξ).mul_const p.price
  filter_upwards [eventually_ge_atTop (2:ℝ),
    h.eventually_lt_const (lt_add_of_pos_right _ he)] with j hj lim
  filter_upwards [p.provided hj,(p.total_limit hj).eventually_le_const lim] with i prov cap
  obtain ⟨f,int,hf,out⟩ := p.buy hj i prov c hc
  exact ⟨f,int,(mul_le_mul_of_nonneg_left hf
    (div_nonneg (by linarith) (U_pos _ _).le)).trans cap,out⟩

end Plan

theorem Pass.box (award : Award t)
    {D : Shade F} {h : ℝ} {c : Count.Coords σ} {B : FreqBox} {P : ℕ+ → Ramp B} {M : Radix σ}
    (sharp : Sharpens P) (deep : DeepBox s B M) (tape : BoxTape D c P M y) (gen : Generators D.K h) :
    Pass σ y (t.price D h B c.volume M.width) :=
  fun ξ pos => Plan.under (σ := σ) (y := y)
    ⟨award,D,h,gen,c,B,P,sharp,M,deep,tape,ξ,pos⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
