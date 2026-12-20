module
public import OAI.NumberTheory.BSD.C10.Decouple.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
public import OAI.NumberTheory.BSD.C10.Query.API
import OAI.NumberTheory.BSD.C10.Decouple.Bar
import OAI.NumberTheory.BSD.C10.Loss.Accum

noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C10.Decoupling

variable {e : Engine} {p : PConfig} {I : Idx} {E : e.External}
  {X : QHerm p.A}

/-- Total cap cost for columns of B. -/
def g (p : PConfig) (X : QHerm p.A) (I : Idx) (B : Matrix p.A I ℍ)
    (V : Formula e p.cfg E) (t : ℝ) : ℝ :=
  ∑ i : I, capCost (p.rank X) (p.W X (B * QCol.e i)) V t t

/-!
## Reading the loss

At right endpoint apply accumulated restrictions.
-/

section Engine
variable [DSL] [e.Good] [e.N.Master]

theorem wide : WideInjective e :=
  fun p I u _ _ hD hl h => Batch.injective e p I u hD hl h

variable [QueryAPI] [e.Queryable]

theorem acc {S : Seed} {n : ℕ} {l : Layout e p I S n} {B : Matrix p.A I ℍ}
    (hX : p.OK X) (s : Scene l X B S.right) (V : Formula e p.cfg E) :
    S.Cost (Fintype.card I) n (g p X I B V)
      (p.rank X V - s.roof.yRank l.x s.preDiv V) := by
  have hu : (l.Y X B S.right).submatrix l.u =
      (l.D - 1/(e.a : ℝ)) • (1 : QHerm l.M) := by
    rw [one_div]
    exact l.Y_u_right X B
  have h := Loss.accumulated l.old s.m.view s.m.cov s.ok (l.Y_old X B _)
    I B l.n_pos S.δ_pos l.hD S.A_pos.le l.fits l.u l.fresh
    (l.Y_link X B _) hu V S.u_nn (S.u_le_n l.n_pos) S.u_le_A
  rw [Scene.preDiv, S.right_add, mass_one, mul_one]
  refine s.cert.ready.cost ?_ ?_ ?_ h.nonneg h.lower h.upper
  · exact Finset.sum_nonneg fun i _ =>
      (p.W_ok hX _).capCost_nonneg V S.u_nn S.u_nn
  · exact Finset.sum_le_sum fun i _ =>
      (p.W_ok hX _).capCost_mono V (add_nonneg S.u_nn S.u_nn) (S.u_le_w n) (S.u_le_w n)
  · exact Finset.sum_le_sum fun i _ =>
      (p.W_ok hX _).capCost_mono V
        (add_nonneg (S.u_nn.trans (S.u_le_n l.n_pos)) (S.u_nn.trans S.u_le_A))
        (le_max_left ..) (le_max_right ..)

/-!
## Recovery
The stage and template uniformity of certificates lets us choose all
price parameters before even the stage.
-/

theorem step
    {S : Seed} {κ : ℝ} {n : ℕ}
    (cl : S.Cert e.N I n (S.left κ)) (cr : S.Cert e.N I n S.right)
    (Ω : Sample) (b : XStage I Ω) (E : e.External) :
    Nonempty (Decouple.Step e b E κ (fee (Fintype.card I) S.A) S.u S.η S.s (S.w n)) := by
  obtain ⟨l,hl,hr⟩ := Layout.exists_two e b.p I S cl.copies_pos b.cont b.ok b.B
    (S.left κ) S.right
  refine ⟨{
    t := l.extend b cl.ready.pos hl
    emb := l.port
    B := l.reach_port b.B
    X := fun x => (l.extend_X b cl.ready.pos hl x).trans (by rw [S.δ_div_left])
    split := l.keeps b cl.ready.pos hl
    G := l.G
    amp := l.supply
    vol := l.G_vol
    J := l.J
    mono := l.J_mono
    le := l.le_J
    upper := fun V x => ?_
    lower := fun V x => ?_ }⟩
  · obtain ⟨s⟩ := Scene.nonempty cl (hl x)
    exact s.compare.upper V
  · obtain ⟨s⟩ := Scene.nonempty cr (hr x)
    exact (s.compare.lower (acc (b.ok x) s V)).trans_eq
      (congrArg (l.post.rank · (l.J V)) (l.Z_shift _ _ _).symm)

theorem recovery
    (I : Idx) {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    ∃ C ≥ (1:ℝ), ∀ u ≥ (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ w ≥ u,
      ∀ Ω (r : XStage I Ω) E, Nonempty (Decouple.Step e r E κ C u η s w) := by
  obtain ⟨A,hA⟩ := exists_high e.a κ
  refine ⟨_, one_le_fee (Fintype.card I) (hA.pos hκ.1).le, fun u hu η hη => ?_⟩
  apply (hA.seed hκ (Fintype.card I) hu hη).mono
  rintro s ⟨S,rfl,rfl,rfl,rfl,hl,hr⟩
  obtain ⟨n,cl,cr⟩ := ((S.eventually_cert e.N I hl).and (S.eventually_cert e.N I hr)).exists
  exact ⟨_, S.u_le_w n, step cl cr⟩

/-!
## Price estimates on pointwise slopes

Only right endpoint needed. Here we can choose certificates in the barred
case after fixing everything else (single kernel application).
-/

def slope (p : PConfig) (X : QHerm p.A) (I : Idx) (B : Matrix p.A I ℍ)
    (V : Formula e p.cfg E) (s : ℝ) :=
  (p.rank (X + s • (1 : QHerm I).cong B) V - p.rank X V) / s

variable (hX : p.OK X)
include hX

theorem upper (I : Idx) (B : Matrix p.A I ℍ) (V : Formula e p.cfg E) :
    Upper E.lim.vol (g p X I B V) (slope p X I B V) := by
  obtain ⟨κ,hκ⟩ := Set.nonempty_Ioo.mpr (zero_lt_one (α := ℝ))
  obtain ⟨A,hA⟩ := exists_high e.a κ
  intro u hu η hη
  apply (hA.seed hκ (Fintype.card I) hu hη).mono
  rintro t ⟨S,rfl,rfl,rfl,-,-,hr⟩
  obtain ⟨n,c⟩ := (S.eventually_cert e.N I hr).exists
  obtain ⟨l,hl⟩ := Layout.exists_one e p I S c.copies_pos hX B S.right
  obtain ⟨s⟩ := Scene.nonempty c hl
  rw [slope, ← vary_def, show vary X B S.s = vary X B (S.δ / S.right) by rw [S.δ_div_right]]
  exact s.compare.slope_le (acc hX s V)

theorem lower (I : Idx) (B : Matrix p.A I ℍ) (V : Formula e p.cfg E)
    (hV : ∀ᶠ t : ℝ in 𝓝[>] 0, p.rank (X + t • (1 : QHerm I).cong B) V = p.rank X V)
    {C : Cfg} {r : Pack palette} (f : Face C p.cfg r) (x : Exit r) :
    let K := V ⊓ Formula.exitPull f x ⊥
    Lower E.lim.vol (g p X I B K) (slope p X I B K) := by
  intro K
  obtain ⟨κ,hκ⟩ := Set.nonempty_Ioo.mpr (zero_lt_one (α := ℝ))
  obtain ⟨A,hA⟩ := exists_high e.a κ
  refine ⟨fee (Fintype.card I) A, fun u hu η hη => ?_⟩
  apply ((hA.seed hκ (Fintype.card I) hu hη).and (hV.and
    (Seed.eventually_barCert e.N I (Bar.payload f X B) (Bar.load e f x X) (hA.pos hκ.1)))).mono
  rintro t ⟨⟨S,rfl,rfl,rfl,rfl,-,hr⟩,ht,hbar⟩
  obtain ⟨n,c,cb⟩ := ((S.eventually_cert e.N I hr).and (hbar S rfl rfl)).exists
  obtain ⟨l,hl⟩ := Layout.exists_one e p I S c.copies_pos hX B S.right
  obtain ⟨s⟩ := Scene.nonempty c hl
  refine ⟨_, S.u_le_w n, ?_⟩
  rw [slope]
  rw [← vary_def, show vary X B S.s = vary X B (S.δ / S.right) by rw [S.δ_div_right]] at ht ⊢
  exact s.compare.slope_ge (acc hX s K) inf_le_left ht (s.excess f x cb wide V)

/-!
Local Lipschitz gives finiteness on a singleton.
-/

omit [QueryAPI] [e.Queryable] in
theorem slope_bounded (I : Idx) (B : Matrix p.A I ℍ) (V : Formula e p.cfg E) :
    ∃ b, ∀ᶠ t in 𝓝[>] 0, b ≤ slope p X I B V t := by
  obtain ⟨K,U,hU,hK⟩ := p.rank_locallyLipschitzOn V hX
  rw [nhdsWithin_eq_nhds.mpr (p.isOpen_ok.mem_nhds hX)] at hU
  let D := (1 : QHerm I).cong B
  have h : Tendsto (fun t : ℝ => X + t • D) (𝓝[>] 0) (𝓝 X) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [zero_smul, add_zero] using!
      ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).smul_const D).const_add X
  refine ⟨-(K * ‖D‖), ?_⟩
  filter_upwards [self_mem_nhdsWithin, h.eventually (eventually_mem_set.mpr hU)] with t ht hut
  have hh := hK.dist_le_mul _ hut _ (mem_of_mem_nhds hU)
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hh
  rw [slope, le_div_iff₀ ht, neg_mul, mul_assoc, mul_comm _ t]
  exact (abs_le.mp hh).1

theorem finite (x : QCol p.A) (V : Formula e p.cfg E) :
    CapFinite (p.rank X) (p.W X x) V := by
  obtain ⟨b,hb⟩ := slope_bounded hX .unit x V
  obtain ⟨M,hM⟩ := (upper hX .unit x V).bounded hb
  refine ⟨M, fun u hu => ?_⟩
  have h := hM u hu
  have hx : x * QCol.e () = x := Matrix.ext fun _ _ => QCol.mul_e_apply ..
  rw [g, Fintype.sum_unique, hx] at h
  exact h

theorem g_limit (I : Idx) (B : Matrix p.A I ℍ) (V : Formula e p.cfg E) :
    Tendsto (g p X I B V) atTop (𝓝 (-∑ i : I, p.h X (B * QCol.e i) V)) := by
  rw [← Finset.sum_neg_distrib]
  refine tendsto_finsetSum _ (fun i _ => ?_)
  rw [PConfig.h, neg_neg]
  exact (finite hX _ V).tendsto (QueryAPI.W_ok hX _)

end Engine

/-! ## Interface -/

public theorem result [DSL] [QueryAPI] : Decouple := by
  constructor
  · intro p X hX x e _ _ _ E V
    exact finite hX x V
  · intro p X hX I B e _ _ _ E V c hc
    have h := (upper hX I B V).eventually_lt (g_limit hX I B V) hc
    exact h.mono fun _ ht => ht.le
  · intro p X hX I B e _ _ _ E V hV C r f x K
    have h := Lower.limit (lower hX I B V hV f x) (upper hX I B K) (g_limit hX I B K)
    exact h
  · intro e _ _ _ I κ hκ
    exact recovery (e := e) I hκ

end OAI.NumberTheory.BSD.C10.Decoupling
