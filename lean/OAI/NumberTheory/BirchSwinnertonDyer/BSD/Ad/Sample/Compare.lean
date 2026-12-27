module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Finsum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Probe.Fourier

/-!
# Single-probe arithmetic comparison
-/

@[expose] public section
noncomputable section

/-!
## Finite-place bill
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Sample

open Flat H Filter Topology
open scoped Classical

variable {K : SubNF} [NumberField K]

def arch (a : Envelope) := a (.infinite ratInf)
def fin (a : Envelope) (v : FPlace K) := a (.finite (v.below ℚ))

private theorem small (a : Envelope) :
    Function.HasFiniteSupport (fun v => a (.finite v)) :=
  (BSD.Place.hasFiniteSupport_iff _).mp (Finsupp.hasFiniteSupport _)

theorem small_fin (a : Envelope) : Function.HasFiniteSupport (fin (K:=K) a) :=
  show ∀ᶠ v in cofinite, fin (K:=K) a v = 0 from
    (FPlace.tendsto_below ℚ).eventually (show ∀ᶠ v in cofinite, a (.finite v) = 0 from small a)

private theorem mass (v : FPlace ℚ) :
    ∑ w : {w : FPlace K // w.below ℚ = v}, wf w.val = 1 := by
  simp only [wf, ← FPlace.relDegree_rat]
  rw [← Finset.sum_div, ← Nat.cast_sum, FPlace.sum_relDegree, div_self]
  exact_mod_cast Module.finrank_pos.ne'

theorem fin_bill (a : Envelope) :
    (∑ᶠ w : FPlace K, wf w * fin a w) = bill a - arch a := by
  rw [bill, BSD.Place.finsum_split _ (Finsupp.hasFiniteSupport _),
    finsum_eq_single (fun v => a (.infinite v)) ratInf (fun _ h => (h (Subsingleton.elim ..)).elim),
    arch, add_sub_cancel_right]
  let f (w : FPlace K) := wf w * fin a w
  have hf : Function.HasFiniteSupport f := by
    change ∀ᶠ w in cofinite, wf w * fin (K:=K) a w = 0
    exact (show ∀ᶠ w in cofinite, fin (K:=K) a w = 0 from small_fin a).mono
      (fun _ h => by rw [h,mul_zero])
  let e := Equiv.sigmaFiberEquiv (fun w : FPlace K => w.below ℚ)
  calc
    _ = ∑' w, f w := (tsum_eq_finsum hf).symm
    _ = ∑' j, (f ∘ e) j := (e.tsum_eq f).symm
    _ = ∑' v, ∑' w, (f ∘ e) ⟨v,w⟩ :=
      (e.summable_iff.mpr (summable_of_hasFiniteSupport hf)).tsum_sigma
    _ = ∑' v, a (.finite v) := tsum_congr fun v => by
      rw [tsum_fintype]
      change ∑ w : {w : FPlace K // w.below ℚ = v}, wf w.val * a (.finite (w.val.below ℚ)) = _
      have he (w : {w : FPlace K // w.below ℚ = v}) : w.val.below ℚ = v := w.prop
      simp only [he, ← Finset.sum_mul, mass, one_mul]
    _ = _ := tsum_eq_finsum (small a)

theorem exists_gal_abs (w : FPlace K) :
    ∃ g : GalAbs ℚ, ∀ x : K, w.abs x = (w.below ℚ).absClosure (g x) := by
  let v := w.below ℚ
  obtain ⟨i,e⟩ := v.exists_over (w:=w) rfl
  obtain ⟨g,hg⟩ := res_surjective K ((qbarComplex.comp i).toRingHom)
  refine ⟨g, fun x => ?_⟩
  have eq : g x = i x := qbarComplex.injective (DFunLike.congr_fun hg x)
  rw [eq]
  exact (congrArg (fun w => w.abs x) e.symm).trans (v.abs_over i x)

end BSD.Ad.Sample

/-!
## Bridge recurrence

Apply the bridge recurrence to a single Laurent coefficient. With one packet's
cost bounded uniformly, bound its cost even on other packets after moving the
hub. Wrappers `Above` etc. use extension over restriction to the coefficient
field; `Span` argument below uses Ad's A10 estimates.
-/

namespace BSD.Ad.Sample

open Flat H Filter Topology
open scoped Classical

open scoped BigOperators

abbrev Above (H : TF Base (AlgebraicClosure ℚ)) (K : SubNF) (g : GalAbs ℚ)
    {l} (P : Price Base l) : Prop :=
  P.Over H K.val.toRingHom (res K g)

private theorem avg_loss {ι : Type} [Fintype ι] [Nonempty ι]
    {s : Set ι} {f : ι → ℝ} {d S u : ℝ}
    (hd : 0 ≤ d)
    (th : Nat.card ι ≤ d * s.ncard) (hi : ∀ i, f i ≤ S) (hs : ∀ i ∈ s, f i ≤ u) :
    S-u ≤ d * (S - 𝔼 i, f i) := by
  have e := Finset.expect_sub_distrib Finset.univ (fun _ => S) f
  rw [Finset.expect_const Finset.univ_nonempty] at e
  rw [← e]
  have hp (i) := sub_nonneg.mpr (hi i)
  rcases le_total S u with h|h
  · exact (sub_nonpos.mpr h).trans (mul_nonneg hd (Finset.expect_nonneg fun i _ => hp i))
  refine le_of_mul_le_mul_left ?_ (show 0 < (Nat.card ι : ℝ) by exact_mod_cast Nat.card_pos)
  refine (mul_le_mul_of_nonneg_right th (sub_nonneg.mpr h)).trans ?_
  rw [mul_left_comm (Nat.card ι : ℝ) d, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_mul_expect,
    Set.ncard_eq_toFinset_card, ← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum (g:= fun i => S-f i) (fun i hi =>
    sub_le_sub_left (hs i ((s.toFinite.mem_toFinset).mp hi)) S)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hp i)

private theorem recurrence {d loss budget h u v c : ℝ} {n : ℕ} (S : ℝ → ℝ)
    (hd : 1 ≤ d) (hb : 0 ≤ budget) (hc : 0 < c)
    (hv : d*budget+2*d*c ≤ v-u)
    (hn : d*loss ≤ n*c)
    (base : S h - u ≤ d*loss)
    (step : ∀ r ≥ h, 2*d*S (r+2) ≤ (2*d-1)*S r + d*budget+u) :
    S (h+2*n) < v := by
  have dp : 0 < d := by linarith
  have uv : u < v := by
    linarith only [hv,mul_nonneg dp.le hb, mul_pos dp hc]
  have down (k : ℕ) (high : v ≤ S (h+2*k)) :
      S (h+2*k) + k*c ≤ S h := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,mul_add,mul_one,← add_assoc] at high ⊢
      have cmp := step (h+2*k) (le_add_of_nonneg_right (by positivity))
      have aux : S (h+2*k+2) + c ≤ S (h+2*k) := by
        refine le_of_mul_le_mul_left ?_ (show 0 < 2*d-1 by linarith)
        linarith only [cmp,high,hv,hc]
      linarith only [aux,ih (by linarith only [high,aux,hc])]
  by_contra! high
  linarith only [hv,hn,uv,base,high,down n high]

namespace Probe

variable {X : Probe} {K : SubNF} {a : Envelope} {j : ℤ}

private theorem frob_le (X : Probe) {M : Matrix X.A X.I ℂ} {L : ℝ}
    (up : M.opNorm ≤ Real.exp L) (ne : M ≠ 0) (q) :
    Real.log (X.R.tensor M q).frob ≤ X.d/2 + L := by
  let := Fintype.ofFinite X.R.box.I
  rw [← Real.log_exp (X.d/2 + L)]
  refine Real.log_le_log ((Ten.frob_pos _).mpr (tensor_nz X.R ne q)) ?_
  refine le_of_sq_le_sq ?_ (Real.exp_nonneg _)
  have e : Real.exp (X.d/2 + L) ^ 2 = ∑ _ : X.A, Real.exp L ^ 2 := by
    rw [Real.exp_add, mul_pow, ← Real.exp_nat_mul, show (↑(2:ℕ):ℝ)*(X.d/2) = X.d by push_cast; ring,
      d, Real.exp_log (by exact_mod_cast Nat.card_pos)]
    simp [Nat.card_eq_fintype_card]
  rw [e]
  change l2 (fun i : X.A × X.R.box.I => X.R.pad M i.1 i.2) ^ 2 ≤ _
  rw [l2_sq, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (l2_nonneg _) ((M.l2_row_le_opNorm i).trans up) 2
  rw [l2_sq] at h
  refine le_trans (le_of_eq ?_) h
  symm
  exact Fintype.sum_of_injective X.R.code X.R.code.injective _ _
    (fun j hj => by simp [X.R.pad_of_not M i hj]) (fun _ => by simp)

-- Data for a nonzero coefficient
structure Coeff (X : Probe) (K : SubNF) (a : Envelope) (j : ℤ) : Prop where
  valid : X.Valid K a
  ne : X.coeff j ≠ 0
  arch_le (g) : (X.part g j).opNorm ≤ Real.exp (arch a)

namespace Coeff

variable (h : X.Coeff K a j)

def x : Matrix X.A X.I K :=
  fun i k => ⟨X.coeff j i k, h.valid.over i k j⟩

def t (q) := X.R.tensor h.x q

theorem nz (q) : (h.t q).NZ := by
  refine tensor_nz X.R (fun e => h.ne (Matrix.ext fun i k => ?_)) q
  change (h.x i k : AlgebraicClosure ℚ) = 0
  rw [e]
  rfl

theorem fin_le [NumberField K] (q) (w : FPlace K) (i) :
    w.abs ((h.t q).val i) ≤ Real.exp (fin a w) := by
  obtain ⟨g,hg⟩ := exists_gal_abs w
  rcases i with ⟨i,k⟩
  change w.abs (X.R.pad h.x i k) ≤ _
  by_cases hk : k ∈ Set.range X.R.code
  · obtain ⟨k,rfl⟩ := hk
    rw [Rack.pad_code,hg]
    exact h.valid.trim.padic (w.below ℚ) g i k j
  · rw [X.R.pad_of_not _ _ hk,map_zero]; exact Real.exp_nonneg _

theorem map_t (q) (g) :
    (h.t q).mapCoeff (res K g) = X.R.tensor (X.part g j) q := by
  refine congrArg (((Box.leg q X.A).prod X.R.box).tensor)
    (show (fun i : X.A × X.R.box.I => res K g (X.R.pad h.x i.1 i.2)) = (fun i => X.R.pad (X.part g j) i.1 i.2) from ?_)
  funext ⟨i,k⟩
  by_cases hk : k ∈ Set.range X.R.code
  · obtain ⟨_,rfl⟩ := hk
    rw [Rack.pad_code,Rack.pad_code]; rfl
  · rw [X.R.pad_of_not _ _ hk,X.R.pad_of_not _ _ hk,map_zero]

/-- Book comparison S for this coefficient. -/
def ground (H : TF Base (AlgebraicClosure ℚ)) (l r : ℝ) :=
  H.real ((h.t (coord r 0)).mapCoeff K.val.toRingHom) + l * arch a - r * X.d

variable {H : TF Base (AlgebraicClosure ℚ)} {l : ℝ}

theorem le_ground {P : Price Base l} {g} (hp : Above H K g P) (r) :
    P.cost X.R (X.part g j) r ≤ h.ground H l r := by
  have b := hp.real_le (h.t (coord r 0))
  rw [h.map_t] at b
  rw [ground,Price.cost,← d]
  linear_combination b + mul_le_mul_of_nonneg_left
    (frob_le X (h.arch_le g) (part_ne.mpr h.ne) (coord r 0)) P.pos.le

variable [NumberField K]
variable {T : Set (GalAbs ℚ)} {D : ℝ}

/-- If the packet is low, charge a loss in the average. -/
theorem average (hd : 1 ≤ D) (th : Thick K T D)
    {r u : ℝ}
    (low : ∀ g ∈ T, ∀ P : Price Base l, Above H K g P → P.cost X.R (X.part g j) r ≤ u)
    (P : (K →+* ℂ) → Price Base l) (hp : ∀ σ, (P σ).Over H K.val.toRingHom σ) :
    h.ground H l r - u ≤ D * (h.ground H l r + (r + l/2)*X.d -
      (𝔼 σ, (P σ).real ((h.t (coord r 0)).mapCoeff σ))) := by
  have : Nonempty (K →+* ℂ) := ⟨res K 1⟩
  rw [show h.ground H l r - u = (h.ground H l r + (r + l/2)*X.d) - (u + (r + l/2)*X.d) by ring]
  refine avg_loss (by linarith) th ?_ ?_
  · intro σ
    obtain ⟨g,rfl⟩ := res_surjective K σ
    rw [h.map_t]
    exact sub_le_iff_le_add.mp (h.le_ground (g:=g) (hp _) r)
  · rintro _ ⟨g,hg,rfl⟩
    rw [h.map_t]
    exact sub_le_iff_le_add.mp (low _ hg _ (hp _))

theorem base (good : ArchGood H) (hl : 0 < l)
    (hd : 1 ≤ D) (th : Thick K T D) {r u : ℝ}
    (low : ∀ g ∈ T, ∀ P : Price Base l, Above H K g P → P.cost X.R (X.part g j) r ≤ u) :
    h.ground H l r - u ≤ D * X.crude l a := by
  obtain ⟨P,hp,b⟩ := good.product hl K.val.toRingHom _ (h.nz (coord r 0)) _ (small_fin a)
    (h.fin_le (coord r 0))
  rw [fin_bill] at b
  refine (h.average hd th low P hp).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [ground,crude]
  linear_combination b

theorem step (good : ArchGood H) (hl : 0 < l)
    (hd : 1 ≤ D) (th : Thick K T D) {r u : ℝ}
    (low : ∀ g ∈ T, ∀ P : Price Base l, Above H K g P → P.cost X.R (X.part g j) r ≤ u) :
    2*D*h.ground H l (r+2) ≤ (2*D-1)*h.ground H l r + D * X.budget l a + u := by
  have sz : (PiLp.single 2 1 0 : Base) = 0 := by ext; simp
  have n : ‖coord 1 0‖ = 1 := by simp [coord,sz,PiLp.norm_single]
  have e : coord r 0 + (coord 1 0 + coord 1 0) = coord (r+2) 0 := by
    simp [coord,sz,PiLp.single_add,show (2:ℝ) = 1+1 by norm_num]
  obtain ⟨P,hp,b⟩ := good.bridge hl K.val.toRingHom (coord r 0) (coord 1 0)
    (norm_ne_zero_iff.mp (by simp [n])) X.R.box h.valid.size
    (fun i => X.R.pad h.x i.1 i.2) (h.nz (coord r 0)) _ (small_fin a) (h.fin_le (coord r 0))
  rw [n, e, fin_bill, ← Probe.D] at b
  change 2 * H.real ((h.t (coord (r+2) 0)).mapCoeff K.val.toRingHom) ≤
    H.real ((h.t (coord r 0)).mapCoeff K.val.toRingHom) +
      (𝔼 σ, (P σ).real ((h.t (coord r 0)).mapCoeff σ)) + _ + _ at b
  have avg := h.average hd th low P hp
  unfold ground at avg ⊢
  have dp : 0 ≤ D := by linarith
  rw [budget]
  linear_combination avg + D*b + D*(l/2)*h.valid.d_le

include h in
/-- Single coefficient comparison. -/
theorem span (good : ArchGood H)
    (hd : 1 ≤ D) (th : Thick K T D) {r u v c : ℝ} {n : ℕ}
    (low : ∀ g ∈ T, ∀ P : Price Base l, Above H K g P → P.cost X.R (X.part g j) r ≤ u)
    (hc : 0 < c)
    (hv : D * X.budget l a + 2*D*c ≤ v-u)
    (hn : D * X.crude l a ≤ n*c)
    {P : Price Base l} {g} (hp : Above H K g P) :
    P.cost X.R (X.part g j) (r+2*n) < v :=
  lt_of_le_of_lt (h.le_ground hp _) (recurrence (h.ground H l)
    hd (h.valid.budget_nonneg P.pos.le) hc hv hn
    (h.base good P.pos hd th low)
    (fun _ le => h.step good P.pos hd th fun _ hg Q hq =>
      (Q.antitone_cost _ _ le).trans (low _ hg _ hq)))

end Coeff
end Probe
end BSD.Ad.Sample

/-!
## Arithmetic comparison of volume for a single probe

`Ready.compare` finds a point in a thick packet whose row volume is at least the
original volume minus `δ * L + ε`. Taking large tensor powers makes the Fourier
comparison error per copy arbitrarily small.
-/

namespace BSD.Ad.Sample

open Flat H Filter Topology
open scoped Classical

namespace Probe

variable {X : Probe} {K : SubNF} {a : Envelope} {N : ℕ}

private theorem power (ok : X.Valid K a) (l : ℝ)
    (band : X.Band N) {s} (on : X.R.box.On s)
    (m : ℕ) (hm : 0 < m) :
    ∃ Y : Probe, ∃ b, Y.Valid K b ∧ Y.budget l b = m*X.budget l a ∧
      Y.crude l b = m*X.crude l a ∧ Y.Band (m*N) ∧ Y.R.box.On s ∧
      ∀ {g z}, X.Full g z → Y.Full g z ∧
        ∀ (P : Price Base l) r, Y.cost P g z r = m*X.cost P g z r := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact ⟨X,a,ok,by simp,by simp,by simpa, on, fun h => ⟨h,by simp⟩⟩
  | succ m hm ih =>
    obtain ⟨Y,b,k,e,f,t,o,c⟩ := ih
    rw [Nat.succ_mul, Nat.cast_succ]
    refine ⟨Y.ten X, _, k.ten ok, ?_, ?_, t.ten band, o.prod on, fun h =>
      ⟨(c h).1.ten h,fun P r => ?_⟩⟩
    · rw [k.budget_ten ok, e]; ring
    · rw [crude_ten,f]; ring
    · rw [(c h).1.cost_ten h, (c h).2]; ring

private theorem large_power (l : ℝ) (s : Finset Base) {ε : ℝ} (e : 0 < ε) (N) :
    ∃ m : ℕ, 0 < m ∧ ∀ (P : Price Base l), P.slope s * Real.log (size (m*N)) ≤ m*ε := by
  obtain ⟨C,b⟩ := Price.uniformSlope l s
  let C' := max C 1
  have cp : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let B : ℝ := 2*N+1
  have bp : 0 < B := by unfold B; positivity
  obtain ⟨x,hx⟩ := eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound
    (show 0 < ε/(C'*B) by positivity))
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 x)
  have hm1 : 1 < (m:ℝ) := lt_of_le_of_lt (le_max_left ..) hm
  have ge : (m:ℝ) ≤ m*B := le_mul_of_one_le_right (by positivity) (by unfold B; simp)
  have lne := hx (m*B) (((le_max_right ..).trans hm.le).trans ge)
  rw [id, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)*B)] at lne
  refine ⟨m, by exact_mod_cast (show 0 < (m:ℝ) by linarith), fun P => ?_⟩
  calc
    _ ≤ P.slope s * Real.log (m*B) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by unfold size; positivity)
        (by unfold size B; push_cast; linarith only [hm1])) (P.slope_pos s).le
    _ ≤ C' * (ε/(C'*B)*(m*B)) :=
      mul_le_mul ((b P).trans (le_max_left ..)) ((le_abs_self _).trans lne)
        (Real.log_nonneg (hm1.le.trans ge)) cp.le
    _ = _ := by field_simp

variable {H : TF Base (AlgebraicClosure ℚ)} {l : ℝ} {P : Price Base l} {g : GalAbs ℚ} {z : ℂ}
variable {T : Set (GalAbs ℚ)} {δ : ℝ}

/-- If costs in a packet are bounded at some hub, then bound
the asymptotic value anywhere, with an arithmetic loss. -/
theorem Valid.volume_le [NumberField K]
    (ok : X.Valid K a) (good : ArchGood H)
    (hd : 1 ≤ δ) (th : Thick K T δ)
    (hp : Above H K g P) (f : X.Full g z) (hz : z ≠ 0)
    {r w : ℝ}
    (low : ∀ g' ∈ T, ∀ y, ‖y‖ = ‖z‖ → ∀ Q : Price Base l, Above H K g' Q →
      X.Full g' y ∧ X.cost Q g' y r ≤ w) :
    X.vol P g z ≤ w + δ * X.budget l a := by
  -- DFT comparison in a large power, with arbitrary per-copy error
  have claim (ε : ℝ) (e : 0 < ε) :
      X.vol P g z ≤ w + δ * X.budget l a + (2*δ+2)*ε := by
    obtain ⟨n,hn⟩ := exists_nat_gt (δ * X.crude l a / ε)
    let t := r+2*n
    let s := insert (coord t 0) (insert (coord r 0) X.R.box.support)
    have on : X.R.box.On s := X.R.box.on_support.mono
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    obtain ⟨N,band⟩ := X.exists_band
    obtain ⟨m,hm,b⟩ := large_power l s e N
    have mp : 0 < (m : ℝ) := by exact_mod_cast hm
    obtain ⟨Y,a',ok',eb,ec,band',on',cost⟩ := power ok l band on m hm
    -- Find one coefficient nearly capturing the initial value at moved hub
    obtain ⟨j,ne,le⟩ := band'.lower P on' (Finset.mem_insert_self (coord t 0) _) (cost f).1 hz
    let score := l * Real.log (‖z‖^(j:ℤ))
    have coeff : Y.Coeff K a' j := ⟨ok',ne,band'.opNorm_part ok'.trim j⟩
    -- Same coefficient is low in the packet
    let u := m*w + m*ε - score
    have low' : ∀ g' ∈ T, ∀ Q : Price Base l, Above H K g' Q →
        Q.cost Y.R (Y.part g' j) r ≤ u := by
      intro g' hg Q hq
      obtain ⟨y,hy,h⟩ := band'.upper Q (r:=r) on' (by simp [s]) j ne g' hz
      obtain ⟨full,up⟩ := low g' hg y hy Q hq
      rw [(cost full).2] at h
      exact le_sub_iff_add_le.mpr (h.trans (add_le_add
        (mul_le_mul_of_nonneg_left up mp.le) (b Q)))
    -- Bridge
    have span : P.cost Y.R (Y.part g j) t < δ*Y.budget l a' + 2*δ*(m*ε)+u := by
      refine coeff.span good hd th low' (mul_pos mp e) (by rw [add_sub_cancel_right]) ?_ hp
      rw [ec]
      linear_combination (m:ℝ) * (((div_lt_iff₀ e).mp hn).le)
    -- Assemble per-copy bound
    refine (show X.vol P g z ≤ X.cost P g z t from hp.sharp.vol_le _ _ f _).trans ?_
    rw [eb] at span
    unfold u score at span
    refine le_of_mul_le_mul_left ?_ mp
    rw [← (cost f).2]
    linear_combination le + span.le + b P
  refine le_of_forall_pos_le_add (fun η he => ?_)
  have p : 0 < 2*δ+2 := by linarith
  simpa [mul_div_cancel₀ _ p.ne'] using claim (η/(2*δ+2)) (div_pos he p)

theorem uniform {ρ : ℝ} (hρ : 0 < ρ) {w}
    (low : ∀ y, ‖y‖ = ρ → ∀ Q : Price Base l, Above H K g Q →
      X.Full g y ∧ X.vol Q g y < w) :
    ∀ᶠ r in atTop, ∀ y, ‖y‖ = ρ → ∀ Q : Price Base l, Above H K g Q →
      X.cost Q g y r ≤ w := by
  let p (s : Set (Price Base l × ℂ)) :=
    ∀ᶠ r in atTop, ∀ i ∈ s, X.cost i.1 g i.2 r ≤ w
  let R : Set (Price Base l) := {Q | Above H K g Q}
  have compact : IsCompact R := (Price.isClosed_over_alg ..).isCompact
  have h : p (R ×ˢ Metric.sphere 0 ρ) := by
    refine (compact.prod (isCompact_sphere ..)).induction_on (p:=p) ?_
      (fun _ _ sub hs => hs.mono fun _ h i hi => h i (sub hi))
      (fun _ _ h k => (h.and k).mono fun _ hk i hi => hi.elim (hk.1 i) (hk.2 i)) ?_
    · simp [p]
    rintro ⟨Q,y⟩ ⟨hq,hy⟩
    change Above H K g Q at hq
    have ey : ‖y‖ = ρ := by simpa using hy
    obtain ⟨full,lt⟩ := low y ey Q hq
    obtain ⟨r,hr⟩ := ((full.tendsto hq.sharp).eventually (gt_mem_nhds lt)).exists
    refine ⟨{i | X.cost i.1 g i.2 r < w}, ?_, (eventually_ge_atTop r).mono
      (fun _ le i hi => (i.1.antitone_cost _ _ le).trans (le_of_lt hi))⟩
    have ne := norm_pos_iff.mp (show 0 < ‖y‖ by rwa [ey])
    exact mem_nhdsWithin_of_mem_nhds ((full.continuousAt ne Q r).eventually (gt_mem_nhds hr))
  exact h.mono fun _ hr y hy Q hq => hr (Q,y) ⟨hq, by simpa⟩

/-- Single-scale arithmetic comparison with an arbitrarily small slack. -/
theorem Ready.compare [NumberField K] {L : ℝ} (ready : X.Ready K l L)
    (good : ArchGood H) (hd : 1 ≤ δ) (th : Thick K T δ) (fin : T.Finite)
    {ρ : ℝ} (pos : 0 < ρ) (hz : ‖z‖ = ρ)
    (hp : Above H K g P) (f : X.Full g z)
    (full : ∀ g' ∈ T, ∀ y, ‖y‖ = ρ → X.Full g' y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g' ∈ T, ∃ y, ‖y‖ = ρ ∧ ∃ Q : Price Base l, Above H K g' Q ∧
      X.vol P g z ≤ X.vol Q g' y + δ * L + ε := by
  by_contra! bad
  let w := X.vol P g z - δ*L - ε
  have ev : ∀ᶠ r in atTop, ∀ g' ∈ T, ∀ y, ‖y‖ = ρ → ∀ Q : Price Base l, Above H K g' Q →
      X.cost Q g' y r ≤ w :=
    (eventually_all_finite fin).mpr fun _ hg => uniform pos fun _ hy _ hq =>
      ⟨full _ hg _ hy, by unfold w; linarith only [bad _ hg _ hy _ hq]⟩
  obtain ⟨r,hr⟩ := ev.exists
  subst ρ
  obtain ⟨a,ok,b⟩ := ready
  have up := ok.volume_le good hd th hp f (norm_pos_iff.mp pos) (r:=r) (w:=w)
    (fun _ hg _ hy _ hq => ⟨full _ hg _ hy,hr _ hg _ hy _ hq⟩)
  unfold w at up
  linarith only [up,he,mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ δ)]

end Probe
end BSD.Ad.Sample

end OAI.NumberTheory.BirchSwinnertonDyer
