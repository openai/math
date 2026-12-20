module

public import OAI.NumberTheory.BSD.C11.B.Initial.Entry
public import OAI.NumberTheory.BSD.C11.B.Initial.Run
public import OAI.NumberTheory.BSD.C11.B.Initial.Selection
public import OAI.NumberTheory.BSD.C11.B.Initial.Metrics
public import OAI.NumberTheory.BSD.MRP.Rich
import OAI.NumberTheory.BSD.C11.B.Initial.Active
import OAI.NumberTheory.BSD.C05.Initial.Pooled

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Startup

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj C10 MRP Filter

variable {C : Stage} [C.Full]

@[expose] public section

def stats {P S : Type} [Fintype P] [Fintype S] {b : S → C.Obj} (n : ℕ)
    (π : S → Equiv.Perm P) (z : S → ℝ) (F : (C.pi b).Flt) : Stats where
  mass := (C.pi b).vol
  cost := permCost π F
  width := (sectors b).pooled n π F
  slip := len F - ∑ i, z i * (b i).vol

structure Draft [C.Tensor] (s : Sites C) (K τ : ℝ) (n : ℕ) (T : Table)
    (coeff : T.Row → C.Obj) where
  weights : 0 < (T.letter coeff).weight → (T.letter coeff).Good
  lanes : Cube T.A → T.Row → C.Obj
  F : ∀ θ, (C.pi (lanes θ)).Flt
  refMean : T.Row → ℝ
  wins : Wins s.noise K τ n T.loss (fun θ => stats n T.π refMean (F θ))
  g : Levels
  levels (θ) : g.Supports (F θ)
  cap (θ) : InCap (-(K*√n)) (K*√n) (F θ)
  e : ∀ θ a, lanes θ a ≅ₒ (T.letter coeff).rowObj s θ a
  adm (t : ℝ) :
    (T.letter coeff).Adm s (fun θ => (Iso.pi (e θ)).hom.map (cut (F θ) t))

end

variable {K τ : ℝ} {n : ℕ}

open Entry in
private lemma regular_stats {I S P : Type} [Fintype I] [Fintype S] [Fintype P]
    {b : (I → Θ) → S → C.Obj} {F : ∀ θ, (C.pi (b θ)).Flt}
    (π : S → Equiv.Perm P) (z : S → ℝ)
    (hv : ∀ i, Continuous (fun θ => (b θ i).vol))
    {g : Levels} (hg : ∀ θ, g.Supports (F θ))
    (hm : ∀ t s, Continuous (fun θ =>
      len (cut (F θ) t ⊓ (sectors (b θ)).mask s)))
    (hp : ∀ {col : Type} [Finite col] (σ : S → Equiv.Perm col) (t u : ℝ),
      Continuous (fun θ => permLen σ (cut (F θ) t) (cut (F θ) u))) :
    Regular (fun θ => stats n π z (F θ)) := by
  let θ₀ : I → Θ := fun _ => ⟨0, by constructor <;> norm_num⟩
  have tr : (Tracks.continuity (I → Θ)).Input g F (F θ₀) :=
    ⟨hg, hg θ₀, hm, fun σ => hp σ⟩
  refine ⟨?_, tr.pooled n π, tr.cost π, ?_⟩
  · simp only [stats, vol_pi]
    exact continuous_finsetSum _ (fun i _ => hv i)
  · apply Continuous.sub (show Continuous (fun θ => len (F θ)) from tr.length)
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (hv i))

variable [C.Tensor]

private lemma rich_batch (rec0 : Sep.Record C K n)
    {R : Type} [Fintype R] [LinearOrder R]
    {Y : C.Obj} {ok : R → rec0.S → Prop} [∀ r s, Decidable (ok r s)]
    (D : Stencil Y ok)
    (h : D.RichOut rec0 (precision K τ))
    (hY : Y.vol = 1) (hK : 0 ≤ K)
    (d : R → ℝ) (hd : ∀ r, 0 ≤ d r)
    (hl : (∑ r, d r * (C.pi (D.lanes rec0.X r)).vol)
      ≤ precision K τ ^ 2 * (C.pi rec0.X).vol) :
    Batch K τ n (C.pi rec0.X).vol d (fun r =>
      stats n (rec0.π ∘ Subtype.val) (sectorMean rec0.flag ∘ Subtype.val)
        (D.grade rec0.flag r)) where
  m_nonneg _ := Obj.vol_nonneg _
  c_nonneg _ := permCost_nonneg ..
  d_nonneg := hd
  upper r := (sectors _).pooled_le_of_inCap _ _ _ hK (h.cap r)
  total := by
    simpa only [h.laws.gradeCut_top, len_top, hY, one_mul] using! h.laws.sum_len_gradeCut ⊤
  loss := hl
  lower := by simpa only [hY, mul_one] using! h.lower
  cost := by simpa only [hY, mul_one] using! h.cost
  compare z := by
    simpa only [stats, mul_sub, Finset.sum_sub_distrib, Function.comp_apply,
      hY, mul_one, Finset.mul_sum, ← mul_assoc] using
      le_trans (le_abs_self _) (h.bounds.mean z)

section assemble

open StrongArtin.Marked

variable {A S P : Type} [Fintype A] [Fintype P] [Fintype S] [Nonempty P]

private def customLoss (P A : Type) [Fintype P] [Fintype A] : ℝ :=
  (Fintype.card P - Fintype.card A : ℝ) / Fintype.card P

omit [Fintype A] [C.Full] [C.Tensor] in
private lemma weights [Nonempty S] (mate : S → Equiv.Perm A) (coeff : S → C.Obj) :
    ∃ w : Law S,
      let ℓ : Letter C A S := ⟨⟨mate,w⟩,coeff⟩
      0 < ℓ.weight → ℓ.Good := by
  classical
  let M := ∑ a, (coeff a).vol
  by_cases h : 0 < M
  · have s : ∑ a ∈ Finset.univ, (coeff a).vol / M = 1 := by
      rw [← Finset.sum_div]
      exact div_self h.ne'
    refine ⟨.ofFinset _ (fun a => (coeff a).vol / M)
      (fun a _ => div_nonneg (Obj.vol_nonneg _) h.le) s, fun _ => ⟨h, fun a => ?_⟩⟩
    simp only [Letter.wt, Law.weight_ofFinset, Finset.mem_univ, ite_true]
    exact (div_mul_cancel₀ _ h.ne').symm
  · exact ⟨.point Classical.ofNonempty, fun h' => (h h').elim⟩

private lemma pack (s : Sites C) (hτ : τ^2 ≤ 1)
    (π : S → Equiv.Perm P) (z : S → ℝ)
    (mate : S → Equiv.Perm A) (fst snd : A ↪ P)
    (hπ : ∀ a i, π a (fst i) = snd (mate a i))
    (b : Cube A → S → C.Obj) (F : ∀ θ, (C.pi (b θ)).Flt)
    (wins : Wins s.noise K τ n (customLoss P A)
      (fun θ => stats n π z (F θ)))
    (g : Levels) (levels : ∀ θ, g.Supports (F θ))
    (cap : ∀ θ, InCap (-(K*√n)) (K*√n) (F θ))
    (coeff : S → C.Obj)
    (adm : ∀ w,
      let ℓ : Letter C A S := ⟨⟨mate,w⟩, coeff⟩
      ∃ e : ∀ θ a, b θ a ≅ₒ ℓ.rowObj s θ a, ∀ t,
        ℓ.Adm s (fun θ => (Iso.pi (e θ)).hom.map (cut (F θ) t))) :
    ∃ (T : Table) (coeff : T.Row → C.Obj), Nonempty (Draft s K τ n T coeff) := by
  classical
  have neA : Nonempty A := by
    by_contra! he
    have d := wins.small.trans_le hτ
    simp [customLoss, (Nat.cast_pos.mpr (Fintype.card_pos (α := P)) : (0:ℝ) < _).ne'] at d
  have neS : Nonempty S := by
    by_contra! he
    have m := wins.pos
    simp [avgMass, Noise.E, stats, vol_pi] at m
  obtain ⟨w,hw⟩ := weights mate coeff
  let T : Table := ⟨P,A,S, ⟨mate,w⟩, π, fst, snd, hπ⟩
  obtain ⟨e,he⟩ := adm w
  exact ⟨T, coeff, ⟨hw, b, F, z, wins, g, levels, cap, e, he⟩⟩

end assemble

variable [C.TensorFlat] [C.TensorVol] [C.Rational] [Freeze]

private lemma oneDraft
    (hK : 1 ≤ K) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hn : 0 < n)
    (L : Lab C) (r : Sep.Record C K n)
    (J : Type) [Fintype J] [Nonempty J] (hJ : L.Enough J (precision K τ ^ 2))
    (h : ∀ θ, (L.stencil (lifted J r.π) θ).RichOut r (precision K τ)) :
    ∃ (T : Table) (coeff : T.Row → C.Obj), Nonempty (Draft L.s K τ n T coeff) := by
  let π := lifted J r.π
  let z := sectorMean r.flag
  obtain ⟨g,hg⟩ := r.simple.levels
  have cuts (u θ t) :
      cut (L.grade π u θ r.flag) t = L.gradeCut π u θ (cut r.flag t) :=
    (h θ).laws.cut_grade r.flag u t
  have levels (u θ) : g.Supports (L.grade π u θ r.flag) := by
    intro t t' hlt
    rw [cuts, cuts, hg hlt]
  let X (u : Log (J × r.P)) (θ : Cube (J × r.P)) :=
    stats n (r.π ∘ Subtype.val) (z ∘ Subtype.val) (L.grade π u θ r.flag)
  have batch (θ) : Batch K τ n (C.pi r.X).vol (fun u => loss u.left) (fun u => X u θ) :=
    rich_batch r _ (h θ) (L.bank_vol θ) (zero_le_one.trans hK)
      (fun u => loss u.left) (fun _ => loss_nonneg _) (L.loss_le hJ π r.X θ)
  have reg (u) : Regular (X u) := by
    apply regular_stats _ _ (L.continuous_vol π r.X u) (levels u)
    · intro t s; simp only [cuts]
      exact (Freeze.laws L π r.X u).mask _ _
    · intro col _ σ t v; simp only [cuts]
      exact (Freeze.laws L π r.X u).perm _ _ _
  obtain ⟨u,hu⟩ := select L.s.noise hK hτ (Nat.cast_pos.mpr hn) r.vol_pos batch reg
  obtain ⟨k,fst,snd,hk⟩ := thinning r.π u
  obtain ⟨η,kept,out,wins⟩ := hu k.emb
  have frozen : k.Frozen η := ⟨kept,fun {_} => out _⟩
  obtain ⟨coeff,hadm⟩ := (Freeze.laws L π r.X u).freeze frozen
  refine pack L.s (pow_le_one₀ hτ.le hτ') (r.π ∘ Subtype.val) (z ∘ Subtype.val)
    k.mate fst snd hk (fun θ => L.lanes π r.X u (η θ))
    (fun θ => L.grade π u (η θ) r.flag)
    ?_ g (fun θ => levels u _) (fun θ => (h (η θ)).cap u) coeff ?_
  · rw [show customLoss r.P (active u.left) = loss u.left from by simp [customLoss, loss]]
    exact wins
  · intro w
    obtain ⟨e,he⟩ := hadm w
    simp only [cuts]
    exact ⟨e,fun t => he (cut r.flag t)⟩

public theorem collect [RichRecording] [Catalyst C]
    (hK : 1 ≤ K) (hτ : 0 < τ) (hτ' : τ ≤ 1) (L : Lab C) :
    ∀ᶠ n in atTop, Sep.Record C K n →
      ∃ (T : Table) (coeff : T.Row → C.Obj), Nonempty (Draft L.s K τ n T coeff) := by
  have hp := precision_pos hK hτ
  obtain ⟨m,hJ⟩ := L.exists_enough (pow_pos hp 2)
  let J := Fin (m + 1)
  obtain ⟨δ,hδ,he⟩ := RichRecording.estimate hK hp J (Fin 3)
  obtain ⟨b,ha⟩ := L.approx δ hδ
  filter_upwards [eventually_gt_atTop 0, he b] with n hn he'
  intro r
  exact oneDraft hK hτ hτ' hn L r J hJ (fun θ => he' r (L.valid θ) (ha θ))

end OAI.NumberTheory.BSD.C11.Startup
