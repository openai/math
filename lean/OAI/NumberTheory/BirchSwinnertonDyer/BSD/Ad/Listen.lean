module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Codec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Template
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ambient.ConvOn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Core.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.LowRank


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
Attach the GHZ templates (hot and cold intervals with common
bottom) to a codec. Comparison if one codec predicts another.
Deduce readings on a register and their properties.

Suppose the first codec predicts the second. Add a fresh residual
register, hot for the first state and cold for the second. Swapping
it with the first codec's residual register makes the original register
all hot for the first state. For the second state, the swap preserves
the hot label outside a set of vanishing probability. By the low-rank
principle, we may prune the swap to keep that label fixed everywhere.
Everything here is in Core units. We don't need cloud representatives
of readings other than the displayed template products.
-/

open Info _root_.Filter Filter Topology H.Row

namespace Place
variable {A : Slot} {p : Place}

lemma rate_codec {r : ℝ} (h : Rate p.copyScale (fun i => bits (A i)) r) :
    p.Rated A ∧ p.rate A = r := by
  have l : Tendsto (p.rateSeq A) p.u (𝓝 r) :=
    (p.tendsto_rate_bits h).congr fun _ => by
      simp [bits,Nat.card_eq_fintype_card, rateSeq, Shape.dim,Shape.card]
  exact ⟨.of_tendsto l,rate_eq l⟩

variable [Live A] (h : p.Rated A)

include h
lemma Rated.hot (c : Codec A) : p.Rated c.hot :=
  (rated_mul_iff.mp (h.perm c.key)).1

lemma Rated.cold (c : Codec A) : p.Rated c.cold :=
  (rated_mul_iff.mp (h.perm c.key)).2

lemma Rated.rate_codec (c : Codec A) :
    p.rate A = p.rate c.hot + p.rate c.cold :=
  (p.rate_perm c.key).trans (rate_mul (h.hot _) (h.cold _))

omit h
variable {X L : Type} [Finite X] {c : Codec (p.reg X)} {f : X → L}

lemma Packs.rate_hot (hc : p.Packs f c) : p.rate c.hot = shannon f :=
  (rate_codec hc.hot).2

private lemma register_ok (p : Place) (X : Type) [Finite X] : p.Rated (p.reg X) :=
  (rate_codec (p.rate_bits_regCopy X)).1

end Place

namespace Codec

variable {A B : Slot} [Live A] [Live B]
variable (c : Codec A) (a : Ambient) {b l u : ℝ}

/-- Hot and cold templates. -/
def tune (b l u : ℝ) : Core a.env A :=
  c.key.symm ◂ₛ (a.ghz c.hot b u ⊗ₛ a.ghz c.cold b l)

theorem key_tune (b l u : ℝ) :
    c.key ◂ₛ c.tune a b l u = a.ghz c.hot b u ⊗ₛ a.ghz c.cold b l :=
  Core.perm_perm_symm ..

theorem tune_full (b l u : ℝ) :
    (full A).tune a b l u = a.ghz A b u := by
  change Reindex.unitR A ◂ₛ (a.ghz A b u ⊗ₛ a.ghz 1 b l) = _
  rw [a.ghz_one, Core.ten_unitR]

theorem tune_empty (b l u : ℝ) :
    (empty A).tune a b l u = a.ghz A b l := by
  change Reindex.unitL A ◂ₛ (a.ghz 1 b u ⊗ₛ _) = _
  rw [a.ghz_one, Core.ten_unitL]

theorem tune_pre (r : Reindex B A) (b l u : ℝ) :
    (c.pre r).tune a b l u = r.symm ◂ₛ c.tune a b l u :=
  Core.perm_trans c.key.symm _ r.symm

theorem dist_tune {s t : ℝ} (hl : b ≤ l) (hu : b ≤ u) (hs : b ≤ s) (ht : b ≤ t) :
    dist (c.tune a b l u) (c.tune a b s t) ^ 2 =
      a.rate c.hot / 2 * (u-t)^2 + a.rate c.cold / 2 * (l-s)^2 := by
  simp [tune,Core.dist_sq_ten,a.dist_ghz_sq _ hu ht,a.dist_ghz_sq _ hl hs]

variable {a} (ha : a.Rated A)
include ha

theorem tune_same (b u : ℝ) : c.tune a b u u = a.ghz A b u := by
  rw [tune, a.ten_ghz (ha.hot _) (ha.cold _),a.perm_ghz]

theorem tune_pair (d : Codec B) (hb : a.Rated B) (b l u : ℝ) :
    (c.pair d).tune a b l u = c.tune a b l u ⊗ₛ d.tune a b l u := by
  unfold tune
  rw [← a.ten_ghz (ha.hot c) (hb.hot d), ← a.ten_ghz (ha.cold c) (hb.cold d)]
  dance
  intros
  rfl

theorem tune_taps (hl : b ≤ l) (hu : l ≤ u) : (c.tune a b l u).Taps b l :=
  (((Core.Taps.ghz (ha.hot _) (hl.trans hu)).sub le_rfl hl hu).ten
    (.ghz (ha.cold _) hl)).perm _

variable (hl : b ≤ l) (hu : l ≤ u)

include hl hu in
/-- Invariance under permutations within each cell. -/
theorem perm_tune (r : Reindex A A) (hr : ∀ i x, c.label i (r i x) = c.label i x) :
    r ◂ₛ c.tune a b l u = c.tune a b l u := by
  apply (Core.isometry_perm c.key).injective
  rw [key_tune,tune,← Core.perm_trans,← Core.perm_trans]
  apply a.control_ghz (ha.hot _) (ha.cold _) le_rfl hl hu
  intro i p
  exact (hr i _).trans (congrArg Prod.fst ((c.key i).apply_symm_apply p))

private lemma trade_hot (b l u : ℝ) :
    c.trade ◂ₛ (c.tune a b l u ⊗ₛ a.ghz c.cold b u) =
      a.ghz A b u ⊗ₛ a.ghz c.cold b l := by
  rw [← c.tune_same ha]
  unfold tune
  dance
  intro i x y z
  apply Prod.ext
  · apply (c.key i).injective
    rw [c.trade_key]
    simp
  · rw [c.trade_resid]
    simp

omit ha in
private lemma sparse {r s : Reindex B B}
    (herr : Tendsto (fun i => prob (fun x => r i x ≠ s i x)) a.u (𝓝 0))
    (z : Core a.env B) : r ◂ₛ z = s ◂ₛ z := by
  classical
  apply Core.ext
  rw [Core.val_perm,Core.val_perm]
  refine Cloud.perm_sparse (fun i => Finset.univ.filter fun x => r i x ≠ s i x) (herr.congr ?_) ?_
  · intro i
    simp [prob_eq_card,Nat.card_eq_fintype_card, Fintype.card_subtype,Shape.dim,Shape.card]
  · simp

variable {d : Codec A}

include hl hu

private lemma trade_cold (h : c.Predicts a.toPlace d) :
    c.trade ◂ₛ (d.tune a b l u ⊗ₛ a.ghz c.cold b l) =
      d.tune a b l u ⊗ₛ a.ghz c.cold b l := by
  obtain ⟨σ,hs,herr⟩ := h.trade
  rw [sparse herr, ← tune_empty a b l u, ← tune_pair _ ha _ (ha.cold _)]
  apply perm_tune _ (ha.mul (ha.cold _)) hl hu
  exact fun i x => Prod.ext (hs i x) rfl

/-- Distance formula for approximate refinement. -/
theorem dist_predicts (h : c.Predicts a.toPlace d) :
    dist (c.tune a b l u) (d.tune a b l u) ^ 2 =
      (a.rate c.hot - a.rate d.hot) / 2 * (u-l)^2 := by
  have e := Core.dist_sq_ten (c.tune a b l u) (a.ghz c.cold b u)
    (d.tune a b l u) (a.ghz c.cold b l)
  rw [← Core.dist_perm c.trade, trade_hot c ha, trade_cold c ha hl hu h,
    Core.dist_ten_right, ← d.tune_same ha, a.dist_ghz_sq _ (hl.trans hu) hl,
    d.dist_tune _ (hl.trans hu) (hl.trans hu) hl (hl.trans hu)] at e
  linear_combination
    -e + (u-l)^2/2 * ha.rate_codec c - (u-l)^2/2 * ha.rate_codec d

end Codec

namespace Ambient

variable (a : Ambient)
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {L M : Type}

/-- Raw reading at bottom b (all temperatures in Core units). -/
def listen (f : X → L) (b l u : ℝ) : Core a.env (a.reg X) :=
  (a.codec f).tune a b l u

variable {f : X → L} {g : X → M} {b l u : ℝ}
  (hl : b ≤ l) (hu : l ≤ u)

@[simp] lemma listen_same (f : X → L) (b u : ℝ) :
    a.listen f b u u = a.ghz (a.reg X) b u :=
  Codec.tune_same _ (a.register_ok _) _ _

lemma rate_codec_hot (f : X → L) : a.rate (a.codec f).hot = shannon f :=
  (a.packs_codec f).rate_hot

lemma rate_codec_cold (f : X → L) :
    a.rate (a.codec f).cold = bits X - shannon f := by
  have eq := (Place.rate_codec (a.rate_bits_regCopy X)).2
  rw [(a.register_ok _).rate_codec (a.codec f), rate_codec_hot] at eq
  rw [← eq]; ring

lemma dist_listen (f : X → L) {s t} (hl : b ≤ l) (hu : b ≤ u) (hs : b ≤ s) (ht : b ≤ t) :
    dist (a.listen f b l u) (a.listen f b s t) ^ 2 =
      shannon f / 2 * (u-t)^2 + (bits X - shannon f) / 2 * (l-s)^2 := by
  rw [listen,listen,Codec.dist_tune _ _ hl hu hs ht,rate_codec_hot,rate_codec_cold]

include hl hu

lemma dist_pack_determines {c d : Codec (a.reg X)} (hc : a.Packs f c) (hd : a.Packs g d)
    (det : Determines f g) :
    dist (c.tune a b l u) (d.tune a b l u) ^ 2 =
      (shannon f - shannon g) / 2 * (u-l)^2 := by
  obtain ⟨j,hj,hjc,hjd⟩ := hc.join hd det
  have h₁ := j.dist_predicts (a.register_ok _) hl hu hjc
  have h₂ := j.dist_predicts (a.register_ok _) hl hu hjd
  rw [(Place.rate_codec hj).2] at h₁ h₂
  rw [hc.rate_hot] at h₁
  rw [hd.rate_hot] at h₂
  simp only [sub_self,zero_div,zero_mul,sq_eq_zero_iff,dist_eq_zero] at h₁
  rw [← h₁]
  exact h₂

lemma dist_listen_determines (det : Determines f g) :
    dist (a.listen f b l u) (a.listen g b l u) ^ 2 =
      (shannon f - shannon g) / 2 * (u-l)^2 :=
  a.dist_pack_determines hl hu (a.packs_codec _) (a.packs_codec _) det

/-- Any efficient encoding works. -/
lemma listen_eq {c} (h : a.Packs f c) :
    a.listen f b l u = c.tune a b l u := by
  have e := a.dist_pack_determines hl hu (a.packs_codec f) h (.refl _)
  simpa only [listen,sub_self,zero_div,zero_mul,sq_eq_zero_iff,dist_eq_zero] using e

lemma listen_congr (hf : Determines f g) (hg : Determines g f) :
    a.listen f b l u = a.listen g b l u :=
  a.listen_eq hl hu ((a.packs_codec g).congr hg hf)

lemma listen_id :
    a.listen (@id X) b l u = a.ghz (a.reg X) b u := by
  rw [a.listen_eq hl hu a.packs_full, Codec.tune_full]

lemma listen_const (x : L) :
    a.listen (fun _ : X => x) b l u = a.ghz (a.reg X) b l := by
  rw [a.listen_eq hl hu (a.packs_empty x), Codec.tune_empty]

lemma listen_pre (f : X → L) (e : Y ≃ X) :
    a.listen (fun y => f (e y)) b l u =
      (Block.letters a.lam e).symm ◂ₛ a.listen f b l u := by
  rw [a.listen_eq hl hu ((a.packs_codec f).pre e), Codec.tune_pre,listen]

lemma listen_prod (f : X → L) (g : Y → M) :
    a.listen (Prod.map f g) b l u =
      Block.join a.lam X Y ◂ₛ (a.listen f b l u ⊗ₛ a.listen g b l u) := by
  rw [a.listen_eq hl hu ((a.packs_codec f).pair (a.packs_codec g)),
    Codec.tune_pre, Codec.tune_pair _ (a.register_ok _) _ (a.register_ok _)]
  rfl

lemma perm_listen (e : Reindex (a.reg X) (a.reg X))
    (he : ∀ i, Determines (fun x => a.samples f i (e i x)) (a.samples f i)) :
    e ◂ₛ a.listen f b l u = a.listen f b l u := by
  conv_lhs => rw [a.listen_eq hl hu ((a.packs_codec f).stable e he),
    Codec.tune_pre,Core.perm_perm_symm]
  rfl

lemma listen_taps (f : X → L) : (a.listen f b l u).Taps b l :=
  Codec.tune_taps _ (a.register_ok _) hl hu

end Ambient

/-!
### Extra raw control for ghost fees

These use a clean strengthening of the swap trick. For a gate controlled
by f-blocks we can compute displacement as if the **whole** controller
were hot, since the trade making it so commutes with the gate (up to a
negligible set where f is misdecoded).
-/

namespace Codec

variable {A B C : Slot}

private def rotate (A B C : Slot) : Reindex (A*B*C) (A*C*B) :=
  (Reindex.assoc A B C).trans ((Reindex.mul (.refl _) (.swap B C)).trans
    (Reindex.assoc A C B).symm)

private def withTarget (B : Slot) (r : Reindex (A*C) (A*C)) :
    Reindex (A*B*C) (A*B*C) := by
  let e := rotate A B C
  exact e.trans ((r.mul (.refl _)).trans e.symm)

variable [Live A] [Live B] [Live C] {e : Env}

private lemma commute_perm (g : Gate e A A) (r : Reindex A A)
    (h : ∀ i x y, g.mat i (r i x) (r i y) = g.mat i x y) (z : Core e A) :
    r ◂ₛ z.act g = (r ◂ₛ z).act g := by
  have : g.trans (.perm r) = (Gate.perm r).trans g := by
    apply Gate.ext
    ext i x y : 3
    simp only [Gate.mat_trans,Gate.mat_perm]
    simpa using (h i ((r i).symm x) y).symm
  unfold Core.perm
  rw [← Core.act_trans,← Core.act_trans,this]

open scoped Classical in
private lemma commute_block (g : Gate e (A*B) (A*B))
    (r : Reindex (A*C) (A*C))
    (hg : ∀ i (x y : (A*B) i), x.1 ≠ y.1 → g.mat i x y = 0)
    (hk : ∀ i a c b b',
      let d := (r i (a,c)).1
      g.mat i (d,b) (d,b') = g.mat i (a,b) (a,b'))
    (z : Core e (A*B*C)) :
    withTarget B r ◂ₛ z.act (g.kron (.refl C)) =
      (withTarget B r ◂ₛ z).act (g.kron (.refl C)) := by
  apply commute_perm
  have eq i (x y : (A*B*C) i) :
      (g.kron (.refl C)).mat i x y =
        if (x.1.1,x.2) = (y.1.1,y.2) then g.mat i x.1 y.1 else 0 := by
    by_cases h : x.1.1 = y.1.1
    · simp [Matrix.one_apply,h]
    · simp [h,hg i _ _ h]
  rintro i ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  rw [eq,eq]
  split_ifs with h h' h'
  · cases h'
    exact hk i a c b b'
  · exact (h' ((r i).injective h)).elim
  · exact (h (congrArg (r i) h')).elim
  · rfl

private lemma transfer (g : Gate e (A*B) (A*B))
    (r : Reindex (A*C) (A*C))
    (hg : ∀ i (x y : (A*B) i), x.1 ≠ y.1 → g.mat i x y = 0)
    (hk : ∀ i a c b b',
      let d := (r i (a,c)).1
      g.mat i (d,b) (d,b') = g.mat i (a,b) (a,b'))
    {x x' : Core e A} {z z' : Core e C}
    (h : r ◂ₛ (x ⊗ₛ z) = x' ⊗ₛ z') (y : Core e B) :
    dist ((x ⊗ₛ y).act g) (x ⊗ₛ y) =
      dist ((x' ⊗ₛ y).act g) (x' ⊗ₛ y) := by
  have k : withTarget B r ◂ₛ (x ⊗ₛ y ⊗ₛ z) = x' ⊗ₛ y ⊗ₛ z' := by
    calc
      _ = (rotate A B C).symm ◂ₛ ((r ◂ₛ (x ⊗ₛ z)) ⊗ₛ y) := by dance; intros; rfl
      _ = _ := by rw [h]; dance; intros; rfl
  have e₁ := Core.dist_perm (withTarget B r)
    ((x ⊗ₛ y ⊗ₛ z).act (g.kron (.refl C))) (x ⊗ₛ y ⊗ₛ z)
  rw [commute_block g r hg hk,k] at e₁
  simpa only [Core.act_kron,Core.act_refl,Core.dist_ten_right] using e₁.symm

private lemma transfer_trade (a : Ambient) (g : Gate a.env (A*B) (A*B))
    (c : Codec A)
    {L : ℕ → Type} (f : ∀ i, A i → L i)
    (herr : Tendsto (fun i => miss (f i) (c.label i)) a.u (𝓝 0))
    (hg : ∀ i (x y : (A*B) i), x.1 ≠ y.1 → g.mat i x y = 0)
    (hk : ∀ i x y b b', f i x = f i y →
      g.mat i (x,b) (x,b') = g.mat i (y,b) (y,b'))
    {x x' : Core a.env A} {z z' : Core a.env c.cold}
    (h : c.trade ◂ₛ (x ⊗ₛ z) = x' ⊗ₛ z') (y : Core a.env B) :
    dist ((x ⊗ₛ y).act g) (x ⊗ₛ y) =
      dist ((x' ⊗ₛ y).act g) (x' ⊗ₛ y) := by
  choose s hs er using fun i => (c.cell i).exists_exchange_approx (f i)
  let σ : Reindex (A * c.cold) (A * c.cold) := s
  have err : Tendsto (fun i => prob (fun x => c.trade i x ≠ σ i x)) a.u (𝓝 0) := by
    have l := herr.const_mul 2
    rw [mul_zero] at l
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun _ => prob_nonneg _) er
  rw [sparse err] at h
  exact transfer g σ hg (fun _ _ _ _ _ => hk _ _ _ _ _ (hs _ _)) h y

end Codec

namespace Ambient

variable (a : Ambient) {X L : Type} [Finite X] [Nonempty X]
  (f : X → L) {B : Slot} [Live B]

theorem listen_disp (b l u : ℝ) (y : Core a.env B)
    (g : Gate a.env (a.reg X * B) (a.reg X * B))
    (hc : ∀ i (x y : (a.reg X * B) i), x.1 ≠ y.1 → g.mat i x y = 0)
    (hf : ∀ i x y z w, a.samples f i x = a.samples f i y →
      g.mat i (x,z) (x,w) = g.mat i (y,z) (y,w)) :
    dist ((a.listen f b l u ⊗ₛ y).act g) (a.listen f b l u ⊗ₛ y) =
    dist ((a.ghz (a.reg X) b u ⊗ₛ y).act g) (a.ghz (a.reg X) b u ⊗ₛ y) :=
  Codec.transfer_trade a g _ _ (a.packs_codec f).errors hc hf
    ((a.codec f).trade_hot (a.register_ok _) b l u) _

theorem listen_wire {b l u t : ℝ} (hb : b ≤ t) (ht : t ≤ u) (hB : a.Rated B)
    (g : Gate a.env (a.reg X * B) (a.reg X * B))
    (hg : g.change.Unitary)
    (hc : ∀ i (x y : (a.reg X * B) i), x.1 ≠ y.1 → g.mat i x y = 0)
    (hf : ∀ i x y z w, a.samples f i x = a.samples f i y →
      g.mat i (x,z) (x,w) = g.mat i (y,z) (y,w)) :
    (a.listen f b l u ⊗ₛ a.q B t).act g = a.listen f b l u ⊗ₛ a.q B t := by
  rw [← dist_eq_zero,a.listen_disp _ _ _ _ _ _ hc hf,dist_eq_zero]
  exact ((Core.Taps.ghz (a.register_ok _) (hb.trans ht)).atTemp hb ht).wire hB g hg hc

/-- Ghost with the encoded register separately tempered. -/
def shade (t u : ℝ) : Core a.env (a.reg X) :=
  (a.codec f).key.symm ◂ₛ (a.q (a.codec f).hot t ⊗ₛ a.q (a.codec f).cold u)

@[simp] lemma shade_same (t : ℝ) : a.shade f t t = a.q (a.reg X) t := by
  have h := a.register_ok X
  rw [shade,a.ten_q (h.hot _) (h.cold _),a.perm_q]

lemma dist_shade (t u : ℝ) :
    dist (a.shade f t u) (a.q (a.reg X) u) ^ 2 = shannon f * (t-u)^2 := by
  rw [← a.shade_same f, shade, shade, Core.dist_perm, Core.dist_ten_right,
    a.dist_q_sq, a.rate_codec_hot]

lemma shade_disp (t u : ℝ) (y : Core a.env B)
    (g : Gate a.env (a.reg X * B) (a.reg X * B))
    (hc : ∀ i (x y : (a.reg X * B) i), x.1 ≠ y.1 → g.mat i x y = 0)
    (hf : ∀ i x y z w, a.samples f i x = a.samples f i y →
      g.mat i (x,z) (x,w) = g.mat i (y,z) (y,w)) :
    dist ((a.shade f t u ⊗ₛ y).act g) (a.shade f t u ⊗ₛ y) =
    dist ((a.q (a.reg X) t ⊗ₛ y).act g) (a.q (a.reg X) t ⊗ₛ y) := by
  apply Codec.transfer_trade a g _ _ (a.packs_codec f).errors hc hf
    (z:=a.q _ t) (z':=a.q _ u)
  rw [← a.shade_same f]
  unfold shade
  dance
  intro i x y z
  apply Prod.ext
  · apply ((a.codec f).key i).injective
    rw [Codec.trade_key]
    simp
  · rw [Codec.trade_resid]
    simp

theorem shade_disp' (t u : ℝ) (y : Core a.env B)
    (g : Gate a.env (B * a.reg X) (B * a.reg X))
    (hc : ∀ i (x y : (B * a.reg X) i), x.2 ≠ y.2 → g.mat i x y = 0)
    (hf : ∀ i x y z w, a.samples f i x = a.samples f i y →
      g.mat i (z,x) (w,x) = g.mat i (z,y) (w,y)) :
    dist ((y ⊗ₛ a.shade f t u).act g) (y ⊗ₛ a.shade f t u) =
    dist ((y ⊗ₛ a.q (a.reg X) t).act g) (y ⊗ₛ a.q (a.reg X) t) := by
  let r := Reindex.swap (a.reg X) B
  let g' := ((Gate.perm r).trans g).trans (Gate.perm r.symm)
  have gm i v w : g'.mat i v w = g.mat i (r i v) (r i w) := by simp [g']
  have e (x : Core a.env (a.reg X)) :
      dist ((y ⊗ₛ x).act g) (y ⊗ₛ x) = dist ((x ⊗ₛ y).act g') (x ⊗ₛ y) := by
    unfold g'
    rw [Core.act_trans,Core.act_trans, ← Core.dist_perm r.symm]
    rw [← x.ten_swap y, Core.perm_symm_perm]
    rfl
  rw [e,e]
  exact a.shade_disp f t u y g'
    (fun i x y h => (gm ..).trans (hc _ _ _ h))
    (fun i x y z w h => by rw [gm,gm]; exact hf _ _ _ _ _ h)

theorem shade_fixed {t u : ℝ} {y : Core a.env B} (hy : y.Taps t t)
    (g : Gate a.env (B * a.reg X) (B * a.reg X))
    (hg : g.change.Unitary)
    (hd : ∀ i x y, x ≠ y → g.mat i x y = 0)
    (hf : ∀ i x y z, a.samples f i x = a.samples f i y →
      g.mat i (z,x) (z,x) = g.mat i (z,y) (z,y)) :
    (y ⊗ₛ a.shade f t u).act g = y ⊗ₛ a.shade f t u := by
  rw [← dist_eq_zero,a.shade_disp' f t u y g]
  · rw [dist_eq_zero]
    exact (hy.ten (.q (a.register_ok _) t)).diagonal g hg hd
  · exact fun _ _ _ h => hd _ _ _ fun e => h (congrArg Prod.snd e)
  · intro i x y z w h
    by_cases k : z = w
    · subst w
      exact hf i x y z h
    · exact (hd _ _ _ fun e => k (congrArg Prod.fst e)).trans
        (hd _ _ _ fun e => k (congrArg Prod.fst e)).symm

end Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
