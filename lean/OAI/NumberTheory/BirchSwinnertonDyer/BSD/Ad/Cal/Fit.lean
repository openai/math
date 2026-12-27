module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.AirLeak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Cert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Experiment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Cauchy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place.Jacobians

/-!
# Cert leakage estimate

At a tile and a draw we have a fixed world with its active states.
Here is the analytic criterion for a field of states to have calibrated
transport (small leakage). It asks for

* deck equivariance
* small kernel costs (hole fees)
* approximate fixed points for the permitted shears at the auxiliary position.

A special case uses an external-only state, for the shear-free alphabet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open H.Row _root_.Filter Filter Topology World Door Sample Common.TruncPath

/-! ## Worlds on tiles -/

namespace Tile

variable (T : Tile) (ω : Draw spine)

/-- D-system at a tile and draw. We spell out its place for convenience
(registers depend on it). -/
abbrev world : World :=
  ⟨{ω.ambient with toPlace := spine},T.k,T.k_pos⟩

def w := Real.sqrt T.r

lemma w_pos : 0 < T.w := Real.sqrt_pos.mpr T.r_pos
lemma w_sq : T.w ^ 2 = T.r := Real.sq_sqrt T.r_pos.le
lemma k_w : T.k * T.w = T.R := rfl
lemma eta_w (j : ℕ) : eta j * T.w = T.d j := rfl

lemma k_world : (T.world ω).k = T.k := rfl

lemma kμ_one : 1 ≤ T.k * (T.world ω).μ := by
  rw [World.μ,k_world,mul_div_cancel₀ _ T.k_pos'.ne']
  norm_num

lemma kμ_two : T.k * (T.world ω).μ ≤ 2 := by
  rw [World.μ,k_world,mul_div_cancel₀ _ T.k_pos'.ne']
  norm_num

lemma μR_two : (T.world ω).μ * T.R ≤ 2 * T.w := by
  rw [← T.k_w, ← mul_assoc, mul_comm _ (T.k:ℝ)]
  exact mul_le_mul_of_nonneg_right (T.kμ_two ω) T.w_pos.le

lemma μR_one : T.w ≤ (T.world ω).μ * T.R := by
  rw [← T.k_w, ← mul_assoc, mul_comm _ (T.k:ℝ)]
  exact le_mul_of_one_le_left T.w_pos.le (T.kμ_one ω)

lemma μ_cost (j : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    (T.world ω).μ * (C * (T.k * T.d j)) ≤ 2*C*eta j * T.w := by
  rw [k_d]
  linarith only [mul_le_mul_of_nonneg_left (T.μR_two ω) (mul_nonneg hc (eta_pos j).le)]

/-- One-sheet fee allowance. -/
def fare (j : ℕ) (δ : ℝ) : ℝ := δ * eta j * T.r / T.k

lemma fare_nonneg (j : ℕ) {δ : ℝ} (h : 0 ≤ δ) : 0 ≤ T.fare j δ :=
  div_nonneg (mul_nonneg (mul_nonneg h (eta_pos _).le) T.r_pos.le) T.k_pos'.le

lemma fare_div (j : ℕ) {δ : ℝ} (h : 0 ≤ δ) :
    T.fare j δ ≤ δ*T.w * (T.d j * (T.world ω).μ) := by
  rw [fare, div_le_iff₀ T.k_pos', ← w_sq, ← eta_w]
  refine (le_mul_of_one_le_left ?_ (T.kμ_one ω)).trans_eq (by ring)
  exact mul_nonneg (mul_nonneg h (eta_pos _).le) (sq_nonneg _)

end Tile

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    (b : Batch L t a) (T : Tile) (ω : Draw spine)

abbrev Note := (T.world ω).Flight (T.mail b.I)
abbrev Bundle := (T.world ω).Flight (T.mail b.I × T.mail b.I)
abbrev Desk (j : ℕ) := (T.world ω).Air (T.board b.I j)

variable {b T ω}

def mount (j : ℕ) (x : Bundle b T ω) : Desk b T ω j :=
  (0 : (T.world ω).Air (T.Mode j)) ⊗ₛ x.air

lemma isometry_mount (j : ℕ) : Isometry (mount (b:=b) (T:=T) (ω:=ω) j) :=
  (Air.isTensor.isometry_right 0).comp Flight.isometry_air

@[simp] lemma dist_mount (j : ℕ) (x y : Bundle b T ω) :
    dist (mount j x) (mount j y) = dist x y :=
  (isometry_mount j).dist_eq ..

@[simp] lemma mount_zero (j : ℕ) : mount j (0 : Bundle b T ω) = 0 :=
  Air.ten_zero_zero

lemma pin_mount (j : ℕ) (e : Equiv.Perm (T.mail b.I × T.mail b.I))
    (x : Bundle b T ω) :
    T.pin j e ◂ₛ mount j x = mount j (e ◂ₛ x) := by
  rw [Tile.pin,mount,Air.perm_mul,Air.perm_zero]
  rfl

lemma solo_ten {S : World} {X : Type} [Finite X] [Nonempty X]
    (e : Equiv.Perm X) (x y : S.Flight X) :
    solo e ◂ₛ (x ⊗ₛ y) = (e ◂ₛ x) ⊗ₛ y := by
  rw [solo,Flight.perm_prodCongr,Flight.perm_refl]

/-- Deck action at hole labels. -/
def Pair.turn (P : Pair b T) (i : P.S ⊕ P.S) : Equiv.Perm (T.mail b.I) :=
  singleDeck b T P.s (Sum.elim id id i).out

/-- Framed tuple. -/
def Pair.lr (P : Pair b T) (x y : Bundle b T ω) (i : P.S ⊕ P.S) : Bundle b T ω :=
  solo (P.turn i) ◂ₛ Sum.elim (fun _ => x) (fun _ => y) i

/-- Fit condition at slack `δ`. -/
structure Fit (j : ℕ) (σ C : ℝ) (shears : Bool) (δ : ℝ)
    (x : Position b → Bundle b T ω) : Prop where
  moves (γ) (u) : x (γ • u) = solo (deck b T γ) ◂ₛ x u
  fee (P : Pair b T) {u v} : P.σ ≤ σ → P.Joins u v →
    W.j P.config (P.lr (x u) (x v)) ≤ Nat.card P.S * T.fare j δ
  fixes : shears = true → ∀ f, Nib b C f →
    dist (writeShear T f ◂ₛ x (aux b)) (x (aux b)) ≤ δ * T.w

variable {j : ℕ} {σ C δ : ℝ} {sh : Bool}
    {x : Position b → Bundle b T ω}
    {u v : Position b} {g : EndOp b T j}

lemma Fit.no_shears (h : Fit j σ C sh δ x) : Fit j σ C false δ x :=
  ⟨h.moves,h.fee,by simp⟩

/-- External-only constant states fit shear-free words. -/
lemma Fit.extra (hδ : 0 ≤ δ) (y : Note b T ω) :
    Fit j σ C false δ (fun _ => (0 : Note b T ω) ⊗ₛ y) where
  moves γ u := by rw [solo_ten,Flight.perm_zero]
  fee P _ _ _ _ := by
    have e : P.lr ((0 : Note b T ω) ⊗ₛ y) ((0 : Note b T ω) ⊗ₛ y) =
        fun _ => (0 : Note b T ω) ⊗ₛ y := by
      funext i
      cases i <;> simp [Pair.lr,solo_ten]
    rw [e,W.j_const]
    exact mul_nonneg (by positivity) (T.fare_nonneg _ hδ)
  fixes := by simp

/-! ## Tameness -/

lemma tame_change {A B : Slot} {f g : Op A B} (hf : spine.Tame f)
    (e : ∀ᶠ i in spine.u, g i = f i) : spine.Tame g := by
  obtain ⟨_,h⟩ := hf
  exact (h.congr_eval (e.mono fun _ => Eq.symm)).tame

lemma Leap.tame (h : Leap b T j σ C u v g) : spine.Tame g := by
  obtain ⟨P,M,pre,mid,post,_,_,_,_,hp,hq,h,_,e⟩ := h
  exact tame_change ((hq.tame.kron .one).mm (h.mm (hp.tame.kron .one))) e

lemma Cert.tame {n} (h : Cert b T j σ C sh u v g n) : spine.Tame g := by
  induction h with
  | one => exact .one
  | deck => exact (Place.Cost.perm _).tame
  | leap h => exact h.tame
  | shear => exact (Place.Cost.perm _).tame
  | trans _ _ i k => exact k.mm i
  | congr _ e i => exact tame_change i e

lemma Cert.admits {n} (h : Cert b T j σ C sh u v g n) (ω : Draw spine) :
    (T.world ω).e.Admits g :=
  Env.admits .refl h.tame

/-! ## Leakage bound -/

private lemma fee_eq (P : Pair b T) (a b' : Bundle b T ω) :
    W.j P.config (fun i => P.frame i ◂ₛ sides P.S a.air b'.air i) =
      W.j P.config (P.lr a b') := by
  rfl

theorem Leap.leak (h : Leap b T j σ C u v g)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hx : Fit j σ C sh δ x) :
    (mount j (x u)).leak g (mount j (x v)) ≤ (4*C*eta j + δ) * T.w := by
  have ht := h.tame
  obtain ⟨P,M,pre,mid,post,hs,hJ,hM,he,h₁,h₂,hm,hR,e⟩ := h
  have : Live (mode M) := live_iff.mpr fun i => by rw [card_mode]; exact hM _
  have hp := (mode_peers he).symm
  have hc := mul_nonneg hC (mul_nonneg T.k_pos'.le (T.d_pos j).le)
  have r : Courier (L:=T.q j) (M:=M) (T.world ω).e.toPlace P.config P.frame mid :=
    ⟨hm,hR⟩
  refine le_trans (Air.leak_congr (Env.admits .refl ht)
    (Env.admits .refl (tame_change ht (e.mono fun _ => Eq.symm))) e ..).le ?_
  refine (r.air hp (T.d_pos j) (T.tendsto_lam_q j) hc h₁ h₂
    (x u).air (x v).air).trans ?_
  rw [fee_eq, add_mul]
  apply add_le_add
  · linarith only [T.μ_cost ω j hC]
  have hP : 0 < (Nat.card P.S : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  refine (div_le_iff₀ (mul_pos (mul_pos hP (T.d_pos j)) (T.world ω).μ_pos)).mpr
    ((hx.fee P hs hJ).trans ?_)
  exact (mul_le_mul_of_nonneg_left (T.fare_div ω _ hδ) hP.le).trans_eq (by ring)

/-- Leakage bound for certified words. -/
theorem Cert.leak {n} (h : Cert b T j σ C sh u v g n)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hx : Fit j σ C sh δ x) :
    (mount j (x u)).leak g (mount j (x v)) ≤ n * (4*C*eta j + δ) * T.w := by
  have h0 : 0 ≤ 4*C*eta j := mul_nonneg (by positivity) (eta_pos j).le
  induction h with
  | one => simp
  | deck u γ =>
    rw [Tile.sticker_mat]
    refine (Air.leak_perm ..).trans ?_
    rw [pin_mount,hx.moves,dist_self]
    exact mul_nonneg (by positivity) T.w_pos.le
  | leap h =>
    simpa using h.leak hC hδ hx
  | shear hs f hf =>
    rw [Tile.sticker_mat]
    refine (Air.leak_perm ..).trans ?_
    rw [pin_mount,dist_mount,Nat.cast_one,one_mul]
    exact (hx.fixes hs f hf).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h0]) T.w_pos.le)
  | trans hf hg i k =>
    exact (Air.leak_mm (hf.admits _) (hg.admits _) ..).trans
      ((add_le_add i k).trans_eq (by push_cast; ring))
  | congr hf e i =>
    rwa [Air.leak_congr ((hf.congr e).admits _) (hf.admits _) e]

/-- Coarse overhead for a certificate of bounded size. -/
def overhead (C : ℝ) : ℝ := 2*C*(4*C+1)

lemma overhead_lower (hC : 0 ≤ C) : 2*C ≤ overhead C :=
  le_mul_of_one_le_right (by positivity) (by linarith)

lemma overhead_pos (hC : 0 < C) : 0 < overhead C := by
  unfold overhead; positivity

lemma Cert.leak_flat {n} (h : Cert b T j σ C sh u v g n)
    (hn : n ≤ 2*C) (hC : 0 ≤ C) (hη : eta j ≤ δ) (hx : Fit j σ C sh δ x) :
    (mount j (x u)).leak g (mount j (x v)) ≤ overhead C * δ * T.w := by
  have hpos := eta_pos j
  have h0 := hpos.le.trans hη
  refine (h.leak hC h0 hx).trans (mul_le_mul_of_nonneg_right ?_ T.w_pos.le)
  unfold overhead
  rw [mul_assoc (2*C), add_mul, one_mul]
  gcongr

lemma modest_flat {g : Gate (T.world ω).e (T.board b.I j) (T.board b.I j)}
    (h : g.Modest (C * (T.k * T.d j))) (hC : 0 ≤ C) (hη : eta j ≤ δ) :
    g.Modest (overhead C * δ * T.w / (T.world ω).μ) :=
  h.mono ((le_div_iff₀' (T.world ω).μ_pos).mpr
    ((T.μ_cost ω j hC).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (overhead_lower hC) hη (eta_pos j).le
        ((by positivity : 0 ≤ 2*C).trans (overhead_lower hC))) T.w_pos.le)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
