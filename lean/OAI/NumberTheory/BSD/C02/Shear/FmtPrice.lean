module

public import OAI.NumberTheory.BSD.C02.Shear.Fmt
public import OAI.NumberTheory.HeckeWeil.T.Basic.Norm
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
import OAI.NumberTheory.BSD.C02.Atmos

/-!
# Cost in ordinary prices for scored tensors

Bridge of `OAI.NumberTheory.HeckeWeil.T.Price.score` to `Format`, including monotonicity for
`MatchLE`. Cost of local matrix operations with arbitrary spectator:
we pass temporarily to a box by expanding the spectator format.

The general tariff bound `Ticket` on matrices is the formula of
`Format.Bounds`, without requiring formats. It is closed under composition
in the nonarchimedean case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.T (Price Tariff)
open scoped Kronecker

variable {S K : Type}

def Ticket (w : K → WithBot ℝ) {A B : Type} (f : A → ℝ) (g : B → ℝ)
    (M : Matrix B A K) (b : ℝ) : Prop :=
  ∀ y x, w (M y x) ≤ ↑(b + f x - g y)

variable [Field K] {c : Tariff K}

namespace Ticket

-- Specialize Atmos sum to single-tariff setting.
theorem scalar_sum {I : Type*} (hna : ¬c.arch) {s : Finset I}
    {z : I → K} {b : WithBot ℝ} (h : ∀ i ∈ s, c.scalar (z i) ≤ b) :
    c.scalar (∑ i ∈ s, z i) ≤ b :=
  Atmos.scalar_sum_le (⟨pure (), fun _ => c, fun _ => hna⟩ : Atmos Unit K) () s z b h

variable {A B D : Type} {f : A → ℝ} {g : B → ℝ} {M : Matrix B A K}
variable {a b : ℝ}

omit [Field K] in
theorem mono {w : K → WithBot ℝ} (h : Ticket w f g M a) (le : a ≤ b) :
    Ticket w f g M b :=
  fun y x => (h y x).trans (WithBot.coe_le_coe.mpr (by gcongr))

theorem zero (c : Tariff K) (f : A → ℝ) (g : B → ℝ) (b : ℝ) :
    Ticket c.scalar f g 0 b :=
  fun _ _ => by simp

theorem one (c : Tariff K) (f : A → ℝ) [DecidableEq A] :
    Ticket c.scalar f f 1 0 := by
  intro y x
  rw [Matrix.one_apply]
  split
  · subst y; simp
  simp

theorem neg (h : Ticket c.scalar f g M a) :
    Ticket c.scalar f g (-M) a := by
  intro y x
  simpa [Tariff.scalar] using h y x

theorem smul (h : Ticket c.scalar f g M a) {z : K} (hz : c.scalar z ≤ ↑b) :
    Ticket c.scalar f g (z • M) (b+a) := by
  intro y x
  rw [Matrix.smul_apply, smul_eq_mul, c.scalar_mul, add_assoc, add_sub_assoc, WithBot.coe_add]
  exact add_le_add hz (h y x)

theorem sum {I : Type*} (hna : ¬c.arch) {s : Finset I} {M : I → Matrix B A K}
    (h : ∀ i ∈ s, Ticket c.scalar f g (M i) a) :
    Ticket c.scalar f g (∑ i ∈ s, M i) a := by
  intro y x
  rw [Matrix.sum_apply]
  exact scalar_sum hna (fun i hi => h i hi y x)

theorem mul [Fintype A] {d : D → ℝ} {N : Matrix A D K}
    (h : Ticket c.scalar f g M a) (k : Ticket c.scalar d f N b) (hna : ¬c.arch) :
    Ticket c.scalar d g (M * N) (a+b) := by
  intro y x
  rw [Matrix.mul_apply]
  apply scalar_sum hna
  intro i _
  rw [c.scalar_mul]
  refine (add_le_add (h y i) (k i x)).trans_eq ?_
  rw [← WithBot.coe_add]
  congr 1
  abel

theorem kronecker {A' B' : Type} {f' : A' → ℝ} {g' : B' → ℝ} {N : Matrix B' A' K}
    (h : Ticket c.scalar f g M a) (k : Ticket c.scalar f' g' N b) :
    Ticket c.scalar (fun x => f x.1 + f' x.2) (fun y => g y.1 + g' y.2)
      (M ⊗ₖ N) (a+b) := by
  intro y x
  rw [Matrix.kroneckerMap_apply, c.scalar_mul]
  refine (add_le_add (h y.1 x.1) (k y.2 x.2)).trans_eq ?_
  rw [← WithBot.coe_add]
  congr 1
  dsimp only
  abel

theorem toll_le [Finite A] (h : Ticket c.scalar f g M b) (hna : ¬c.arch) :
    c.toll f g M ≤ ↑b := by
  apply c.toll_le_of_nonarch hna
  intro y x
  refine (add_le_add (h y x) (le_refl (g y : WithBot ℝ))).trans ?_
  rw [← WithBot.coe_add, sub_add_cancel]

end Ticket

namespace Format

variable {F G H : Format S}

section

variable {w : K → WithBot ℝ} {M : Matrix G F K} {a b : ℝ}

omit [Field K] in
theorem Bounds.ticket (h : F.Bounds G w M a) :
    Ticket w F.score G.score M a := h

omit [Field K] in
theorem Bounds.mono (h : F.Bounds G w M a) (le : a ≤ b) :
    F.Bounds G w M b := h.ticket.mono le

omit [Field K] in
theorem Bounds.transpose (h : F.Bounds G w M a) :
    G.dual.Bounds F.dual w M.transpose a := by
  intro x y
  rw [score_dual, score_dual, show a + -G.score y - -F.score x = a + F.score x - G.score y by abel]
  exact h y x

theorem Emb.bounds_incl {e : F → G} [DecidableEq G] (h : F.Emb G e) (c : Tariff K) :
    F.Bounds G c.scalar (Matrix.of fun y x => if y = e x then 1 else 0) 0 := by
  intro y x
  rw [Matrix.of_apply]
  split
  · subst y
    simp [h.score]
  simp

theorem bounds_one [DecidableEq F] : F.Bounds F c.scalar 1 0 :=
  Ticket.one c _

theorem bounds_zero : F.Bounds G c.scalar 0 b :=
  Ticket.zero c _ _ _

theorem Bounds.mul {N : Matrix F H K} (h : F.Bounds G c.scalar M a)
    (k : H.Bounds F c.scalar N b) (hna : ¬c.arch) :
    H.Bounds G c.scalar (M * N) (a+b) :=
  h.ticket.mul k.ticket hna

theorem Bounds.kronecker {F' G' : Format S} {N : Matrix G' F' K}
    (h : F.Bounds G c.scalar M a) (k : F'.Bounds G' c.scalar N b) :
    (F*F').Bounds (G*G') c.scalar (M ⊗ₖ N) (a+b) :=
  h.ticket.kronecker k.ticket

theorem Emb.bounds_proj {e : F → G} [DecidableEq G] (h : F.Emb G e) (c : Tariff K) :
    G.Bounds F c.scalar (Matrix.of fun x y => if y = e x then 1 else 0) 0 := by
  intro x y
  rw [Matrix.of_apply]
  split
  · subst y
    simp [h.score]
  simp

end

variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

def cost (F : Format S) (P : Price S c) (t : F → K) : WithBot ℝ :=
  P.score F.view F.score t

variable (P : Price S c) [Price.ScoreRules]

section
variable [c.Full]

@[simp] theorem cost_bot (F : Format S) (t : F → K) : F.cost P t = ⊥ ↔ t = 0 :=
  P.score_eq_bot F.sep

@[simp] theorem cost_zero (F : Format S) : F.cost P 0 = ⊥ :=
  (cost_bot ..).mpr rfl

theorem cost_shift (F : Format S) (a : ℝ) (t : F → K) :
    (F.shift a).cost P t = F.cost P t + ↑a :=
  P.score_shift F.sep F.valid a t

theorem cost_delta (F : Format S) (t : F → K) (x : F)
    (ht : ∀ y, y ≠ x → t y = 0) :
    F.cost P t = c.scalar (t x) + ↑(F.score x) :=
  P.score_delta F.sep F.valid t x ht

theorem cost_one (t : (1 : Format S) → K) :
    (1 : Format S).cost P t = c.scalar (t ()) := by
  rw [cost_delta P _ t () (fun _ h => (h rfl).elim), score_one, WithBot.coe_zero, add_zero]

@[simp] theorem cost_unit : (1 : Format S).cost P (fun _ => 1) = 0 :=
  (cost_one ..).trans (c.scalar_one)

theorem Match.cost_eq {t : F → K} {u : G → K} (h : F.Match G t u) :
    F.cost P t = G.cost P u := by
  obtain ⟨Z,x,y,r,l,d,s,e⟩ := h
  exact P.score_congr F.sep G.sep F.valid G.valid x y r l d s e

theorem MatchLE.cost_le {t : F → K} {u : G → K} (h : F.MatchLE G t u) :
    F.cost P t ≤ G.cost P u := by
  obtain ⟨Z,x,y,r,l,d,s,e⟩ := h
  obtain ⟨w,hw,ew⟩ := (F.valid.comap x le_rfl).extend (W := G.view)
    y (fun _ _ _ h => (r ..).mpr h)
  have ei (i) : w (y i) = F.score (x i) := congrFun ew i
  unfold cost
  rw [P.score_congr F.sep G.sep F.valid hw x y r l d (fun i => (ei i).symm) e]
  have hle : ∀ a, u a ≠ 0 → w a ≤ G.score a + 0 := by
    intro a ha
    obtain ⟨i,rfl⟩ := d a ha
    rw [ei, add_zero]
    exact s i
  simpa using P.score_le G.sep hw G.valid u hle

theorem cost_mul (F G : Format S) (t : F → K) (u : G → K) :
    (F*G).cost P (fun x => t x.1 * u x.2) = F.cost P t + G.cost P u :=
  P.score_tmul F.sep F.valid G.sep G.valid t u

theorem cost_pi {I : Type} [Fintype I] [DecidableEq I]
    (F : I → Format S) (t : ∀ i, F i → K) :
    (pi F).cost P (fun x => ∏ i, t i (x i)) = ∑ i, (F i).cost P (t i) := by
  -- As HeckeWeil/T/Core/Times `val_tpi`.
  rcases isEmpty_or_nonempty I with hemp | ⟨⟨i⟩⟩
  · let x : pi F := Classical.ofNonempty
    rw [cost_delta P _ _ x]
    · simp
    intro y hy
    exact (hy (funext (fun i => isEmptyElim i))).elim
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← cost_pi (fun j : {j // j ≠ i} => F j) (fun j => t j), ← cost_mul]
  apply Match.cost_eq
  apply (emb_piSplitAt F i).match_equiv
  intro x
  exact (Fintype.prod_eq_mul_prod_subtype_ne (fun i => t i (x i)) i).symm
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

end

variable {M : Matrix G F K} {b : ℝ}

theorem cost_mv (hF : F.IsBox) (hG : G.IsBox) (hna : ¬c.arch)
    (hl : F.IsLocal G M) (hb : F.Bounds G c.scalar M b)
    {t : F → K} {u : G → K} (hu : ∀ y, u y = ∑ x, M y x * t x) :
    G.cost P u ≤ F.cost P t + ↑b := by
  have := c.full_of_nonarch hna
  have e : u = HeckeWeil.T.mv M t := funext fun y =>
    (hu y).trans (finsum_eq_sum_of_fintype _).symm
  rw [e]
  exact (P.score_mv (L := hF.layout) (M := hG.layout) F.valid G.valid hl t).trans
    (add_le_add le_rfl (hb.ticket.toll_le hna))

private theorem cost_op_box (hF : F.IsBox) (hG : G.IsBox) (hH : H.IsBox) (hna : ¬c.arch)
    (hl : F.IsLocal G M) (hb : F.Bounds G c.scalar M b)
    {t : (F*H) → K} {u : (G*H) → K}
    (hu : ∀ y z, u (y,z) = ∑ x, M y x * t (x,z)) :
    (G*H).cost P u ≤ (F*H).cost P t + ↑b := by
  classical
  apply cost_mv P (hF.mul hH) (hG.mul hH) hna (hl.kronecker isLocal_one)
    ((hb.kronecker bounds_one).mono (by simp))
  rintro ⟨y,z⟩
  rw [hu, sum_mul_slot]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Apply a local matrix with an arbitrary spectator. -/
theorem cost_op (hF : F.IsBox) (hG : G.IsBox) (hna : ¬c.arch)
    (hl : F.IsLocal G M) (hb : F.Bounds G c.scalar M b)
    {t : (F*H) → K} {u : (G*H) → K}
    (hu : ∀ y z, u (y,z) = ∑ x, M y x * t (x,z)) :
    (G*H).cost P u ≤ (F*H).cost P t + ↑b := by
  have := c.full_of_nonarch hna
  have ef := (Emb.refl F).prod H.emb_embed
  have eg := (Emb.refl G).prod H.emb_embed
  rw [(ef.match_extend t).cost_eq P, (eg.match_extend u).cost_eq P]
  apply cost_op_box P hF hG H.isBox_expand hna hl hb
  intro y z
  by_cases hz : z ∈ Set.range H.embed
  · obtain ⟨z,rfl⟩ := hz
    refine (eg.injective.extend_apply u 0 (y,z)).trans ((hu y z).trans ?_)
    exact Finset.sum_congr rfl fun x _ =>
      congrArg (M y x * ·) (ef.injective.extend_apply t 0 (x,z)).symm
  · have hn {A : Format S} (x : A) :
        ¬∃ p, Prod.map id H.embed p = (x,z) :=
      fun ⟨p,e⟩ => hz ⟨p.2, congrArg Prod.snd e⟩
    rw [Function.extend_apply' _ _ _ (hn (A := G) y)]
    exact (Finset.sum_eq_zero fun x _ => by
      rw [Function.extend_apply' _ _ _ (hn (A := F) x), Pi.zero_apply, mul_zero]).symm

theorem cost_le_pure (hF : F.IsBox) (hna : ¬c.arch) {t : F → K}
    (h : F.view.Pure t) (hb : ∀ x, c.scalar (t x) ≤ ↑(b - F.score x)) :
    F.cost P t ≤ ↑b := by
  have := c.full_of_nonarch hna
  rw [← zero_add (b : WithBot ℝ), ← cost_unit P]
  apply cost_mv P isBox_one hF hna (M := Matrix.of fun x _ => t x)
  · exact h.pull (f := Prod.fst) (fun _ _ _ h => h.1)
  · intro x _
    simpa using hb x
  · intro x
    change t x = ∑ _ : Unit, t x * 1
    simp

theorem cost_le_matrix (hF : F.IsBox) (hG : G.IsBox) (hna : ¬c.arch)
    (hl : F.IsLocal G M) (hb : F.Bounds G c.scalar M b) :
    (G * F.dual).cost P (fun x => M x.1 x.2) ≤ ↑b := by
  refine cost_le_pure P (hG.mul (isBox_dual.mpr hF)) hna hl ?_
  intro x
  rw [score_mul, score_dual, show b - (G.score x.1 + -F.score x.2) = b + F.score x.2 - G.score x.1 by abel]
  exact hb _ _

end Format
end OAI.NumberTheory.BSD.C02
