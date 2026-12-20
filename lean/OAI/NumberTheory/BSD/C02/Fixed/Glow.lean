module

public import OAI.NumberTheory.BSD.C02.Fixed.Solo
public import OAI.NumberTheory.BSD.C02.Fixed.Trays
import OAI.NumberTheory.BSD.C02.Backup.Pad

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Fixed

open HeckeWeil AR Assign RowWeb

variable {I Site : Type} {C : Catalog Site} {Ω : Type*}
variable (W : Ω → RowWeb I C) [∀ ω, (W ω).TrayData]
variable (common : CommonPred W)

/-- Closure properties for the literal constructions. -/
structure LitRules : Prop extends CommonLaws W common where
  shifted {R : Rack C} {A : Slot} (s : ℝ) {x : Profile W R A} :
    common x → common (fun ω => shift (x ω) s)
  mixed {R : Rack C} {A : Slot} (K : Slot) (g : K.GLQ) {x : Profile W R (K*A)} :
    common x → common (K := K*A) (fun ω => (W ω).mix K g (x ω))

variable {W common}
variable {R : Rack C} {A B : Slot}

/-! ## Closure of finite joins -/

theorem Lamp.glow {x : Profile W R A} {f : Roads W R A}
    (h : Lamp W common x f) : Glow W common x f :=
  ⟨1, fun _ => f, fun _ => h, fun _ _ _ => Finset.sup'_const _ _⟩

theorem Glow.congr {x y : Profile W R A} {f g : Roads W R A}
    (hf : Glow W common x f) (e : ∀ ω, x ω = y ω)
    (h : ∀ ω (t : ℝ), 0 ≤ t → f ω t = g ω t) : Glow W common y g := by
  have : x = y := funext e
  subst y
  obtain ⟨J, a, ha, hf⟩ := hf
  exact ⟨J, a, ha, fun ω t ht => (hf ω t ht).trans (h _ _ ht)⟩

theorem Glow.sup {x : Profile W R A} {f g : Roads W R A}
    (hf : Glow W common x f) (hg : Glow W common x g) :
    Glow W common x (fun ω t => f ω t ⊔ g ω t) := by
  obtain ⟨J, a, ha, hfa⟩ := hf
  obtain ⟨K, b, hb, hgb⟩ := hg
  refine ⟨J+K, Sum.elim a b, ?_, ?_⟩
  · rintro (i|i)
    exact ha i
    exact hb i
  intro ω t ht
  apply eq_of_forall_ge_iff
  intro z
  dsimp only
  rw [← hfa ω t ht, ← hgb ω t ht, sup_le_iff]
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  exact Sum.forall

theorem Glow.sup' {x : Profile W R A} {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → Roads W R A) (hf : ∀ i, Glow W common x (f i)) :
    Glow W common x (fun ω t => Finset.univ.sup' Finset.univ_nonempty (fun i => f i ω t)) := by
  have h : Glow W common x (Finset.univ.sup' Finset.univ_nonempty f) :=
    Finset.sup'_induction _ _ (fun _ h _ k => Glow.sup h k) (fun i _ => hf i)
  refine h.congr (fun _ => rfl) (fun ω t _ => ?_)
  rw [Finset.sup'_apply, Finset.sup'_apply]

variable (r : LitRules W common)
include r

theorem Lamp.scalar (c : ℝ) (x : Profile W R A) :
    Lamp W common x (fun ω t => shift (x ω) (c*t)) := by
  refine ⟨fun _ => by rw [mul_zero, shift_zero], fun ω => ?_, ?_⟩
  · intro s t _ _
    rw [dist_shift_self, dist_shift_self, ← mul_sub, mul_zero, mul_one, zero_sub, abs_neg, abs_mul]
    ac_rfl
  refine ⟨fun _ t => shift 0 (c * max t 0), ⟨fun ρ _ h => h.scalar (ρ.slot A) c,
    fun t => r.shifted _ (r.zero _ A)⟩, fun ω => ⟨dist (x ω) 0, ?_⟩⟩
  intro t ht
  rw [pad_shift, pad_zero, max_eq_left ht, dist_shift]

theorem Lamp.const (x : Profile W R A) : Lamp W common x (fun ω _ => x ω) := by
  simpa only [zero_mul, shift_zero] using Lamp.scalar r 0 x

theorem Lamp.reindex (e : A ≃ B) {x : Profile W R A} {f : Roads W R A}
    (hf : Lamp W common x f) :
    Lamp W common (A := B) (fun ω => (W ω).reindex (fun _ => e) (x ω))
      (fun ω t => (W ω).reindex (fun _ => e) (f ω t)) := by
  refine ⟨fun ω => by rw [hf.start], fun ω => ?_, ?_⟩
  · intro s t hs ht
    unfold RowWeb.reindex
    rw [dist_move, dist_move]
    exact hf.isRay ω hs ht
  obtain ⟨p, hp, h⟩ := hf.lit
  refine ⟨fun ω t => (W ω).reindex (fun _ => e) (p ω t), ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact fun ρ _ z => z.reindex (ρ.slot A) (ρ.slot B) _ (hp.1 ρ _ z)
  · exact fun t => r.move _ A B e (hp.2 t)
  · obtain ⟨b, hb⟩ := h ω
    refine ⟨b, fun t ht => ?_⟩
    rw [← move_pad _ (.refl R)]
    exact ((W ω).dist_move _ _ _ _).le.trans (hb _ ht)

theorem Glow.reindex (e : A ≃ B) {x : Profile W R A} {f : Roads W R A}
    (hf : Glow W common x f) :
    Glow W common (A := B) (fun ω => (W ω).reindex (fun _ => e) (x ω))
      (fun ω t => (W ω).reindex (fun _ => e) (f ω t)) := by
  obtain ⟨J, a, ha, h⟩ := hf
  refine ⟨J, _, fun i => Lamp.reindex r e (ha i), fun ω t ht => ?_⟩
  dsimp only
  rw [← h ω t ht]
  exact (Finset.apply_sup'_eq_sup'_comp _ _ ((W ω).move_sup _ _)).symm

variable [∀ ω, (W ω).Trays]

theorem Lamp.stack (K : Slot) (x : K → Profile W R A) (f : K → Roads W R A)
    (hf : ∀ k, Lamp W common (x k) (f k)) :
    Lamp W common (A := K*A) (fun ω => (W ω).stack K (fun k => x k ω))
      (fun ω t => (W ω).stack K (fun k => f k ω t)) := by
  refine ⟨fun ω => congrArg _ (funext fun k => (hf k).start ω), fun ω =>
    (W ω).isRay_stack K (fun k => (hf k).isRay ω), ?_⟩
  choose p hp h using fun k => (hf k).lit
  refine ⟨fun ω t => (W ω).stack K (fun k => p k ω t), ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact fun ρ _ z => z.stack K (ρ.slot A) p (fun k => (hp k).1 ρ _ z)
  · exact fun t => r.stack K _ (fun k => (hp k).2 t)
  · choose b hb using fun k => h k ω
    refine ⟨Finset.univ.sup' Finset.univ_nonempty b, fun t ht => ?_⟩
    rw [pad_stack]
    exact (W ω).dist_stack_le K (fun k => (hb k t ht).trans (Finset.le_sup' b (Finset.mem_univ k)))

theorem Glow.stack (K : Slot) (x : K → Profile W R A) (f : K → Roads W R A)
    (hf : ∀ k, Glow W common (x k) (f k)) :
    Glow W common (A := K*A) (fun ω => (W ω).stack K (fun k => x k ω))
      (fun ω t => (W ω).stack K (fun k => f k ω t)) := by
  classical
  choose J a ha h using hf
  let P := Slot.of (∀ k, J k)
  refine ⟨P, _, fun m => Lamp.stack r K x (fun k => a k (m k)) (fun k => ha k _),
    fun ω t ht => ?_⟩
  rw [← stack_sup']
  refine congrArg _ (funext fun k => ?_)
  rw [← h k ω t ht]
  apply eq_of_forall_ge_iff
  intro z
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  exact ((Function.surjective_eval (β := fun l => ↥(J l)) k).forall
    (p := fun i => a k i ω t ≤ z)).symm

theorem Lamp.mix (K : Slot) (g : K.GLQ)
    {x : Profile W R (K*A)} {f : Roads W R (K*A)} (hf : Lamp W common x f) :
    Lamp W common (A := K*A) (fun ω => (W ω).mix K g (x ω))
      (fun ω t => (W ω).mix K g (f ω t)) := by
  refine ⟨fun ω => by rw [hf.start], fun ω => (W ω).isRay_mix K g (hf.isRay ω), ?_⟩
  obtain ⟨p, hp, h⟩ := hf.lit
  refine ⟨fun ω t => (W ω).mix K g (p ω t), ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact fun ρ _ z => z.mix K (ρ.slot A) g (hp.1 ρ _ z)
  · exact fun t => r.mixed K g (hp.2 t)
  · obtain ⟨b, hb⟩ := h ω
    refine ⟨b, fun t ht => ?_⟩
    rw [← mix_pad, Trays.dist_mix]
    exact hb _ ht

theorem Lamp.pair
    {x y : Profile W R A} {f g : Roads W R A} (hf : Lamp W common x f) (hg : Lamp W common y g) :
    Lamp W common (A := duo*A) (fun ω => (W ω).pairStack (x ω) (y ω))
      (fun ω t => (W ω).pairStack (f ω t) (g ω t)) := by
  have h := Lamp.stack r duo (G.Slots.lr x y) (G.Slots.lr f g)
    (fun i => by cases i; exact hf; exact hg)
  simp only [stack_two] at h
  exact h

/-! ## Interval transposition gives rays -/

omit r

private theorem sup_ray {X : Type*} [BT X] (P : X) (q : ℝ → X) (hq : IsRay q)
    (mono : Monotone q) (meet : ∀ t : ℝ, 0 ≤ t → P ⊓ q t = q 0) :
    IsRay (fun t => q t ⊔ P) := by
  have recover (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
      (q a ⊔ P) ⊓ q b = q a := by
    rw [sup_inf_assoc_of_le _ (mono h), meet _ (ha.trans h), sup_eq_left.mpr (mono ha)]
  have isom (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      dist (q s ⊔ P) (q t ⊔ P) = dist (q s) (q t) := by
    refine (dist_sup_right_le ..).antisymm ?_
    have h := dist_inf_right_le (q s ⊔ P) (q t ⊔ P) (q (max s t))
    rwa [recover _ _ hs (le_max_left ..), recover _ _ ht (le_max_right ..)] at h
  intro s t hs ht
  rw [isom _ _ hs ht, isom _ _ le_rfl zero_le_one]
  exact hq hs ht

omit [∀ ω, (W ω).Trays] in
private theorem Lamp.transplant (P : Profile W R A)
    {x : Profile W R A} {q : Roads W R A} (h : Lamp W common x q)
    (mono : ∀ ω, Monotone (q ω)) (meet : ∀ ω t, 0 ≤ t → P ω ⊓ q ω t = q ω 0) :
    Lamp W common P (fun ω t => q ω t ⊔ P ω) := by
  refine ⟨fun ω => sup_eq_right.mpr (inf_eq_right.mp (meet ω 0 le_rfl)),
    fun ω => sup_ray _ _ (h.isRay ω) (mono ω) (meet ω), ?_⟩
  obtain ⟨p, hp, h⟩ := h.lit
  refine ⟨p, hp, fun ω => ?_⟩
  obtain ⟨b, hb⟩ := h ω
  refine ⟨dist (P ω) (q ω 0) + b, fun t ht => ?_⟩
  refine (dist_triangle _ (q ω t) _).trans (add_le_add ?_ (hb _ ht))
  have u := dist_sup_left_le (q ω t) (P ω) (q ω 0)
  rwa [sup_eq_left.mpr (mono ω ht)] at u

/-! ## Shear construction -/

section Pointwise
variable (U : RowWeb I C) [U.TrayData] [U.Trays]
variable {D : Row I} (a b : U R D)

private theorem shear_meet (w : U R D) (hw : a ⊓ b ≤ w) :
    U.pairStack a b ⊓ U.shear w (a ⊓ b) = U.shear (a ⊓ b) (a ⊓ b) := by
  let m := U.pairStack a b ⊓ U.shear w (a ⊓ b)
  let z := a ⊓ b
  let v := a ⊔ b ⊔ w
  have av : a ≤ v := le_sup_left.trans le_sup_left
  have bv : b ≤ v := le_sup_right.trans le_sup_left
  have wv : w ≤ v := le_sup_right
  have zb : z ≤ b := inf_le_right
  have ma : m ≤ U.shear a v := by
    rw [shear_of_le _ _ _ av]
    exact inf_le_left.trans ((U.pairStack_le_pairStack_iff ..).mpr ⟨le_rfl, bv⟩)
  have mb : m ≤ U.shear b b := by
    have i : m ≤ U.shear v b :=
      inf_le_right.trans ((U.shear_le_shear_iff ..).mpr ⟨wv, zb⟩)
    have j : m ≤ U.pairStack v b :=
      inf_le_left.trans ((U.pairStack_le_pairStack_iff ..).mpr ⟨av, le_rfl⟩)
    have u := le_inf i j
    rw [(Trays.shear_elim v b b v bv le_rfl le_rfl bv).1, inf_eq_right.mpr bv] at u
    rwa [shear_self]
  have upper := le_inf (le_inf ma mb) (show m ≤ U.shear w z from inf_le_right)
  rw [← shear_inf, ← shear_inf, inf_eq_left.mpr hw,
    inf_eq_right.mpr bv, inf_eq_right.mpr zb] at upper
  refine upper.antisymm (le_inf ?_ ?_)
  · rw [shear_self, pairStack_le_pairStack_iff]
    exact ⟨inf_le_left, inf_le_right⟩
  · exact (U.shear_le_shear_iff ..).mpr ⟨hw, le_rfl⟩

private theorem shear_join {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    let z := a ⊓ b
    (U.shear (shift z s) z ⊔ U.pairStack a b) ⊔ U.pairStack (shift a t) b =
      U.pairStack (shift a t) (shift z s ⊔ b) := by
  intro z
  let v := shift a t
  let w := shift z s
  have av : a ≤ v := le_shift _ (hs.trans ht)
  have zw : z ≤ w := le_shift _ hs
  have wv : w ≤ v := shift_le_shift inf_le_left ht
  have decomp : U.pairStack a b ⊔ U.pairStack v b =
      U.pairStack v z ⊔ U.pairStack v b := by
    rw [← pairStack_sup, ← pairStack_sup, sup_eq_right.mpr av,
      sup_eq_right.mpr (show z ≤ b from inf_le_right), sup_idem, sup_idem]
  change (U.shear w z ⊔ U.pairStack a b) ⊔ U.pairStack v b = U.pairStack v (w ⊔ b)
  rw [sup_assoc, decomp, ← sup_assoc,
    (Trays.shear_elim w z z v zw le_rfl wv (zw.trans wv)).2,
    ← pairStack_sup, sup_idem, sup_eq_left.mpr zw]

end Pointwise

include r

theorem glow_shear (a b : Profile W R A) {c d : ℝ} (hc : 0 ≤ c) (hd : c ≤ d) :
    Glow W common (A := duo*A) (fun ω => (W ω).pairStack (a ω) (b ω))
      (fun ω t => (W ω).pairStack (shift (a ω) (d*t)) (shift (a ω ⊓ b ω) (c*t) ⊔ b ω)) := by
  let z : Profile W R A := fun ω => a ω ⊓ b ω
  have dr := Lamp.mix r duo G.Slots.boolShear
    (Lamp.pair r (Lamp.scalar r c z) (Lamp.const r z))
  let q : Roads W R (duo*A) := fun ω t => (W ω).shear (shift (z ω) (c*t)) (z ω)
  let P : Profile W R (duo*A) := fun ω => (W ω).pairStack (a ω) (b ω)
  have mono (ω) : Monotone (q ω) := fun _ _ h =>
    ((W ω).shear_le_shear_iff ..).mpr
      ⟨shift_le_shift le_rfl (mul_le_mul_of_nonneg_left h hc), le_rfl⟩
  have meet (ω t) (ht : 0 ≤ t) : P ω ⊓ q ω t = q ω 0 := by
    unfold q
    rw [mul_zero, shift_zero]
    exact shear_meet _ _ _ _ (le_shift _ (mul_nonneg hc ht))
  have ray := Lamp.transplant P (q := q) dr mono meet
  refine (ray.glow.sup (Lamp.pair r (Lamp.scalar r d a) (Lamp.const r b)).glow).congr
    (fun _ => rfl) (fun ω _ ht => ?_)
  exact shear_join _ _ _ (mul_nonneg hc ht) (mul_le_mul_of_nonneg_right hd ht)

/-! ## Many pairings -/

omit r

/-- Exchange outer two slots. -/
abbrev exch (K L A : Slot) : ↥(K*(L*A)) ≃ (L*(K*A) : Slot) :=
  Row.prodExch K.row L.row A.row ()

/-- Independent permutations on a pair. -/
def eitherIx (e f : A ≃ B) : ↥(duo*A) ≃ (duo*B : Slot) :=
  Row.copyIso duo duo (Equiv.refl _) (G.Slots.lr (fun _ => e) (fun _ => f))
    (A := A.row) (B := B.row) ()

section Pointwise
variable (U : RowWeb I C) [U.TrayData] [U.Trays]

theorem either_pair (e f : A ≃ B) (x y : U R A.row) :
    U.reindex (B := duo.row*B.row) (fun _ => eitherIx e f) (U.pairStack x y) =
      U.pairStack (U.reindex (fun _ => e) x) (U.reindex (fun _ => f) y) := by
  have eq : (fun _ => eitherIx e f) =
      (Row.copyIso duo duo (.refl _) (G.Slots.lr (fun _ => e) (fun _ => f))
        (I := I) (A := A.row) (B := B.row)) := by
    funext i
    apply Equiv.ext
    rintro (⟨b, x⟩)
    cases b <;> rfl
  rw [eq]
  exact U.move_pairStack x y _ _ _

theorem exch_pairStack (K : Slot) {D : Row I} (x y : K → U R D) :
    U.reindex (Row.prodExch K.row duo.row D)
        (U.stack K (fun k => U.pairStack (x k) (y k))) =
      U.pairStack (U.stack K x) (U.stack K y) := by
  simp only [pairStack_eq]
  rw [U.stack_stack, U.stack_two, U.stack_two]
  rfl

private def rearr (K A : Slot) (p : K ≃ K) :
    ↥(K*(duo*A)) ≃ (duo*(K*A) : Slot) :=
  (exch K duo A).trans <| eitherIx (.refl (K*A : Slot)) (p.prodCongr (.refl A))

private theorem rearr_eq (K : Slot) (p : K ≃ K) (x y : K → U R A.row) :
    U.reindex (fun _ => rearr K A p) (U.stack K (fun k => U.pairStack (x k) (y k))) =
      U.pairStack (U.stack K x) (U.stack K (fun k => y (p.symm k))) := by
  have tr := U.move_trans (.refl R) (.refl R) (Row.prodExch K.row duo.row A.row)
    (B := duo.row*(K.row*A.row)) (D := duo.row*(K.row*A.row))
    (fun _ => eitherIx (.refl (K*A : Slot)) (p.prodCongr (.refl A)))
  refine (tr _).trans ?_
  change U.reindex _ (U.reindex _ _) = _
  rw [exch_pairStack, either_pair]
  exact congrArg₂ U.pairStack (U.move_refl _) (U.reindex_stack_perm K K p y)

end Pointwise

def weave {X : Type*} [BT X] (K : Slot) (c : K → ℝ) (a : K → X) (b : X) (t : ℝ) : X :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => shift (a k ⊓ b) (c k*t) ⊔ b)

include r

/-- Pair block output: all primary slots see all mesh levels. -/
theorem glow_weave (K : Slot) (a : K → Profile W R A) (b : Profile W R A)
    (c : K → ℝ) (d : ℝ) (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, c k ≤ d) :
    Glow W common (A := duo*(K*A))
      (fun ω => (W ω).pairStack ((W ω).stack K (fun k => a k ω)) ((W ω).diag K (b ω)))
      (fun ω t => (W ω).pairStack (shift ((W ω).stack K (fun k => a k ω)) (d*t))
        ((W ω).diag K (weave K c (fun k => a k ω) (b ω) t))) := by
  classical
  have h := Glow.stack r K _ _ (fun k => glow_shear r (a k) b (hc k) (hd k))
  let g (k : K) (ω : Ω) (t : ℝ) := shift (a k ω ⊓ b ω) (c k*t) ⊔ b ω
  let s (ω : Ω) := (W ω).stack K (fun k => a k ω)
  let X : Profile W R (duo*(K*A)) := fun ω => (W ω).pairStack (s ω) ((W ω).diag K (b ω))
  let F (p : Equiv.Perm K) : Roads W R (duo*(K*A)) := fun ω t =>
    (W ω).pairStack (shift (s ω) (d*t)) ((W ω).stack K (fun k => g (p.symm k) ω t))
  have hf (p : Equiv.Perm K) : Glow W common X (F p) := by
    refine (Glow.reindex r (rearr K A p) h).congr ?_ ?_
    · exact fun ω => rearr_eq _ K p (fun k => a k ω) (fun _ => b ω)
    · intro ω t _
      refine (rearr_eq _ K p (fun k => shift (a k ω) (d*t)) (fun k => g k ω t)).trans ?_
      rw [Trays.stack_shift]
      rfl
  refine (Glow.sup' F hf).congr (fun _ => rfl) ?_
  intro ω t _
  dsimp only [F, s]
  rw [← pairStack_sup', Finset.sup'_const, ← stack_sup']
  refine congrArg _ (congrArg ((W ω).stack K) (funext fun k => ?_))
  change _ = Finset.univ.sup' Finset.univ_nonempty (fun i => g i ω t)
  apply eq_of_forall_ge_iff
  intro z
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  exact ⟨fun h i => by simpa using h (Equiv.swap k i), fun h _ => h _⟩

end OAI.NumberTheory.BSD.C02.Fixed
