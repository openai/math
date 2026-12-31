module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Bound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Desk.Normalize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Erase

/-!
# Echo price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

open Player

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
variable {L K : Label I} {a b : ℝ}

/-- Exact size labels, convenient e.g. for powered task indices. -/
def Full (t : Timer I) (L : Label I) (a : ℝ) :=
  0 ≤ a ∧ ∀ i, L.card i = exp (a*t.N i)

namespace Full

variable {t : Timer I}

lemma prod (h : Full t L a) (k : Full t K b) :
    Full t (L ×ₗ K) (a+b) := by
  refine ⟨add_nonneg h.1 k.1,fun i => ?_⟩
  rw [add_mul,exp_add, ← h.2, ← k.2]
  exact ((congrArg Nat.cast (Nat.card_prod (L i) (K i))).trans (Nat.cast_mul ..))

lemma small (h : Full t L a) : Small t L a :=
  ⟨(exp_linear t a).congr (.of_forall fun i => (h.2 i).symm),h.1⟩

lemma inhabited (h : Full t L a) (i) : Nonempty (L i) :=
  (Nat.card_pos_iff.mp (Nat.cast_pos.mp
    (show 0 < L.card i from (h.2 i).symm ▸ exp_pos _))).1

lemma one (t : Timer I) : Full t .one 0 := by
  simp [Full,Label.card]

end Full

namespace Desk

abbrev echo (W : Finset (H × ℝ)) (L : Label I) :=
  span W (fun _ => (⊥ : Info L))

omit [Zero H] in
lemma hear_echo {W : Finset (H × ℝ)} {x i} {l k : L i} :
    ((echo W L).hear x i).r l k ↔ (x ∈ W → l = k) :=
  hear_span_iff

variable [TableLaw w] (W : Finset (H × ℝ))

lemma lists_echo {x} (h : ((echo W L).play w).Lists x)
    {D : Desk (H × ℝ) L} (m : Modest w.t L)
    (e : ∀ y i l k, (D.hear y i).r l k ↔ (y ∈ W → l=k)) :
    (D.play w).Lists x :=
  h.of_iff fun _ => same m (funext fun _ => funext fun _ => Setoid.ext
    fun _ _ => (e ..).trans hear_echo.symm)

/-- Witness that the exact rate a has echo price r. -/
def Listed (w : World I C H) (W : Finset (H × ℝ)) (a r : ℝ) :=
  ∃ L, Full w.t L a ∧ ((echo W L).play w).Lists (↑r)

lemma lists_exists (f : Full w.t L a) : ∃ r : ℝ, ((echo W L).play w).Lists (↑r) := by
  have h := ((echo W L).cap (w := w) f.small (0,0)).lists
  have ha := (h _).mp ((echo W L).attain_zero f.inhabited)
  generalize ((echo W L).play w).quote = v at *
  cases v
  · exact (WithBot.coe_ne_bot (le_bot_iff.mp ha)).elim
  · exact ⟨_,h⟩

namespace Listed

variable {W} {r s : ℝ}

omit [TableLaw w] in
lemma nonneg (h : Listed w W a r) : 0 ≤ r :=
  let ⟨_,f,p⟩ := h
  WithBot.coe_le_coe.mp ((p _).mp (attain_zero _ f.inhabited))

lemma bound (h : Listed w W a r) (x) :
    r ≤ a * (echo W (I := Unit) .one).toll w.g x :=
  let ⟨_,f,p⟩ := h
  cap _ f.small x _ ((p _).mpr le_rfl)

lemma zero (W) : Listed w W 0 0 := by
  have f := Full.one w.t
  refine ⟨_,f,lists_of (attain_zero _ f.inhabited) ?_⟩
  simpa only [zero_mul] using ((echo W _).cap (w := w) f.small (0,0))

lemma add (h : Listed w W a r) (k : Listed w W b s) :
    Listed w W (a+b) (r+s) := by
  obtain ⟨L,f,h⟩ := h
  obtain ⟨K,g,k⟩ := k
  have v := h.par k
  rw [par,play_pull,play_pull, ← play_pair] at v
  refine ⟨_,f.prod g,v.of_iff fun _ => same (f.prod g).small.modest (funext fun x => ?_)⟩
  rw [hear_pair,hear_pull,hear_pull]
  apply funext
  intro i
  apply Setoid.ext
  intro l k
  rw [hear_echo]
  change _ ↔ ((echo W L).hear x i).r l.1 k.1 ∧ ((echo W K).hear x i).r l.2 k.2
  rw [hear_echo, hear_echo, Prod.ext_iff]
  exact imp_and

private abbrev house (W : Finset (H × ℝ)) (L : Label I) :=
  (echo W L).pair (.leaf (0,0) ⊤)

omit [TableLaw w] in
private lemma hit {u z} (ne : W.Nonempty) (e : ∀ i, L i ↪ K i)
    (h : ((echo W L).play w).Hit u z) : ((echo W K).play w).Hit u z := by
  obtain ⟨S,s,x,hx,win⟩ := h
  let f : (S ×ₗ L).Arr (S ×ₗ K) := fun i l => (l.1,e i l.2)
  have inj (i) : Function.Injective (f i) :=
    fun _ _ h => Prod.ext (congrArg (@Prod.fst (S i) (K i)) h) ((e i).injective (congrArg Prod.snd h))
  let R (i) (k) (l) := k = f i l
  have reads (j) : ((house W K).see j).plus S |>.Reads (((house W L).see j).plus S) R := by
    rintro i _ l _ l' rfl rfl ⟨s,t⟩
    cases j
    · exact ⟨s,(e i).injective t⟩
    · exact ⟨s,trivial⟩
  obtain ⟨m,py,eq,no⟩ := (house W L).permits_rel R _ reads hx
  let y : Offer C H (S ×ₗ K) := ⟨x.toTray,m⟩
  have tot : x.total = y.total := by
    funext i
    let := Fintype.ofFinite ((S ×ₗ K) i)
    let := Fintype.ofFinite ((S ×ₗ L) i)
    simp only [Offer.total, finsum_eq_sum_of_fintype]
    refine Fintype.sum_of_injective _ (inj i) _ _ ?_ (fun _ => (eq i _ _ rfl).symm)
    intro k hk
    obtain ⟨_,w⟩ := ne
    obtain ⟨j,_⟩ := seat_surj w
    apply no i k (.inl j)
    rintro _ l h rfl
    exact hk ⟨l,(Prod.ext h.1 h.2).symm⟩
  exact ⟨_,s,y,py,win.balance,by rw [← tot]; exact win.pos⟩

lemma empty (h : Listed w ∅ a r) : r = 0 := by
  refine le_antisymm ?_ h.nonneg
  obtain ⟨L,f,p⟩ := h
  have k := lists_echo _ p (D := .one) f.small.modest (by
    intro _ _ _ _; rw [hear_one]; exact iff_of_true trivial (by simp))
  have v := (one (X := H × ℝ) (L := L)).cap f.small (0,0) _ ((k _).mpr le_rfl)
  rwa [toll_one,mul_zero] at v

lemma mono (h : Listed w W a r) (k : Listed w W b s) (ab : a ≤ b) : r ≤ s := by
  rcases W.eq_empty_or_nonempty with e|ne
  · subst W
    rw [h.empty,k.empty]
  obtain ⟨L,f,h⟩ := h
  obtain ⟨K,g,k⟩ := k
  have emb (i) : Nonempty (L i ↪ K i) := by
    let := Fintype.ofFinite (L i)
    let := Fintype.ofFinite (K i)
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    apply Nat.cast_le (α := ℝ) |>.mp
    change L.card i ≤ K.card i
    rw [f.2,g.2]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right ab (w.t.N_nonneg i))
  exact WithBot.coe_le_coe.mp (h.le_of k fun _ a _ _ e v => hit ne (fun i => (emb i).some)
    (a e v))

lemma multiples (h : Listed w W a r) (n : ℕ) :
    Listed w W (n*a) (n*r) := by
  induction n with
  | zero => simpa using zero W
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    exact ih.add h

omit [TableLaw w] in
lemma rate_nonneg (h : Listed w W a r) : 0 ≤ a :=
  let ⟨_,f,_⟩ := h; f.1

lemma cross (h : Listed w W a r) (k : Listed w W b s) : r*b ≤ s*a := by
  rcases k.rate_nonneg.eq_or_lt with e|b0
  · subst b
    rw [mul_zero]
    exact mul_nonneg k.nonneg h.rate_nonneg
  by_contra! gt
  obtain ⟨n,hn⟩ := exists_nat_gt (b*s / (r*b-s*a))
  let m := ⌈(n:ℝ)*a / b⌉₊
  have lower : n*a ≤ m*b := (div_le_iff₀ b0).mp (Nat.le_ceil _)
  have upper : (m:ℝ)*b ≤ (n:ℝ)*a + b := by
    have l := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg n) h.rate_nonneg)
      b0.le)
    have u := mul_le_mul_of_nonneg_right l.le b0.le
    rwa [add_mul, div_mul_cancel₀ _ b0.ne', one_mul] at u
  have le := mul_le_mul_of_nonneg_right ((h.multiples n).mono (k.multiples m) lower) b0.le
  rw [div_lt_iff₀ (sub_pos.mpr gt)] at hn
  linarith [mul_le_mul_of_nonneg_right upper k.nonneg]
end Listed

abbrev binary (t : Timer I) : Label I :=
  ⟨fun i => Fin (2^t.n i),fun _ => inferInstance⟩

lemma log2_pos : 0 < log 2 := log_pos (by norm_num)

lemma full_binary (t : Timer I) : Full t (binary t) (log 2) := by
  refine ⟨log2_pos.le,fun i => ?_⟩
  change (Nat.card (Fin (2^t.n i)) : ℝ) = exp (log 2 * (t.n i : ℝ))
  rw [Nat.card_fin, mul_comm, exp_nat_mul, exp_log (by norm_num)]
  norm_cast

variable (w) in
def width (W : Finset (H × ℝ)) :=
  (((echo W (binary w.t)).play w).quote.unbotD 0) / log 2

variable (w)

lemma listed_width : Listed w W (log 2) (width w W * log 2) := by
  have f := full_binary w.t
  obtain ⟨_,h⟩ := lists_exists (w := w) W f
  have k := ((echo W _).cap (w := w) f.small (0,0)).lists
  rw [width,div_mul_cancel₀ _ log2_pos.ne', k.unique h]
  exact ⟨_,f,h⟩

lemma echo_price (h : Full w.t L a) :
    ((echo W L).play w).Lists (↑(width w W * a)) := by
  obtain ⟨r,k⟩ := lists_exists (w := w) W h
  have p : Listed w W a r := ⟨_,h,k⟩
  have q := listed_width w W
  have e : r * log 2 = (width w W * a) * log 2 :=
    (le_antisymm (p.cross q) (q.cross p)).trans (mul_right_comm ..)
  rwa [← mul_right_cancel₀ log2_pos.ne' e]

lemma width_empty : width w ∅ = 0 :=
  (mul_eq_zero.mp (listed_width w ∅).empty).resolve_right log2_pos.ne'

lemma width_nonneg : 0 ≤ width w W :=
  nonneg_of_mul_nonneg_left (listed_width w W).nonneg log2_pos

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
