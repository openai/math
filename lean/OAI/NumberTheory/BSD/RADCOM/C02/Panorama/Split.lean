module
public import OAI.NumberTheory.BSD.RADCOM.C02.Panorama.Bill
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Batches

/-!
# Splitting a horizontal packet by chambers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau

open OAI.NumberTheory.RankCircuits DeskTheory Spectrum Sharp Real NumberField Fan
open Filter Topology
open scoped RealInnerProductSpace

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {D : Deck} {A : Setup K D.S} {μ : Means D.S K} {P : Prizes D K μ}
variable {α β : Type} {σ : F →+* K} {b : OAI.NumberTheory.RankCircuits.Band} {m : ℕ}

open Dusk OAI.NumberTheory.HeckeWeil.Tile

variable {M : ℕ}

def centered (F : Type) [Field F] [NumberField F] (M : ℕ) : Set (𝓞 F) :=
  Set.range (OAI.NumberTheory.HeckeWeil.Tile.read : OAI.NumberTheory.HeckeWeil.Tile.Box F M → _)

def Centered (Y : Batch A F) (M : ℕ) : Prop :=
  ∀ a i, Y.signal a i ∈ centered F M

lemma read_inj : Function.Injective (OAI.NumberTheory.HeckeWeil.Tile.read : OAI.NumberTheory.HeckeWeil.Tile.Box F M → _) :=
  Function.LeftInverse.injective code_read

lemma log_box (F : Type) [Field F] [NumberField F] (M : ℕ) [NeZero M] :
    log (Nat.card (OAI.NumberTheory.HeckeWeil.Tile.Box F M)) = OAI.NumberTheory.HeckeWeil.absDeg F * log M := by
  simp [OAI.NumberTheory.HeckeWeil.Tile.Box, Nat.card_eq_fintype_card, card_I, ZMod.card,
    Real.log_pow, OAI.NumberTheory.HeckeWeil.absDeg]

lemma fits_of_centered [NeZero M] {f : α → 𝓞 F} (h : ∀ a, f a ∈ centered F M) :
    Fits M f := by
  intro a b i
  obtain ⟨x,e⟩ := h a
  obtain ⟨y,e'⟩ := h b
  rw [← e, ← e']
  exact fits_read F M x y i

variable {J I : Type} [Fintype J] [Fintype I]

lemma fits_sum {f : J → α → 𝓞 F} (h : ∀ j, Fits M (f j))
    {L} (hL : 0 < L) (hle : Fintype.card J * M ≤ L) :
    Fits L (∑ j, f j) := by
  intro a b i
  cases isEmpty_or_nonempty J
  · simpa using hL
  simp only [Finset.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => h j a b i)).trans_le ?_
  simpa using Int.ofNat_le.mpr hle

private lemma range_le [NeZero M] [Finite α] [Nonempty α] {f : α → I → 𝓞 F}
    (h : ∀ i, Fits M (fun a => f a i)) :
    Config.rangeLog f ≤ Fintype.card I * (OAI.NumberTheory.HeckeWeil.absDeg F * log M) := by
  have hi : Function.Injective (fun a : Set.range f => fun i => code F M (a.val i)) := by
    rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ e
    apply Subtype.ext
    change f a = f b
    funext i
    apply (coord F).injective
    funext k
    have ed : (M : ℤ) ∣ coord F (f a i) k - coord F (f b i) k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, ← code_apply,
        ← code_apply]
      exact congrFun (congrFun e i) k
    rcases lt_trichotomy (coord F (f a i) k) (coord F (f b i) k) with he|he|he
    · exact ((h i b a k).not_ge (Int.le_of_dvd (sub_pos.mpr he)
        (by rw [← neg_sub]; exact dvd_neg.mpr ed))).elim
    · exact he
    · exact ((h i a b k).not_ge (Int.le_of_dvd (sub_pos.mpr he) ed)).elim
  have hc := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := I)] at hc
  rw [← log_box, ← Real.log_pow, ← Nat.cast_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast hc)

structure Good (σ : F →+* K) (b : OAI.NumberTheory.RankCircuits.Band) (m M : ℕ)
    (C : Set Base) (Y : Batch A F) : Prop where
  center : Centered Y M
  tag : Y.Tagged σ b m
  quiet (i) : Quiet Y.desk C (fun a => Y.signal a i)

variable [IsGalois ℚ F] [WAPI]

omit [Fintype I] in
lemma Good.of_out {C : Set Base} {x : Desk A α} {f : α → I → 𝓞 F}
    (hc : ∀ a i, f a i ∈ centered F M) (ht : ∀ i, PowerTag σ b m x (fun a => f a i))
    (hq : ∀ i, Quiet x C (fun a => f a i))
    {e h : ℝ} {Y : Batch A F} (hy : Batch.Out x f e h Y) :
    Good σ b m M C Y where
  center a i := by
    obtain ⟨a',i',eq⟩ := hy.support a i
    rw [eq]
    exact hc a' i'
  tag := hy.tagged ht
  quiet i := by
    obtain ⟨j,hj⟩ := hy.carries i
    exact (hq j).carry hj

variable [Nonempty I] [Laws A]

omit [Fintype J] in
private lemma series [Nonempty (Batch A F)]
    (s : Finset J) {C : J → Set Base} {f : J → α → I → 𝓞 F}
    (hc : ∀ j a i, f j a i ∈ centered F M)
    {x : Desk A α} (ht : ∀ j i, PowerTag σ b m x (fun a => f j a i))
    (hq : ∀ j i, Quiet x (C j) (fun a => f j a i))
    (hz : ∀ y : Desk A α, x.Carries id y id →
      (∀ j ∈ s, ∀ i, Quiet y ∅ (fun a => f j a i)) → y.e ≤ 0)
    {ε} (hε : 0 < ε) :
    ∃ Z : J → Batch A F, (∀ j ∈ s, Good σ b m M (C j) (Z j)) ∧
      x.e / Fintype.card I ≤ ∑ j ∈ s, (Z j).e ∧
      ∑ j ∈ s, (Z j).h ≤ x.ht / Fintype.card I + s.card * ε := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨fun _ => Classical.ofNonempty, by simp, ?_, ?_⟩
    · rw [Finset.sum_empty]
      exact div_nonpos_of_nonpos_of_nonneg (hz x (.refl _ _) (by simp)) (by positivity)
    · simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
      exact div_nonneg x.ht_nonneg (by positivity)
  | @insert j s hj ih =>
    let r := x.reveal (f j)
    have hr := r.kernel
    obtain ⟨Z,hZ,he,hh⟩ := ih (x := r.k)
      (fun l i => (ht l i).carry (hr.carry.comp (fun a => f l a i)))
      (fun l i => (hq l i).carry (hr.carry.comp (fun a => f l a i)))
      (by
        intro y hy hq
        apply hz y (hr.carry.trans hy)
        intro l hl i
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact (Quiet.of_vanish (hr.vanish.comp (· i))).carry (hy.comp (fun a => f l a i))
        · exact hq l hl i)
    obtain ⟨Y,hy⟩ := r.out ε hε
    let Z' := Function.update Z j Y
    have eq : Z' j = Y := Function.update_self ..
    have eq' : ∀ l ∈ s, Z' l = Z l := fun l hl => Function.update_of_ne
      (fun e : l = j => hj (e ▸ hl)) _ _
    refine ⟨Z', ?_, ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · rw [eq]
        exact Good.of_out (hc _) (ht _) (hq _) hy
      · rw [eq' l hl]
        exact hZ l hl
    · rw [Finset.sum_insert hj, eq, hy.e,
        Finset.sum_congr rfl (fun l hl => congrArg Batch.e (eq' l hl))]
      rw [hr.e, sub_div] at he
      exact sub_le_iff_le_add'.mp he
    · rw [Finset.sum_insert hj, eq,
        Finset.sum_congr rfl (fun l hl => congrArg Batch.h (eq' l hl)),
        Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      apply (add_le_add hy.h hh).trans
      have he' := div_le_div_of_nonneg_right hr.ht' (show (0:ℝ) ≤ Fintype.card I by positivity)
      rw [add_div] at he'
      linarith only [he']

variable [Nonempty J] [NeZero M] {N : J → Finset Base}
variable [BoxCopyAPI] [PrismAPI]

private lemma split_aux (o : Office A P) [Nonempty (Batch A F)]
    (hn : ∀ j, 0 ∉ N j)
    (hd : Pairwise fun j k => Disjoint (Fan.chamber (N j)) (Fan.chamber (N k)))
    (x : Desk A α) (y : α → I → 𝓞 F) (f : J → α → I → 𝓞 F)
    (hc : ∀ j a i, f j a i ∈ centered F M)
    (hq : ∀ j i, Quiet x (Fan.chamber (N j)) (fun a => f j a i))
    (hy : ∀ a i, y a i ∈ centered F M)
    (ht : ∀ i, PowerTag σ b m x (fun a => y a i))
    (hi : ∀ a a', y a = y a' → (∀ j, f j a = f j a') → a = a') :
    ∃ Z : J → Batch A F, (∀ j, Good σ b m M (Fan.chamber (N j)) (Z j)) ∧
      x.e / Fintype.card I - OAI.NumberTheory.HeckeWeil.absDeg F * log ((Fintype.card J+1:ℝ)*M) ≤ ∑ j, (Z j).e ∧
      ∑ j, (Z j).h ≤ x.ht / Fintype.card I + 1 := by
  let z (j : J) (i : I) (a : α) := f j a i
  let yy (i : I) (a : α) := y a i
  let diff (a : α) (i : I) := ((∑ j, z j i) - yy i) a
  let r := x.reveal diff
  have hq' (j : J) (i : I) : Quiet r.k (Fan.chamber (N j)) (z j i) :=
    (hq j i).carry (r.kernel.carry.comp (z j i))
  have hv (i : I) : r.k.Vanish ((∑ j, z j i) - yy i) := r.kernel.vanish.comp (· i)
  have ht' (j : J) (i : I) : PowerTag σ b m r.k (z j i) :=
    tag_isolate hn hd (fun j => hq' j i)
      (((ht i).carry (r.kernel.carry.comp (yy i))).of_vanish_sub (hv i)) j
  have hp : (0:ℝ) < Fintype.card J := by positivity
  obtain ⟨Z,hZ,he,hh⟩ := series Finset.univ hc ht' hq'
    (by
      intro w hw h
      apply quiet_cap o σ (Sum.elim yy (fun t : J × I => z t.1 t.2))
      · exact fun a a' h => hi a a' (funext fun i => congrFun h (.inl i))
          (fun j => funext fun i => congrFun h (.inr (j,i)))
      rintro (i|⟨j,i⟩)
      · change Quiet w ∅ (yy i)
        rw [← sub_sub_cancel (∑ j, z j i) (yy i)]
        exact (Quiet.sum (fun j => h j (Finset.mem_univ _) i)).sub
          ((Quiet.of_vanish (hv i)).carry (hw.comp ((∑ j, z j i) - yy i)))
      · exact h j (Finset.mem_univ _) i)
    (inv_pos.mpr hp)
  refine ⟨Z, fun j => hZ j (Finset.mem_univ _), ?_, ?_⟩
  · have := x.finite
    have := x.nonempty
    have hd (i : I) : Fits ((Fintype.card J+1)*M) (fun a => diff a i) := by
      change Fits _ ((∑ j, z j i) - yy i)
      rw [sub_eq_add_neg, add_mul, one_mul]
      exact (fits_sum (fun j => fits_of_centered (fun a => hc j a i)) (mul_pos Fintype.card_pos (NeZero.pos M))
        le_rfl).add (fits_of_centered (fun a => hy a i)).neg
    refine le_trans ?_ he
    rw [r.kernel.e, sub_div, sub_le_sub_iff_left, div_le_iff₀' (by positivity)]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      (x.H_le diff).trans (range_le hd)
  · rw [Finset.card_univ, mul_inv_cancel₀ hp.ne'] at hh
    exact hh.trans (add_le_add_left (div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right r.kernel.nonneg).trans r.kernel.ht') (by positivity)) _)

lemma split_fan (o : Office A P)
    (hn : ∀ j, 0 ∉ N j)
    (hd : Pairwise fun j k => Disjoint (Fan.chamber (N j)) (Fan.chamber (N k)))
    (hs : ∑ j, Fan.weight (N j) = 1)
    {Y : Batch A F} (hy : Centered Y M) (ht : Y.Tagged σ b m) :
    ∃ Z : J → Batch A F, (∀ j, Good σ b m M (Fan.chamber (N j)) (Z j)) ∧
      Y.e - OAI.NumberTheory.HeckeWeil.absDeg F * log (Fintype.card J+1:ℝ) ≤ ∑ j, (Z j).e ∧
      ∑ j, (Z j).h ≤ Y.h + 1 := by
  let X := Y.I → OAI.NumberTheory.HeckeWeil.Tile.Box F M
  have ex (j : J) : ∃ d : Desk A X, Chamber d D.frm (N j) :=
    Angular.chamber _ _ _ (hn j)
  choose d hc using ex
  let x := Y.desk.pair (Desk.pi d)
  have : Nonempty (Batch A F) := ⟨Y⟩
  let r (i : Y.I) (a : X) := OAI.NumberTheory.HeckeWeil.Tile.read (a i)
  obtain ⟨Z,hZ,he,hh⟩ := split_aux o hn hd x (Y.signal ∘ Prod.fst) (fun j a i => r i (a.2 j))
    (M := M) (fun _ _ _ => ⟨_,rfl⟩)
    (fun j i => (Quiet.of_chamber (r i) (hn j) (hc j)).carry
      (((Desk.carry_pi d j).trans ((Y.desk.carry_snd (Desk.pi d)).comp (· j))).comp (r i)))
    (fun a => hy a.1)
    (fun i => (ht i).carry ((Y.desk.carry_fst _).comp (fun a => Y.signal a i)))
    (fun _ _ h h' => Prod.ext (Y.inj h)
      (funext fun j => funext fun i => read_inj (congrFun (h' j) i)))
  refine ⟨Z,hZ, le_trans ?_ he, hh.trans ?_⟩
  · have e (j : J) : (d j).e = Fan.weight (N j) * log (Nat.card X) := (hc j).e
    have l : log (Nat.card X) = Fintype.card Y.I * (OAI.NumberTheory.HeckeWeil.absDeg F * log M) := by
      rw [Nat.card_fun, Nat.cast_pow, Real.log_pow, log_box, Nat.card_eq_fintype_card]
    have hM : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
    unfold x Batch.e Batch.N
    rw [Desk.e_pair, Desk.e_pi, Finset.sum_congr rfl (fun j _ => e j), ← Finset.sum_mul,
      hs, one_mul, l, add_div, mul_div_cancel_left₀ _ (by positivity),
      Real.log_mul (by positivity) hM.ne']
    exact le_of_eq (by ring)
  · have h := Desk.ht_pi d
    rw [Finset.sum_eq_zero (fun j _ => (hc j).ht)] at h
    exact add_le_add_left (div_le_div_of_nonneg_right
      ((Desk.ht_pair ..).trans (add_le_of_nonpos_right h)) Y.N_pos.le) _

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau
