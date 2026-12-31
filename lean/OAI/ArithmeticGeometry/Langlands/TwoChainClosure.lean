module

public import OAI.NumberTheory.Langlands.HideDefs
public import OAI.Combinatorics.Langlands.MatchClosure
import OAI.Combinatorics.Langlands.TCProof.TwoChainAtom
import OAI.NumberTheory.Langlands.PagesOverlap

/-!
# Two-chain packing

Choose a rectangular grid of "slots" (subsets giving independent contributions at
controlled cost), group them by the layers in a subgroup chain, and per layer trim
to exact radices then correct via sparse matching. The resulting page hides every
body in either chain at controlled cost and retains exact subgroup behavior.
-/

namespace OAI.ArithmeticGeometry.Langlands

open Combinatorics.Langlands NumberTheory.Langlands
open scoped Pointwise Classical
open Body (subgroup)
open TCProof

private noncomputable def loss (t c D : ℝ) : ℝ :=
  let r := c * ((c*8+1+3) * (6*D))
  2 * ((t*c*8+1)*D + 2000 * (t*(c+1)*D + r)) + (r + t*c*D)

private theorem loss_le {n t c : ℕ} {D : ℝ} (ht : t ≤ n+2) (hc : c ≤ (n+2)^2)
    (hd : 0 ≤ D) : loss t c D ≤ packConst n * D := by
  have ht' : (t:ℝ) ≤ n+2 := by exact_mod_cast ht
  have hc' : (c:ℝ) ≤ (n+2)^2 := by exact_mod_cast hc
  calc
    _ ≤ loss (n+2) ((n+2)^2) D := by
      dsimp [loss]
      gcongr
    _ ≤ (100 * (n+2))^4 * D := by
      apply sub_nonneg.mp
      dsimp [loss]
      ring_nf
      positivity
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by decide)) hd


variable {W : Type} [AddCommGroup W] [Finite W] {S T : Set (Body W)}
  {P : Slots W} {t : ℕ} {D : ℝ}

private theorem fragment_cost (F : Fragment P S D ⊥ ⊤ t)
    (A : Body W) (r : Reading W)
    (mass : r.hidden = F.b.mass A)
    (diff : (r.diff : Set W) ⊆ (↑((t * P.count * 8) • A) : Set W) + F.E)
    (hA : A.vol ≤ P.score A + P.count * localLoss (P.count*8+1) D)
    (htop : (⊤ : Body W).vol ≤ P.score ⊤ + P.count * localLoss (P.count*8+1) D)
    (he : A.err ≤ D) :
    r.hideCost A ≤ loss t P.count D := by
  let k := t * P.count * 8
  have hv : (r.diff + A).vol ≤ A.vol + (k+1 : ℕ)*D + logSize F.E := by
    have hsub : (↑(r.diff + A) : Set W) ⊆ (↑((k+1) • A) : Set W) + F.E := by
      rw [add_smul, one_smul, Body.coe_add, Body.coe_add, add_right_comm _ _ F.E]
      exact Set.add_subset_add diff .rfl
    calc
      _ ≤ ((k+1) • A).vol + logSize F.E :=
        (logSize_mono hsub).trans (logSize_add_le ..)
      _ ≤ _ := add_le_add
        ((A.vol_nsmul_le _).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left he (by positivity)))) le_rfl
  have hm := F.mass A
  rw [Slots.pot_top, Slots.pot_bot] at hm
  have hc := F.cost
  rw [Slots.slack, Slots.slack, Body.subgroup_bot, Body.subgroup_top, Body.vol_zero,
    P.score_zero] at hc
  unfold k at hv
  unfold localLoss at hA htop
  push_cast at hv hA htop
  dsimp [Reading.hideCost, Body.drift, loss]
  linarith

private theorem make_page (F : Fragment P S D ⊥ ⊤ t) (h0 : 0 ∈ S) (h1 : ⊤ ∈ S)
    (hs : ∀ A ∈ S ∪ T, A.vol ≤ P.score A + P.count * localLoss (P.count*8+1) D)
    (he : ∀ A ∈ S ∪ T, A.err ≤ D) :
    ∃ p : Page W F.b.I,
      (∀ A ∈ S ∪ T, (p.read (F.b.hid A)ᶜ).hideCost A ≤ loss t P.count D) ∧
      (∀ H, subgroup H ∈ S → p.read (F.b.hid (subgroup H))ᶜ = Reading.coset H) := by
  have bij : Function.Bijective F.f := by
    constructor
    · intro x y hxy
      rw [← F.b.agree_none F.lo, F.iff_sub _ (by simpa) le_rfl bot_le]
      simp [hxy]
    · intro w
      obtain ⟨x,hx⟩ := F.onto w trivial
      exact ⟨x, (sub_eq_zero.mp (by simpa using hx)).symm⟩
  let p : Page W F.b.I := ⟨F.b.Letter, (Equiv.ofBijective _ bij).symm⟩
  have enc x : F.f (p.enc x) = x := (Equiv.ofBijective _ bij).apply_symm_apply _
  have same A x y :
      (p.read (F.b.hid A)ᶜ).part.same x y ↔ F.b.Agree A (p.enc x) (p.enc y) :=
    p.same_part
  refine ⟨p, ?_, ?_⟩
  · intro A hA
    refine fragment_cost F A _ ?_ ?_ (hs A hA) (hs _ (.inl h1)) (he A hA)
    · rw [Page.hidden_compl, Page.mass_part_indicator, Bundle.mass]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ F.b.hid A
      · rw [Set.indicator_of_mem hi, ite_eq_left hi]; rfl
      · rw [Set.indicator_of_notMem hi, ite_eq_right hi]
    · rintro _ ⟨x,y,hxy,rfl⟩
      have h := F.diff A _ _ ((same A x y).mp hxy)
      rwa [enc, enc] at h
  · intro H hH
    ext x y
    rw [same, F.iff_sub H hH bot_le le_top, enc, enc, Reading.coset_same]


omit [Finite W] in
private theorem extend_chain (hs : IsChain (· ≤ ·) S) (hD : 0 ≤ D)
    (he : ∀ A ∈ S, A.err ≤ D) :
    ∃ S', S ⊆ S' ∧ IsChain (· ≤ ·) S' ∧ 0 ∈ S' ∧ ⊤ ∈ S' ∧
      S'.ncard ≤ S.ncard + 2 ∧ (∀ A ∈ S', A.err ≤ D) := by
  refine ⟨insert 0 (insert ⊤ S), fun _ h => .inr (.inr h),
    (hs.insert (fun _ _ _ => .inr le_top)).insert (fun A _ _ => .inl A.nonneg),
    by simp, by simp, (Set.ncard_insert_le ..).trans
      (Nat.succ_le_succ (Set.ncard_insert_le ..)), ?_⟩
  rintro A (rfl|rfl|h)
  · simpa [Body.err, Body.drift]
  · simpa [Body.err, Body.drift]
  · exact he A h

public theorem twoChainPages : TwoChainPages := by
  intro W _ _ S T hs ht D hd he
  have hD : 0 ≤ D := zero_le_one.trans ((one_le_digitLoss _).trans hd)
  obtain ⟨S',hs',hs,h0,h1,ns,es⟩ := extend_chain hs hD fun A h => he A (.inl h)
  obtain ⟨T',ht',ht,g0,g1,nt,et⟩ := extend_chain ht hD fun A h => he A (.inr h)
  have he' : ∀ A ∈ S' ∪ T', A.err ≤ D := fun A h => h.elim (es A) (et A)
  obtain ⟨P,hc,hscore,sep⟩ := exists_slots hs h0 h1 ht g0 g1 hD he'
  obtain ⟨t,hle,⟨F⟩⟩ := Fragment.assemble hs h0 h1 fun _ _ gap =>
    atom sparseMatching hd gap (sep _ gap.1)
  obtain ⟨p,hp,exact'⟩ := make_page F h0 h1 hscore he'
  refine ⟨_, F.b.fin, p, F.b.hid, F.mono, by simpa using F.lo, by simpa using F.hi,
    fun A h => (hp A (Set.union_subset_union hs' ht' h)).trans (loss_le (by omega) ?_ hD),
    fun H h => exact' H (hs' h)⟩
  rw [sq]
  exact hc.trans (Nat.mul_le_mul (by omega) (by omega))

end OAI.ArithmeticGeometry.Langlands
