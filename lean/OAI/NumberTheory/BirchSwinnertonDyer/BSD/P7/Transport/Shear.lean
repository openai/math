module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Words


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport
open NumberField Arch

/-- Close up to short lists. -/
def Close (p : Plan) (n : ℕ) {α : Type} (o o' : Obs α) : Prop :=
  o.ListBound o' (p.cap n) ∧ o'.ListBound o (p.cap n)

lemma Close.symm {p : Plan} {n : ℕ} {α : Type} {o o' : Obs α}
    (h : Close p n o o') : Close p n o' o := ⟨h.2,h.1⟩

lemma Close.fst {p : Plan} {n : ℕ} {α β : Type} {o o' : Obs α}
    (h : Close p n o o') : Close p n (o.fst (β := β)) o'.fst := ⟨h.1.fst,h.2.fst⟩

variable {p : Plan} {n : ℕ}

lemma close_pair {α β ι : Type} [AddCommGroup β] [Fintype ι] {o o' : Obs α}
    (f g : α → β)
    (hf : ∀ a b, o a b ↔ f a = f b) (hg : ∀ a b, o' a b ↔ g a = g b)
    (err : ι → β) (card : Fintype.card ι ≤ p.cap n)
    (he : ∀ a, ∃ i, f a - g a = err i) :
    Close p n o o' := by
  classical
  constructor
  · apply Obs.listBound_of_cover _ _ _ f (fun a b => (hf a b).mpr)
    intro a
    refine ⟨Finset.univ.image (fun i => err i + g a), Finset.card_image_le.trans card, ?_⟩
    intro b hb
    obtain ⟨i,hi⟩ := he b
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [(hg _ _).mp hb, ← hi, sub_add_cancel]⟩
  · apply Obs.listBound_of_cover _ _ _ g (fun a b => (hg a b).mpr)
    intro a
    refine ⟨Finset.univ.image (fun i => f a - err i), Finset.card_image_le.trans card, ?_⟩
    intro b hb
    obtain ⟨i,hi⟩ := he b
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [(hf _ _).mp hb, ← hi, sub_sub_cancel]⟩

abbrev Carry (p : Plan) (n : ℕ) := ↥(box p.E (p.radius n))
abbrev Box (p : Plan) (n : ℕ) := Fin p.u → Carry p n

lemma card_carry : Fintype.card (Carry p n) ≤ p.cap n := by
  rw [Fintype.card_coe]; exact p.box_le_cap n

lemma card_box : Fintype.card (Box p n × Box p n) ≤ p.cap n := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_add,
    ← two_mul]
  exact Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos p.q) _)

lemma card_box_single : Fintype.card (Box p n) ≤ p.cap n :=
  (Fintype.card_le_of_injective (fun i => (i,i)) (fun _ _ h => congrArg Prod.fst h)).trans card_box

local notation "B" => p.B n
local notation "I" => Fin p.u
local notation "P" => p.main n
local notation "𝕌" => p.W (p.b n)
local notation "O" => 𝓞 p.E

lemma cut_B (good : p.Good n) (a : Arch p.E) : ‖embed (cut a) - a‖ ≤ B :=
  (cut_le _ a).trans good.apron

lemma rep_B (good : p.Good n) (x : 𝕌) : ‖embed ((P).rep x) / (P).arch‖ ≤ B :=
  ((P).norm_rep x).trans good.apron

lemma fits (good : p.Good n) : 10 * B ^ 2 ≤ p.radius n := by
  calc
    _ ≤ B ^ 3 := by rw [pow_succ' _ 2]; gcongr; linarith [good.B]
    _ ≤ _ := pow_le_pow_right₀ (p.one_le_B n) (by have := p.u_pos; omega)

/-- Carry between the split and unsplit readings. -/
private lemma split_carry (good : p.Good n) {l s e : ℕ} (hl : s + e = l)
    (D : p.Gen s) (hd : ‖D.arch⁻¹‖ ≤ B)
    (x : p.W l) (a : Arch p.E) :
    ∃ j : Carry p n,
      D.split hl (x - p.wd l (cut a)) -
        (D.split hl x - (p.wd s (cut a), p.wd e (cut (a / D.arch)))) =
          (0, p.wd e j) := by
  obtain ⟨c,h,hh⟩ := D.high_add_small hl.le x (-cut a)
  rw [map_neg, ← sub_eq_add_neg] at h
  refine ⟨⟨c + cut (a / D.arch), mem_box.mpr ?_⟩, ?_⟩
  · have he : ‖(embed (cut a) - a) * D.arch⁻¹‖ ≤ B ^ 2 :=
      (norm_mul_le ..).trans (by rw [sq]; exact mul_le_mul (cut_B good a) hd (norm_nonneg _) (p.B_pos n).le)
    rw [show embed (c + cut (a / D.arch)) = (embed c - embed (-cut a) / D.arch) +
        (embed (cut (a / D.arch)) - a / D.arch) - (embed (cut a) - a) * D.arch⁻¹ by
      rw [map_add, map_neg]; simp only [div_eq_mul_inv]; ring]
    apply (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add hh (cut_B good _))) he).trans ?_)
    exact le_trans (by nlinarith only [good.apron, good.B]) (fits good)
  · apply Prod.ext
    · simp [D.split_apply]
    · simp [D.split_apply, h]

variable {Y Z : Type}

private lemma refdelta (good : p.Good n) (S : Source p n Y) (y : Fin p.N × Y)
    (m : 𝕌) (x : p.Xs n) :
    ∃ j : Box p n, S.refShift y m x - S.slide y (S.target y) m x =
      (0,fun i => p.wd _ (j i)) := by
  obtain ⟨z,rfl⟩ := (p.split n).surjective x
  let a (i) := S.wt y i * embed ((P).rep m)
  have he (i) : cut (a i / (p.rowGen n i).arch) =
      Source.boost (S.target y) m i := by
    unfold Source.boost Source.target a
    simp only [div_eq_mul_inv, mul_right_comm]
  choose j hj using fun i =>
    split_carry good (p.tail_add n i) _ (good.rb i) (z i) (a i)
  simp_rw [he] at hj
  refine ⟨j, ?_⟩
  rw [Source.refShift, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply Prod.ext
  · exact funext fun i => (Prod.ext_iff.mp (hj i)).1
  · exact funext fun i => (Prod.ext_iff.mp (hj i)).2

lemma close_reference (good : p.Good n) (S : Source p n Y) (y : Fin p.N × Y) :
    Close p n (S.finish y) (S.reference y) := by
  apply Close.symm
  apply close_pair (S.report y (S.refShift y) 0) (S.report y (S.slide y (S.target y)) 0)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun j : Box p n => (0, (0, fun i => p.wd _ (j i)), 0)) card_box_single
  intro d
  obtain ⟨j,h⟩ := refdelta good S y (S.m y d.1) d.2.1
  exact ⟨j, by simp [Source.report,h]⟩

namespace Shear

def val (x : 𝕌) := embed ((P).rep x)

def scale (k : Box p n) (i : I) := (P).arch * embed (k i)

private lemma carry (good : p.Good n) (w : Arch p.E) (hw : ‖w‖ ≤ B)
    (m x y : 𝕌) (hy : y = x - p.wd _ (cut (w * val m))) :
    ∃ k : Carry p n, ‖val y - val x + val m * w - (P).arch * embed k‖ ≤ B := by
  have dvd : (P).val ∣ (P).rep y - (P).rep x + cut (w * val m) := by
    apply (P).assoc.dvd.trans (p.wd_eq_zero.mp ?_)
    rw [map_add, map_sub, Radix.Gen.wd_rep, Radix.Gen.wd_rep, hy]
    abel
  obtain ⟨k,hk⟩ := dvd
  have h : ‖val y - val x + val m * w - (P).arch * embed k‖ ≤ B := by
    rw [Radix.Gen.arch, ← map_mul, ← hk, map_add, map_sub, ← val, ← val,
      add_sub_add_left_eq_sub, mul_comm, norm_sub_rev]
    exact cut_B good _
  refine ⟨⟨k, mem_box.mpr ?_⟩,h⟩
  let a := val y - val x + val m * w - (P).arch * embed k
  have e : embed k = val y / (P).arch - val x / (P).arch +
      val m / (P).arch * w - a * (P).arch⁻¹ := by
    unfold a
    funext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    field_simp [(P).arch_ne j]
    ring
  rw [e]
  have mul {x y : Arch p.E} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x * y‖ ≤ B * B :=
    (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (p.B_pos n).le)
  calc
    _ ≤ B + B + B * B + B * B := (norm_sub_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add ((norm_sub_le ..).trans
        (add_le_add (rep_B good y) (rep_B good x))) (mul (rep_B good m) hw)))
      (mul h good.mb))
    _ ≤ 10 * B ^ 2 := by nlinarith only [good.B]
    _ ≤ _ := fits good

private lemma error (good : p.Good n) (A w x y z : I → Arch p.E) (m : 𝕌) (v : O)
    (hA : ∀ i, ‖A i‖ ≤ p.sh n) (hv : ‖(A ⬝ᵥ w - embed v) * (P).arch‖ ≤ 1)
    (hx : ∀ i, ‖y i - x i + val m * w i - z i‖ ≤ B) :
    ‖embed (cut (A ⬝ᵥ y) - cut (A ⬝ᵥ x) + (P).rep m * v - cut (A ⬝ᵥ z))‖ ≤ p.radius n := by
  have b := p.B_pos n
  have sh : 1 ≤ p.sh n := one_le_pow₀ (p.one_le_B n)
  have hs := zero_le_one.trans sh
  have h₁ : ‖A ⬝ᵥ (y - x + val m • w - z)‖ ≤ B * (p.sh n * B) := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun i _ =>
      (norm_mul_le ..).trans (mul_le_mul (hA i) (hx i) (norm_nonneg _) hs))).trans
    simpa using mul_le_mul_of_nonneg_right good.u (mul_nonneg hs b.le)
  rw [dotProduct_sub, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h₁
  have h₂ : ‖val m * (A ⬝ᵥ w - embed v)‖ ≤ B := by
    rw [show val m * (A ⬝ᵥ w - embed v) = val m / (P).arch * ((A ⬝ᵥ w - embed v) * (P).arch) by
      funext j; simp only [Pi.mul_apply, Pi.div_apply]; field_simp [(P).arch_ne j]]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (rep_B good m))
  rw [map_sub, map_add, map_sub, map_mul, ← val]
  have sub {x y : Arch p.E} {a b} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x-y‖ ≤ a+b :=
    (norm_sub_le ..).trans (add_le_add hx hy)
  have h := sub (sub h₁ h₂)
    (sub (cut_B good (A ⬝ᵥ z)) (sub (cut_B good (A ⬝ᵥ y)) (cut_B good (A ⬝ᵥ x))))
  rw [mul_sub] at h
  apply le_trans (b := B * (p.sh n * B) + B + (B + (B+B)))
  · exact le_trans (congrArg norm (by abel)).le h
  calc
    _ ≤ p.sh n * (10 * B ^ 2) := by
      nlinarith only [good.B, mul_le_mul_of_nonneg_right sh (sq_nonneg B)]
    _ ≤ p.sh n * B ^ 3 := by rw [pow_succ' _ 2]; gcongr; linarith [good.B]
    _ ≤ _ := by
      rw [Plan.sh, ← pow_add]
      exact pow_le_pow_right₀ (p.one_le_B n) (by have := p.u_pos; omega)

end Shear

variable [Fintype Y] [Fintype Z] {S : Source p n Y}
    {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
    (G : Near S g) (z : Z) (y : Fin p.N × Y)

namespace Shear

def raw (x : I → Arch p.E) (i : I) : O := cut (G.A z i ⬝ᵥ x)

def map (x : p.Xraw n) :=
  G.change z (p.wd _ ∘ raw G z (val ∘ x))

def perm : Equiv.Perm (p.Active n) where
  toFun a := (a.1,a.2.1,a.2.2 - map G z ((p.split n).symm a.2.1))
  invFun a := (a.1,a.2.1,a.2.2 + map G z ((p.split n).symm a.2.1))
  left_inv _ := by simp
  right_inv _ := by simp

def err (e : Box p n × Box p n) :=
  G.change z (fun i => p.wd _ (raw G z (scale e.1) i + e.2 i))

private lemma adjustment (good : p.Good n) (hy : 0 < g.f y (0,z))
    (m : 𝕌) (x xb : p.Xraw n) (hx : xb = x - p.wd _ ∘ S.raw y m) :
    ∃ e, map G z xb - map G z x + m • G.spread.aug y = err G z e := by
  obtain ⟨v,hchange,hv⟩ := G.shear _ _ hy
  choose k hk using fun j => carry good _ (S.wt_le y j) m (x j) (xb j) (by rw [hx]; rfl)
  let r i := raw G z (val ∘ xb) i - raw G z (val ∘ x) i +
    (P).rep m * v i - raw G z (scale k) i
  have hr i : ‖embed (r i)‖ ≤ p.radius n :=
    error good _ _ (val ∘ x) (val ∘ xb) (scale k) m _ (G.bound z i) (hv i) hk
  refine ⟨(k,fun i => ⟨r i, mem_box.mpr (hr i)⟩), ?_⟩
  rw [← hchange, ← map_smul, map, map, ← map_sub, ← map_add, err]
  apply congrArg (G.change z)
  funext i
  simp [r]

def corrected (a : p.Active n) :=
  (perm G z).symm (S.report y (S.refShift y) 0 (perm G z a))

lemma close (good : p.Good n) (hy : 0 < g.f y (0,z)) :
    Close p n ((S.reference y).comap (perm G z)) (G.spare y) := by
  apply close_pair (corrected G z y) (S.report y (S.refShift y) (G.spread.aug y))
    (fun _ _ => (perm G z).symm.apply_eq_iff_eq.symm) (fun _ _ => Iff.rfl)
    (fun e => (0,0,err G z e)) card_box
  intro a
  let m := S.m y a.1
  let xb := S.refShift y m a.2.1
  let x := (p.split n).symm a.2.1
  obtain ⟨e,he⟩ := adjustment G z y good hy m x ((p.split n).symm xb)
    (by simp [xb, x, Source.refShift])
  refine ⟨e, ?_⟩
  change (S.o y a.1,xb,a.2.2 - map G z x - m • 0 + map G z ((p.split n).symm xb)) -
    (_,xb,a.2.2 - m • _) = _
  simp [← he]
  abel

end Shear

lemma close_ideal : Close p n (G.spare y) (G.ideal y) := by
  apply Close.symm
  apply close_pair (G.file y)
    (fun d => (S.report y (S.refShift y) (G.spread.aug y) d,0))
    (G.ideal_rel y) (fun _ _ => by simp [Near.spare, Source.observe_rel])
    (fun i => (0,i))
  · rw [← Nat.card_eq_fintype_card, p.card]
    exact (Nat.pow_le_pow_right (NeZero.pos p.q) (min_le_left ..)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (p.box_pos n) _))
  · simp [Near.file]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport
