module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Pan

/-!
# Coarse time masks on one window

For a cutoff `t` in a period, want the projector to `time ≤ t`. Set up
the p-step ruler spanning the period (in log scale). Use label one
on the low frequencies (later times). The nilpotence sieve gives an
exact lift modulo two exceptional strips, at any finite precision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open _root_.CategoryTheory CategoryTheory Category Preadditive P2 P3 P3.Odd Phase Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} {p : Nat.Primes}

abbrev Stamp (p : Nat.Primes) : Type := Set.Icc (0 : ℝ) (period p)

def smudged (t : Stamp p) (δ : ℝ) : Skin p :=
  pool p 0 δ ⊔ pool p t δ

lemma mem_smudged {θ : Phase p} {t : Stamp p} {δ} :
    θ ∈ (smudged t δ).1 ↔ θ.time ≤ δ ∨ |θ.time - t| ≤ δ := by
  change (|θ.time-0| ≤ δ ∨ _) ↔ _
  rw [sub_zero,abs_of_nonneg θ.time_mem.1]
  rfl

lemma smudged_mono (t : Stamp p) : Monotone (smudged t) :=
  fun _ _ h _ g => mem_smudged.mpr ((mem_smudged.mp g).imp (·.trans h) (·.trans h))

structure Fuzz (p : Nat.Primes) where
  δ : ℝ
  pos : 0 < δ
  one : δ ≤ 1
  le : δ ≤ period p

namespace Fuzz

variable (h : Fuzz p) (t : Stamp p) (k : ℕ)

def q (p : Nat.Primes) (k : ℕ) (u : ℝ) := Ping.freq p k * Real.exp (-u)

lemma strictAnti_q : StrictAnti (q p k) :=
  fun _ _ g => mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg g)) (Ping.pos ..)


lemma pos_q (u : ℝ) : 0 < q p k u :=
  mul_pos (Ping.pos ..) (Real.exp_pos _)

def ruler : Ruler where
  m := p.val-1
  s := q p k (period p)
  e := h.δ * q p k (period p) / 2
  m_pos := Nat.sub_pos_of_lt p.prop.one_lt
  e_pos := half_pos (mul_pos h.pos (pos_q ..))
  e_le := by
    gcongr
    exact mul_le_of_le_one_left (pos_q ..).le h.one

lemma top : (h.ruler k).top = q p k 0 := by
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  simp [Ruler.top,ruler,q,Nat.cast_sub p.prop.one_lt.le,Real.exp_neg,
    period,Real.exp_log hp]
  field_simp

lemma gap {u v : ℝ} (le : v ≤ period p) (g : u + h.δ ≤ v) :
    q p k v + 2*(h.ruler k).e ≤ q p k u := by
  calc
    _ = q p k v + h.δ * q p k (period p) := by unfold ruler; dsimp; ring
    _ ≤ q p k v + (v-u) * q p k v := add_le_add le_rfl (mul_le_mul
      (by linarith) ((strictAnti_q k).antitone le) (pos_q ..).le (by linarith [h.pos]))
    _ = ((v-u)+1) * q p k v := by ring
    _ ≤ Real.exp (v-u) * q p k v := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp _) (pos_q ..).le
    _ = _ := by rw [q,q,mul_left_comm, ← Real.exp_add]; ring_nf


def spot := max h.δ (t:ℝ)

lemma spot_le : h.spot t ≤ period p :=
  max_le h.le t.prop.2

lemma margin :
    q p k (h.spot t) + (h.ruler k).e ≤ (h.ruler k).top - (h.ruler k).e := by
  rw [h.top k]
  linarith [h.gap k (h.spot_le t) (show 0+h.δ ≤ h.spot t by
    rw [zero_add]; exact le_max_left ..)]

def pan : Pan p where
  r := h.ruler k
  m := rfl
  I := ⟨((h.ruler k).s,q p k (h.spot t)),(strictAnti_q k).antitone (h.spot_le t)⟩
  le := ⟨le_rfl,(le_add_of_nonneg_right (h.ruler k).e_pos.le).trans (h.margin t k)⟩

def high : NonemptyInterval ℝ :=
  ⟨(q p k (h.spot t)+(h.ruler k).e,(h.ruler k).top-(h.ruler k).e),h.margin t k⟩

lemma high_le : h.high t k ≤ (h.ruler k).band :=
  ⟨(h.pan t k).I.fst_le_snd.trans
    (le_add_of_nonneg_right (h.ruler k).e_pos.le),le_rfl⟩

lemma away : (h.ruler k).Away (h.pan t k).I (h.high t k) := .inl le_rfl


lemma on_low {K : Skin p} (lo : K ≤ (cap p t)ᶜ) (good : K ≤ (smudged t h.δ)ᶜ) :
    On K k (h.pan t k).I := by
  apply (h.pan t k).on (h.pan t k).le
  intro θ m
  rw [Ping.exp_val]
  refine ⟨(strictAnti_q k).antitone θ.time_mem.2.le,
    strictAnti_q k (max_lt ?_ (not_le.mp (lo m)))⟩
  exact not_le.mp (fun g => (good m) (mem_smudged.mpr (.inl g)))

lemma on_high {K : Skin p} (hi : K ≤ cap p t) (good : K ≤ (smudged t h.δ)ᶜ) :
    On K k (h.high t k) := by
  apply (h.pan t k).on (h.high_le t k)
  intro θ m
  have d := mem_smudged.not.mp (good m)
  have ti := mem_cap.mp (hi m)
  rw [abs_of_nonpos (sub_nonpos.mpr ti)] at d
  push Not at d
  rw [Ping.exp_val]
  have := (h.ruler k).e_pos
  constructor
  · change q p k (h.spot t) + (h.ruler k).e ≤ q p k θ.time
    have le : θ.time + h.δ ≤ h.spot t := le_max_of_le_right (by linarith)
    linarith [h.gap k (h.spot_le t) le]
  · change q p k θ.time < (h.ruler k).top - (h.ruler k).e
    rw [h.top k]
    linarith [h.gap k θ.time_mem.2.le (show 0+h.δ ≤ θ.time by linarith)]

end Fuzz


lemma Echo.zero (K : Skin p) (k) : Echo K k 0 0 := by
  intro θ _
  rw [MeasureTheory.SimpleFunc.coe_zero,Pi.zero_apply,map_zero,map_zero]
  simp

lemma Echo.one (K : Skin p) (k) : Echo K k 1 1 := by
  intro θ _
  rw [MeasureTheory.SimpleFunc.coe_one,Pi.one_apply,map_one,map_one]
  simp

namespace Loom

open Limits

variable [R.World] (w : Loom R p) (n : ℕ) (s : ℝ)

/-- Test agreement after projection using complementary masks. -/
lemma ticket_in {X : R.sat.RAb} {f g : w.see n s ⟶ X} {K : Skin p} (J : Skin p)
    (yes : w.ticket n s (K ⊓ J) ≫ f = w.ticket n s (K ⊓ J) ≫ g)
    (no : w.ticket n s (K ⊓ Jᶜ) ≫ f = w.ticket n s (K ⊓ Jᶜ) ≫ g) :
    w.ticket n s K ≫ f = w.ticket n s K ≫ g := by
  rw [ticket_inf,ticket_compl,comp_sub,comp_id,sub_comp,sub_comp,
    ←ticket_inf,yes,sub_left_inj] at no
  exact no


variable (t : Stamp p) (h : Fuzz p)

abbrev lowPan := h.pan t (Ping.pick w 0)

def pulse :=
  w.run s s ((w.lowPan t h).hang w 1 (w.lowPan t h).can_one)

lemma pulse_comm (K) :
    w.ticket n s K ≫ (R.eye p n).map (w.pulse s t h) =
    (R.eye p n).map (w.pulse s t h) ≫ w.ticket n s K :=
  w.helm_commute n ((w.lowPan t h).rent_free _) _ _


lemma pulse_low {K : Skin p} (lo : K ≤ (cap p t)ᶜ) (good : K ≤ (smudged t h.δ)ᶜ) :
    (R.eye p 1).map (w.pulse s t h) ≫ w.ticket 1 s K = w.ticket 1 s K := by
  let d := w.lowPan t h
  refine (w.tick_detect (d.rent_free s) d.rent_nonneg le_rfl (d.plays w 1 d.can_one)
    (Ping.large ..) (h.on_low t _ lo good) (Echo.one _ _)).trans ?_
  rw [pipe_self,CategoryTheory.Functor.map_id,id_comp,map_one]
  exact id_comp _

lemma pulse_high {K : Skin p} (hi : K ≤ cap p t) (good : K ≤ (smudged t h.δ)ᶜ) :
    (R.eye p 1).map (w.pulse s t h) ≫ w.ticket 1 s K = 0 := by
  let d := w.lowPan t h
  refine (w.tick_detect (d.rent_free s) d.rent_nonneg le_rfl
    (d.away w 1 d.can_one (h.high_le ..) (h.away ..))
    (Ping.large ..) (h.on_high t _ hi good) (Echo.zero _ _)).trans ?_
  rw [pipe_self,CategoryTheory.Functor.map_id,id_comp,map_zero]
  exact zero_comp


/-- Coarse cap. Use zero and identity at the ends. -/
def blur : w.win s ⟶ w.win s :=
  if t.val = 0 then 0 else if t.val = period p then 𝟙 _
  else 𝟙 _ - sieve n (w.pulse s t h)


lemma clip {K J : Skin p} (le : K ≤ Jᶜ) :
    w.ticket n s K ≫ w.ticket n s J = 0 :=
  w.ticket_disjoint n s (disjoint_compl_left.mono_left le)

lemma blur_good (hn : 1 ≤ n) {K : Skin p} (good : K ≤ (smudged t h.δ)ᶜ) :
    w.ticket n s K ≫ (R.eye p n).map (w.blur n s t h) =
    w.ticket n s K ≫ w.ticket n s (cap p t) := by
  unfold blur
  split
  · rename_i ht
    rw [Functor.map_zero,comp_zero,w.clip]
    intro θ m ti
    exact (good m) (mem_smudged.mpr (.inl ((mem_cap.mp ti).trans (ht.le.trans h.pos.le))))
  split
  · rename_i ht
    rw [CategoryTheory.Functor.map_id,comp_id,w.ticket_more]
    exact fun θ _ => θ.time_mem.2.le.trans ht.ge
  rw [Functor.map_sub,CategoryTheory.Functor.map_id]
  apply w.ticket_in n s (cap p t)
  · rw [comp_sub,comp_id,w.sieve_comm _ _ (w.pulse_comm ..),
      w.sieve_zero hn _ _ (w.pulse_comm ..)
        (w.pulse_high s t h inf_le_right (inf_le_left.trans good)),
      sub_zero,w.ticket_more n s inf_le_right]
  · rw [comp_sub,comp_id,w.sieve_comm _ _ (w.pulse_comm ..),
      w.sieve_one hn _ _ (w.pulse_comm ..)
        (w.pulse_low s t h inf_le_right (inf_le_left.trans good)),
      sub_self,w.clip n s inf_le_right]


end Loom

variable {I : Type} {B : Budget I} {S : I → Set ℝ}

lemma Tight.ite {X Y : I → Raw R.A} {f g : ∀ i, X i ⟶ Y i}
    (q : I → Prop) [DecidablePred q] (hf : Tight R B S f) (hg : Tight R B S g) :
    Tight R B S (fun i => if q i then f i else g i) :=
  Plot.Tidy.cases q ((hf.pull Subtype.val).congr (fun i => (ite_eq_left i.prop).symm))
    ((hg.pull Subtype.val).congr (fun i => (ite_eq_right i.prop).symm))

namespace Loom.Nice

variable {W : I → Loom R p} (hw : Nice B S W) (s : I → ℝ) (t : I → Stamp p)
  {H : I → Fuzz p} (cheap : ScaledModerate B.v B.T (fun i => (H i).δ⁻¹))

include hw cheap

lemma low : Pan.OK B (fun i => (W i).lowPan (t i) (H i)) := by
  refine ⟨(Ping.cheap hw.ok (.const _ _ 0)).mul (.const ..),
    (cheap.mul (.const _ _ 2)).congr (fun i => ?_)⟩
  change _ = Fuzz.q p _ _ / ((H i).δ * Fuzz.q p _ _ / 2)
  rw [div_div_eq_mul_div, mul_comm (H i).δ,
    mul_div_mul_left _ _ (Fuzz.pos_q ..).ne', div_eq_mul_inv,mul_comm]

variable [R.World]

lemma pulse : Tight R B S (fun i => (W i).pulse (s i) (t i) (H i)) :=
  let ok := hw.low t cheap
  hw.run (ok.hang _ (fun _ => Pan.rent_nonneg _) ok.rent _
    (fun _ => Pan.can_one _)) (fun _ => Pan.rent_free _ _)


lemma blur {n : I → ℕ} (hn : Poly B.v (fun i => n i)) :
    Tight R B S (fun i => (W i).blur (n i) (s i) (t i) (H i)) :=
  let c := hw.clean s
  Tight.ite _ (.zero c.src c.src)
    (Tight.ite _ c (c.sub (Tight.sieve c hn (hw.pulse s t cheap))))

end Loom.Nice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
