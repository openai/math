module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.SeedBalcony
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

abbrev ChoirLine (T : Tape A) (X : A.C) := (w : ℝ) → Cut (T.obj w ⊗ X)

/-- Radix at a prime, with coefficients. -/
abbrev noiseRadix (T : Tape A) (X : A.C) (p : Nat.Primes) (a b : ℝ) := T.radix p a b ▷ X

variable {T : Tape A} {a b c : ℝ} {W : T.ChoirLine X}

def Slides (W : T.ChoirLine X) (p : Nat.Primes) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → pullCut (T.noiseRadix X p a b) (W b) = W a

variable {p q : Nat.Primes}

lemma Slides.push (h : Slides W p) (e : a ≤ b) :
    pushCut (T.noiseRadix X p a b) (W a) ≤ W b :=
  pushCut_le_iff.mpr (h e).ge

section
variable (T X) [T.Base] [Neutral X]

lemma size_push_noise (p) (e : a ≤ b) (V) :
    size (pushCut (T.noiseRadix X p a b) V) = size V := by
  have := T.mono_radix p e
  unfold noiseRadix
  exact size_pushCut_mono _ _

omit [Neutral X] in
lemma noise_comp (p) (h : a ≤ b) (k : b ≤ c) :
    T.noiseRadix X p a b ≫ T.noiseRadix X p b c = T.noiseRadix X p a c := by
  unfold noiseRadix
  rw [← comp_whiskerRight, T.radix_comp p h k]

omit [Neutral X] in
lemma noise_comm (p q) {d : ℝ} (h : a ≤ b) (k : b ≤ c) (e : b-a = c-d) :
    T.noiseRadix X p a b ≫ T.noiseRadix X q b c =
      T.noiseRadix X q a d ≫ T.noiseRadix X p d c := by
  unfold noiseRadix
  simpa only [← comp_whiskerRight] using
    congrArg (fun f => f ▷ X) (T.radix_comm p q h k e)

omit [Neutral X] in
private lemma split (pq : p ≠ q) (ha : a ≤ c) (hb : b ≤ c) (hc : c = a+b) :
    pushCut (T.noiseRadix X p a c) ⊤ ⊔ pushCut (T.noiseRadix X q b c) ⊤ = ⊤ := by
  rw [← tensorCut_top_top (T.obj a), ← tensorCut_top_top (T.obj b),
    pushCut_whiskerRight, pushCut_whiskerRight, ← sup_tensorCut,
    T.push_radix_top _ ha, T.push_radix_top _ hb]
  have m := Pole.radix_drop p ha
  have n := Pole.radix_drop q hb
  rw [T.sup_cut_disjoint m.nonneg n.nonneg
    (Pole.disjoint_smul_atBase (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (fun e => pq (Place.finite.inj e))) (by rw [m.width_eq,n.width_eq]; linarith)]
  exact tensorCut_top_top ..

/-- Pulling the p-image back by q. Use the q-complement at width b-a. -/
private lemma square (pq : p ≠ q) {d} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (e : b-a = c-d) :
    pullCut (T.noiseRadix X q b c) (pushCut (T.noiseRadix X p d c) ⊤) =
      pushCut (T.noiseRadix X p a b) ⊤ := by
  have hdc : d ≤ c := by linarith
  have s : pushCut (T.noiseRadix X q b c) ⊤ ⊔ pushCut (T.noiseRadix X p d c) ⊤ = ⊤ := by
    apply top_unique
    rw [← T.split X (a := b-a) pq.symm (by linarith) hdc (by linarith),
      ← T.noise_comp X q (by linarith : b-a ≤ b) hbc, pushCut_comp]
    exact sup_le_sup (pushCut_mono _ le_top) le_rfl
  symm
  apply eq_of_le_of_size_eq
  · rw [← pushCut_le_iff, ← pushCut_comp, T.noise_comm X _ _ hab hbc e, pushCut_comp]
    exact pushCut_mono _ le_top
  · have k := size_cut_exchange (T.noiseRadix X q b c) ⊤ (pushCut (T.noiseRadix X p d c) ⊤)
    rw [s, top_inf_eq, T.size_push_noise X p hdc] at k
    rw [T.size_push_noise X p hab]
    simp only [size_cut_top, mass_tensor, mass_obj, posPart_of_nonneg ha,
      posPart_of_nonneg (ha.trans hab), posPart_of_nonneg ((ha.trans hab).trans hbc),
      posPart_of_nonneg (show 0 ≤ d by linarith)] at k ⊢
    linear_combination -k - mass X * e

end

variable [Shifts A] [H.Good A] [T.Good]
variable {U V : Cut (T.obj a ⊗ X)} {B : Cut X}

omit [Shifts A] [H.Good A] [T.Good] in
private lemma Balcony.sup (h : T.Balcony F U B) (k : T.Balcony F V B) :
    T.Balcony F (U ⊔ V) B := by
  intro J ε hε
  filter_upwards [h J _ (half_pos hε), k J _ (half_pos hε)] with n hn kn
  rw [pushCut_sup, ← sup_idem (cylR ..)]
  apply (dirDist_sup_le ..).trans
  exact (add_le_add hn kn).trans_eq (by ring)

private lemma Balcony.push (h : T.Balcony F U B) (p : Nat.Primes) (ab : a ≤ b) :
    T.Balcony F (pushCut (T.noiseRadix X p a b) U) B := by
  intro J ε hε
  filter_upwards [h J ε hε] with n hn
  rw [← pushCut_comp, noiseRadix, ← comp_whiskerRight,
    ← (J.echo T n).eval_slotRadix p ab, comp_whiskerRight, pushCut_comp, dirDist_pushCut]
  apply le_trans _ hn
  apply dirDist_mono le_rfl
  rw [← pushCut_le_iff, cylR, pushCut_whiskerRight]
  exact tensorCut_mono le_top le_rfl

variable [Neutral X]

private lemma Balcony.seat (h : T.Balcony F U B) (c : Clear U) (ha : 0 ≤ a) :
    size U ≤ a * size B := by
  let J : Concert F := Classical.ofNonempty
  refine J.audience c ha fun ε hε ↦ ?_
  filter_upwards [h J ε hε] with n hn
  apply (size_le_dirDist_add_size _ (cylR _ B)).trans
  apply (add_le_add hn le_rfl).trans_eq
  rw [cylR, size_tensorCut, size_cut_top, J.mass_slot]; ring

private lemma Balcony.spread (hp : Slides W p) (hq : Slides W q) (pq : p ≠ q)
    (ha : 0 ≤ a) (ab : a ≤ b) (h : T.Balcony F (W b) B) (k : Clear (W b))
    (n : ℕ) (c : ℝ) (hc : c = b+n*(b-a)) :
    ∃ E : Cut (T.obj c ⊗ X), Clear E ∧ T.Balcony F E B ∧
      pushCut (T.noiseRadix X q b c) (W b) ≤ E ∧
      size E = size (W b) + n * (size (W b)-size (W a)) := by
  induction n generalizing c with
  | zero =>
    have : c = b := by simpa using hc
    clear hc; subst c
    exact ⟨_, k, h, by simp [noiseRadix], by simp⟩
  | succ n ih =>
    let d := b+n*(b-a)
    obtain ⟨E, ke, ge, le, se⟩ := ih d rfl
    have bd : b ≤ d := le_add_of_nonneg_right (by positivity)
    have s : b-a = c-d := by rw [hc]; unfold d; push_cast; ring
    have dc : d ≤ c := by linarith
    have bc := bd.trans dc
    let R := pushCut (T.noiseRadix X p d c) E
    let f := T.noiseRadix X q b c
    refine ⟨pushCut f (W b) ⊔ R, (k.push f).sup (ke.push _),
      (h.push q bc).sup (ge.push p dc), le_sup_left, ?_⟩
    have overlap : W b ⊓ pullCut f R = pushCut (T.noiseRadix X p a b) (W a) := by
      apply le_antisymm
      · rw [← hp ab, pushCut_pullCut, ← T.square X pq ha ab bc s, inf_comm _ (W b)]
        exact inf_le_inf le_rfl (pullCut_mono _ (pushCut_mono _ le_top))
      · refine le_inf (hp.push ab) (pushCut_le_iff.mp ?_)
        unfold f R
        rw [← pushCut_comp, T.noise_comm X p q ab bc s, pushCut_comp,
          ← T.noise_comp X q ab bd, pushCut_comp]
        exact pushCut_mono _ ((pushCut_mono _ (hq.push ab)).trans le)
    have ex := size_cut_exchange f (W b) R
    have er : size R = _ := (T.size_push_noise X p dc E).trans se
    rw [overlap, T.size_push_noise X p ab, er] at ex
    rw [Nat.cast_succ]
    linarith only [ex]

lemma Balcony.increment (hp : Slides W p) (hq : Slides W q) (pq : p ≠ q)
    (ha : 0 ≤ a) (ab : a ≤ b) (h : T.Balcony F (W b) B) (k : Clear (W b)) :
    size (W b) - size (W a) ≤ (b-a) * size B := by
  by_contra! ne
  obtain ⟨n,hn⟩ := exists_nat_gt ((b*size B-size (W b)) /
    (size (W b)-size (W a) - (b-a)*size B))
  obtain ⟨E,c,g,_,e⟩ := h.spread hp hq pq ha ab k n _ rfl
  have hb := ha.trans ab
  have u := g.seat c (by positivity)
  rw [div_lt_iff₀ (sub_pos.mpr ne)] at hn
  linarith only [u,e,hn]

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
