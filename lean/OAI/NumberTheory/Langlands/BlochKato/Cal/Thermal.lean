module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reward
public import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Thermal polarizations

Through product coordinates the matrix readings have exact thermal norm
and the expected pairings, even after ports on larger hidden labels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open _root_.Matrix EN Lab

variable {L H X Y : Lab finiteKit} {G : Geo finiteKit}

/-- The product of two tones through identified coordinates. -/
def blend (e : L ≃ X × Y) (t : Tone X) (u : Tone Y) : Tone L :=
  Tone.pull e (Tone.product t u)


lemma blend_full (e : L ≃ X × Y) (a : ℝ) :
    blend e (Tone.full X a) (Tone.full Y a) = Tone.full L a := by
  funext x y
  unfold blend Tone.pull Tone.product Tone.full
  rw [← e.injective.eq_iff, Prod.ext_iff]
  split_ifs <;> simp_all

variable {t t' : Tone X} {u u' : Tone Y}

lemma blend_good (e : L ≃ X × Y) (ht : t.Good) (hu : u.Good) :
    Tone.Good (blend e t u) :=
  (ht.product hu).pull ⟨e, trivial⟩

lemma blend_state (e : L ≃ X × Y) (ht : t.Good) (hu : u.Good) :
    Tone.state G (blend e t u) = push (Gate.symm (⟨e,trivial⟩ : Gate L (X.prod Y))) (Tone.state G t ⊗ₑ Tone.state G u) :=
  (Tone.state_pull G (⟨e,trivial⟩ : Gate L (X.prod Y)) (ht.product hu)).trans (by rw [Tone.state_product G ht hu])

/-- Thermal pairing of two good probes, by polarization. -/
structure Beam (G : Geo finiteKit) (t u : Tone L) (c : ℝ) : Prop where
  left : t.Good
  right : u.Good
  eq : dist (Tone.state G t) (Tone.state G u) ^ 2 =
    dist (Tone.state G t) 0 ^ 2 + dist (Tone.state G u) 0 ^ 2 - 2*c

variable {a b c : ℝ}

lemma Beam.symm (h : Beam G t t' a) : Beam G t' t a :=
  ⟨h.right,h.left, by rw [dist_comm, h.eq, add_comm]⟩

lemma Beam.zero (ht : t.Good) : Beam G t 0 0 :=
  ⟨ht,Tone.good_zero,by simp⟩

lemma Beam.self (h : Beam G t t a) : dist (Tone.state G t) 0 ^ 2 = a := by
  have H := h.eq
  rw [dist_self] at H
  linarith

lemma Beam.total :
    Beam G (Tone.full L a) (Tone.full L b) (a*b * G.rate L) := by
  refine ⟨Tone.good_full .., Tone.good_full .., ?_⟩
  rw [Tone.state_full, Tone.state_full, dist_anchor_sq, dist_anchor_zero_sq,
    dist_anchor_zero_sq, lon_anchor]
  ring

lemma Beam.prod (e : L ≃ X × Y) (h : Beam G t t' a) (g : Beam G u u' b) (hc : c = a+b) :
    Beam G (blend e t u) (blend e t' u') c := by
  refine ⟨blend_good e h.left g.left, blend_good e h.right g.right, ?_⟩
  rw [blend_state e h.left g.left, blend_state e h.right g.right, dist_push, dist_push_zero,
    dist_push_zero, dist_tens_sq, dist_tens_zero_sq, dist_tens_zero_sq, h.eq, g.eq, hc]
  ring

lemma Beam.pad (e : L ≃ X × Y) (h : Beam G u u' b) :
    Beam G (blend e (0 : Tone X) u) (blend e (0 : Tone X) u') b :=
  .prod e (.zero Tone.good_zero) h (zero_add _).symm

variable {R m n v : Type} [CommRing R]
  [Fintype m] [Fintype n] [Fintype v]

lemma rate_reg [Finite R] :
    G.rate (reg m R) = Fintype.card m * G.rate (Lab.ofFinite R) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Tone.rate_parts G (Parts.fpi (fun _ : m => Lab.ofFinite R))

variable (p : Port L m R)

omit [Fintype m] in
lemma Port.hidden :
    ∃ (X : Lab finiteKit) (e : L ≃ X × (m → R)),
      (∀ x, (e x).2 = p.read x) ∧
      ∀ x z, e (p.shift x z) = ((e x).1, (e x).2 + z) := by
  let T := {x : L // p.read x = 0}
  let f (x : L) : T := ⟨p.shift x (-p.read x), by simp [p.read_shift]⟩
  have : Nonempty T := Nonempty.map f inferInstance
  let e : L ≃ T × (m → R) :=
    { toFun := fun x => (f x,p.read x)
      invFun := fun a => p.shift a.1 a.2
      left_inv := fun x => by simp [f, ← p.shift_add, p.shift_zero]
      right_inv := by
        rintro ⟨⟨x,hx⟩,z⟩
        simp [f, p.read_shift, ← p.shift_add, p.shift_zero, hx] }
  refine ⟨Lab.ofFinite T, e, fun _ => rfl, fun x z => Prod.ext (Subtype.ext ?_) (p.read_shift ..)⟩
  change (f _).1 = (f _).1
  simp [f, ← p.shift_add, p.read_shift]

/-! ## Factorization rules -/

lemma heat_blend (e : L ≃ X × Y) (p' : Port Y v R) (ha : 0 ≤ a)
    {A : Matrix n m R} {B : Matrix n v R}
    (h : ∀ x, A *ᵥ p.read x = B *ᵥ p'.read (e x).2) :
    heat p A a = blend e (0 : Tone X) (heat p' B a) := by
  funext x y
  simp only [heat, Tone.single, blend, Tone.pull, Tone.product, Pi.zero_apply, h]
  split_ifs <;> simp_all

omit [Fintype m] [Fintype v] in
lemma cool_blend (e : L ≃ X × Y) (p' : Port Y v R) (ha : 0 ≤ a)
    {A : Matrix m n R} {B : Matrix v n R}
    (h : ∀ x z, e (p.shift x (A *ᵥ z)) = ((e x).1,p'.shift (e x).2 (B *ᵥ z))) :
    cool p A a = blend e (0 : Tone X) (cool p' B a) := by
  funext x y
  unfold cool blend Tone.pull Tone.product
  by_cases hf : (e x).1 = (e y).1
  · have he z : y = p.shift x (A *ᵥ z) ↔ (e y).2 = p'.shift (e x).2 (B *ᵥ z) := by
      rw [← e.injective.eq_iff, h, Prod.ext_iff]
      simp [hf]
    have he' : x = y ↔ (e x).2 = (e y).2 := by
      rw [← e.injective.eq_iff, Prod.ext_iff, and_iff_right hf]
    rw [ite_eq_left hf]
    classical
    exact if_congr (and_congr (not_congr he') (exists_congr he)) rfl rfl
  · have : ¬ ∃ z, y = p.shift x (A *ᵥ z) := by
      rintro ⟨z,rfl⟩
      simp [h] at hf
    simp only [this, and_false, ↓reduceIte, hf, Pi.zero_apply]
    split_ifs <;> simp [ha]


variable [Finite R]

lemma heat_unit [DecidableEq n] (a : ℝ) :
    heat (A := reg n R) Port.std (1 : Matrix n n R) a = Tone.full _ a := by
  funext x y
  unfold heat Tone.single Tone.full
  dsimp only
  split_ifs with h h' <;> try rfl
  · rw [one_mulVec, one_mulVec] at h; exact (h' h).elim
  · subst y; exact (h rfl).elim

set_option backward.isDefEq.respectTransparency.types false in
lemma cool_unit [DecidableEq n] (a : ℝ) :
    cool (A := reg n R) Port.std (1 : Matrix n n R) a = Tone.full _ (-a) := by
  funext x y
  simp only [cool, Port.std, Tone.full, one_mulVec]
  have he : ∃ z, y = x + z := ⟨-x+y, (add_neg_cancel_left _ _).symm⟩
  split_ifs <;> simp_all

lemma heat_as (e : L ≃ X × (n → R)) (ha : 0 ≤ a)
    {A : Matrix n m R} (h : ∀ x, (e x).2 = A *ᵥ p.read x) :
    heat p A a = blend e (0 : Tone X) (Tone.full (reg n R) a) := by
  classical
  rw [← heat_unit]
  exact heat_blend p _ _ ha (by intro x; rw [one_mulVec]; exact (h x).symm)

omit [Fintype m] in
lemma cool_as (e : L ≃ X × (n → R)) (ha : 0 ≤ a)
    {A : Matrix m n R} (h : ∀ x z, e (p.shift x (A *ᵥ z)) = ((e x).1,(e x).2 + z)) :
    cool p A a = blend e (0 : Tone X) (Tone.full (reg n R) (-a)) := by
  classical
  rw [← cool_unit]
  exact cool_blend p _ _ ha (by intro x z; rw [one_mulVec]; exact h _ _)

omit [Fintype n] in
lemma On.hidden {A : Matrix n m R} (h : On A) :
    ∃ (X : Lab finiteKit) (e : L ≃ X × (n → R)), ∀ x, (e x).2 = A *ᵥ p.read x := by
  obtain ⟨X,e,he,-⟩ := p.hidden
  obtain ⟨Z,_,_,f,hf⟩ := h.equiv
  refine ⟨X.prod (Lab.ofFinite Z), e.trans
    ((Equiv.prodCongr (.refl _) (f.trans (.prodComm ..))).trans
      (Equiv.prodAssoc ..).symm), fun x => ?_⟩
  rw [← he]
  exact hf _

lemma Into.hidden {A : Matrix m n R} (h : Into A) :
    ∃ (X : Lab finiteKit) (e : L ≃ X × (n → R)), ∀ x z,
      e (p.shift x (A *ᵥ z)) = ((e x).1,(e x).2 + z) := by
  obtain ⟨X,e,-,he⟩ := p.hidden
  obtain ⟨Z,_,_,f,hf⟩ := h.equiv
  refine ⟨X.prod (Lab.ofFinite Z), e.trans
    ((Equiv.prodCongr (.refl _) f).trans (Equiv.prodAssoc ..).symm), fun x z => ?_⟩
  simp [he,hf]
  rfl


lemma On.beam {A : Matrix n m R} (h : On A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Beam G (heat p A a) (heat p A b) (a*b * G.rate (reg n R)) := by
  obtain ⟨X,e,he⟩ := h.hidden p
  rw [heat_as p e ha he, heat_as p e hb he]
  exact .pad _ .total

lemma On.beam_full {A : Matrix n m R} (h : On A) (ha : 0 ≤ a) :
    Beam G (heat p A a) (Tone.full L b) ((a)*b * G.rate (reg n R)) := by
  obtain ⟨X,e,he⟩ := h.hidden p
  rw [heat_as p e ha he, ← blend_full (Y := reg n R) e]
  exact .prod _ (.symm (.zero (Tone.good_full ..))) .total (zero_add _).symm

lemma Into.beam {A : Matrix m n R} (h : Into A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Beam G (cool p A a) (cool p A b) (a*b * G.rate (reg n R)) := by
  obtain ⟨X,e,he⟩ := h.hidden p
  rw [cool_as p e ha he, cool_as p e hb he, ← neg_mul_neg a b]
  exact .pad _ .total

lemma Into.beam_full {A : Matrix m n R} (h : Into A) (ha : 0 ≤ a) :
    Beam G (cool p A a) (Tone.full L b) ((-a)*b * G.rate (reg n R)) := by
  obtain ⟨X,e,he⟩ := h.hidden p
  rw [cool_as p e ha he, ← blend_full (Y := reg n R) e]
  exact .prod _ (.symm (.zero (Tone.good_full ..))) .total (zero_add _).symm

lemma On.beam_mul {A : Matrix v m R} {B : Matrix n v R}
    (hA : On A) (hB : On B) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Beam G (heat p (B * A) a) (heat p A b) (a*b * G.rate (reg n R)) := by
  obtain ⟨X,e,he⟩ := hA.hidden p
  rw [heat_as p e hb he, heat_blend (Y := reg v R) p e Port.std ha (B := B)]
  · exact .pad _ (hB.beam_full (L := reg v R) Port.std ha)
  · intro x; rw [← mulVec_mulVec, ← he]; rfl

lemma On.beam_unit [DecidableEq m] {A : Matrix n m R}
    (h : On A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Beam G (heat p A a) (heat p (1 : Matrix m m R) b) (a*b * G.rate (reg n R)) := by
  simpa using On.beam_mul (G := G) p on_one h ha hb


lemma Into.beam_mul {A : Matrix m v R} {B : Matrix v n R}
    (hA : Into A) (hB : Into B) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Beam G (cool p (A * B) a) (cool p A b) (a*b * G.rate (reg n R)) := by
  obtain ⟨X,e,he⟩ := hA.hidden p
  rw [cool_as p e hb he, cool_blend (Y := reg v R) p e Port.std ha (B := B), ← neg_mul_neg a b]
  · exact .pad _ (hB.beam_full (L := reg v R) Port.std ha)
  · intro x z; rw [← mulVec_mulVec, he]; rfl

lemma Into.beam_unit [DecidableEq m] {A : Matrix m n R}
    (h : Into A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Beam G (cool p A a) (cool p (1 : Matrix m m R) b) (a*b * G.rate (reg n R)) := by
  simpa using Into.beam_mul (G := G) p into_one h ha hb


set_option backward.isDefEq.respectTransparency.types false in
lemma blend_symm (e : L ≃ X × Y) (ht : t.Good) (hu : u.Good) :
    blend (e.trans (.prodComm ..)) u t = blend e t u := by
  funext x y
  simp only [blend, Tone.pull, Tone.product, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap]
  split_ifs with h h' <;> try rfl
  · simp [h,h',ht.self,hu.self]
  · exact max_comm _ _

lemma Complement.beam {A : Matrix n m R} {B : Matrix m v R}
    (h : Complement A B) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Beam G (heat p A a) (cool p B b) 0 := by
  obtain ⟨H,e,he,hs⟩ := p.hidden
  rw [heat_blend (Y := reg m R) p e Port.std ha (B := A),
    cool_blend (Y := reg m R) p e Port.std hb (B := B)]
  · apply Beam.pad
    obtain ⟨d,hd,hs'⟩ := h.equiv
    rw [heat_as (X := reg v R) _ (d.trans (.prodComm ..)) ha hd,
      cool_as (X := reg n R) _ d hb hs',
      blend_symm (X := reg n R) _ (Tone.good_full ..) Tone.good_zero]
    exact .prod _ (.zero (Tone.good_full ..)) (.symm (.zero (Tone.good_full ..))) (zero_add _).symm
  · intro x z; exact hs _ _
  · intro x; rw [← he]; rfl

end OAI.NumberTheory.Langlands.BlochKato.Cal
