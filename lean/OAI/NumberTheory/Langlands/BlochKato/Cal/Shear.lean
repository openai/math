module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Support

/-!
# Temperature-preserving shears

Hot and cold dummy leverage tests come from writing the dummy extension
itself as a product in suitable sheared coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open _root_.Matrix EN Lab

variable {X L : Lab finiteKit} {t : Tone X}

private lemma four {x y z w : X} {a : ℝ} (ha : 0 ≤ a) (ht : t.Good)
    (h : t x y ≤ a) (g : t z w ≤ a) :
    max (t x z) a = max (t y w) a := by
  have cross (u v U V : X) (b : ℝ) (hb : 0 ≤ b) (hu : t u U ≤ b)
      (hv : t v V ≤ b) :
      t u v ≤ b ↔ t U V ≤ b := by
    obtain ⟨ι,_,Y,p,s,rfl⟩ := ht
    have e (x y) : Tone.ofParts p s x y ≤ b ↔ ∀ i, b < s i → p.get i x = p.get i y := by
      by_cases h : x = y
      · simp [h,hb]
      · rw [Tone.ofParts_le p s h]
        exact forall_congr' fun _ => by rw [← not_imp_not]; simp
    simp only [e] at hu hv ⊢
    exact forall_congr' (fun i => forall_congr' fun hi => by rw [hu i hi,hv i hi])
  apply eq_of_forall_ge_iff
  intro b
  simp only [max_le_iff]
  rw [and_comm,and_comm (b := a ≤ b)]
  exact and_congr_right (fun hb => cross _ _ _ _ _ (ha.trans hb) (h.trans hb) (g.trans hb))

variable {R m n : Type} [CommRing R] [Fintype m] [Fintype n]
  (p : Port X m R)

private def inRow (A : Matrix n m R) :
    X × (n → R) ≃ X × (n → R) where
  toFun x := (x.1,A *ᵥ p.read x.1 + x.2)
  invFun x := (x.1,-(A *ᵥ p.read x.1) + x.2)
  left_inv x := by simp
  right_inv x := by simp

private def inCol (B : Matrix m n R) :
    X × (n → R) ≃ X × (n → R) where
  toFun x := (p.shift x.1 (B *ᵥ (-x.2)),x.2)
  invFun x := (p.shift x.1 (B *ᵥ x.2),x.2)
  left_inv x := by simp [mulVec_neg, ← p.shift_add,p.shift_zero]
  right_inv x := by simp [mulVec_neg, ← p.shift_add,p.shift_zero]

variable [Finite R] (e : L ≃ X × (n → R))
  {G : Geo finiteKit} {a b : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
private lemma row {A : Matrix n m R}
    (hot : ∀ x y, A *ᵥ p.read x ≠ A *ᵥ p.read y → a ≤ t x y) :
    blend e t (Tone.full (reg n R) a) =
      blend (e.trans (inRow p A)) t (Tone.full (reg n R) a) := by
  funext x y
  simp only [blend, Tone.pull, Tone.product, Tone.full, Equiv.trans_apply,
    inRow, Equiv.coe_fn_mk]
  by_cases h : A *ᵥ p.read (e x).1 = A *ᵥ p.read (e y).1
  · split_ifs <;> first | rfl | (rename_i hh; rw [h, add_right_inj] at hh; contradiction)
  · have hne : (e x).1 ≠ (e y).1 := fun z => h (by rw [z])
    rw [ite_eq_right hne,ite_eq_right hne]
    split_ifs <;> simp [hot _ _ h]

set_option backward.isDefEq.respectTransparency.types false in
omit [Fintype m] in
private lemma col {B : Matrix m n R}
    (ht : t.Good) (hs : ∀ x y u, t (p.shift x u) (p.shift y u) = t x y)
    (cold : ∀ x v, t x (p.shift x (B *ᵥ v)) ≤ a) :
    blend e t (Tone.full (reg n R) a) =
      blend (e.trans (inCol p B)) t (Tone.full (reg n R) a) := by
  have ha : 0 ≤ a := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    simpa [p.shift_zero,ht.self] using cold x 0
  classical
  have formula (e' : L ≃ X × (n → R)) (x y) :
      blend e' t (Tone.full (reg n R) a) x y =
        if (e' x).2 = (e' y).2 then t (e' x).1 (e' y).1 else max (t (e' x).1 (e' y).1) a := by
    simp only [blend, Tone.pull, Tone.product, Tone.full]
    split_ifs with h <;> first | rfl | simp [h,ht.self,ha]
  funext x y
  simp only [formula,Equiv.trans_apply,inCol,Equiv.coe_fn_mk]
  split
  · rename_i h; rw [h,hs]
  · exact four ha ht (cold _ _) (cold _ _)

variable [DecidableEq n]

lemma shear_heat {A : Matrix n m R} (hb : 0 ≤ b) (ht : t.Good)
    (hot : ∀ x y, A *ᵥ p.read x ≠ A *ᵥ p.read y → a ≤ t x y) :
    Beam G (heat ((p.prod Port.std).pull e) (fromCols A 1) b)
      (blend e t (Tone.full (reg n R) a)) (b*a * G.rate (reg n R)) := by
  rw [row p e hot, heat_as (X := X) _ (e.trans _) hb]
  · exact .prod _ (.symm (.zero ht)) .total (zero_add _).symm
  · intro x
    rw [fromCols_mulVec,one_mulVec]
    rfl

omit [Fintype m] in
lemma shear_cool {B : Matrix m n R} (hb : 0 ≤ b) (ht : t.Good)
    (hs : ∀ x y u, t (p.shift x u) (p.shift y u) = t x y)
    (cold : ∀ x v, t x (p.shift x (B *ᵥ v)) ≤ a) :
    Beam G (cool ((p.prod Port.std).pull e) (fromRows B 1) b)
      (blend e t (Tone.full (reg n R) a)) (-b*a * G.rate (reg n R)) := by
  rw [col p e ht hs cold, cool_as (X := X) _ (e.trans _) hb]
  · exact .prod _ (.symm (.zero ht)) .total (zero_add _).symm
  · intro x z
    rw [fromRows_mulVec,one_mulVec]
    simp only [Port.pull, Equiv.trans_apply, Equiv.apply_symm_apply]
    change (p.shift (p.shift (e x).1 (B *ᵥ z)) (B *ᵥ -((e x).2+z)),
      (e x).2+z) = _
    rw [← p.shift_add, ← mulVec_add, neg_add_rev, add_neg_cancel_left]
    rfl

private lemma auxite {p q : Prop} {d : Decidable p} {d' : Decidable q} {a b c e : ℝ}
    (h : p ↔ q) (h₁ : a = c) (h₂ : b = e) :
    @ite ℝ p d a b = @ite ℝ q d' c e := by
  split_ifs <;> simp_all

omit [Fintype m] [DecidableEq n] in
lemma Tempered.extend {d : ℝ} (ht : Tempered p d t) (ha : a ∈ Set.Icc 0 d) :
    Tempered ((p.prod Port.std).pull e) d (blend e t (Tone.full (reg n R) a)) where
  bounds x y := by
    simp only [blend, Tone.pull, Tone.product, Tone.full]
    split_ifs
    · exact ⟨le_rfl, ha.1.trans ha.2⟩
    · exact ha
    · exact ht.bounds ..
    · rcases max_choice (t (e x).1 (e y).1) a with h|h <;> rw [h]
      · exact ht.bounds ..
      · exact ha
  shift x y v := by
    have inj (u) : Function.Injective (fun z => p.shift z u) :=
      Function.LeftInverse.injective (g := fun z => p.shift z (-u))
        (fun z => by simp [← p.shift_add, p.shift_zero])
    have eq (x) : e (((p.prod Port.std).pull e).shift x v) =
        (p.shift (e x).1 (v ∘ Sum.inl), (e x).2 + v ∘ Sum.inr) :=
      e.apply_symm_apply _
    unfold blend Tone.pull
    rw [eq,eq]
    simp only [Tone.product,Tone.full,ht.shift]
    refine auxite ((inj _).eq_iff) (auxite (add_left_inj _) rfl rfl) ?_
    exact auxite (add_left_inj _) rfl (congrArg (max _) (auxite (add_left_inj _) rfl rfl))

end OAI.NumberTheory.Langlands.BlochKato.Cal

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Filter Probability.Langlands.Cov EN

variable {I κ m n : Type} {q : Filter I} {G : I → Geo finiteKit} {r : ℝ}
  {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {L L' : I → Lab finiteKit} {t : Probes L}
  [Fintype m] [Fintype n]

lemma Moderate.extend (ht : Moderate q G t) (hr : WordRate q G r W)
    (e : ∀ i, L' i ≃ L i × (n → W i)) (a : ℝ) :
    Moderate q G (extendProbe e t a) :=
  ht.prod (Y := Words W n) e (hr.moderate_full a)

variable [DecidableEq m] [DecidableEq n]
  {E : κ → Type} {C : Circuit q W E}
  {S : Stack E m} {j : Reward L m} {p : Ports L m W}
  {T : Stack E n} {e : ∀ i, L' i ≃ L i × (n → W i)}
  {j' : Reward L' (m ⊕ n)}

lemma Dock.dummy (h : Dock G r C S j p T e j') (hr : WordRate q G r W)
    (ht : Moderate q G t) (a : ℝ) :
    Dummy (-j t) a (-j' (extendProbe e t a)) where
  lip := by
    obtain ⟨c,hc⟩ := h.law.exists_lip hr.pos (ht.extend hr e a)
    exact ⟨c,fun x y => by rw [Pi.neg_apply,Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hc x y⟩
  split x y := by rw [Pi.neg_apply,Pi.neg_apply,h.split ht]; ring

lemma Dock.lip (h : Dock G r C S j p T e j') (hr : WordRate q G r W)
    (ht : Moderate q G t) {d : ℝ} (hd : 0 ≤ d) :
    Lip (d * √(Fintype.card n)) (-j' (extendProbe e t 0) - -j' (extendProbe e t d)) := by
  rw [neg_sub_neg]
  apply h.law.lip (ht.extend hr ..) (ht.extend hr ..)
  filter_upwards [ht.good, hr.reg (n := n)] with i hi he
  apply le_of_sq_le_sq _ (by positivity)
  change dist (Tone.state _ (blend _ _ (Tone.full (reg n (W i)) _)))
    (Tone.state _ (blend _ _ (Tone.full (reg n (W i)) _))) ^ 2 ≤ _
  rw [blend_state _ hi (Tone.good_full ..), blend_state _ hi (Tone.good_full ..),
    dist_push, dist_tens_sq, dist_self, Tone.full_zero, Tone.state_zero,
    Tone.state_full, dist_anchor_zero_sq, he, mul_pow, Real.sq_sqrt hr.pos.le,
    mul_pow, Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.BlochKato.Cal
