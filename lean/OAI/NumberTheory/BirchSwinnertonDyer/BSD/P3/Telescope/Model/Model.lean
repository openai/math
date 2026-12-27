module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sheets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kar


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model

open CategoryTheory Vol Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat Real

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C]
variable {I J : Type}

def widen (l : Label) (t : ℝ) : Label :=
  { l with K := l.K * exp t, pos := mul_pos l.pos (exp_pos t) }

lemma le_widen (l : Label) {t} (ht : 0 ≤ t) : l ≤ widen l t :=
  ⟨le_rfl,le_rfl,le_mul_of_one_le_right l.pos.le (one_le_exp_iff.mpr ht)⟩

lemma widen_mono {l m : Label} {t u} (h : l ≤ m) (k : t ≤ u) :
    widen l t ≤ widen m u :=
  ⟨h.1,h.2.1,mul_le_mul h.2.2 (exp_le_exp.mpr k) (exp_pos t).le m.pos.le⟩

lemma widen_add (l : Label) (t u : ℝ) :
    widen l (t + u) = widen (widen l t) u :=
  Label.ext rfl rfl (by simp [widen,exp_add,mul_assoc])

lemma widen_mul (l m : Label) (t : ℝ) :
    widen (l * m) t = widen l t * widen m t :=
  Label.ext rfl rfl (by
    simp [widen,max_mul_of_nonneg _ _ (exp_pos t).le,mul_assoc])

/-- Rate-dilated label. -/
abbrev bill (A : ℝ) (d : I → ℝ) (l : Label) (i : I) : Label :=
  widen l (A * |d i|)

lemma regular (A : ℝ) (d : I → ℝ) (l : Label) : Regular d (bill A d l) where
  a := Poly.const ..
  b := Poly.const ..
  logK := by
    simp only [bill, widen, log_mul l.pos.ne' (exp_pos _).ne', log_exp]
    exact (Poly.const d _).add ((Poly.const d A).mul (Poly.refl d).abs)

variable {A : ℝ}

section

variable {X Y Z : I → Twin C} {f g : ∀ i, X i ⟶ Y i} {d w : I → ℝ}

abbrev Trace (d : I → ℝ) (l : I → Label) (p : Sheet) (w : I → ℝ) (f : ∀ i, X i ⟶ Y i) :=
  TWt d l p w (fun i => (f i).mat)

/-- At some label with only the prescribed rate dilation. -/
def Paid (A : ℝ) (d w : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ l p, Trace d (bill A d l) p w f

abbrev Size (d : I → ℝ) (X : I → Twin C) :=
  Format d (fun i => (X i).toShape)

namespace Paid

lemma source (h : Paid A d w f) : Size d X := h.choose_spec.choose_spec.source

lemma target (h : Paid A d w f) : Size d Y := h.choose_spec.choose_spec.target

lemma const (hA : 0 ≤ A) (d : I → ℝ) {X Y : Twin C} (f : X ⟶ Y) :
    Paid A d 0 (fun _ => f) := by
  obtain ⟨l,p,h⟩ := f.bound
  exact ⟨l,p,(h.const d).weaken (regular ..) fun _ => le_widen _ (by positivity)⟩

lemma zero (hX : Size d X) (hY : Size d Y) :
    Paid A d w (fun _ => 0 : ∀ i, X i ⟶ Y i) :=
  ⟨.basic,0,DWt.zero hX hY (regular ..)⟩

lemma congr (h : Paid A d w f) (he : ∀ i, f i = g i) : Paid A d w g := funext he ▸ h

lemma neg (h : Paid A d w f) : Paid A d w (fun i => -f i) :=
  ⟨_,_,h.choose_spec.choose_spec.neg⟩

lemma add (h : Paid A d w f) (k : Paid A d w g) : Paid A d w (fun i => f i + g i) := by
  obtain ⟨l,p,h⟩ := h
  obtain ⟨m,q,k⟩ := k
  exact ⟨l ⊔ m,p ⊔ q,(h.add_sup k).weaken (regular ..) fun i =>
    sup_le (widen_mono le_sup_left le_rfl) (widen_mono le_sup_right le_rfl)⟩

lemma sub (h : Paid A d w f) (k : Paid A d w g) : Paid A d w (fun i => f i - g i) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma comp (h : Paid A d w f) {w'} {g : ∀ i, Y i ⟶ Z i} (k : Paid A d w' g) :
    Paid A d (w + w') (fun i => f i ≫ g i) := by
  obtain ⟨l,p,h⟩ := h
  obtain ⟨m,q,k⟩ := k
  exact ⟨l * m,p + q,(h.comp k).weaken (regular ..) fun i => (widen_mul ..).ge⟩

lemma comp_right (h : Paid A d w f) {g : ∀ i, Y i ⟶ Z i} (k : Paid A d 0 g) :
    Paid A d w (fun i => f i ≫ g i) :=
  add_zero w ▸ h.comp k

lemma comp_left (h : Paid A d 0 f) {g : ∀ i, Y i ⟶ Z i} (k : Paid A d w g) :
    Paid A d w (fun i => f i ≫ g i) :=
  zero_add w ▸ h.comp k

lemma of_le (h : Paid A d w f) {w'} (le : w ≤ w') : Paid A d w' f :=
  ⟨_,_,h.choose_spec.choose_spec.of_le le⟩

lemma pull (h : Paid A d w f) (r : J → I) :
    Paid A (d ∘ r) (w ∘ r) (fun j => f (r j)) :=
  ⟨_,_,h.choose_spec.choose_spec.reindex r⟩

lemma near (h : Paid A d w f) (hA : 0 ≤ A) {e} (he : Near d e) :
    Paid A e w f := by
  obtain ⟨l,p,h⟩ := h
  obtain ⟨c,hc⟩ := he
  have he i : |d i| ≤ c + |e i| :=
    by simpa using (abs_sub_le (d i) (e i) 0).trans (add_le_add (hc i) le_rfl)
  refine ⟨widen l (A * c),p,(h.mono (((Poly.const e c).add (Poly.refl e).abs).of_le' he)).weaken
    (regular ..) fun i => ?_⟩
  rw [bill,bill,← widen_add,← mul_add]
  exact widen_mono le_rfl (mul_le_mul_of_nonneg_left (he i) hA)

lemma cases (p : I → Prop)
    (h : Paid A (fun i : Subtype p => d i) (fun i => w i) (fun i => f i))
    (k : Paid A (fun i : {i // ¬p i} => d i) (fun i => w i) (fun i => f i)) :
    Paid A d w f := by
  obtain ⟨l,r,h⟩ := h
  obtain ⟨m,q,k⟩ := k
  exact ⟨l ⊔ m,r ⊔ q,DWt.glue p
    ((h.relax fun _ => le_sup_left).weaken (regular ..) fun _ => widen_mono le_sup_left le_rfl)
    ((k.relax fun _ => le_sup_right).weaken (regular ..) fun _ => widen_mono le_sup_right le_rfl)⟩

lemma sum {K : I → Type} [∀ i, Fintype (K i)] (f : ∀ i, K i → (X i ⟶ Y i))
    (hX : Size d X) (hY : Size d Y)
    (hk : Moderate d (fun i => Fintype.card (K i)))
    (h : Paid A (d ∘ Sigma.fst) (w ∘ Sigma.fst) (fun ik => f ik.1 ik.2)) :
    Paid A d w (fun i => ∑ k, f i k) := by
  obtain ⟨l,p,h⟩ := h
  refine ⟨l,p, (DWt.sum hX hY (regular ..) (f := fun i k => (f i k).mat) ?_ h).congr ?_⟩
  · simpa [Nat.card_eq_fintype_card]
  · exact fun i => (MatSystem.mat_sum ..).symm

end Paid

/-- Paid on nonzero support. -/
def Funded (A : ℝ) (d : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ ⦃J : Type⦄ (r : J → I), (∀ j, f (r j) ≠ 0) →
    Paid A (d ∘ r) 0 (fun j => f (r j))

lemma Paid.funded (h : Paid A d 0 f) : Funded A d f :=
  fun _ r _ => h.pull r

namespace Funded

lemma paid (h : Funded A d f) (hX : Size d X) (hY : Size d Y) :
    Paid A d 0 f :=
  .cases (fun i => f i = 0)
    ((Paid.zero (hX.comp _) (hY.comp _)).congr fun i => i.2.symm)
    (h _ Subtype.property)

lemma zero : Funded A d (fun _ => 0 : ∀ i, X i ⟶ Y i) := by
  intro J r hr
  exact Paid.zero ⟨0,fun j => (hr j.1 rfl).elim⟩ ⟨0,fun j => (hr j.1 rfl).elim⟩

lemma pull (h : Funded A d f) (r : J → I) :
    Funded A (d ∘ r) (fun j => f (r j)) :=
  fun _ s hs => h (r ∘ s) hs

lemma neg (h : Funded A d f) : Funded A d (fun i => -f i) :=
  fun _ r hr => (h r (by simpa using hr)).neg

lemma comp (h : Funded A d f) {g : ∀ i, Y i ⟶ Z i} (k : Funded A d g) :
    Funded A d (fun i => f i ≫ g i) :=
  fun _ r hr =>
    (h r (fun j e => hr j (by dsimp only; rw [e,Limits.zero_comp]))).comp_right
      (k r (fun j e => hr j (by dsimp only; rw [e,Limits.comp_zero])))

lemma add (h : Funded A d f) (k : Funded A d g) :
    Funded A d (fun i => f i + g i) := by
  intro J r hr
  refine Paid.cases (fun j => f (r j) = 0) ?_ ?_
  · refine (k (r ∘ Subtype.val) ?_).congr (fun j => by simp [j.2])
    rintro ⟨j,e⟩ (e' : g (r j) = 0)
    exact hr j (by dsimp only; rw [e,e',zero_add])
  · let s := r ∘ (Subtype.val (p := fun j => f (r j) ≠ 0))
    have a := h s Subtype.property
    exact a.add ((k.pull s).paid a.source a.target)

lemma sum {K : I → Type} [∀ i, Fintype (K i)] (f : ∀ i, K i → (X i ⟶ Y i))
    (h : Funded A (d ∘ Sigma.fst) (fun ik : Sigma K => f ik.1 ik.2))
    (hk : Moderate d (fun i => Fintype.card (K i))) :
    Funded A d (fun i => ∑ k, f i k) := by
  intro J r hr
  have ex j : ∃ k, f (r j) k ≠ 0 := by
    by_contra! H
    exact hr j (Finset.sum_eq_zero fun k _ => H k)
  choose k hk' using ex
  have a := h (fun j => ⟨r j,k j⟩) hk'
  let s : (Σ j, K (r j)) → Sigma K := fun p => ⟨r p.1,p.2⟩
  exact Paid.sum (fun j k => f (r j) k) a.source a.target (hk.comp r)
    ((h.pull s).paid (a.source.comp Sigma.fst) (a.target.comp Sigma.fst))

end Funded

open ShrinkRank (rk)
variable [ShrinkRank C]

/-- Test the constant coefficient, with row through depth `L`. -/
def Needle {X Y : Twin C} (f : X ⟶ Y) (L H : ℝ) : Prop :=
  ∀ ⦃U V : C⦄ (u : ∀ x, U ⟶ X.seq.base.obj x) (v : ∀ y, Y.seq.base.obj y ⟶ V),
    (∀ y, L < Y.seq.d y → v y = 0) →
    rk (∑' y, (∑' x, u x ≫ f y x 0) ≫ v y) ≤ ENNReal.ofReal H

lemma Needle.mono {X Y : Twin C} {f : X ⟶ Y} {L L' H H' : ℝ}
    (h : Needle f L H) (l : L' ≤ L) (b : H ≤ H') : Needle f L' H' :=
  fun _ _ u v hv => (h u v (fun y hy => hv y (l.trans_lt hy))).trans
    (ENNReal.ofReal_le_ofReal b)

/-- Rank slack for cutoff exponent A+ε. -/
def Slack (A ε : ℝ) (d : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∃ B : ℝ, 0 < B ∧ ∀ i t, 0 ≤ t →
    Needle (f i) (c * (t + exp ((A+ε) * |d i|))) (B * exp (-(1+ε) * |d i|) * (1+t))

/-- Thin generator. Only need rank tests through the eventual cutoff. -/
structure Pinhole (A : ℝ) (d : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop where
  paid : Paid A d 0 f
  static : ∀ i y x n, f i y x (n + 1) = 0
  rank : ∃ ε > 0, Slack A ε d f

lemma Pinhole.reindex (h : Pinhole A d f) (hA : 0 ≤ A) (r : J → I)
    {e} (he : Near (d ∘ r) e) : Pinhole A e (fun j => f (r j)) where
  paid := (h.paid.pull r).near hA he
  static j := h.static (r j)
  rank := by
    obtain ⟨ε,heps,rank⟩ := h.rank
    refine ⟨ε,heps, fun c hc => ?_⟩
    obtain ⟨k,hk⟩ := he
    have le (j) : |e j| ≤ |k| + |d (r j)| := by
      have n := (hk j).trans (le_abs_self _)
      rw [abs_sub_comm] at n
      simpa using (abs_sub_le (e j) (d (r j)) 0).trans (add_le_add n le_rfl)
    obtain ⟨B,hB,b⟩ := rank (c * exp ((A+ε)*|k|)) (by positivity)
    refine ⟨B * exp ((1+ε) * |k|), by positivity, fun j t ht => (b (r j) t ht).mono ?_ ?_⟩
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc
      rw [mul_add,← exp_add,← mul_add]
      exact add_le_add
        (le_mul_of_one_le_left ht (one_le_exp_iff.mpr (by positivity)))
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le j) (by positivity)))
    · rw [mul_assoc B (exp ((1+ε) * |k|)),← exp_add]
      gcongr
      linarith [mul_le_mul_of_nonneg_left (le j) (show 0 ≤ 1+ε by positivity)]

end

/-- Model category. -/
abbrev Theater (C : Type u) [Category.{v} C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] :=
  FKar (TwinN C)

variable {X Y : Theater C}

/-- Underlying object, with nonnegative depths. -/
abbrev field (X : Theater C) : Twin C := X.X.obj

abbrev ray (f : X ⟶ Y) : field X ⟶ field Y := f.f.hom

lemma ray_ext {f g : X ⟶ Y} (h : ray f = ray g) : f = g :=
  FKar.hom_ext (ObjectProperty.hom_ext _ h)

lemma ray_sum [Fintype I] (f : I → (X ⟶ Y)) :
    ray (∑ i, f i) = ∑ i, ray (f i) :=
  map_sum (AddMonoidHom.mk' ray (fun _ _ => rfl)) f _

variable [ShrinkRank C]

abbrev meter (C : Type u) [Category.{v} C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] [ShrinkRank C]
    {A : ℝ} (_ : 0 ≤ A) : Meter (Theater C) where
  Good d f := Funded A d (fun i => ray (f i))
  Thin d f := Pinhole A d (fun i => ray (f i))

instance (hA : 0 ≤ A) : (meter C hA).Lawful where
  const d _ _ f := (Paid.const hA d (ray f)).funded
  zero {I X Y} _ := Funded.zero (X := fun i => field (X i)) (Y := fun i => field (Y i))
  add {_ _ _ _ f g} h k := Funded.add (f := fun i => ray (f i)) (g := fun i => ray (g i)) h k
  neg {_ _ _ _ f} h := Funded.neg (f := fun i => ray (f i)) h
  comp {_ _ _ _ _ f g} h k := Funded.comp (f := fun i => ray (f i)) (g := fun i => ray (g i)) h k
  supports p _ hp h _ r hr := by
    exact hp (fun j => ⟨r j,of_not_not fun hn => hr j (by dsimp only; rw [h _ hn]; rfl)⟩) hr
  sum f h hk := by
    dsimp only
    simp_rw [ray_sum]
    exact Funded.sum (fun i k => ray (f i k)) h hk
  reindex r h he := fun _ s hs =>
    (h (r ∘ s) hs).near hA (he.comp s)
  thin_reindex r h := Pinhole.reindex h hA r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model
