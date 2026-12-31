module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Joint
public import Mathlib.Algebra.Group.Subgroup.Order
public import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Linarith

/-!
# Regularity of triangles

We isolate a joint closedness hypothesis `Zip`, later obtained by compactness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

section

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {X Y : ℝ → AddSubgroup G} {X' Y' : ℝ → AddSubgroup H}
variable {s t : ℝ} {x : G}

theorem tri_closed (hx : ∀ t < s, x ∈ tri X Y t) : x ∈ tri X Y s := by
  obtain ⟨r,hr⟩ := exists_lt s
  refine mem_tri.mpr ⟨(tri_le_left (X := X)) (hx r hr), (tri_le_right (X := X)) (hx r hr), ?_⟩
  intro i j hi hj hij
  obtain ⟨t,ht,h⟩ := exists_between hij
  exact tri_le_split (X := X) hi hj ht (hx t h)

theorem map_mem_tri (f : G →+ H)
    (hx : ∀ i, 0 ≤ i → ∀ x ∈ X i, f x ∈ X' i)
    (hy : ∀ j, 0 ≤ j → ∀ x ∈ Y j, f x ∈ Y' j)
    (h : x ∈ tri X Y s) : f x ∈ tri X' Y' s := by
  refine mem_tri.mpr ⟨hx 0 le_rfl _ ((tri_le_left (X := X)) h), hy 0 le_rfl _ ((tri_le_right (X := X)) h), ?_⟩
  intro i j hi hj hij
  obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp (tri_le_split (X := X) hi hj hij h)
  rw [map_add]
  exact AddSubgroup.add_mem_sup (hx i hi a ha) (hy j hj b hb)

theorem map_mem_of_tri (hx : Antitone X) (hy : Antitone Y)
    (f : G →+ H) {Z : AddSubgroup H} (h : x ∈ tri X Y s)
    (ht : t < s)
    (hf : ∀ i j, 0 ≤ i → 0 ≤ j → i+j = t⁺ → ∀ x ∈ X i, x ∈ Y j → f x ∈ Z) :
    f x ∈ Z :=
  (tri_le (z := Z.comap f) hx hy ht
    (fun i j hi hj hij x hx => hf i j hi hj hij x hx.1 hx.2)) h

end

namespace Shape

variable {R U S : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [AddCommGroup S] [Lattice S] [Module ℝ S]
variable {B : Budget R U}

/-- Closedness for the sum of any families. -/
def Zip (X Y : Shape B S) : Prop :=
  ∀ {I : Band} {C : ℝ → U} {v w : ℝ → S} {d : U} {a b : S} {x : R},
    0 ≤ d → 0 ≤ a → 0 ≤ b → (∀ ε : ℝ, 0 < ε →
      x ∈ X.family I (fun r => C r + ε • d) (fun r => v r - ε • a) ⊔
          Y.family I (fun r => C r + ε • d) (fun r => w r - ε • b)) →
    x ∈ X.family I C v ⊔ Y.family I C w

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

theorem Zip.level {X Y : Shape B S} (h : Zip X Y) (hx : X.Regular) (hy : Y.Regular)
    {I : Band} {p d : U} {s t e : S} {x : R} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : ∀ ε : ℝ, 0 < ε →
      x ∈ X.level I (p + ε • d) (s - ε • e) ⊔ Y.level I (p + ε • d) (t - ε • e)) :
    x ∈ X.level I p s ⊔ Y.level I p t := by
  rw [← hx.family_const, ← hy.family_const]
  refine h hd he he (fun ε hε => ?_)
  rw [hx.family_const, hy.family_const]
  exact hf ε hε

omit [Module ℝ S] [IsOrderedAddMonoid S] [PosSMulMono ℝ S] in
private theorem split_live {I : Band} {a : S} {s t i j : ℝ} (h : Live I (a,s))
    (ht : t < s) (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i+j = t⁺) :
    Live I (a,i) ∧ Live I (a,j) := by
  rcases h with h|h
  · exact ⟨.inl h, .inl h⟩
  · have hs : s ≤ 0 := h.2
    rw [posPart_of_nonpos (ht.le.trans hs)] at hij
    exact ⟨.inr ⟨h.1, show i ≤ 0 by linarith⟩, .inr ⟨h.1, show j ≤ 0 by linarith⟩⟩

namespace Regular

variable {X Y : Shape B (S × ℝ)}

theorem antitone_last (h : X.Regular) (I : Band) (p : U) (a : S) :
    Antitone (fun i => X.level I p (a,i)) :=
  fun _ _ hi => h.mono le_rfl le_rfl ⟨le_rfl,hi⟩

variable (hx : X.Regular) (hy : Y.Regular)
include hx hy

private theorem product_rule
    {I J : Band} {p q : U} {a b : S} {s t : ℝ} {x y : R}
    (hs : Live I (a,s)) (ht : Live J (b,t))
    (hx' : x ∈ (X.joint Y).level I p (a,s)) (hy' : y ∈ (X.joint Y).level J q (b,t)) :
    x * y ∈ (X.joint Y).level (I+J) (p+q) (a+b,s+t) := by
  rw [joint_level] at hx' hy' ⊢
  refine tri_closed (fun r hr => ?_)
  obtain ⟨s',hs₁,hs₂⟩ := exists_between (sub_lt_iff_lt_add.mpr hr)
  have ht₂ : r-s' < t := by linarith
  refine map_mem_of_tri (hx.antitone_last ..) (hy.antitone_last ..)
    (.mulRight y) hx' hs₂ (fun i j hi hj hij x h₁ h₂ => ?_)
  refine map_mem_of_tri (hx.antitone_last ..) (hy.antitone_last ..)
    (.mulLeft x) hy' ht₂ (fun k l hk hl hkl y h₃ h₄ => ?_)
  obtain ⟨hi',hj'⟩ := split_live hs hs₂ hi hj hij
  obtain ⟨hk',hl'⟩ := split_live ht ht₂ hk hl hkl
  refine inf_le_tri (hx.antitone_last ..) (hy.antitone_last ..)
    (add_nonneg hi hk) (add_nonneg hj hl) ?_
    ⟨hx.mul hi' hk' h₁ h₃, hy.mul hj' hl' h₂ h₄⟩
  linarith only [hij,hkl,le_posPart s',le_posPart (r-s')]

omit hx hy in
private theorem exists_small {x y e ε : ℝ} (h : x < y) (he : 0 ≤ e) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ x < y - δ * e := by
  rcases he.eq_or_lt with hh|hh
  · exact ⟨_,hε,le_rfl, by rwa [← hh,mul_zero,sub_zero]⟩
  obtain ⟨δ,hδ,h'⟩ := exists_between
    (lt_min hε (div_pos (sub_pos.mpr h) hh))
  refine ⟨δ,hδ,h'.le.trans (min_le_left ..),?_⟩
  linarith only [(lt_div_iff₀ hh).mp (lt_min_iff.mp h').2]

private theorem closing (hz : Zip X Y)
    {I : Band} {p d : U} {a : S} {s : ℝ} {e : S × ℝ} {x : R}
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : ∀ ε : ℝ, 0 < ε → x ∈ (X.joint Y).level I (p + ε • d) ((a,s) - ε • e)) :
    x ∈ (X.joint Y).level I p (a,s) := by
  change ∀ ε : ℝ, 0 < ε → x ∈ (X.joint Y).level I (p + ε • d)
      (a - ε • e.1,s - ε * e.2) at hf
  simp only [joint_level, mem_tri] at hf
  let b : S × ℝ := (e.1,0)
  have hb : 0 ≤ b := ⟨he.1,le_rfl⟩
  have step (i ε : ℝ) : (a,i) - ε • b = (a - ε • e.1,i) :=
    Prod.ext rfl (show i - ε * 0 = i by simp)
  rw [joint_level]
  refine mem_tri.mpr ⟨hx.closed hd hb ?_, hy.closed hd hb ?_, ?_⟩
  · intro ε hε
    rw [step]
    exact (hf ε hε).1
  · intro ε hε
    rw [step]
    exact (hf ε hε).2.1
  intro i j hi hj hij
  refine hz.level hx hy hd hb (fun ε hε => ?_)
  obtain ⟨δ,hδ,hδε,hij'⟩ := exists_small hij he.2 hε
  rw [step, step]
  have hd' := add_le_add (le_refl p) (smul_le_smul_of_nonneg_right hδε hd)
  have he' := sub_le_sub (le_refl a) (smul_le_smul_of_nonneg_right hδε he.1)
  have h₁ := hx.mono (le_refl I) hd' (show (_,i) ≤ (_,i) from ⟨he',le_rfl⟩)
  have h₂ := hy.mono (le_refl I) hd' (show (_,j) ≤ (_,j) from ⟨he',le_rfl⟩)
  exact sup_le_sup h₁ h₂ ((hf δ hδ).2.2 _ _ hi hj hij')

omit hy in
theorem fst_pos (I : Band) (p : U) (a : S) (i : ℝ) :
    X.level I p (a⁺,i) = X.level I p (a,i) := by
  rw [← hx.pos I p (a⁺,i), ← hx.pos I p (a,i)]
  change X.level I p (a⁺⁺,i⁺) = X.level I p (a⁺,i⁺)
  rw [posPart_of_nonneg (posPart_nonneg _)]

theorem joint (hz : Zip X Y) : (X.joint Y).Regular where
  zero I p := by
    rw [show (0:S × ℝ) = (0,0) from rfl, joint_level, tri_nonpos le_rfl]
    change X.level I p 0 ⊓ Y.level I p 0 = _
    rw [hx.zero, hy.zero, inf_idem]
  pos I p := by
    rintro ⟨a,s⟩
    change (X.joint Y).level I p (a⁺,s⁺) = _
    simp only [joint_level, tri_pos, hx.fst_pos, hy.fst_pos]
  mono := by
    rintro I J p q ⟨a,s⟩ ⟨b,t⟩ hi hp ht
    rw [joint_level, joint_level]
    refine tri_mono ?_ ?_ ht.2
    · exact fun _ _ => hx.mono hi hp ⟨ht.1,le_rfl⟩
    · exact fun _ _ => hy.mono hi hp ⟨ht.1,le_rfl⟩
  slice_mem J h := map_mem_tri _ (fun _ _ _ => hx.slice_mem J) (fun _ _ _ => hy.slice_mem J) h
  closed hd he hf := closing hx hy hz hd he hf
  mul hs ht h k := product_rule hx hy hs ht h k

end Regular
end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
