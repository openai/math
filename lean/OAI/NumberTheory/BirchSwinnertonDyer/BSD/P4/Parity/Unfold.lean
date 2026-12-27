module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Dials
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Padded slot coordinates for the pivot

Build the differentials on the local fold as stacked augmentations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Probe SharedCat P3 Vol _root_.CochainComplex CochainComplex


local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)

variable {P : Probe} {W : P.RAb} {p : ℕ}
variable {R : ℤ → P.RAb} {s : Paired.Sums R} {d : Diff s}
  {B : ∀ n, Subobject (R n)} {L : Jars s} {w : W ⟶ (s 0).pt}
  {V : CochainComplex P.RAb ℤ} {k : Into s V}

lemma local_pair {A C : P.RAb} (t : BinSum A C)
    (h : Frac.IsLocal (some p) A) (g : Frac.IsLocal (some p) C) :
    Frac.IsLocal (some p) t.pt := by
  intro n
  have := h n
  have := g n
  rw [← t.map_id, ← t.map_smul]
  infer_instance

section
variable (h : Dials p s d B L w V k)
include h

namespace Dials

lemma rational (n : ℤ) : Frac.IsLocal (some p) (s n).pt :=
  local_pair _ (h.rapid.rational _) (h.rapid.rational _)

lemma zero : IsZero (V.X 0) := by
  have := h.mono 0
  exact .of_mono_eq_zero (k 0)
    (Subobject.image_eq_bot_iff.mp ((h.range 0).trans h.blank))

end Dials

end

/-! ## Folded slots

The parity total of the padded lattice differs from that of the
positive model by adding W in even degree.
-/

section padding

private lemma exists_unit {A X : P.RAb} (f : A ⟶ X) [Mono f]
    {S : Subobject X} (h : imageSubobject f = S) :
    ∃ i : A ≅ (S : P.RAb), i.hom ≫ S.arrow = f := by
  rw [imageSubobject_mono] at h
  subst S
  exact ⟨(Subobject.underlyingIso f).symm, by simp⟩

private lemma Dials.exists_term (h : Dials p s d B L w V k) (n : ℤ) :
    ∃ f : V.X n ⟶ (pad s L w n : P.RAb),
      f ≫ (pad s L w n).arrow = k n ∧ (n ≠ 0 → IsIso f) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0, h.zero.eq_of_src _ _, fun g => (g rfl).elim⟩
  have := h.mono n
  rw [pad, Function.update_of_ne hn]
  obtain ⟨i, e⟩ := exists_unit (k n) (h.range n)
  exact ⟨_, e, fun _ => i.isIso_hom⟩

private lemma Dials.exists_unit (h : Dials p s d B L w V k) :
    ∃ i : W ≅ (pad s L w 0 : P.RAb), i.hom ≫ (pad s L w 0).arrow = w := by
  have := h.mono_w
  exact Parity.exists_unit w (by simp [pad])

private lemma extend_zero {A B : ℤ → P.RAb}
    (z : IsZero (A 0)) (f : ∀ n, A n ⟶ B n) (hf : ∀ n, n ≠ 0 → IsIso (f n)) (i : W ≅ B 0) :
    IsIso (tot.map f 1) ∧ ∃ u : SumFrame (tot A 0) W (tot B 0), u.inl = tot.map f 0 ∧
      u.inr = i.hom ≫ tot.ι B 0 (by simp) ∧
      u.snd ≫ i.hom = tot.π B 0 (by simp) := by
  have aux (n : ℤ) : ∃ g : B n ⟶ A n, f n ≫ g = 𝟙 _ ∧ (n ≠ 0 → g ≫ f n = 𝟙 _) := by
    by_cases hn : n=0
    · subst n; exact ⟨0, z.eq_of_src _ _, fun h => (h rfl).elim⟩
    have := hf n hn
    exact ⟨inv (f n), by simp⟩
  choose g e r using aux
  have l (j) : tot.map f j ≫ tot.map g j = 𝟙 _ := by rw [← tot.map_comp]; simp_rw [e, tot.map_id]
  have f0 : f 0 = 0 := z.eq_of_src _ _
  have g0 : g 0 = 0 := z.eq_of_tgt _ _
  refine ⟨⟨tot.map g 1, l 1, ?_⟩, ?_⟩
  · apply tot.ext; intro n hn
    rw [← tot.map_comp, tot.map_π, r n (by rintro rfl; simp at hn)]
    simp
  · refine ⟨{
      fst := tot.map g 0
      snd := tot.π B 0 (by simp) ≫ i.inv
      inl := tot.map f 0
      inr := i.hom ≫ tot.ι B 0 (by simp)
      inl_fst := l 0
      inl_snd := by simp [f0]
      inr_fst := by simp [g0]
      inr_snd := by simp
      total := ?_ }, rfl, rfl, by dsimp; simp⟩
    apply tot.ext; intro n hn
    rw [← tot.map_comp]
    by_cases e : n=0
    · subst n; simp [f0]
    · simp [tot.ι_π_ne _ (Ne.symm e), r n e]

end padding

variable (p) in
/-- Step equation for a differential on the rationalized total.
Parameterized by any two consecutive parities to avoid casts. -/
def StepsD (s : Paired.Sums R) (d : Diff s) (A : Jars s)
    (i j : ZMod 2) (e : i+1=j)
    (δ : Q p (jars_tot s A i) ⟶ Q p (jars_tot s A j)) : Prop :=
  ∀ (n : ℤ) (hn : (n : ZMod 2)=i),
    δ ≫ (F p).map (test s A (n+1) (by simp [hn, e])) = (F p).map (test s A n hn ≫ d n)

/-- Differential of the total (downstairs). -/
def dt (V : CochainComplex P.RAb ℤ) (i j : ZMod 2) (e : i+1=j) :
    tot V.X i ⟶ tot V.X j :=
  tot.shift (fun n m _ => V.d n m) i j e

variable {A : Jars s} {G H : P.RAb}
  {b : Frac.obj (some p) W ⟶ Frac.obj (some p) (V.homology 1)}

/-- Rational differentials on the two parity totals, from an
integral splitting in terms of the positive complex, and the augmentation
column represented in degree one. -/
structure Pulse (V : CochainComplex P.RAb ℤ)
    (b : Q p W ⟶ Q p (V.homology 1)) (G H : P.RAb) where
  even : SumFrame (tot V.X 0) W G
  odd : tot V.X 1 ≅ H
  x : Q p W ⟶ Q p (V.X 1)
  rep : V.IsRep (F p) 1 x b

namespace Pulse

variable (P₀ : Pulse V b G H)

def d0 : Q p G ⟶ Q p H :=
  ((P₀.even.image (F p)).bin).desc
    ((F p).map (dt V 0 1 (by decide) ≫ P₀.odd.hom))
    (P₀.x ≫ (F p).map (tot.ι _ 1 (by simp) ≫ P₀.odd.hom))

def d1 : Q p H ⟶ Q p G :=
  (F p).map (P₀.odd.inv ≫ dt V 1 0 (by decide) ≫ P₀.even.inl)

@[reassoc] lemma base_d0 : (F p).map P₀.even.inl ≫ P₀.d0 =
    (F p).map (dt V 0 1 (by decide) ≫ P₀.odd.hom) :=
  (P₀.even.image (F p)).inl_desc ..

@[reassoc] lemma wire_d0 : (F p).map P₀.even.inr ≫ P₀.d0 =
    P₀.x ≫ (F p).map (tot.ι _ 1 (by simp) ≫ P₀.odd.hom) :=
  (P₀.even.image (F p)).inr_desc ..

@[reassoc] lemma base_d1 : (F p).map P₀.odd.hom ≫ P₀.d1 =
    (F p).map (dt V 1 0 (by decide) ≫ P₀.even.inl) := by
  simp [d1, ← Functor.map_comp]

lemma ext0 {Z : P.RAb} {f g : Q p G ⟶ Z}
    (l : (F p).map P₀.even.inl ≫ f = (F p).map P₀.even.inl ≫ g)
    (r : (F p).map P₀.even.inr ≫ f = (F p).map P₀.even.inr ≫ g) :
    f=g := (P₀.even.image (F p)).hom_ext' l r
end Pulse

open CategoryTheory.Category

private lemma Dials.step_base (h : Dials p s d B L w V k)
    {f : ∀ n, V.X n ⟶ (A n : P.RAb)} (hf : ∀ n, f n ≫ (A n).arrow = k n)
    {i j : ZMod 2} (e : i+1=j)
    (n : ℤ) (hn : (n : ZMod 2)=i) :
    (F p).map (dt V i j e ≫ tot.map f j) ≫
      (F p).map (test s A (n+1) (by simp [hn, e])) =
    (F p).map (tot.map f i) ≫ (F p).map (test s A n hn ≫ d n) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  simp only [dt, test, assoc, tot.map_π_assoc, hf]
  rw [tot.shift_π'_assoc _ n rfl, ← h.comm]
  rw [← assoc (f n), hf]

private lemma step_wire {f : ∀ n, V.X n ⟶ (A n : P.RAb)}
    {x : Q p W ⟶ Q p (V.X 1)} {u : W ⟶ (A 0 : P.RAb)}
    (hf : f 1 ≫ (A 1).arrow = k 1) (hw : u ≫ (A 0).arrow = w)
    (hx : x ≫ (F p).map (k 1) = (F p).map (w ≫ d.column))
    (n : ℤ) (hn : (n : ZMod 2)=0) :
    x ≫ (F p).map (tot.ι _ 1 (by simp) ≫ tot.map f 1) ≫
      (F p).map (test s A (n+1) (by simp [hn])) =
    (F p).map (u ≫ tot.ι (i:=0) (fun n => (A n : P.RAb)) 0 (by simp)) ≫ (F p).map (test s A n hn ≫ d n) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  simp only [test, tot.ι_map, assoc]
  by_cases e : n = 0
  · subst n
    erw [tot.ι_π_assoc, tot.ι_π_assoc, hf, hx, ← assoc u, hw]
    rfl
  · rw [tot.ι_π_ne_assoc _ (show (1:ℤ) ≠ n+1 by omega),
      tot.ι_π_ne_assoc _ (Ne.symm e)]
    simp

lemma Dials.pulse (h : Dials p s d B L w V k) (hb : Focus p s d w V k b) :
    ∃ P₀ : Pulse V b (jars_tot s (pad s L w) 0) (jars_tot s (pad s L w) 1),
      StepsD p s d (pad s L w) 0 1 (by decide) P₀.d0 ∧
      StepsD p s d (pad s L w) 1 0 (by decide) P₀.d1 ∧
      (∀ n hn, P₀.even.inl ≫ test s (pad s L w) n hn = tot.π _ _ hn ≫ k n) ∧
      (∀ n hn, P₀.odd.hom ≫ test s (pad s L w) n hn = tot.π _ _ hn ≫ k n) ∧
      P₀.even.snd ≫ w = test s (pad s L w) 0 (by simp) := by
  choose f hf hi using h.exists_term
  obtain ⟨i, hw⟩ := h.exists_unit
  obtain ⟨iso, u, l, r, v⟩ := extend_zero h.zero f hi i
  obtain ⟨x, hx, eq⟩ := hb
  let P₀ : Pulse V b (jars_tot s (pad s L w) 0) (jars_tot s (pad s L w) 1) :=
    ⟨u, asIso (tot.map f 1), x, hx⟩
  change P₀.even.inl = _ at l
  change P₀.even.inr = _ at r
  refine ⟨P₀, fun n hn => P₀.ext0 ?_ ?_, fun n hn => ?_, ?_, ?_, ?_⟩
  · rw [P₀.base_d0_assoc, l]
    exact h.step_base hf _ _ _
  · rw [P₀.wire_d0_assoc, r]
    exact step_wire (hf _) hw eq n hn
  · rw [← cancel_epi ((F p).map P₀.odd.hom), P₀.base_d1_assoc, l]
    exact h.step_base hf _ _ _
  · intros; rw [l, test, tot.map_π_assoc, hf]
  · intro n hn
    change tot.map f 1 ≫ _ = _
    rw [test, tot.map_π_assoc, hf]
  · change u.snd ≫ _ = _
    rw [test, ← v, assoc, hw]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
