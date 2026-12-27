module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarWide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist

/-!
# Changing axis sets in hard families
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Log

section

variable {I A P S : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable {r : P} {ι : Type} {u : ι → ℝ}

namespace LocalFam

variable [Controls P] [Controls S]
variable {D : ι → Twist I P S} {E : ι → Twist A P S}

lemma inflate (h : LocalFam r u D) (k : ι → I ↪ A) :
    LocalFam r u (fun i => (D i).inflate r (k i)) where
  bound := by
    obtain ⟨n, hn⟩ := h.bound
    refine ⟨n, fun i => ?_⟩
    rw [Twist.live_inflate]
    exact (Set.encard_image_le ..).trans (hn i)
  pole := by
    apply (h.pole.union (Palette.const _ (Set.finite_singleton r))).mono
    rintro i _ ⟨a, rfl⟩
    by_cases ha : a ∈ Set.range (k i)
    · rcases ha with ⟨_, rfl⟩
      rw [Twist.pole_inflate]
      exact Or.inl ⟨_, rfl⟩
    · rw [Twist.pole_inflate_outside _ _ _ ha]
      exact Or.inr rfl
  seam := by
    apply (h.seam.union (Palette.const _ (Set.finite_singleton 0))).mono
    rintro i _ ⟨⟨a,b⟩, rfl⟩
    rw [Function.uncurry_apply_pair, Twist.seam_inflate]
    by_cases ha : a ∈ Set.range (k i)
    · by_cases hb : b ∈ Set.range (k i)
      · rcases ha with ⟨a, rfl⟩
        rcases hb with ⟨b, rfl⟩
        rw [SeamTuple.extend_apply]
        exact Or.inl ⟨(a,b), rfl⟩
      · exact Or.inr (SeamTuple.extend_eq_zero_right _ _ _ hb)
    · exact Or.inr (SeamTuple.extend_eq_zero_left _ _ ha _)

lemma restrict (h : LocalFam r u E) (k : ι → I ↪ A) :
    LocalFam r u (fun i => (E i).restrict (k i)) where
  bound := by
    obtain ⟨n, hn⟩ := h.bound
    refine ⟨n, fun i => le_trans ?_ (hn i)⟩
    exact Set.encard_le_encard_of_injOn (Twist.live_restrict ..) (k i).injective.injOn
  pole := h.pole.mono (fun _ _ ⟨_, hx⟩ => ⟨_, hx⟩)
  seam := h.seam.mono (fun i _ ⟨(a,b), hx⟩ => ⟨(k i a, k i b), hx⟩)

end LocalFam

namespace Twist
variable {W : Type*} [AddCommGroup W] [PartialOrder W]

variable [Apart S] [Nulls S] [Mass S W] [Mass P W]
variable (k : I ↪ A) {p : Set S}

lemma Paid.inflate {D : Twist I P S} (h : D.Paid p) (hr : 0 ≤ mass r) :
    (D.inflate r k).Paid p := by
  obtain ⟨c, h⟩ := h
  let d := Function.extend k (fun i => Function.extend k (c i) 0) 0
  have ineq (i j) : d (k i) (k j) = c i j := by
    simp [d, k.injective.extend_apply]
  have lo {a} (ha : a ∉ Set.range k) : d a = 0 :=
    Function.extend_apply' _ _ _ ha
  have ro (i) {a} (ha : a ∉ Set.range k) : d (k i) a = 0 := by
    unfold d
    rw [k.injective.extend_apply]
    exact Function.extend_apply' _ _ _ ha
  refine ⟨d, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a b
    by_cases ha : a ∈ Set.range k
    · by_cases hb : b ∈ Set.range k
      · rcases ha with ⟨i,rfl⟩
        rcases hb with ⟨j,rfl⟩
        simpa [ineq] using h.applies i j
      · simp [hb]
    · simp [ha]
  · intro a b
    by_cases ha : a ∈ Set.range k
    · rcases ha with ⟨i,rfl⟩
      by_cases hb : b ∈ Set.range k
      · rcases hb with ⟨j,rfl⟩
        rw [ineq]
        exact h.nonneg i j
      · exact (ro _ hb).ge
    · simp [lo ha]
  · intro a
    by_cases ha : a ∈ Set.range k
    · rcases ha with ⟨i,rfl⟩
      apply ((h.finite i).image k).subset
      intro b hb
      have e : b ∈ Set.range k := by_contra fun ne => hb (ro _ ne)
      rcases e with ⟨j,rfl⟩
      exact ⟨j, by simpa [ineq] using hb, rfl⟩
    · simp [lo ha]
  · intro a
    by_cases ha : a ∈ Set.range k
    · rcases ha with ⟨i,rfl⟩
      have e : (∑ᶠ b, d (k i) b) = ∑ᶠ b ∈ Set.range k, d (k i) b := by
        rw [finsum_mem_def]
        apply finsum_congr
        intro b
        by_cases hb : b ∈ Set.range k
        · simp [hb]
        · simpa [hb] using ro i hb
      rw [e, finsum_mem_range k.injective, width_inflate]
      simpa [ineq] using h.fits i
    · simpa [lo ha, ha] using hr

lemma Paid.restrict [IsOrderedAddMonoid W] {E : Twist A P S}
    (h : E.Paid p) (hc : E.live r ⊆ Set.range k) :
    (E.restrict k).Paid p := by
  obtain ⟨c, h⟩ := h
  refine ⟨fun i j => c (k i) (k j), ⟨fun _ _ => h.applies _ _, fun _ _ => h.nonneg ..,
    fun i => (h.finite (k i)).preimage k.injective.injOn, ?_⟩⟩
  intro i
  rw [← finsum_mem_range k.injective,
    ← width_inflate r k (E.restrict k) i, inflate_restrict _ _ hc]
  apply le_trans _ (h.fits (k i))
  rw [← SeamTuple.due_univ]
  exact SeamTuple.due_subset (by simpa using h.finite (k i)) (fun _ _ => h.nonneg ..)
    (Set.subset_univ _)

end Twist

variable [Controls P] [Controls S] [Apart S] [Nulls S] [Mass S ℝ] [Mass P ℝ]
variable (k : ι → I ↪ A)
variable {D : ι → Twist I P S} {E : ι → Twist A P S}

lemma WideFam.inflate (h : WideFam r u D) (hr : 0 ≤ mass r) :
    WideFam r u (fun i => (D i).inflate r (k i)) := by
  obtain ⟨p, hp, hD⟩ := h.paid
  exact ⟨h.toLocalFam.inflate k, p, hp, fun i => (hD i).inflate _ hr⟩

lemma WideFam.restrict (h : WideFam r u E) (hc : ∀ i, (E i).live r ⊆ Set.range (k i)) :
    WideFam r u (fun i => (E i).restrict (k i)) := by
  obtain ⟨p, hp, hE⟩ := h.paid
  exact ⟨h.toLocalFam.restrict k, p, hp, fun i => (hE i).restrict _ (hc i)⟩

variable [IsOrderedAddMonoid S] {hr : 0 ≤ mass r} {b : Budget ι}

lemma wide_fam_inflate (h : (WideLayout I S hr).Fam b D) :
    (WideLayout A S hr).Fam b (fun i => (D i).inflate r (k i)) :=
  Filter.Eventually.mono h (fun _ hD => hD.inflate k hr)

end

section Windows

variable {I A P S : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Controls P] [Controls S] [ControlsFlip S]
variable {ι : Type} {u : ι → ℝ} {b : Budget ι}

namespace LocalFam

variable {D : ι → Twist A P S} {r : P}

/-- Restrict a local family to a window, obtaining a single controlled
twist there. -/
def cut (h : LocalFam r u D) (k : ι → I ↪ A) :
    Twist I (Ctrl u P) (Ctrl u S) where
  pole a := ⟨_, h.pole_controlled (fun i => k i a)⟩
  seam := {
    atPair := fun a b => ⟨_, h.seam_controlled (fun i => k i a) (fun i => k i b)⟩
    diagonal := fun _ => Ctrl.ext (funext fun _ => (D _).seam.diagonal _)
    symm := fun _ _ => Ctrl.ext (funext fun _ => (D _).seam.symm _ _)
  }

@[simp] lemma eval_cut (h : LocalFam r u D) (k : ι → I ↪ A) (i : ι) :
    (h.cut k).eval i = (D i).restrict (k i) := rfl

lemma inflate_cut (h : LocalFam r u D) (k : ι → I ↪ A)
    (hc : ∀ i, (D i).live r ⊆ Set.range (k i)) (i : ι) :
    ((h.cut k).eval i).inflate r (k i) = D i :=
  Twist.inflate_restrict _ _ (hc i)

omit [PartialOrder P] in
lemma null_cut [Nulls S] (h : LocalFam r u D) (k : ι → I ↪ A)
    (hn : ∀ i, (D i).Null) : (h.cut k).Null :=
  fun _ _ i => hn i _ _

end LocalFam

namespace Twist

variable [Finite I] (k : ι → I ↪ A) (r : P)

lemma local_eval (D : Twist I (Ctrl u P) (Ctrl u S)) :
    LocalFam r u (fun i => D.eval i) where
  bound := ⟨_, fun _ => (Set.encard_mono (Set.subset_univ _)).trans
    Set.finite_univ.cast_ncard_eq.ge⟩
  pole := Palette.range D.pole
  seam := Palette.range (Function.uncurry D.seam)

lemma fits_local (D : Twist I (Ctrl b.u P) (Ctrl b.u S)) :
    (LocalLayout A S r).Fits b (fun i => Set.range (k i))
      (fun i => (D.eval i).inflate r (k i)) :=
  ⟨((D.local_eval r).inflate k).soft, fun _ => live_inflate_subset ..⟩

variable {D : Twist I (Ctrl b.u P) (Ctrl b.u S)}

lemma fits_rect (h : D.seam = 0) :
    (RectLayout A S r).Fits b (fun i => Set.range (k i))
      (fun i => (D.eval i).inflate r (k i)) := by
  have l := D.fits_local k r
  refine ⟨⟨l.fam, fun i => ?_⟩, l.span⟩
  simp [h]

variable [Nulls S]

lemma Null.fits_null (h : D.Null) :
    (NullLayout A S r).Fits b (fun i => Set.range (k i))
      (fun i => (D.eval i).inflate r (k i)) := by
  have l := D.fits_local k r
  exact ⟨⟨l.fam, fun i => (h.eval i).inflate _ _⟩, l.span⟩

lemma Null.fits_neg [IsOrderedAddMonoid S] (h : D.Null) (hle : D.seam ≤ 0) :
    (NegLayout A S r).Fits b (fun i => Set.range (k i))
      (fun i => (D.eval i).inflate r (k i)) := by
  have l := h.fits_null k r
  refine ⟨⟨l.fam.1, fun i => ⟨(l.good i).2, ?_⟩⟩, l.span⟩
  have : (D.eval i).seam ≤ 0 := fun a b => hle a b i
  rw [seam_inflate]
  simpa using SeamTuple.extend_mono (k i) this

lemma Null.fits_pos [IsOrderedAddMonoid S] (h : D.Null) (hle : 0 ≤ D.seam) :
    (PosLayout A S r).Fits b (fun i => Set.range (k i))
      (fun i => (D.eval i).inflate r (k i)) := by
  have l := h.fits_null k r
  refine ⟨⟨l.fam.1, fun i => ⟨(l.good i).2, ?_⟩⟩, l.span⟩
  have : 0 ≤ (D.eval i).seam := fun a b => hle a b i
  rw [seam_inflate]
  simpa using SeamTuple.extend_mono (k i) this


variable [Mass P ℝ] [Mass S ℝ] [ControlsMass P] [ControlsMass S]
variable {r}

lemma Null.fits_wideNull (hr : 0 ≤ mass r) (h : D.Null) (hw : ∀ a, 0 ≤ D.width a) :
    (WideNullLayout A S hr).Fits b (fun i => Set.range (k i))
      (fun i => (D.eval i).inflate r (k i)) := by
  have l := h.fits_null k r
  refine ⟨⟨l.fam.1, fun i => ⟨(l.good i).2, fun a => ?_⟩⟩, l.span⟩
  by_cases ha : a ∈ Set.range (k i)
  · rcases ha with ⟨a,rfl⟩
    rw [width_inflate, width_eval]
    exact hw a i
  · rw [width_inflate_outside _ _ _ ha]
    exact hr

variable [Apart S]

lemma Ticket.eval {p : Set (Ctrl u S)} {s : Ctrl u S} {a b}
    (h : Ticket p s a b) (i : ι) :
    Ticket ((fun x => x i) '' p) (s i) (a i) (b i) := by
  obtain ⟨t,h,rfl,rfl,m⟩ := h
  exact ⟨t.eval i, h.eval i, rfl, rfl, fun j => ⟨⟨_, (m j).1, rfl⟩, ⟨_, (m j).2, rfl⟩⟩⟩

private lemma eval_finsum (f : I → Ctrl u ℝ) (i : ι) :
    (∑ᶠ j, f j) i = ∑ᶠ j, f j i :=
  map_finsum (Ctrl.eval u i) (Set.toFinite _)

lemma Paid.eval {p : Set (Ctrl u S)} {D : Twist I (Ctrl u P) (Ctrl u S)}
    (h : D.Paid p) (i : ι) : (D.eval i).Paid ((fun x => x i) '' p) := by
  obtain ⟨c,h⟩ := h
  refine ⟨fun a b => c a b i, ⟨?_, fun _ _ => h.nonneg _ _ i, fun _ => Set.toFinite _, ?_⟩⟩
  · intro a b ne
    refine (h.applies a b ?_).eval i
    intro eq
    exact ne (congrArg (fun x => x i) eq)
  · intro a
    rw [← eval_finsum, width_eval]
    exact h.fits a i

lemma Wide.wideFam [IsOrderedAddMonoid S] {D : Twist I (Ctrl u P) (Ctrl u S)}
    (h : D.Wide) (r : P) : WideFam r u (fun i => D.eval i) := by
  obtain ⟨p,hp,hD⟩ := h.paid_finite (r := 0) (Set.toFinite _)
  exact ⟨D.local_eval r, _, ⟨p,hp,fun _ => Set.Subset.rfl⟩, hD.eval⟩

lemma Wide.fits_wide [IsOrderedAddMonoid S] (hr : 0 ≤ mass r) (h : D.Wide) :
    (WideLayout A S hr).Fits b (fun i => Set.range (k i))
      (fun i => (D.eval i).inflate r (k i)) :=
  ⟨((h.wideFam r).inflate k hr).soft hr, fun _ => live_inflate_subset ..⟩

lemma wide_of_wideFam {D : Twist I (Ctrl u P) (Ctrl u S)}
    (h : WideFam r u (fun i => D.eval i)) : D.Wide := by
  obtain ⟨p,hp,h⟩ := h.paid
  let q i := p i ∪ {0}
  have hq : Palette u q := hp.union (Palette.const _ (Set.finite_singleton 0))
  choose c hc ht using fun i => ((h i).mono (p' := q i) Set.subset_union_left).extract
    (Or.inr (Set.mem_singleton _))
  unfold Ticket at ht
  choose t ht l r' hm using ht
  have tc a b : SwitchPair.Controlled u (fun i => t i a b) :=
    ⟨fun j => hq.select (fun i => (hm i a b j).1), fun j => hq.select (fun i => (hm i a b j).2)⟩
  let C a b := mass (tc a b).bundle.total
  have e a b i : C a b i = c i a b := l i a b
  apply Paid.wide (p := Set.univ)
  refine ⟨C, ⟨?_, ?_, fun _ => Set.toFinite _, ?_⟩⟩
  · intro a b _
    exact ⟨_, (tc a b).fits (fun i => ht i a b), rfl,
      Ctrl.ext (funext fun i => (r' i a b).trans (e b a i).symm), fun _ => ⟨trivial,trivial⟩⟩
  · exact fun a b i => ((hc i).nonneg a b).trans (e a b i).ge
  · intro a i
    rw [eval_finsum, ← width_eval]
    simpa only [e] using (hc i).fits a

end Twist

variable [Finite I] [Mass P ℝ] [Mass S ℝ] [ControlsMass P] [ControlsMass S]
variable {D : ι → Twist A P S} {r : P}

lemma LocalFam.width_cut_apply (h : LocalFam r u D) (k : ι → I ↪ A)
    (hc : ∀ i, (D i).live r ⊆ Set.range (k i)) (a) (i) :
    (h.cut k).width a i = (D i).width (k i a) := by
  rw [← Twist.width_eval, ← Twist.width_inflate r (k i), h.inflate_cut k hc]

lemma WideFam.wide_cut [Nulls S] [Apart S] (h : WideFam r u D) (k : ι → I ↪ A)
    (hc : ∀ i, (D i).live r ⊆ Set.range (k i)) :
    (h.cut k).Wide :=
  Twist.wide_of_wideFam (h.restrict k hc)

end Windows
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
