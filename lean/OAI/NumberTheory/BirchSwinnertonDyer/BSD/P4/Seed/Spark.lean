module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Shard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SeedRaster

/-!
# Lifting matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.CategoryTheory CategoryTheory Category Preadditive P2 P3 Log BSD.Bound Filter Sample
open scoped NNRat

variable {R : Realization} [R.World] {p : Nat.Primes}

namespace Twig

variable (T : Twig R p) (m : BSD.Shape) (n : ℕ)

abbrev box (a b) := Amp.arr m (T.win a b)

abbrev trim (a b c d) : T.box m a b ⟶ T.box m c d :=
  Amp.addCopy m (T.crop a b c d)

abbrev mats := Matrix m m (End (T.grove n))

abbrev bundle : CropSystem (Raw R.A) :=
  { T.farm.map (Raw.copies m) with piece := T.box m, crop := T.trim m }

end Twig

variable {T : Twig R p} {m : BSD.Shape} {n : ℕ}
    {M N : T.mats m n}

section
variable {a b c d e h : ℝ}

/-- Lift of a matrix at a pair of windows. -/
def Spark (M : T.mats m n) (f : T.box m a b ⟶ T.box m c d) : Prop :=
  ∀ i j, Acts (k := a) (l := b) (i := c) (j := d)
    (M i j) (Amp.entry (R.eye p n) ((R.eye p n).map f) i j)

namespace Spark

variable {f g : T.box m a b ⟶ T.box m c d}

lemma unique (x : Spark M f) (y : Spark M g) :
    (R.eye p n).map f = (R.eye p n).map g :=
  Amp.ext _ fun i j => (x i j).unique (y i j)


lemma add (x : Spark M f) (y : Spark N g) :
    Spark (M+N) (f+g) := by
  intro i j
  rw [Functor.map_add,Amp.entry,add_comp,comp_add]
  exact (x i j).add (y i j)

lemma nsmul (x : Spark M f) (k : ℕ) :
    Spark (k • M) (k • f) := by
  intro i j
  rw [Functor.map_nsmul,Amp.entry,nsmul_comp,comp_nsmul]
  exact (x i j).nsmul k

lemma comp (x : Spark M f) {k : T.box m c d ⟶ T.box m e h} (y : Spark N k) :
    Spark (N * M) (f ≫ k) := by
  intro i j
  rw [Matrix.mul_apply,Functor.map_comp,Amp.entry_comp]
  exact Acts.sum _ fun _ _ => (y ..).mul (x ..)

lemma trim (u : c ≤ a) (v : d ≤ b) :
    Spark (1 : T.mats m n) (T.trim m a b c d) := by
  intro i j
  rw [Twig.trim,Amp.entry_addCopy,Matrix.one_apply]
  split_ifs
  · exact Acts.tr _ u v
  · exact Acts.zero

lemma pre (x : Spark M f) (u : a ≤ e) (v : b ≤ h) :
    Spark M (T.trim m e h a b ≫ f) := by
  simpa only [mul_one] using (trim u v).comp x

lemma post (x : Spark M f) (u : e ≤ c) (v : h ≤ d) :
    Spark M (f ≫ T.trim m c d e h) := by
  simpa only [one_mul] using x.comp (trim u v)


lemma vanishes (x : Spark M f) {r} (y : ∀ i j, Loss (M i j) r) (u : r ≤ a - d) :
    (R.eye p n).map f = 0 := by
  refine Amp.ext _ fun i j => ?_
  rw [show Amp.entry _ 0 i j = 0 by simp [Amp.entry]]
  refine ((x i j).match_iff Acts.zero).mpr ?_
  rw [sub_zero]
  exact y i j u

end Spark
end


abbrev Loom.scanAt (w : Loom R p) (c : ℝ) (s : Sample p) : Scan R p :=
  ⟨w.twig,c,s⟩

namespace Stage

variable {I : Type} {u : I → ℝ} {S : I → Set ℝ} {W : I → Loom R p} {n : I → ℕ}
variable (H : Stage u S W n) (clear : Clear R p) (c : I → ℝ)
variable {r : I → ℚ≥0} {s : I → ℝ}
variable (hr : Moderate u (fun i => r i)) (hs : Moderate u s)
variable {t : I → ℝ} (le : ∀ i, scorch p (r i) ≤ s i - t i)

include H clear

lemma piece (b) : TicketShown u S W n (fun i => Kit.piece (c i) b) :=
  let h := clear H (fun i => Kit.stop (c i))
  Bool.rec h (h.compl H) b

include hr hs le

variable (X : I → Matrix m m (Kit p))

lemma entry (a b : m) :
    ∃ f : ∀ i, (W i).win (s i) ⟶ (W i).win (t i),
      Tight R (.basic u) S f ∧ ∀ i, ∀ᶠ q in fine p, (W i).twig.Lit
        (k := s i) (l := s i + (W i).d) (i := t i) (j := t i + (W i).d)
        (((W i).scanAt (c i) q).op (n i) (r i) (X i) a b) (f i) := by
  have h (d) := H.laurent hr hs clear (fun i => X i a b d) (H.piece clear c d) le
  obtain ⟨_,u,v⟩ := h false
  obtain ⟨_,w,z⟩ := h true
  refine ⟨_,u.add w,fun i => ?_⟩
  filter_upwards [v i,z i] with q v z
  rw [Twig.Lit,Functor.map_add,Scan.op_split]
  exact v.add z

theorem lift {e d : I → ℝ} (end₁ : ∀ i, e i = s i + (W i).d)
    (end₂ : ∀ i, d i = t i + (W i).d) :
    ∃ f : ∀ i, (W i).twig.box m (s i) (e i) ⟶ (W i).twig.box m (t i) (d i),
      Tight R (.basic u) S f ∧ ∀ i, ∀ᶠ q in fine p, Spark
        (((W i).scanAt (c i) q).op (n i) (r i) (X i)) (f i) := by
  obtain rfl : e = _ := funext end₁
  obtain rfl : d = _ := funext end₂
  choose g u v using H.entry clear c hr hs le X

  refine ⟨fun i => Amp.build m (fun a b => g a b i),Plot.Tidy.build m
    (H.toNice.clean s).src (H.toNice.clean t).src u,fun i => ?_⟩
  filter_upwards [eventually_all.mpr (fun a => eventually_all.mpr (fun b => v a b i))]
    with q h a b
  rw [Amp.entry_build]
  exact h a b

end Stage


/-! ## Projector on principal parts -/

variable {w x y z : ℝ}

def morning (g' : T.box m x z ⟶ T.box m x z)
    (f : T.box m y z ⟶ T.box m x y) : T.box m x y ⟶ T.box m x y :=
  T.trim m _ _ _ _ ≫ g' ≫ T.trim m _ _ _ _ ≫ f

namespace Morning

variable {g : T.box m x y ⟶ T.box m x y}
  {g' : T.box m x z ⟶ T.box m x z}
  {f : T.box m y z ⟶ T.box m x y}
  {f' : T.box m x z ⟶ T.box m w y}
  (a : w ≤ x) (b : x ≤ y) (c : y ≤ z)
  (G : Spark N g) (G' : Spark N g')
  (F : Spark M f) (F' : Spark M f')

include b c G F

lemma hit (left : N * M = 1) :
    (R.eye p n).map (morning g' f ≫ g) = 0 := by
  have h := F.comp G
  rw [left] at h
  have z : T.trim m y z x y = 0 := (T.bundle m).crop_zero (by simp)
  rw [morning,assoc,assoc,assoc,Functor.map_comp,Functor.map_comp,Functor.map_comp,
    h.unique (Spark.trim b c),z,Functor.map_zero]
  simp

include a G' F'

open Set Limits

lemma fix (right : M * N = 1)
    {X} (i : X ⟶ (R.eye p n).obj (T.box m x y))
    (h : i ≫ (R.eye p n).map g = 0) :
    i ≫ (R.eye p n).map (morning g' f) = i := by
  let E := R.eye p n
  let u := i ≫ E.map (T.trim m x y x z ≫ g')

  have v : u ≫ E.map (T.trim m x z x y) = 0 := by
    have cut : T.trim m x y x z ≫ T.trim m x z x y = 𝟙 _ :=
      (T.bundle m).crop_comp_id (Ico_subset_Ico le_rfl c)
    unfold u
    rw [assoc,← E.map_comp,assoc,E.map_comp,
      (G'.post le_rfl c).unique (G.pre le_rfl c),
      ← E.map_comp,← assoc,cut,id_comp]
    exact h
  have tail : u ≫ E.map (T.trim m x z y z ≫ T.trim m y z x z) = u := by
    have cut : T.trim m x z x y ≫ T.trim m x y x z +
        T.trim m x z y z ≫ T.trim m y z x z = 𝟙 _ :=
      (T.bundle m).cut b c
    rw [eq_sub_of_add_eq' cut,Functor.map_sub,comp_sub,
      E.map_id,comp_id,E.map_comp,← assoc,v,zero_comp,sub_zero]

  have both := G'.comp F'
  rw [right] at both
  have chop : T.trim m x y x z ≫ T.trim m x z w y = T.trim m x y w y :=
    (T.bundle m).crop_comp (inter_subset_left.trans (Ico_subset_Ico le_rfl c))
  have out : u ≫ E.map f' = i ≫ E.map (T.trim m x y w y) := by
    unfold u
    rw [assoc,← E.map_comp,assoc,E.map_comp,
      both.unique (Spark.trim a c),← E.map_comp,chop]

  have : Mono (E.map (T.trim m x y w y)) := by
    have h : T.trim m x y w y ≫ T.trim m w y x y = 𝟙 _ :=
      (T.bundle m).crop_comp_id (Ico_subset_Ico a le_rfl)
    exact (SplitMono.mk (E.map (T.trim m w y x y))
      (by rw [← E.map_comp,h,E.map_id])).mono
  rw [morning,← assoc _ g',Functor.map_comp,← assoc,← cancel_mono (E.map (T.trim m x y w y))]
  change (u ≫ E.map _) ≫ _ = _
  generalize u = u₀ at tail out ⊢
  rw [assoc,← E.map_comp,assoc,E.map_comp,(F.post a le_rfl).unique (F'.pre b le_rfl),
    ← E.map_comp,← assoc,E.map_comp,← assoc,tail,out]

end Morning
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
