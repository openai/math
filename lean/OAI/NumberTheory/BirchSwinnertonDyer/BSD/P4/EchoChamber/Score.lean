module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Endpoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Naturality and resonance: elementary API for the external-factor lemma
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.P3.Vol

namespace BSD.P4.EchoChamber

open Probe Probe.RAb SharedCat

attribute [local irreducible] Adic.Hat Frac.functor

variable {P : Probe.{0}} [P.Saturated]

variable {W X Y Z : Lat P}

lemma iso_nsmul_id (X : Lat P) (v : Place ℚ) (n : ℕ) (hn : 0 < n) :
    IsIso (n • 𝟙 (X.realize v)) := by
  change IsIso (n • 𝟙 (X.toQ.realize v))
  rw [← QForm.realizeMap_id, ← QForm.realizeMap_nsmul]
  have := isIso_nsmul_id n hn.ne' X.toQ
  infer_instance

lemma cancel_nsmul {v : Place ℚ} {K : P.RAb} {n : ℕ} (hn : 0 < n)
    {f g : K ⟶ X.realize v} (h : n • f = n • g) : f = g := by
  have := iso_nsmul_id X v n hn
  rw [← cancel_mono (n • 𝟙 (X.realize v)), Preadditive.comp_nsmul,
    Preadditive.comp_nsmul, Category.comp_id, Category.comp_id]
  exact h

namespace Token

variable {N : Type} {a : Token N X} {b : Token N Y}

/-- Index all local entries together at a place. -/
def note (a : Token N X) (v : Place ℚ) : N ⊕ N → (X.realize v ⟶ X.realize v) :=
  Sum.elim (a.col v) (a.row v)

lemma tracks_iff {f : X ⟶ Y} : a.Tracks b f ↔
    ∀ v k, f.realize v ≫ b.note v k = a.note v k ≫ f.realize v :=
  ⟨by rintro h v (i | i); exact h.col v i; exact h.row v i,
    fun h => ⟨fun v i => h v (.inl i), fun v i => h v (.inr i)⟩⟩

end Token

namespace Natural

variable {f g : X ⟶ Y}

lemma iff : Natural W f ↔ ∀ᶠ s in fresh W, ∀ v k,
    f.realize v ≫ (s.play Y).note v k = (s.play X).note v k ≫ f.realize v := by
  simp only [Natural, Token.tracks_iff]

lemma id (X : Lat P) : Natural W (𝟙 X) :=
  iff.mpr (Eventually.of_forall (by simp))

lemma zero : Natural W (0 : X ⟶ Y) :=
  iff.mpr (Eventually.of_forall (by simp))

lemma add (hf : Natural W f) (hg : Natural W g) : Natural W (f + g) := by
  apply iff.mpr
  filter_upwards [iff.mp hf, iff.mp hg] with _ h i v k
  rw [Lat.add_realize, Preadditive.add_comp, Preadditive.comp_add, h, i]

lemma neg (hf : Natural W f) : Natural W (-f) := by
  apply iff.mpr
  filter_upwards [iff.mp hf] with _ h v k
  rw [Lat.neg_realize, Preadditive.neg_comp, Preadditive.comp_neg, h]

lemma sub (hf : Natural W f) (hg : Natural W g) : Natural W (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma sum {I : Type*} {S : Finset I} {f : I → (X ⟶ Y)}
    (hf : ∀ i ∈ S, Natural W (f i)) : Natural W (∑ i ∈ S, f i) :=
  Finset.sum_induction _ (Natural W) (fun _ _ => add) zero hf

lemma nsmul (hf : Natural W f) (n : ℕ) : Natural W (n • f) := by
  induction n with
  | zero => simpa using (zero : Natural W (0 : X ⟶ Y))
  | succ n ih => rw [succ_nsmul]; exact ih.add hf

lemma of_nsmul {n : ℕ} (hn : 0 < n) (hf : Natural W (n • f)) : Natural W f := by
  apply iff.mpr
  filter_upwards [iff.mp hf] with _ h v k
  apply cancel_nsmul hn
  simpa only [Lat.nsmul_realize, Preadditive.nsmul_comp, Preadditive.comp_nsmul] using h v k

lemma comp {k : Y ⟶ Z} (hf : Natural W f) (hk : Natural W k) :
    Natural W (f ≫ k) := by
  apply iff.mpr
  filter_upwards [iff.mp hf, iff.mp hk] with _ h i v j
  rw [Lat.comp_realize, Category.assoc, i, ← Category.assoc, h, Category.assoc]

lemma inv [IsIso f] (hf : Natural W f) : Natural W (inv f) := by
  apply iff.mpr
  filter_upwards [iff.mp hf] with _ h v k
  rw [Lat.inv_realize, ← cancel_epi (f.realize v), IsIso.hom_inv_id_assoc,
    ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

variable {I : Type*} [Countable I] {A : I → Lat P}

lemma target (p : ∀ i, Y ⟶ A i)
    (ext : ∀ v {a b : X.realize v ⟶ Y.realize v},
      (∀ i, a ≫ (p i).realize v = b ≫ (p i).realize v) → a = b)
    (hp : ∀ i, Natural W (p i)) (hf : ∀ i, Natural W (f ≫ p i)) : Natural W f := by
  apply iff.mpr
  simp only [iff, ← eventually_countable_forall] at hp hf
  filter_upwards [hp, hf] with s h k v j
  apply ext
  intro i
  rw [Category.assoc, ← h, ← Category.assoc, Category.assoc ((s.play X).note _ _),
    ← Lat.comp_realize]
  exact k i v j

lemma source (a : ∀ i, A i ⟶ X)
    (ext : ∀ v {b c : X.realize v ⟶ Y.realize v},
      (∀ i, (a i).realize v ≫ b = (a i).realize v ≫ c) → b = c)
    (ha : ∀ i, Natural W (a i)) (hf : ∀ i, Natural W (a i ≫ f)) : Natural W f := by
  apply iff.mpr
  simp only [iff, ← eventually_countable_forall] at ha hf
  filter_upwards [ha, hf] with s h k v j
  apply ext
  intro i
  rw [← Category.assoc _ ((s.play X).note _ _), h, Category.assoc, ← Category.assoc,
    ← Lat.comp_realize]
  exact k i v j

lemma source_sum {A B : Lat P} (b : SumFrame A B X)
    (hl : Natural W b.inl) (hr : Natural W b.inr)
    (h : Natural W (b.inl ≫ f)) (i : Natural W (b.inr ≫ f)) : Natural W f := by
  let F : Bool → Lat P := fun t => cond t B A
  let a : ∀ t, F t ⟶ X := fun t => match t with | false => b.inl | true => b.inr
  refine source a ?_ (by rintro (_ | _); exact hl; exact hr) (by rintro (_ | _); exact h; exact i)
  intro v x y e
  exact (b.image (Lat.realizeFunctor P v)).hom_ext' (e false) (e true)

lemma target_sum {A B : Lat P} (b : SumFrame A B Y)
    (hl : Natural W b.fst) (hr : Natural W b.snd)
    (h : Natural W (f ≫ b.fst)) (i : Natural W (f ≫ b.snd)) : Natural W f := by
  let F : Bool → Lat P := fun t => cond t B A
  let p : ∀ t, Y ⟶ F t := fun t => match t with | false => b.fst | true => b.snd
  refine target p ?_ (by rintro (_ | _); exact hl; exact hr) (by rintro (_ | _); exact h; exact i)
  intro v x y e
  exact (b.image (Lat.realizeFunctor P v)).hom_ext (e false) (e true)

end Natural

lemma Duet.ingress (b : SumFrame X Y Z) (hl : Natural W b.inl) (hr : Natural W b.inr) :
    Duet W b := by
  refine ⟨hl, hr, Natural.source_sum b hl hr ?_ ?_, Natural.source_sum b hl hr ?_ ?_⟩ <;>
    simp [Natural.id, Natural.zero]

lemma Duet.egress (b : SumFrame X Y Z) (hl : Natural W b.fst) (hr : Natural W b.snd) :
    Duet W b := by
  refine ⟨Natural.target_sum b hl hr ?_ ?_, Natural.target_sum b hl hr ?_ ?_, hl, hr⟩ <;>
    simp [Natural.id, Natural.zero]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I J : Type} {u v : I → ℝ} {F G : I → Lat P}

def Console.self (W : Lat P) : Console W W where
  ports := Unit
  col _ := 𝟙 _
  ci _ := by simp
  disc_ext h := by simpa using h ()
  taps := Unit
  row _ := 𝟙 _
  ri _ := by simp
  row_ext h := by simpa using h ()

namespace Resonates

lemma congr (h : Resonates W u F) (he : ∀ i, F i = G i) : Resonates W u G :=
  funext he ▸ h

lemma reindex (h : Resonates W u F) (r : J → I) :
    Resonates W (fun j => u (r j)) (fun j => F (r j)) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun j => c (r j), ?_⟩
  filter_upwards [hc] with _ k x hx
  obtain ⟨y, wy, m⟩ := k x hx
  exact ⟨_, wy.reindex r, fun j => m _⟩

lemma mono (h : Resonates W u F) (hu : Poly v u) : Resonates W v F := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  filter_upwards [hc] with _ k x hx
  obtain ⟨y, wy, m⟩ := k x hx
  exact ⟨y, wy.mono hu, m⟩

lemma empty [IsEmpty I] : Resonates W u F :=
  ⟨isEmptyElim, Eventually.of_forall (fun _ _ _ => ⟨_, ScaledWeight.zero, isEmptyElim⟩)⟩

lemma single (h : Resonates W u F) (i : I) : CanRing W (F i) :=
  (h.reindex (fun _ : Unit => i)).mono (Poly.const _ _)

lemma self (W : Lat P) (u : I → ℝ) : Resonates W u (fun _ => W) := by
  refine ⟨fun _ => Console.self W, ?_⟩
  filter_upwards [eventually_audible W] with _ h x hx
  refine ⟨_, (h.arch x hx).weight u, ?_⟩
  intro i j
  change (𝟙 W : W ⟶ W).realize _ ≫ x = x ≫ (𝟙 W : W ⟶ W).realize _
  simp only [Lat.id_realize, Category.id_comp, Category.comp_id]

lemma cases (p : I → Prop)
    (ht : Resonates W (fun i : {i // p i} => u i) (fun i => F i))
    (hf : Resonates W (fun i : {i // ¬p i} => u i) (fun i => F i)) : Resonates W u F := by
  classical
  obtain ⟨c, hc⟩ := ht
  obtain ⟨d, hd⟩ := hf
  refine ⟨fun i => if h : p i then c ⟨i, h⟩ else d ⟨i, h⟩, ?_⟩
  filter_upwards [hc, hd] with _ t f x hx
  obtain ⟨y, wy, sy⟩ := t x hx
  obtain ⟨z, wz, sz⟩ := f x hx
  refine ⟨fun i => if h : p i then y ⟨i, h⟩ else z ⟨i, h⟩, ScaledWeight.cases p ?_ ?_, ?_⟩
  · exact wy.congr (fun i => by rw [_root_.dite_eq_left i.2])
  · exact wz.congr (fun i => by rw [_root_.dite_eq_right i.2])
  · intro i
    dsimp only
    split
    · exact sy _
    · exact sz _

end Resonates

lemma CanRing.self (W : Lat P) : CanRing W W :=
  Resonates.self ..

lemma CanRing.const (h : CanRing W X) (u : I → ℝ) :
    Resonates W u (fun _ => X) :=
  (Resonates.reindex h (fun _ : I => ())).mono (Poly.const _ _)

lemma Resonates.finite [Finite I] (h : ∀ i, CanRing W (F i)) : Resonates W u F := by
  classical
  have aux (s : Finset I) : Resonates W (fun i : {i // i ∈ s} => u i) (fun i => F i) := by
    induction s using Finset.induction_on with
    | empty =>
      have : IsEmpty {i // i ∈ (∅ : Finset I)} :=
        ⟨fun i => Finset.notMem_empty _ i.2⟩
      exact empty
    | @insert i s _ ih =>
      apply cases (fun j => j.1 = i)
      · exact ((h i).const _).congr (fun j => congrArg F j.2.symm)
      · let r : {j : {j // j ∈ insert i s} // j.1 ≠ i} → {j // j ∈ s} :=
          fun j => ⟨j.1, (Finset.mem_insert.mp j.1.2).resolve_left j.2⟩
        exact ih.reindex r
  let := Fintype.ofFinite I
  exact (aux Finset.univ).reindex (fun i => ⟨i, Finset.mem_univ i⟩)

end BSD.P4.EchoChamber

end OAI.NumberTheory.BirchSwinnertonDyer
