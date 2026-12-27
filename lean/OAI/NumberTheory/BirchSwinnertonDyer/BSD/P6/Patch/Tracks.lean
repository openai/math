module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ThinBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Density

/-! # Transfer lemmas and small-thin functions -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Topology Filter Common

section

theorem haze_exists {X : ℕ → Type*} [∀ n, Nonempty (X n)] {P : ∀ n, X n → Prop} :
    (∀ᶠ n in haze, ∃ x, P n x) ↔ ∃ x : ∀ n, X n, ∀ᶠ n in haze, P n (x n) := by
  refine ⟨fun h => ⟨fun n => Classical.epsilon (P n), h.mono fun _ => Classical.epsilon_spec⟩, ?_⟩
  rintro ⟨x,h⟩
  exact h.mono fun _ hn => ⟨_,hn⟩

theorem haze_forall {X : ℕ → Type*} [∀ n, Nonempty (X n)] {P : ∀ n, X n → Prop} :
    (∀ᶠ n in haze, ∀ x, P n x) ↔ ∀ x : ∀ n, X n, ∀ᶠ n in haze, P n (x n) := by
  rw [← not_iff_not]
  simp only [not_forall, ← Ultrafilter.eventually_not]
  exact haze_exists

theorem transfer_forall {X : ℕ → Type*} [∀ n, Nonempty (X n)]
    {P : (∀ n, X n) → Prop} {Q : ∀ n, X n → Prop}
    (h : ∀ x, P x ↔ ∀ᶠ n in haze, Q n (x n)) :
    (∀ x, P x) ↔ ∀ᶠ n in haze, ∀ x, Q n x := by
  rw [haze_forall]
  exact forall_congr' h

theorem transfer_imp {P P' : Prop} {Q Q' : ℕ → Prop}
    (h : P ↔ ∀ᶠ n in haze, Q n) (h' : P' ↔ ∀ᶠ n in haze, Q' n) :
    (P → P') ↔ ∀ᶠ n in haze, Q n → Q' n := by
  rw [Ultrafilter.eventually_imp, h, h']

theorem transfer_of_eventually {P : Prop} {Q : ℕ → Prop} (h : ∀ᶠ n in haze, P ↔ Q n) :
    P ↔ ∀ᶠ n in haze, Q n := by
  exact eventually_const.symm.trans (eventually_congr h)

theorem haze_finite {X : Type*} [Finite X] (f : ℕ → X) :
    ∃ x, ∀ᶠ n in haze, f n = x :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)

theorem haze_finite_set {X : Type*} {s : Set X} (hs : s.Finite) {f : ℕ → X}
    (h : ∀ᶠ n in haze, f n ∈ s) : ∃ x ∈ s, ∀ᶠ n in haze, f n = x := by
  have : Finite s := hs
  obtain ⟨x,hx⟩ : ∃ x : s, ∀ᶠ n in haze, f n = x :=
    Ultrafilter.eventually_exists_iff.mp (h.mono fun n hn => ⟨⟨f n,hn⟩,rfl⟩)
  exact ⟨x,x.prop,hx⟩

end

variable {A B C : Type*}

/-- `w` realizes `f` pointwise on all sequences. -/
def Tracks (f : G → A) (w : ℕ → Γ → A) : Prop :=
  ∀ g, ∀ᶠ n in haze, w n (g n) = f g

def SmallThin (f : G → A) : Prop :=
  ∃ w, Tracks f w ∧ ∀ n, IsLocallyConstant (w n)

variable {f f' : G → A} {g : G → B}
  {w w' : ℕ → Γ → A} {v : ℕ → Γ → B}

namespace Tracks

theorem comp (h : Tracks f w) (k : A → B) :
    Tracks (k ∘ f) (fun n => k ∘ w n) :=
  fun _ => (h _).mono fun _ => congrArg k

theorem const (a : A) : Tracks (fun _ => a) (fun _ _ => a) :=
  fun _ => Eventually.of_forall fun _ => rfl

theorem prodMk (h : Tracks f w) (h' : Tracks g v) :
    Tracks (fun x => (f x, g x)) (fun n y => (w n y, v n y)) :=
  fun _ => ((h _).and (h' _)).mono fun _ hn => Prod.ext hn.1 hn.2

theorem comp₂ (h : Tracks f w) (h' : Tracks g v) (k : A → B → C) :
    Tracks (fun x => k (f x) (g x)) (fun n y => k (w n y) (v n y)) :=
  (h.prodMk h').comp (Function.uncurry k)

theorem pi {ι : Type*} [Finite ι] {D : ι → Type*}
    {f : ∀ i, G → D i} {w : ∀ i, ℕ → Γ → D i} (h : ∀ i, Tracks (f i) (w i)) :
    Tracks (fun x i => f i x) (fun n y i => w i n y) :=
  fun _ => (eventually_all.mpr fun i => h i _).mono fun _ hn => funext hn

theorem blur {r : Γ → A} (h : IsLocallyConstant r) :
    Tracks (r ∘ blur) (fun _ => r) :=
  fun x => (tendsto_blur x).eventually (h.eventually_eq _)

theorem congr (h : Tracks f w) (e : w =ᶠ[haze] w') : Tracks f w' :=
  fun _ => ((h _).and e).mono fun _ hn => hn.2 ▸ hn.1

theorem test (h : Tracks f w) (x : G) (P : A → Prop) :
    P (f x) ↔ ∀ᶠ n in haze, P (w n (x n)) :=
  transfer_of_eventually ((h x).mono fun _ hn => hn ▸ Iff.rfl)

theorem eq (h : Tracks f w) (x : G) (a : A) :
    f x = a ↔ ∀ᶠ n in haze, w n (x n) = a :=
  h.test _ (· = a)

theorem eq_iff (h : Tracks f w) (h' : Tracks f' w') :
    f = f' ↔ w =ᶠ[haze] w' := by
  simp only [EventuallyEq, funext_iff]
  exact transfer_forall fun _ => (h.prodMk h').test _ fun a => a.1 = a.2

theorem quietOn_iff (h : Tracks f w) (S : Finset Tape) (a : A) :
    QuietOn S f a ↔ ∀ᶠ n in haze, Quiet (slice S n) (w n) a :=
  transfer_forall fun _ => transfer_imp Iff.rfl <|
    transfer_forall fun _ => transfer_imp Iff.rfl (h.eq _ _)

theorem decAt_iff (h : Tracks f w) (q : Tape) (P : A → Prop) :
    (∀ x, DecAt q x → P (f x)) ↔
      ∀ᶠ n in haze, ∀ y ∈ (ratPlace (q n)).decomp, P (w n y) :=
  transfer_forall fun _ => transfer_imp Iff.rfl (h.test _ _)

theorem inertia_iff (h : Tracks f w) (q : Tape) (P : A → Prop) :
    (∀ x, Inertia q x → P (f x)) ↔
      ∀ᶠ n in haze, ∀ y ∈ (ratPlace (q n)).inertia, P (w n y) :=
  transfer_forall fun _ => transfer_imp Iff.rfl (h.test _ _)

theorem smallThin (h : Tracks f w) (hw : ∀ᶠ n in haze, IsLocallyConstant (w n)) :
    SmallThin f := by
  classical
  obtain ⟨n,hn⟩ := hw.exists
  refine ⟨fun m => if IsLocallyConstant (w m) then w m else w n, h.congr ?_, ?_⟩
  · exact hw.mono fun _ hm => (_root_.ite_eq_left hm).symm
  · intro m
    dsimp only
    split <;> assumption

end Tracks

theorem exists_tracks [Finite A] (w : ℕ → Γ → A) : ∃ f, Tracks f w :=
  Classical.skolem.mp (fun _ => haze_finite _)

namespace SmallThin

theorem blur {r : Γ → A} (h : IsLocallyConstant r) : SmallThin (r ∘ blur) :=
  ⟨_, .blur h, fun _ => h⟩

theorem const (a : A) : SmallThin (fun _ => a) :=
  ⟨_, .const _, fun _ => .const _⟩

theorem comp (h : SmallThin f) (k : A → B) : SmallThin (k ∘ f) := by
  obtain ⟨w,hw,hc⟩ := h
  exact ⟨_, hw.comp k, fun n => (hc n).comp k⟩

theorem of_comp {k : A → B} (hk : Function.Injective k) (h : SmallThin (k ∘ f)) :
    SmallThin f := by
  have : Nonempty A := ⟨f 1⟩
  rw [← Function.id_comp f, ← (Function.leftInverse_invFun hk).id]
  exact h.comp _

theorem prodMk (h : SmallThin f) (h' : SmallThin g) : SmallThin (fun x => (f x, g x)) := by
  obtain ⟨w,hw,hc⟩ := h
  obtain ⟨v,hv,hd⟩ := h'
  exact ⟨_, hw.prodMk hv, fun n => (hc n).prodMk (hd n)⟩

theorem comp₂ (h : SmallThin f) (h' : SmallThin g) (k : A → B → C) :
    SmallThin (fun x => k (f x) (g x)) :=
  (h.prodMk h').comp (Function.uncurry k)

theorem pi {ι : Type*} [Finite ι] {D : ι → Type*}
    {f : ∀ i, G → D i} (h : ∀ i, SmallThin (f i)) : SmallThin (fun x i => f i x) := by
  choose w hw hc using h
  refine ⟨_, .pi hw, fun n => (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_⟩
  exact (eventually_all.mpr fun i => (hc i n).eventually_eq y).mono fun _ hh => funext hh

theorem pre (h : SmallThin f) (u : ℕ → Γ → Γ) (hu : ∀ n, Continuous (u n)) :
    SmallThin (fun x => f (fun n => u n (x n))) := by
  obtain ⟨w,hw,hc⟩ := h
  exact ⟨fun n => w n ∘ u n, fun _ => hw _, fun n => (hc n).comp_continuous (hu n)⟩

theorem eq_of_eventuallyEq (h : SmallThin f) {x y : G} (he : x =ᶠ[haze] y) :
    f x = f y := by
  obtain ⟨w,hw,_⟩ := h
  exact (hw.eq x (f y)).mpr ((he.and (hw y)).mono fun _ hn => hn.1 ▸ hn.2)

/-- A small-thin homomorphism can be tracked by locally constant homomorphisms. -/
theorem exists_hom [Monoid A] {ρ : G →* A} (h : SmallThin ρ) :
    ∃ σ : ℕ → Γ →* A, Tracks ρ (fun n => σ n) ∧ ∀ n, IsLocallyConstant (σ n) := by
  obtain ⟨w,hw,hc⟩ := h
  let X := {m : Γ →* A // IsLocallyConstant m}
  have : Nonempty X := ⟨⟨1, .const _⟩⟩
  have hm : ∀ᶠ n in haze, ∀ x y, w n (x * y) = w n x * w n y := by
    rw [haze_forall]
    intro x
    rw [haze_forall]
    intro y
    filter_upwards [hw x, hw y, hw (x*y)] with n hx hy hxy
    rw [hx, hy, ← map_mul]
    exact hxy
  have he : ∀ᶠ n in haze, ∃ m : X, w n = m.val := by
    filter_upwards [hm, (hw.eq 1 1).mp (map_one _)] with n hn hn1
    exact ⟨⟨⟨⟨w n, hn1⟩, hn⟩,hc n⟩,rfl⟩
  obtain ⟨σ,hσ⟩ := haze_exists.mp he
  exact ⟨fun n => (σ n).1, hw.congr hσ, fun n => (σ n).2⟩

end SmallThin

/-- Boxes modulo eventuality. Note each set in `fine x` contains *all* sequences
eventually equal to x. -/
def fine (x : G) : Filter G where
  sets := {s | ∃ u : ℕ → Set Γ, (∀ n, u n ∈ 𝓝 (x n)) ∧
    ∀ y : G, (∀ᶠ n in haze, y n ∈ u n) → y ∈ s}
  univ_sets := ⟨fun _ => Set.univ, fun _ => univ_mem, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨u,hu,hs⟩ e
    exact ⟨u,hu,fun y hy => e (hs y hy)⟩
  inter_sets := by
    rintro _ _ ⟨u,hu,hs⟩ ⟨v,hv,ht⟩
    exact ⟨fun n => u n ∩ v n, fun n => inter_mem (hu n) (hv n), fun y hy =>
      ⟨hs y (hy.mono fun _ => And.left), ht y (hy.mono fun _ => And.right)⟩⟩

theorem eventually_fine {x : G} {P : G → Prop} :
    (∀ᶠ y in fine x, P y) ↔ ∃ u : ℕ → Set Γ, (∀ n, u n ∈ 𝓝 (x n)) ∧
      ∀ y : G, (∀ᶠ n in haze, y n ∈ u n) → P y := Iff.rfl

theorem pure_le_fine {x y : G} (h : y =ᶠ[haze] x) : pure y ≤ fine x := by
  rintro s ⟨u,hu,hs⟩
  exact hs y (h.mono fun n hn => hn ▸ mem_of_mem_nhds (hu n))

instance (x : G) : (fine x).NeBot := neBot_of_le (pure_le_fine .rfl)

instance (x : G) : CountableInterFilter (fine x) where
  countable_sInter_mem S hSc hS := by
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨s,rfl⟩ := hSc.exists_eq_range hs
    choose u hu ht using fun i => hS _ ⟨i,rfl⟩
    refine ⟨fun n => ⋂ i ∈ Finset.range n, u i n,
      fun n => (biInter_finset_mem _).mpr fun _ _ => hu _ _, ?_⟩
    intro y hy
    rw [Set.mem_sInter]
    rintro _ ⟨i,rfl⟩
    apply ht i y
    filter_upwards [hy, (eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop]
      with n hn hi
    exact Set.mem_iInter₂.mp hn i (Finset.mem_range.mpr hi)

theorem SmallThin.fine (h : SmallThin f) (x : G) :
    ∀ᶠ y in fine x, f y = f x := by
  obtain ⟨w,hw,hc⟩ := h
  exact ⟨fun n => {y | w n y = w n (x n)}, fun _ => (hc _).eventually_eq _,
    fun y hy => (hw.eq y _).mpr ((hy.and (hw x)).mono fun _ hn => hn.1.trans hn.2)⟩

theorem fine_blur (x : G) : ∀ᶠ y in fine x, blur y = blur x := by
  have e : ∀ᶠ y in fine x, ∀ a, blur y a = blur x a :=
    eventually_countable_forall.mpr fun _ =>
      (SmallThin.blur ((IsLocallyConstant.iff_eventually_eq _).mpr fun _ =>
        gal_eventually_eq _ _)).fine x
  exact e.mono fun _ => AlgEquiv.ext

/-- If X is finite and bijects (via the relation `r`) with the ultraproduct of Y,
cardinalities agree eventually. -/
theorem transfer_card {X : Type*} [Finite X] {Y : ℕ → Type*} [∀ n, Nonempty (Y n)]
    (r : X → (∀ n, Y n) → Prop)
    (hX : ∀ x, ∃ y, r x y) (hY : ∀ y, ∃ x, r x y)
    (he : ∀ ⦃x x' y y'⦄, r x y → r x' y' → (x = x' ↔ ∀ᶠ n in haze, y n = y' n)) :
    ∀ᶠ n in haze, Nat.card X = Nat.card (Y n) := by
  choose u hu using hX
  have hinj : ∀ᶠ n in haze, ∀ x x', u x n = u x' n → x = x' := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun x' => ?_
    rw [Ultrafilter.eventually_imp, eventually_const]
    exact (he (hu x) (hu x')).mpr
  have hsurj : ∀ᶠ n in haze, ∀ y, ∃ x, u x n = y := by
    rw [haze_forall]
    intro y
    obtain ⟨x,hx⟩ := hY y
    exact ((he (hu x) hx).mp rfl).mono fun _ hn => ⟨x,hn⟩
  filter_upwards [hinj, hsurj] with n hi hs
  exact Nat.card_congr (Equiv.ofBijective (fun x => u x n) ⟨fun x x' => hi x x', hs⟩)


/-- Patch version of Frobenius density. -/
theorem fine_frob {x : G} {P : G → Prop} (h : ∀ᶠ y in fine x, P y) (S : Finset Tape) :
    ∃ q, Moving q ∧ Away q S ∧ ∃ u : G, P (u * frob q * u⁻¹) := by
  obtain ⟨s,hs,hP⟩ := h
  have key (n : ℕ) : ∃ p : Primes, ∃ u : Γ, n < p.val ∧ p ∉ slice S n ∧
      u * (ratPlace p).arithFrob * u⁻¹ ∈ s n := by
    have he : ∀ᶠ p : Primes in cofinite, n < p.val :=
      (Subtype.val_injective.tendsto_cofinite).eventually
        (by rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop n)
    have hf := Modular.frequent_frob (P := fun y => y ∈ s n) (hs n)
    obtain ⟨p,⟨u,hu⟩,hp,hn⟩ :=
      (hf.and_eventually (he.and (slice S n).eventually_cofinite_notMem)).exists
    exact ⟨p,u,hp,hn,hu⟩
  choose q u hq hn hu using key
  refine ⟨q, moving_iff.mpr ?_, Eventually.of_forall hn, u, hP _ (Eventually.of_forall hu)⟩
  intro p
  filter_upwards [(eventually_ge_atTop p.val).filter_mono Nat.hyperfilter_le_atTop] with n he
  exact fun e => (he.trans_lt (hq n)).ne (congrArg Subtype.val e.symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
