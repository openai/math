module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Numeric
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
open Common Function
open _root_.CategoryTheory CategoryTheory Limits

namespace Bridge
variable {C : Type*} [Category* C] [Abelian C]
    {L X Y Z X' Y' Z' : C}

section
variable {i : X ⟶ Y} {o : Y ⟶ Z} {l : L ⟶ X}
    {q : X ⟶ X'} {b : Y ⟶ Y'}
    (e : IsSES i o)
    (x : ExactPair l q) [Epi q]
    (y : ExactPair (l ≫ i) b) [Epi b]

include e x y in
lemma ses {i' : X' ⟶ Y'} {o' : Y' ⟶ Z}
    (h : q ≫ i' = i ≫ b) (k : b ≫ o' = o) : IsSES i' o' := by
  have := e.mono
  have w : i' ≫ o' = 0 := by
    rw [← cancel_epi q, ← Category.assoc, h, Category.assoc, k, e.zero, comp_zero]
  refine ⟨⟨w, (ShortComplex.exact_iff_exact_up_to_refinements _).mpr ?_⟩,
    Preadditive.mono_of_cancel_zero _ ?_, ?_⟩
  · intro V t ht
    obtain ⟨V', π, hπ, g, hg⟩ := surjective_up_to_refinements_of_epi b t
    have hz : g ≫ o = 0 := by
      rw [← k, ← Category.assoc, ← hg, Category.assoc, ht, comp_zero]
    exact ⟨_, π, hπ, e.lift g hz ≫ q, by
      rw [hg, Category.assoc, h, e.lift_f_assoc]⟩
  · intro V t ht
    obtain ⟨V', π, hπ, g, hg⟩ := surjective_up_to_refinements_of_epi q t
    have hz : (g ≫ i) ≫ b = 0 := by
      rw [Category.assoc, ← h, ← Category.assoc, ← hg, Category.assoc, ht, comp_zero]
    obtain ⟨V'', σ, hσ, r, hr⟩ := y.exact.exact_up_to_refinements (g ≫ i) hz
    have a : σ ≫ g = r ≫ l := by
      rw [← cancel_mono i, Category.assoc, hr, Category.assoc]
    rw [← cancel_epi π, hg, ← cancel_epi σ, ← Category.assoc, a, Category.assoc, x.zero]
    simp
  · have : Epi (b ≫ o') := k.symm ▸ e.epi
    exact epi_of_epi b _

end

variable {i : X ⟶ Y} {o : Y ⟶ Z} {i' : X' ⟶ Y'} {o' : Y' ⟶ Z'}
    (e : IsSES i o) (e' : IsSES i' o')
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (h : i ≫ b = a ≫ i') (k : b ≫ o' = o ≫ c)

include e e' h k

lemma kernel [Mono c] {f : L ⟶ X} (g : ExactPair f a) : ExactPair (f ≫ i) b := by
  have := e'.mono
  refine ⟨by rw [Category.assoc, h, ← Category.assoc, g.zero, zero_comp],
    (ShortComplex.exact_iff_exact_up_to_refinements _).mpr ?_⟩
  dsimp only
  intro V t ht
  have z : t ≫ o = 0 := by
    rw [← cancel_mono c, Category.assoc, ← k, ← Category.assoc, ht, zero_comp, zero_comp]
  have z' : e.lift t z ≫ a = 0 := by
    rw [← cancel_mono i', Category.assoc, ← h, e.lift_f_assoc, ht]
    exact (zero_comp).symm
  obtain ⟨V', π, hπ, r, hr⟩ := g.exact.exact_up_to_refinements _ z'
  exact ⟨V', π, hπ, r, by rw [← Category.assoc, ← hr, Category.assoc, e.lift_f]⟩

lemma cokernel [Epi a] {f : Z' ⟶ L} (g : ExactPair c f) : ExactPair b (o' ≫ f) :=
  (kernel e'.op e.op (b := b.op) (c := a.op)
    (congrArg Quiver.Hom.op k) (congrArg Quiver.Hom.op h) g.op).unop

end Bridge

variable {p : Nat.Primes} {A T : Type} [AddCommGroup A] [AddCommGroup T]

abbrev boxMod (p : Nat.Primes) (A : Type) [AddCommGroup A] (j : ℕ) :=
  ModuleCat.of ℤ (ModPow p j A)

abbrev boxT (p : Nat.Primes) (T : Type) [AddCommGroup T] (j : ℕ) :=
  ModuleCat.of ℤ (layer p T j)

abbrev hit (p : Nat.Primes) {d : ℕ} (x : Fin d → A) (j : ℕ) :
    Labels p j d ⟶ boxMod p A j :=
  arrow (marks p j x)

abbrev modQ (p : Nat.Primes) {d : ℕ} (x : Fin d → A) (j : ℕ) :
    boxMod p A j ⟶ boxMod p (gap x) j :=
  arrow (right p j (generated x))

lemma pairQ (p : Nat.Primes) {d : ℕ} (x : Fin d → A) (j : ℕ) :
    ExactPair (hit p x j) (modQ p x j) := by
  apply ExactPair.of_module
  intro a
  change right p j (generated x) a = 0 ↔ a ∈ (marks p j x).range
  rw [marks_range]
  exact exact p j (generated x) a

instance epi_modQ (p : Nat.Primes) {d : ℕ} (x : Fin d → A) (j : ℕ) :
    Epi (modQ p x j) :=
  (ModuleCat.epi_iff_surjective _).mpr (ModPow.map_surjective p j _ (generated x).mkQ_surjective)

namespace Sequences

variable (s : Sequences p A T)

abbrev first (j : ℕ) : boxMod p A j ⟶ s.sel j := arrow (s.points j)
abbrev last (j : ℕ) : s.sel j ⟶ boxT p T j := arrow (s.obs j)

lemma ses (j : ℕ) : IsSES (s.first j) (s.last j) :=
  IsSES.of_module (s.inj j) (s.ex j) (s.surj j)

abbrev ptUp (p : Nat.Primes) (A : Type) [AddCommGroup A] {i j : ℕ} (h : i ≤ j) :
    boxMod p A i ⟶ boxMod p A j := arrow (asc p A h)
abbrev ptDown (p : Nat.Primes) (A : Type) [AddCommGroup A] {i j : ℕ} (h : i ≤ j) :
    boxMod p A j ⟶ boxMod p A i := arrow (ModPow.desc h).toAddMonoidHom

abbrev obsUp (p : Nat.Primes) (T : Type) [AddCommGroup T] {i j : ℕ} (h : i ≤ j) :
    boxT p T i ⟶ boxT p T j := arrow (AddSubgroup.inclusion (mono_ntors T p h))
abbrev obsDown (p : Nat.Primes) (T : Type) [AddCommGroup T] {i j : ℕ} (h : i ≤ j) :
    boxT p T j ⟶ boxT p T i := arrow (drop p T h)

instance epi_ptDown {i j : ℕ} (h : i ≤ j) : Epi (ptDown p A h) :=
  (ModuleCat.epi_iff_surjective _).mpr (ModPow.desc_surjective h)

instance mono_obsUp {i j : ℕ} (h : i ≤ j) : Mono (obsUp p T h) :=
  (ModuleCat.mono_iff_injective _).mpr (Set.inclusion_injective (mono_ntors T p h))

/-- One-directional arrow on Selmer. -/
structure Pass (i j : ℕ) where
  left (B : Type) [AddCommGroup B] : boxMod p B i ⟶ boxMod p B j
  mid : s.sel i ⟶ s.sel j
  right : boxT p T i ⟶ boxT p T j
  first : s.first i ≫ mid = left A ≫ s.first j
  last : mid ≫ s.last j = s.last i ≫ right
  natural {d : ℕ} (x : Fin d → A) :
    modQ p x i ≫ left (gap x) = left A ≫ modQ p x j

/-- Data on sequences for recovering elementary divisors.
(We don't need any relations between arrows.) -/
structure Steps where
  up {i j : ℕ} : i ≤ j → (s.sel i ⟶ s.sel j)
  down {i j : ℕ} : i ≤ j → (s.sel j ⟶ s.sel i)
  up_pt {i j} (h : i ≤ j) : s.first i ≫ up h = ptUp p A h ≫ s.first j
  down_pt {i j} (h : i ≤ j) : s.first j ≫ down h = ptDown p A h ≫ s.first i
  up_obs {i j} (h : i ≤ j) : up h ≫ s.last j = s.last i ≫ obsUp p T h
  down_obs {i j} (h : i ≤ j) : down h ≫ s.last i = s.last j ≫ obsDown p T h

variable {s} (g : s.Steps)

abbrev Steps.rise {i j} (h : i ≤ j) : s.Pass i j where
  left B _ := ptUp p B h
  mid := g.up h
  right := obsUp p T h
  first := g.up_pt h
  last := g.up_obs h
  natural x := by
    apply ConcreteCategory.hom_ext
    intro z
    change asc p _ h (right p i (generated x) z) =
      right p j (generated x) (asc p _ h z)
    induction z using ModPow.induction_on with | _ a =>
    rw [right_mk, asc_mk, asc_mk, right_mk, map_nsmul (generated x).mkQ]

abbrev Steps.fall {i j} (h : i ≤ j) : s.Pass j i where
  left B _ := ptDown p B h
  mid := g.down h
  right := obsDown p T h
  first := g.down_pt h
  last := g.down_obs h
  natural x := ConcreteCategory.hom_ext _ _ fun z =>
    ModPow.desc_map h (generated x).mkQ.toAddMonoidHom z

end Sequences

namespace Screen

open Sequences

variable {s : Sequences p A T}
    {C : Type*} [Category* C] [Abelian C] (D : Screen s C)
    {d : ℕ} (x : Fin d → A)

def sk (j : ℕ) : D.W.obj (s.sel j) ⟶ D.B j x :=
  (D.iso j).hom ≫ cokernel.π _

lemma sk_pair (j : ℕ) : ExactPair (D.W.map (s.tuple j x)) (D.sk x j) := by
  refine (ExactPair.cokernel (D.tuple j x)).of_iso (Iso.refl _) (D.iso j).symm (Iso.refl _) ?_ ?_
  · simp [tuple]
  · simp [sk]

instance (j : ℕ) : Epi (D.sk x j) := by unfold sk; infer_instance

lemma sk_pair' (j : ℕ) : ExactPair (D.W.map (hit p x j) ≫ D.W.map (s.first j)) (D.sk x j) := by
  rw [← Functor.map_comp]
  exact D.sk_pair x j

def pt (j : ℕ) : D.W.obj (boxMod p (gap x) j) ⟶ D.B j x :=
  ((pairQ p x j).map D.W).desc (D.W.map (s.first j) ≫ D.sk x j)
    (by rw [← Category.assoc, (D.sk_pair' x j).zero])

@[reassoc] lemma modQ_pt (j : ℕ) :
    D.W.map (modQ p x j) ≫ D.pt x j = D.W.map (s.first j) ≫ D.sk x j :=
  ExactPair.g_desc ..

def obs (j : ℕ) : D.B j x ⟶ D.W.obj (boxT p T j) :=
  (D.sk_pair' x j).desc (D.W.map (s.last j)) (by
    rw [Category.assoc, ((s.ses j).map D.W).zero, comp_zero])

@[reassoc] lemma sk_obs (j : ℕ) :
    D.sk x j ≫ D.obs x j = D.W.map (s.last j) := ExactPair.g_desc ..

lemma ses (j : ℕ) : IsSES (D.pt x j) (D.obs x j) :=
  Bridge.ses ((s.ses j).map D.W) ((pairQ p x j).map D.W) (D.sk_pair' x j)
    (D.modQ_pt x j) (D.sk_obs x j)

instance (j : ℕ) : Mono (D.pt x j) := (D.ses x j).mono
instance (j : ℕ) : Epi (D.obs x j) := (D.ses x j).epi

variable {i j : ℕ} (a : s.Pass i j)

/-- Arrow on the kernel. -/
def kMap : D.K i ⟶ D.K j :=
  (D.iso i).inv ≫ D.W.map a.mid ≫ (D.iso j).hom

/-- Arrow modulo marks. -/
def push : D.B i x ⟶ D.B j x :=
  (D.sk_pair' x i).desc (D.W.map a.mid ≫ D.sk x j) (by
    rw [Category.assoc, ← Category.assoc _ (D.W.map a.mid), ← Functor.map_comp, a.first,
      Functor.map_comp, Category.assoc, ← modQ_pt, ← Category.assoc (D.W.map (a.left A)),
      ← Functor.map_comp, ← a.natural, Functor.map_comp, Category.assoc, ← Category.assoc,
      ((pairQ p x i).map D.W).zero, zero_comp])

@[reassoc] lemma sk_push :
    D.sk x i ≫ D.push x a = D.W.map a.mid ≫ D.sk x j := ExactPair.g_desc ..

lemma π_push :
    cokernel.π _ ≫ D.push x a = D.kMap a ≫ cokernel.π _ := by
  rw [← cancel_epi (D.iso i).hom, kMap]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc]
  exact D.sk_push x a

lemma push_left :
    D.pt x i ≫ D.push x a = D.W.map (a.left (gap x)) ≫ D.pt x j := by
  rw [← cancel_epi (D.W.map (modQ p x i)), modQ_pt_assoc, sk_push,
    ← Category.assoc, ← Functor.map_comp, a.first, Functor.map_comp, Category.assoc,
    ← Category.assoc _ (D.W.map (a.left (gap x))), ← Functor.map_comp,
    a.natural, Functor.map_comp, Category.assoc, modQ_pt]

lemma push_right :
    D.push x a ≫ D.obs x j = D.obs x i ≫ D.W.map a.right := by
  rw [← cancel_epi (D.sk x i), sk_push_assoc, sk_obs, sk_obs_assoc,
    ← Functor.map_comp, a.last, Functor.map_comp]

variable (g : s.Steps)

abbrev up (h : i ≤ j) : D.B i x ⟶ D.B j x := D.push x (g.rise h)
abbrev down (h : i ≤ j) : D.B j x ⟶ D.B i x := D.push x (g.fall h)

lemma kernel_up (h : i ≤ j) {X : C} {f : X ⟶ D.W.obj (boxMod p (gap x) i)}
    (hf : ExactPair f (D.W.map (ptUp p (gap x) h))) :
    ExactPair (f ≫ D.pt x i) (D.up x g h) :=
  Bridge.kernel (D.ses x i) (D.ses x j)
    (c := D.W.map (obsUp p T h))
    (D.push_left x (g.rise h)) (D.push_right x (g.rise h)) hf

lemma cokernel_down (h : i ≤ j) {X : C} {f : D.W.obj (boxT p T i) ⟶ X}
    (hf : ExactPair (D.W.map (obsDown p T h)) f) :
    ExactPair (D.down x g h) (D.obs x i ≫ f) :=
  Bridge.cokernel (D.ses x j) (D.ses x i)
    (a := D.W.map (ptDown p (gap x) h))
    (D.push_left x (g.fall h)) (D.push_right x (g.fall h)) hf

end Screen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
