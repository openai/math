module

public import OAI.NumberTheory.Langlands.Duality.EulerLattice
public import OAI.NumberTheory.Langlands.FRep.Perm
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-! Some reduction mod p constructors. -/

public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Duality

open Function
open FRep

variable {G : Type} [Group G]

section

variable {k : Type} [Field k] {δ : FRep k G → ℤ}

theorem IsAdditive.prod (h : IsAdditive δ) (X Y : FRep k G) : δ (X.prod Y) = δ X + δ Y := by
  apply h
  refine ⟨inl X Y, snd X Y, ?_, fun y => ⟨(0,y), rfl⟩, ?_⟩
  · exact fun _ _ e => congrArg Prod.fst e
  · rintro ⟨x,y⟩
    exact ⟨fun e => ⟨x, Prod.ext rfl e.symm⟩, fun ⟨_, e⟩ => congrArg Prod.snd e.symm⟩

theorem IsAdditive.zero (h : IsAdditive δ) : δ 0 = 0 := h.zero_of_subsingleton 0

end

namespace ModSeq

variable {p : ℕ} [Fact p.Prime]
variable {δ : FRep (ZMod p) G → ℤ}
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable {σ : G → A → A} {τ : G → B → B}

private theorem prodExact {X Y Z X' Y' Z' : Type} [Zero Z] [Zero Z']
    {f : X → Y} {g : Y → Z} {f' : X' → Y'} {g' : Y' → Z'}
    (h : Exact f g) (h' : Exact f' g') : Exact (Prod.map f f') (Prod.map g g') := by
  rintro ⟨x,y⟩
  change (g x, g' y) = (0, 0) ↔ _
  simp [h x, h' y, Set.mem_range]

def prod (s : ModSeq p σ) (t : ModSeq p τ) : ModSeq p (fun g => Prod.map (σ g) (τ g)) where
  tor := s.tor.prod t.tor
  red := s.red.prod t.red
  ι := s.ι.prodMap t.ι
  π := s.π.prodMap t.π
  inj := s.inj.prodMap t.inj
  surj := s.surj.prodMap t.surj
  exactTor := prodExact s.exactTor t.exactTor
  exactRed := prodExact s.exactRed t.exactRed
  tor_eqv g _ := Prod.ext (s.tor_eqv g _) (t.tor_eqv g _)
  red_eqv g _ := Prod.ext (s.red_eqv g _) (t.red_eqv g _)

theorem index_prod (hδ : IsAdditive δ) (s : ModSeq p σ) (t : ModSeq p τ) :
    (s.prod t).index δ = s.index δ + t.index δ := by simp [index, prod, hδ.prod]; omega


private def torFree (X : FRep (ZMod p) G) (f : A →+ X)
    (h : ∀ x, p • x = 0 → x = (0 : A)) (h0 : ∀ g, σ g 0 = 0)
    (he : Exact (p • ·) f) (hs : Surjective f)
    (heq : ∀ g x, f (σ g x) = X.ρ g (f x)) :
    ModSeq p σ where
  tor := 0
  red := X
  ι := 0
  π := f
  inj _ _ _ := Subsingleton.elim ..
  surj := hs
  exactTor x := ⟨fun hx => ⟨0, (h x hx).symm⟩, by rintro ⟨_,rfl⟩; simp⟩
  exactRed := he
  tor_eqv g _ := (h0 g).symm
  red_eqv := heq

variable (p) in
structure RankOneReduction (A : Type) [AddCommGroup A] where
  f : A →+ ZMod p
  ker : ∀ x : A, p • x = 0 → x = 0
  exact : Exact (p • ·) f
  surj : Surjective f

variable (p) in
def intRed : RankOneReduction p ℤ where
  f := (Int.castRingHom _).toAddMonoidHom
  ker := by simp [NeZero.ne p]
  exact x := by
    change (x : ZMod p) = 0 ↔ ∃ y, p • y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_def]
    simp [eq_comm]
  surj := ZMod.intCast_surjective


variable (G)

variable (p) in
def integer : ModSeq p (fun _ : G => @id ℤ) :=
  torFree 1 (intRed p).f (intRed p).ker (fun _ => rfl)
    (intRed p).exact (intRed p).surj (fun _ _ => rfl)

variable {G} in
theorem index_integer (hδ : IsAdditive δ) : (integer G p).index δ = δ 1 := by
  change δ 1 - δ 0 = _
  rw [hδ.zero, sub_zero]

variable (I : Type) [Finite I] [MulAction G I]

def permutation (r : RankOneReduction p A) :
    ModSeq p (fun (g : G) (x : I → A) i => x (g⁻¹ • i)) := by
  let f : (I → A) →+ (I → ZMod p) := {
    toFun x i := r.f (x i)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp
  }
  refine torFree (perm (ZMod p) G I) f ?_ (fun _ => rfl) ?_ ?_ (fun _ _ => rfl)
  · exact fun x hx => funext fun i => r.ker _ (congrFun hx i)
  · intro x
    constructor
    · intro hx
      choose y hy using fun i => (r.exact _).mp (congrFun hx i)
      exact ⟨y, funext hy⟩
    · rintro ⟨_,rfl⟩
      exact funext fun _ => r.exact.apply_apply_eq_zero _
  · intro x
    choose y hy using fun i => r.surj (x i)
    exact ⟨y, funext hy⟩

variable {G I}

theorem index_permutation (hδ : IsAdditive δ) (r : RankOneReduction p A) :
    (permutation G I r).index δ = δ (perm (ZMod p) G I) := by
  change δ (perm ..) - δ 0 = _
  rw [hδ.zero, sub_zero]

