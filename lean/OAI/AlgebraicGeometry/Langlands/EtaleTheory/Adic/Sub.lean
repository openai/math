module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub

/-! # Subobjects of adic systems -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic

open CategoryTheory

variable {ℓ : ℕ} {S : Site} {X Y : Spc} {A B C : Adic ℓ S X}

/-- Subsystem. -/
@[ext]
structure Subsystem (A : Adic ℓ S X) where
  sub (n) : (A.obj n).Subsheaf
  closed (n p) : ∀ x ∈ (sub (n+1)).pt p, (A.step n).pt p x ∈ (sub n).pt p

namespace Subsystem

variable (M : A.Subsystem)

@[instance_reducible]
def obj : Adic ℓ S X where
  obj n := (M.sub n).obj
  step n := (M.sub n).lift ((A.step n).comp (M.sub _).ι) fun p x => M.closed n p x.1 x.2
  killed n := (A.killed n).of_injective (M.sub n).injective

def ι : M.obj.Hom A where
  app n := (M.sub n).ι
  comm _ := rfl

lemma injective : M.ι.Injective := fun n => (M.sub n).injective

@[instance_reducible]
def quot : Adic ℓ S X where
  obj n := (M.sub n).quot
  step n := {
    pt := fun p => QuotientAddGroup.map _ _ _ (M.closed n p)
    mem := fun h => (M.sub (n+1)).surjective.check
      (H := (M.sub n).quot) (fun p => QuotientAddGroup.map _ _ _ (M.closed n p))
      (fun _ _ hx => (M.sub n).π.mem ((A.step n).mem hx)) h
  }
  killed n := (A.killed n).of_surjective (M.sub n).surjective

def π : A.Hom M.quot where
  app n := (M.sub n).π
  comm _ := rfl

lemma surjective : M.π.Surjective := fun n => (M.sub n).surjective

lemma ses : SES M.ι M.π := fun n => (M.sub n).ses

@[instance_reducible]
def pull (u : Y ⟶ X) : (A.pull u).Subsystem where
  sub n := (M.sub n).pull u
  closed n p := M.closed n (p.map u)

end Subsystem

namespace Hom

variable (f : A.Hom B)

@[instance_reducible]
def ker : A.Subsystem where
  sub n := (f.app n).ker
  closed n p x h := (f.comm_pt n p x).symm.trans ((congrArg _ h).trans (map_zero _))

@[instance_reducible]
def range : B.Subsystem where
  sub n := (f.app n).range
  closed n p := by rintro _ ⟨x,rfl⟩; exact ⟨_, (f.comm_pt n p x).symm⟩

def factor : A.Hom f.range.obj where
  app n := (f.app n).factor
  comm n := by ext p x; apply Subtype.ext; exact f.comm_pt n p x

lemma comp_factor : f.range.ι.comp f.factor = f := rfl

lemma factor_surjective : f.factor.Surjective := fun n => (f.app n).factor_surjective

lemma ses_factor : SES f.ker.ι f.factor := fun n => (f.app n).ses_factor

lemma exact_ker : Exact f.ker.ι f :=
  fun _ _ _ => ⟨fun h => ⟨⟨_,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩

lemma exact_quot : Exact f f.range.π :=
  fun _ _ _ => QuotientAddGroup.eq_zero_iff _
variable {f}

lemma Injective.lift (hf : f.Injective) (g : C.Hom B)
    (h : ∀ n p x, (g.app n).pt p x ∈ Set.range ((f.app n).pt p)) :
    ∃ i : C.Hom A, f.comp i = g := by
  choose i e using fun n => (hf n).lift _ (h n)
  refine ⟨⟨i, ?_⟩, Hom.ext (funext e)⟩
  have v n p x : (f.app n).pt p ((i n).pt p x) = (g.app n).pt p x :=
    congrArg (fun j => j.pt p x) (e n)
  intro n
  ext p x
  apply hf n p
  simp only [Sh.Hom.comp_pt, AddMonoidHom.comp_apply]
  rw [← comm_pt,v,v,comm_pt]

lemma Surjective.desc (hf : f.Surjective) (g : A.Hom C)
    (h : ∀ n p x, (f.app n).pt p x = 0 → (g.app n).pt p x = 0) :
    ∃ i : B.Hom C, i.comp f = g := by
  choose i e using fun n => (hf n).desc _ (h n)
  refine ⟨⟨i, ?_⟩, Hom.ext (funext e)⟩
  have v n p x : (i n).pt p ((f.app n).pt p x) = (g.app n).pt p x :=
    congrArg (fun j => j.pt p x) (e n)
  intro n
  ext p x
  obtain ⟨x,rfl⟩ := hf _ p x
  simp [v,comm_pt]

end Hom
namespace Exact

variable {f : A.Hom B} {g : B.Hom C} (s : Exact f g)
include s

lemma range_eq_ker : f.range = g.ker :=
  Subsystem.ext (funext fun n => Sh.Subsheaf.ext (funext fun p =>
    AddSubgroup.ext fun x => (s n p x).symm))

lemma short : SES f.range.ι g.factor := by rw [s.range_eq_ker]; exact g.ses_factor

end Exact

namespace SES

variable {f : A.Hom B} {g : B.Hom C} (s : SES f g)
include s

lemma inj : f.Injective := fun n p => (s n p).1
lemma surj : g.Surjective := fun n p => (s n p).3
lemma exact : Exact f g := fun n p => (s n p).2

end SES

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic
