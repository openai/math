module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawCart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sub

/-!
# Existence of raw pushforward

Construct on skyscrapers; use a presentation as a kernel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box
namespace PushImpl

/-! ## Regrouping skyscraper data in fibers -/

section

variable {X Y : Type} (f : Y → X) (T : X → DG) (S : Y → DG)


def scatter :
    (DG.prodAll fun x ↦ (T x).iHom (fan f S x)).Hom
      (DG.prodAll fun y ↦ (T (f y)).iHom (S y)) :=
  DG.prodAll.lift fun y ↦
    ((DG.prodAll.eval _ (f y)).uncurry.post (fan.coord (f := f) (S := S) y rfl)).curry

theorem scatter_apply (m y a) :
    scatter f T S m y a = m (f y) a ⟨y,rfl⟩ := rfl

def collect :
    (DG.prodAll fun y ↦ (T (f y)).iHom (S y)).Hom
      (DG.prodAll fun x ↦ (T x).iHom (fan f S x)) :=
  DG.prodAll.lift fun _ ↦
    (DG.prodAll.liftPair fun j ↦
      (DG.iHom.eval _ _).comp (DG.prodAll.eval _ j.val) (alongDG T j.property.symm)).curry

theorem scatter_bijective : Function.Bijective (scatter f T S) := by
  refine ⟨fun _ _ h ↦ ?_, fun w ↦ ⟨collect f T S w, rfl⟩⟩
  ext x a ⟨y,e⟩
  subst x
  exact DFunLike.congr_fun (DFunLike.congr_fun h y) a

end

variable {X Y : Land} {f : Y ⟶ X}

/-- Existence predicate. -/
def Has (f : Y ⟶ X) (B : Box Y) : Prop :=
  ∃ (A : Box X) (e : (pull f A).raw B), RawCart f e

theorem sky_has (f : Y ⟶ X) (S : Y.Pt → DG) (b : FamBdd S) :
    Has f (sky S b) := by
  let R := fan f S
  have a : FamBdd R := b.imp fun _ h _ ↦ DG.prodAll.ge fun _ ↦ h _
  let s : ∀ y, ((sky R a).stalk (f y)).Hom (S y) :=
    fun y ↦ (fan.coord (f := f) (S := S) y rfl).comp (skyEval R a (f y))
  let e : (pull f (sky R a)).raw (sky S b) := skyLiftHom S b s
  refine ⟨_,e,closed_skyLiftHom .., fun C ↦ ((skyAdj_bijective S b).of_comp_iff' _).mp ?_⟩
  have h (u : C.raw (sky R a)) :
      skyAdj S b (e.comp (rp f u)) = scatter f C.stalk S (skyAdj R a u) := by
    ext y z
    erw [skyAdj_apply, scatter_apply, skyAdj_apply]
    exact skyEval_liftHom (A := pull f (sky R a)) S b s y (u (f y) z)
  rw [Function.comp_def, funext h]
  exact (scatter_bijective f _ S).comp (skyAdj_bijective R a)

/-! ## Kernels -/

section

variable {A₀ A₁ A₂ : Box X} {u : A₀.raw A₁} {v : A₁.raw A₂}
variable {B₀ B₁ B₂ : Box Y} {r : B₀.raw B₁} {s : B₁.raw B₂}
variable {e₁ : (pull f A₁).raw B₁} {e₂ : (pull f A₂).raw B₂}

/-- A pair of kernel forks, and a raw cartesian arrow between them on the
non-kernel objects: extend to the kernel object. -/
theorem extend (du : u.Closed 0) (mu : u.Monic) (a : u.Exact v)
    (dr : r.Closed 0) (mr : r.Monic) (b : r.Exact s)
    (h : RawCart f e₁) (k : RawCart f e₂)
    (sq : s.comp e₁ = e₂.comp (rp f v)) :
    ∃ e : (pull f A₀).raw B₀, RawCart f e ∧ r.comp e = e₁.comp (rp f u) := by
  have z : s.comp (e₁.comp (rp f u)) = 0 := by
    rw [← raw.comp_assoc, sq, raw.comp_assoc, ← raw.rp_comp, a.zero, map_zero, raw.comp_zero]
  obtain ⟨e, l⟩ := b.exists_lift mr dr.deg z
  refine ⟨e, ⟨mr.closed₀ dr (l.symm ▸ h.closed.comp_left (du.rp f)), ?_⟩, l⟩
  intro C
  have nat (w : C.raw A₀) : e₁.comp (rp f (u.comp w)) = r.comp (e.comp (rp f w)) := by
    rw [raw.rp_comp, ← raw.comp_assoc, ← l, raw.comp_assoc]
  constructor
  · intro w w' eq
    dsimp only at eq
    exact mu.cancel (h.cancel (by rw [nat, nat, eq]))
  · intro t
    let x := h.lift (r.comp t)
    have p : e₁.comp (rp f x) = r.comp t := h.fac _
    have q : v.comp x = 0 := k.cancel (by
      rw [raw.rp_comp, ← raw.comp_assoc, ← sq, raw.comp_assoc, p,
        ← raw.comp_assoc, b.zero, raw.zero_comp, map_zero, raw.comp_zero])
    obtain ⟨w, hw⟩ := a.exists_lift mu du.deg q
    exact ⟨w, mr.cancel (by rw [← nat, hw, p])⟩

theorem of_kernel (dr : r.Closed 0) (mr : r.Monic) (ds : s.Closed 0)
    (b : r.Exact s) (h₁ : Has f B₁) (h₂ : Has f B₂) :
    Has f B₀ := by
  obtain ⟨_,e₁,h⟩ := h₁
  obtain ⟨_,_,k⟩ := h₂
  have d := k.closed_lift (ds.comp_left h.closed)
  obtain ⟨_,w,-⟩ := extend d.ker.closed_ι d.ker.monic_ι d.exact_ker
    dr mr b h k (k.fac (s.comp e₁)).symm
  exact ⟨_,_,w⟩

end

theorem enough (h : ∀ B : Box Y, ∃ (C : Box Y) (u : B.raw C), u.Closed 0 ∧ u.Monic ∧ Has f C)
    (B : Box Y) : Has f B := by
  obtain ⟨_,_,dr,mr,h₁⟩ := h B
  obtain ⟨_,s,ds,ms,h₂⟩ := h dr.range.quot
  exact of_kernel dr mr (ds.comp_left dr.range.closed_π)
    (fun y ↦ (dr.exact_range y).comp_injective (s y) (ms y) (map_zero _)) h₁ h₂

end PushImpl

theorem exists_rawCart_impl {X Y : Land} (f : Y ⟶ X) (B : Box Y) :
    ∃ (A : Box X) (e : (pull f A).raw B), RawCart f e :=
  PushImpl.enough (fun C ↦
    ⟨_, _, closed_skyUnit C, monic_skyUnit C, PushImpl.sky_has f _ _⟩) B

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
