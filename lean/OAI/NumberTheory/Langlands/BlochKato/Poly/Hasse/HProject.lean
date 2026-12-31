module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HSeed
public import OAI.NumberTheory.Langlands.CFT.Brauer
public import OAI.NumberTheory.Langlands.FRep.ScalarHom

/-! # Hasse: the Schur obstruction -/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Hasse

open Langlands

open Langlands.CFT

variable {G K L : Type} [Group G] [Field K] [Field L]

structure Project (f : K →+* L) (X : FRep L G) where
  t (a : f.Gal) : X →ₛₗ[a.toRingHom] X
  comm (a g x) : t a (X.ρ g x) = X.ρ g (t a x)
  z : Z2 (unitAct f)
  comp (a b x) : t a (t b x) = (z.val a b : L) • t (a*b) x
  one (x) : t 1 x = x

namespace Project

variable {f : K →+* L} {X : FRep L G} (p : Project f X)

def ob : Br f := H2.mk _ p.z

lemma bij (a) : Bijective (p.t a) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have := congrArg (p.t a⁻¹) h
    rw [p.comp,p.comp,inv_mul_cancel,p.one,p.one] at this
    exact smul_right_injective _ (Units.ne_zero _) this
  · exact ⟨p.t a⁻¹ ((p.z.val a a⁻¹ : L)⁻¹ • y), by
      rw [p.comp,mul_inv_cancel,p.one,smul_smul,mul_inv_cancel₀ (Units.ne_zero _),one_smul]⟩

lemma normalized [Nontrivial X] (a) :
    p.z.val 1 a = 1 ∧ p.z.val a 1 = 1 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  obtain ⟨y,rfl⟩ := (p.bij a).2 x
  constructor
  · apply Units.ext
    apply smul_left_injective L hx
    have e := (p.comp 1 a y).symm
    rw [one_mul] at e
    simpa [p.one] using e
  · apply Units.ext
    apply smul_left_injective L hx
    have e := (p.comp a 1 y).symm
    rw [mul_one] at e
    simpa [p.one] using e

lemma exists_t (a : f.Gal) (h : (X.map a.toRingHom).Iso X) :
    ∃ t : X →ₛₗ[a.toRingHom] X, (∀ g x, t (X.ρ g x) = X.ρ g (t x)) ∧
      Surjective t ∧ (a = 1 → ∀ x, t x = x) := by
  by_cases ha : a = 1
  · subst a
    exact ⟨{ toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      fun _ _ => rfl, surjective_id, fun _ _ => rfl⟩
  obtain ⟨e⟩ := h
  let t := e.toLinearEquiv.toLinearMap.comp (X.toMap a.toRingHom)
  refine ⟨t, fun g x => ?_, e.surjective.comp ?_, fun hh => (ha hh).elim⟩
  · change e (X.toMap _ _) = _
    rw [← FRep.ρ_toMap]
    exact DFunLike.congr_fun (e.isIntertwining' g) _
  · intro y
    induction y using (X.isBC_toMap a.toRingHom).inductionOn with
    | mem => exact ⟨_,rfl⟩
    | add _ _ hx hy =>
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      exact ⟨x+y,map_add _ _ _⟩
    | smul b _ hx =>
      obtain ⟨x,rfl⟩ := hx
      exact ⟨a⁻¹ b • x, by rw [map_smulₛₗ]; simp⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_project [Nontrivial X] (h : ∀ a : f.Gal, (X.map a.toRingHom).Iso X)
    (r : X.homDim X = 1) : Nonempty (Project f X) := by
  choose t ht st ot using fun a => exists_t a (h a)
  obtain ⟨w,hw⟩ := exists_ne (0 : X)
  have law (a b) : ∃ z : Lˣ, ∀ x, t a (t b x) = (z : L) • t (a*b) x := by
    let d := FRep.liftMap (t (a*b)) (ht _)
    have hd : d ≠ 0 := by
      obtain ⟨x,e⟩ := st (a*b) w
      rw [← FRep.liftMap_toMap _ (ht _) x] at e
      intro hz
      unfold d at hz
      rw [hz] at e
      exact hw e.symm
    have span : L ∙ d = ⊤ :=
      (finrank_eq_one_iff_of_nonzero _ hd).mp (((h _).homDim (.refl X)).trans r)
    let u : X →ₛₗ[(a*b).toRingHom] X :=
      { toFun x := t a (t b x)
        map_add' := by simp
        map_smul' := by simp }
    have hu (g x) : u (X.ρ g x) = X.ρ g (u x) := by simp [u,ht]
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (show FRep.liftMap u hu ∈ L ∙ d by rw [span]; trivial)
    have q (x) : t a (t b x) = c • t (a*b) x := by
      change u x = _
      rw [← FRep.liftMap_toMap _ hu, ← hc, ← FRep.liftMap_toMap _ (ht _) x]
      rfl
    have nz : c ≠ 0 := by
      rintro rfl
      obtain ⟨y,ey⟩ := st a w
      obtain ⟨x,ex⟩ := st b y
      exact hw (by rw [← ey,← ex,q, zero_smul])
    exact ⟨.mk0 c nz, q⟩
  choose z hz using law
  refine ⟨⟨t,ht,⟨z,fun a b c => ?_⟩,hz,ot _ rfl⟩⟩
  apply Units.ext
  obtain ⟨x,e⟩ := st (a*(b*c)) w
  apply smul_left_injective L hw
  dsimp only
  rw [Units.val_mul,Units.val_mul,coe_unitAct,← e,mul_smul,mul_smul,
    ← hz a (b*c), ← mul_assoc, ← hz, ← hz]
  rw [hz b c x, map_smulₛₗ]; rfl

lemma extend {K' L' : Type} [Field K'] [Field L'] (hf : f.IsGalois)
    {f' : K' →+* L'} {i : K →+* K'} {j : L →+* L'} (sq : j.comp f = f'.comp i) :
    ∃ q : Project f' (X.map j), q.ob = brRes hf f' i j sq p.ob := by
  let r := hf.restrict f' i j sq
  let z := zmap _ _ _ _ (brEquivariant hf f' i j sq) p.z
  have step (a : f'.Gal) : ∃ t : (X.map j) →ₛₗ[a.toRingHom] (X.map j),
      ∀ x, t (X.toMap j x) = X.toMap j (p.t (r a) x) := by
    let u : X →ₛₗ[a.toRingHom.comp j] (X.map j) :=
      { toFun x := X.toMap j (p.t (r a) x)
        map_add' := by simp
        map_smul' := fun c x => by
          simp [r, hf.map_restrict f' i j sq] }
    have : RingHomCompTriple j a.toRingHom (a.toRingHom.comp j) := ⟨rfl⟩
    exact (X.isBC_toMap j).exists_liftₛₗ a.toRingHom u
  choose t ht using step
  refine ⟨⟨t,?_,z,?_,?_⟩, (brRes_mk hf _ _ _ sq _).symm⟩
  · intro a g y
    induction y using (X.isBC_toMap j).inductionOn with
    | mem x => rw [FRep.ρ_toMap, ht, ht, FRep.ρ_toMap, p.comm]
    | add _ _ h k => simp [h,k]
    | smul _ _ h => simp [h]
  · intro a b y
    induction y using (X.isBC_toMap j).inductionOn with
    | mem x => rw [ht,ht,p.comp,ht,map_smulₛₗ,map_mul]; rfl
    | add _ _ h k => simp [h,k]
    | smul _ _ h => rw [map_smulₛₗ,map_smulₛₗ,h,map_smulₛₗ,smul_comm]; rfl
  · intro y
    induction y using (X.isBC_toMap j).inductionOn with
    | mem x => rw [ht,map_one,p.one]
    | add _ _ h k => simp [h,k]
    | smul _ _ h => simp [h]

end Project

namespace Seed
variable {E G : Type} [Field E] [NumberField E] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {σ : E →+* ℂ} {χ : FRep ℂ G} (s : Seed σ χ)

lemma simpleX : s.X.Simple :=
  FRep.Simple.of_map (s.iso.simple.mpr s.simple)

lemma project : Nonempty (Project s.f s.X) := by
  have := s.simpleX.nontrivial
  refine Project.exists_project (fun a => ?_) ?_
  · refine ((semisimple (s.openX.map _)).iso_iff_char_eq (semisimple s.openX)).mpr ?_
    ext g; rw [FRep.char_map,s.char]; exact a.fix _
  · rw [← FRep.homDim_map _ _ s.d,s.iso.homDim s.iso]
    exact s.simple.homDim_self

end Seed
end Hasse
end OAI.NumberTheory.Langlands.BlochKato.Poly
