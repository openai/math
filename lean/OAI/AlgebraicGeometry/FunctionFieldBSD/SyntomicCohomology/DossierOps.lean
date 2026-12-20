module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Dossier

/-! # Kernels and direct sums of coefficient dossiers -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Crystal Sel

variable {p : ℕ} [Fact p.Prime] [EtIntegralBC.{0}]


namespace Dossier

abbrev prod (F G : Dossier p) : Dossier p where
  c := F.c.prod G.c
  valid := F.valid.prod G.valid
  deep v := (F.deep v).prod (G.deep v)
  φ_mem v _ h := ⟨F.φ_mem v h.1, G.φ_mem v h.2⟩

namespace Hom

abbrev fst (F G : Dossier p) : (F.prod G).Hom F :=
  ⟨.fst .., fun _ _ h => h.1⟩

abbrev snd (F G : Dossier p) : (F.prod G).Hom G :=
  ⟨.snd .., fun _ _ h => h.2⟩

variable {F G H : Dossier p}

abbrev pair (f : F.Hom G) (g : F.Hom H) : F.Hom (G.prod H) :=
  ⟨.pair f.val g.val, fun v _ h => ⟨f.property v h, g.property v h⟩⟩

variable (f : F.Hom G)

abbrev ker : Dossier p where
  c := f.val.ker
  valid := F.valid.ker G.valid f.val
  deep v := (F.deep v).comap (f.val.app _).ker.subtype
  φ_mem v _ h := F.φ_mem v h

abbrev into : f.ker.Hom F := ⟨f.val.into, fun _ _ h => h⟩

abbrev toKer (u : H.Hom F) (h : ∀ X a, f.val.app X (u.val.app X a) = 0) : H.Hom f.ker :=
  ⟨f.val.toKer u.val h, u.property⟩

lemma ses_into
    (h : ∀ {S : Type} [CommRing S] [StrictHenselian S] {r : La.G p →+* S}
      (X : EulerLift (coordBase p) r), Function.Surjective (f.val.app X.probe))
    (d : ∀ v, Function.Surjective (f.deep v)) :
    SES f.into f where
  stalk X := ⟨Subtype.val_injective, fun x => ⟨fun e => ⟨⟨x,e⟩,rfl⟩,
    by rintro ⟨y,rfl⟩; exact y.property⟩, h X⟩
  deep v := by
    refine ⟨fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : F.deep v => x.val) e)),
      fun x => ⟨fun e => ⟨⟨⟨x.val,congrArg Subtype.val e⟩,x.property⟩,rfl⟩, ?_⟩, d v⟩
    rintro ⟨y,rfl⟩; exact Subtype.ext y.val.property

abbrev inl (F G : Dossier p) : F.Hom (F.prod G) := pair (.id _) 0
abbrev inr (F G : Dossier p) : G.Hom (F.prod G) := pair 0 (.id _)

lemma H_apply_comp (g : G.Hom H) (i : ℤ) (x) :
    g.tot.H i (f.tot.H i x) = (g.comp f).tot.H i x := by
  rw [comp_tot, Cx.Hom.comp_H]; rfl

end Hom

open Hom

variable (F G : Dossier p)

def Hprod (i : ℤ) : (F.prod G).tot.H i ≃+ F.tot.H i × G.tot.H i where
  toFun x := ((fst F G).tot.H i x, (snd F G).tot.H i x)
  map_add' _ _ := Prod.ext (map_add ..) (map_add ..)
  invFun y := (inl F G).tot.H i y.1 + (inr F G).tot.H i y.2
  left_inv x := by
    have e : (inl F G).comp (fst F G) + (inr F G).comp (snd F G) = Hom.id _ :=
      Hom.ext (fun _ _ => Prod.ext (add_zero _) (zero_add _))
    dsimp only
    rw [H_apply_comp, H_apply_comp, ← AddMonoidHom.add_apply, ← Cx.Hom.add_H, ← add_tot, e,
      id_tot, Cx.Hom.id_H, AddMonoidHom.id_apply]
  right_inv y := by
    simp only [map_add, H_apply_comp,
      show (fst F G).comp (inl F G) = Hom.id _ from rfl,
      show (snd F G).comp (inr F G) = Hom.id _ from rfl,
      show (fst F G).comp (inr F G) = 0 from rfl,
      show (snd F G).comp (inl F G) = 0 from rfl,
      id_tot, zero_tot]
    simp

end Dossier
end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
