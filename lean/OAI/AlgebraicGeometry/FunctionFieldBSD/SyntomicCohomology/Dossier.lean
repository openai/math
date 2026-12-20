module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.CoeffOps
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.EulerLa
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Seal

/-! # Coefficients with deep subgroups -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Crystal Sel

variable {p : ℕ} [Fact p.Prime] [EtIntegralBC.{0}]


structure Dossier (p : ℕ) [Fact p.Prime] [EtIntegralBC.{0}] where
  c : Coeff p (rGW p)
  valid : c.Valid (coordBase p)
  deep (v : Bool) : AddSubgroup (c.obj (localProbe p v))
  φ_mem (v : Bool) {x} : x ∈ deep v → c.map (localφ p v) x ∈ deep v

namespace Dossier

variable (F : Dossier p)

abbrev geo : Seal (EtSite (Sp (Gg p))) (fun _ => EtSite (Sp (Lg p))) where
  U := F.valid.ab (globalLift p)
  L v := F.valid.ab (localLift p v)
  res v := F.valid.arrow _ _ (ιProbe p v)
  D v := .of (F.deep v)
  inc v := (F.valid.secs _).toAddMonoidHom.comp (F.deep v).subtype

abbrev frob : F.geo.Arrow F.geo where
  U := F.valid.arrow _ _ (globalφ p)
  L v := F.valid.arrow _ _ (localφ p v)
  res v := by
    dsimp only [geo]
    rw [← Coeff.Valid.arrow_comp, ← Coeff.Valid.arrow_comp, ι_φ]
  D v := ((F.c.map (localφ p v)).comp (F.deep v).subtype).codRestrict (F.deep v)
    fun x => F.φ_mem v x.property
  inc v x := F.valid.global_secs (localLift p v) (localLift p v) (localφ p v) x.val

abbrev tot := F.geo.diagram.tot

def Φ : F.tot ⟶ₖ F.tot := F.frob.diagram.tot

abbrev homSub (G : Dossier p) : AddSubgroup (F.c.Hom G.c) where
  carrier := {f | ∀ v ⦃x⦄, x ∈ F.deep v → f.app (localProbe p v) x ∈ G.deep v}
  add_mem' hf hg v _ hx := AddSubgroup.add_mem _ (hf v hx) (hg v hx)
  neg_mem' hf v _ hx := AddSubgroup.neg_mem _ (hf v hx)
  zero_mem' _ _ _ := AddSubgroup.zero_mem _

abbrev Hom (G : Dossier p) := ↥(F.homSub G)

variable {F} {G H : Dossier p}

namespace Hom

abbrev id (F : Dossier p) : F.Hom F := ⟨.id _, fun _ {_} h => h⟩

abbrev comp (g : G.Hom H) (f : F.Hom G) : F.Hom H :=
  ⟨g.val.comp f.val, fun v {_} h => g.property v (f.property v h)⟩

variable (f : F.Hom G)

abbrev pocket : F.geo.toPocket.Hom G.geo.toPocket where
  U := f.val.ab _ F.valid G.valid
  L _ := f.val.ab _ F.valid G.valid
  res v := f.val.square (globalLift p) (localLift p v) F.valid G.valid (ιProbe p v)

abbrev deep (v) : F.deep v →+ G.deep v :=
  ((f.val.app (localProbe p v)).comp (F.deep v).subtype).codRestrict (G.deep v)
    fun x => f.property v x.property

abbrev arrow : F.geo.Arrow G.geo where
  toArrow := f.pocket.arrow
  D := f.deep
  inc v x := f.val.global_secs (localLift p v) F.valid G.valid x.val

def tot : F.tot ⟶ₖ G.tot := f.arrow.diagram.tot

lemma natural : G.frob.comp f.arrow = f.arrow.comp F.frob :=
  Seal.Arrow.ext
    (Pocket.Arrow.ext
      (f.val.square (globalLift p) (globalLift p) F.valid G.valid (globalφ p))
      (fun v => f.val.square (localLift p v) (localLift p v) F.valid G.valid (localφ p v)))
    (fun v => AddMonoidHom.ext fun x => Subtype.ext (f.val.natural (localφ p v) x.val))

lemma natural_Φ : G.Φ.comp f.tot = f.tot.comp F.Φ := by
  rw [Φ, Φ, tot, ← Cospan.Hom.comp_tot, ← Seal.Arrow.comp_diagram, f.natural,
    Seal.Arrow.comp_diagram, Cospan.Hom.comp_tot]

lemma id_arrow : (id F).arrow = .id _ := rfl

lemma id_tot : (id F).tot = .id _ := by
  rw [tot, id_arrow, Seal.Arrow.id_diagram, Cospan.Hom.id_tot]

lemma comp_arrow (g : G.Hom H) : (g.comp f).arrow = g.arrow.comp f.arrow :=
  Seal.Arrow.ext (g.pocket.comp_arrow f.pocket) (fun _ => rfl)

lemma comp_tot (g : G.Hom H) : (g.comp f).tot = g.tot.comp f.tot := by
  rw [tot, comp_arrow, Seal.Arrow.comp_diagram, Cospan.Hom.comp_tot]; rfl

omit [EtIntegralBC] in
open Cx in
private lemma tot_add {A B : Cospan} (u v w : A.Hom B)
    (hu : w.U = u.U + v.U) (hl : ∀ i, w.L i = u.L i + v.L i)
    (hd : ∀ i, w.D i = u.D i + v.D i) :
    w.tot = u.tot + v.tot := by
  ext i x
  · exact prod.ext (congrArg (fun f => f.f i (prod.fst (fiber.fst x))) hu)
      (pi.ext fun j => congrArg (fun f => f.f i (pi.eval j (prod.snd (fiber.fst x)))) (hd j))
  · rename_i j
    exact congrArg (fun f => f.f _ (pi.eval j (fiber.snd x))) (hl j)

lemma add_tot (g : F.Hom G) : (f + g).tot = f.tot + g.tot := by
  unfold tot
  refine tot_add _ _ _ ?_ (fun v => ?_) (fun _ => rfl)
  · change (f+g).pocket.bank.U = f.pocket.bank.U + g.pocket.bank.U
    rw [Pocket.Hom.bank_U, Pocket.Hom.bank_U, Pocket.Hom.bank_U,
      ← CxSh.Hom.rg_add, ← AbSh.Hom.single_add]
    rfl
  · change (f+g).pocket.bank.L v = f.pocket.bank.L v + g.pocket.bank.L v
    rw [Pocket.Hom.bank_L, Pocket.Hom.bank_L, Pocket.Hom.bank_L,
      ← CxSh.Hom.rg_add, ← AbSh.Hom.single_add]
    rfl

def totAdd (F G : Dossier p) : F.Hom G →+ (F.tot ⟶ₖ G.tot) :=
  .mk' _ add_tot

lemma nsmul_tot (n : ℕ) : (n • f).tot = n • f.tot :=
  map_nsmul (totAdd ..) ..

lemma sub_tot (g : F.Hom G) : (f - g).tot = f.tot - g.tot :=
  map_sub (totAdd ..) ..

lemma zero_tot : (0 : F.Hom G).tot = 0 := map_zero (totAdd ..)

lemma ext {u v : F.Hom G} (e : ∀ X a, u.val.app X a = v.val.app X a) : u = v :=
  Subtype.ext (Coeff.Hom.ext (funext fun _ => AddMonoidHom.ext (e _)))

end Hom

structure SES (f : F.Hom G) (g : G.Hom H) : Prop where
  stalk {S : Type} [CommRing S] [StrictHenselian S] {r : La.G p →+* S}
    (X : EulerLift (coordBase p) r) :
    Coeff.Triple (f.val.app X.probe) (g.val.app X.probe)
  deep (v) : Coeff.Triple (f.deep v) (g.deep v)

variable {f : F.Hom G} {g : G.Hom H}

lemma SES.ab (h : SES f g) {S : Type} [CommRing S] {r : La.G p →+* S}
    (X : EulerLift (coordBase p) r) :
    AbSh.ShortExact (f.val.ab X F.valid G.valid) (g.val.ab X G.valid H.valid) where
  inj x := (h.stalk (X.loc x)).1
  exact x := (h.stalk (X.loc x)).2.1
  surj x := (h.stalk (X.loc x)).2.2

lemma SES.tot (h : SES f g) : Cx.ShortExact f.tot g.tot := by
  have k : Pocket.ShortExact f.pocket g.pocket :=
    ⟨h.ab (globalLift _), fun v => h.ab (localLift _ v)⟩
  exact Cospan.ShortExact.tot ⟨k.bank, fun v =>
    Cx.single.shortExact_map 0 (f.deep v) (g.deep v)
      (h.deep v).1 (h.deep v).2.1 (h.deep v).2.2⟩

end Dossier
end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
