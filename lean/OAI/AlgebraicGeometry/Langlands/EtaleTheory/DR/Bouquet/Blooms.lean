module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Bouquet
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Garden
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolve.Transplant
import OAI.NumberTheory.Langlands.AG.Kernel
import OAI.NumberTheory.Langlands.FiniteDesc
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! Geometric resolution and excision. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Bouquet

open CategoryTheory NumberTheory.Langlands.AG Space QC Scene HTheory

variable {K : Type} [Field K] {X Y : Over (spec K)}
variable {M : QC Y.left} {c : M ⟶ QC.unit Y.left} {i : X ⟶ Y} {d : ℕ}

lemma Tight.finite (inj : Tight c) (y : SP Y) : M.IsFinite := by
  have : IsNoetherianRing (aff K) := inferInstanceAs (IsNoetherianRing K)
  have := y.proper.finiteType.noetherian
  apply isFinite_of_chart
  intro A z h
  have := h.isNoetherianRing
  let f : M.obj z →ₗ[A] A := c.appL z
  exact Module.Finite.of_injective f (inj z h)

lemma isoOver (c : M ⟶ QC.unit Y.left) :
    IsoOver (Rose.π c) (imageIdeal c).good := by
  intro W g h
  obtain ⟨t,p⟩ := Resolve.rose_off ((QIdeal.pull_eq_top g).mpr h)
  refine ⟨t,p.w.trans (Category.id_comp _),fun b e => ?_⟩
  have l : b ≫ Rose.π c = 𝟙 _ ≫ g := e.trans (Category.id_comp _).symm
  have k := p.lift_fst b (𝟙 _) l
  rw [show p.lift b (𝟙 _) l = 𝟙 _ from p.lift_snd ..,Category.id_comp] at k
  exact k.symm

variable [Entree] [CartierAPI] [Grass.API]

lemma blooms (x : SP X) (y : SP Y) (center : IsCenter d Y (imageIdeal c))
    (h : (imageIdeal c).Defines i.left) (inj : Tight c) :
    ∃ ρ : Resolution d i, Universal ρ ∧ ρ.I = imageIdeal c ∧ Transfer i ρ.π ρ.j ρ.p ∧
    ∃ (t : Rose c ⟶ ρ.B.left), IsIso t ∧ t ≫ ρ.π.left = Rose.π c ∧
      Pic.pull t ρ.s.L.cls = (Rose.stamp c).L.cls := by
  let S := scene c i
  have g : Proper S.π.left := Model.proper_rose c (inj.finite y)
  have b := bouquet h y.smooth center inj g.finiteType.locallyFiniteType.representable
  have k := g.base S.pb
  have m := b.smooth k.finiteType.locallyFiniteType.representable
  let ρ : Resolution d i :=
    { B := S.B
      E := S.E
      π := S.π
      j := S.j
      p := S.p
      I := imageIdeal c
      s := stamp c i
      spB := { smooth := b.spark.smooth, proper := g.comp y.proper }
      spE :=
        { smooth := by rw [← Over.w S.p]; exact m.comp x.smooth
          proper := by rw [← Over.w S.p]; exact k.comp x.proper }
      sq := S.pb
      defines := h
      isoOver := isoOver c
      ideal := Rose.ideal_stamp c
      pb := b.pb }
  have := qc y
  refine ⟨ρ,⟨b.spark.regular,b.spark.dense,?_⟩,rfl,b.durable.transfer,
    𝟙 _,inferInstanceAs (IsIso (𝟙 (Rose c))),rfl,rfl⟩
  intro W f t r e
  let u : Blowup.Route c f := .ofRegular t r e
  exact ⟨Rose.lift u,rfl,fun z w => Rose.eq_lift u z w r⟩

lemma garden : Garden where
  blooms x y _ _ _ a b c := by
    obtain ⟨ρ,u,v,_,w⟩ := blooms x y a b c
    exact ⟨ρ,u,v,w⟩
  pull c f := by
    obtain ⟨t,p,l⟩ := Resolve.transplant c f
    exact ⟨t,p,congrArg Line.cls l⟩

lemma resolves : Resolves := by
  intro K _ _ d X Y i I x y center h
  have := qc y
  obtain ⟨M,c,m⟩ := I.exists_sheaf_scheme
  obtain rfl := m.image
  obtain ⟨ρ,u,v,w,_⟩ := blooms x y center h (fun _ z g => m.injective z (OpenImm.etale g).smooth.flat)
  exact ⟨ρ,v,u,w⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Bouquet
