module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Glaze

/-! A marker obtained by varying a fixed slice under an action. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Shutter
open scoped Ac
variable {B : Base} [Venue B]
  {p : Nat.Primes} {θ : ℝ} {X : B.R.Bundle}

structure Shield (p : Nat.Primes) (σ : Type) (θ : ℝ) (X : B.R.Bundle) where
  N : B.R.Bundle
  Z : B.R.Bundle
  A : B.R.Bundle
  D : B.R.Bundle
  wash : Socket A N X
  glow : Socket D Z X
  act : σ → Adaptor X X
  facet : Facets Z.gen σ
  painted : Painted facet p
  x : N.Cut
  part : Tile.Part N x θ
  aside i : wash.Aside (glow.Rr (facet.part i))
  fixes i j : (act j).hom.push (glow.Rr (facet.part i)) ≤ glow.Rr (facet.part i)

namespace Shield
variable {σ : Type} (S : Shield p σ θ X)

abbrev faces := S.glow.liftFac S.facet

def marker (u : σ → σ) :=
  ⨆ i, S.faces.part i ⊓ (S.act (u i)).hom.push (S.wash.Rr S.x)

structure Safe (y : X.Cut) : Prop where
  wash : S.wash.Aside y
  glow : S.glow.Aside y
  acts i : (S.act i).hom.push y ≤ y

lemma safe_top : S.Safe ⊤ :=
  ⟨⟨_,(map_top _).symm⟩,⟨_,(map_top _).symm⟩,fun _ => le_top⟩

variable {S} {y z : X.Cut}

lemma Safe.inf (h : S.Safe y) (k : S.Safe z) : S.Safe (y ⊓ z) :=
  ⟨h.wash.inf k.wash,h.glow.inf k.glow,fun i => by
    rw [(S.act i).hom_monic.push_inf]
    exact inf_le_inf (h.acts i) (k.acts i)⟩

lemma Safe.sup (h : S.Safe y) (k : S.Safe z) : S.Safe (y ⊔ z) :=
  ⟨h.wash.sup k.wash,h.glow.sup k.glow,fun i => by
    rw [Mor.push_sup]
    exact sup_le_sup (h.acts i) (k.acts i)⟩

lemma Safe.split [Fintype σ] (h : S.Safe y) (u) :
    SplitWith p θ X (S.marker u) y := by
  apply Painted.split S.faces (S.glow.raises _ S.painted) (Socket.Aside.holds _ _ h.glow)
  intro i
  let g := S.act (u i)
  have b : g.hom.push (y ⊓ S.faces.part i) = y ⊓ S.faces.part i := by
    apply eq_of_le_of_rk_ge _ ((Cable.kept g.hom_monic _).ge)
    rw [g.hom_monic.push_inf]
    exact inf_le_inf (h.acts _) (S.fixes i _)
  obtain ⟨y',e⟩ := h.wash.inf (S.aside i)
  rw [← b]
  erw [e]
  exact (S.wash.split S.part y').push g

variable (S) (E : B.R.Bundle)

def pref : Shield p σ θ (E.tensor X) where
  N := S.N
  Z := S.Z
  A := E.tensor S.A
  D := E.tensor S.D
  wash := S.wash.pref E
  glow := S.glow.pref E
  act i := (Adaptor.id E).tensor (S.act i)
  facet := S.facet
  painted := S.painted
  x := S.x
  part := S.part
  aside i := by rw [Socket.pref_R,ambR_eq]; exact (S.aside i).pref ..
  fixes i j := by
    rw [Socket.pref_R,ambR_eq]
    change (aid _ ⊗ₐ _).push _ ≤ _
    rw [Sb.push_tensor,Mor.aid_push]
    exact Sb.tensor_mono le_rfl (S.fixes i j)

lemma safeL (a) : (S.pref E).Safe (ambL E X a) where
  wash := by rw [ambL_eq]; exact S.safe_top.wash.pref ..
  glow := by rw [ambL_eq]; exact S.safe_top.glow.pref ..
  acts i := by
    rw [ambL_eq]
    change (aid _ ⊗ₐ _).push _ ≤ _
    rw [Sb.push_tensor,Mor.aid_push]
    exact Sb.tensor_mono le_rfl le_top

lemma pref_marker (u) : (S.pref E).marker u = ambR E X (S.marker u) := by
  rw [marker,marker,RankHom.map_iSup]
  refine iSup_congr fun i => ?_
  rw [map_inf]
  refine congrArg₂ _ (S.glow.pref_R ..) ?_
  change (aid _ ⊗ₐ (S.act (u i)).hom).push ((S.wash.pref E).Rr S.x) = _
  rw [Socket.pref_R,ambR_eq,Sb.push_tensor,Mor.aid_push,ambR_eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shield
