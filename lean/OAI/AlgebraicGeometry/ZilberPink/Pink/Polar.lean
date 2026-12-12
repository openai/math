module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.CartanDatum
public import OAI.AlgebraicGeometry.ZilberPink.Pink.CentralTwist
public import OAI.AlgebraicGeometry.ZilberPink.Pink.SignedForms
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DatumLaws

/-!
# Polarizations of the adjoint gradeds. Also ready to use
on a centerless pure datum for the defining representation
(even on any representation). Sign convention B J positive.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp PositiveForms

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge

variable {G H : QGrp} {h : Hodge G} {k : Hodge H} {j : ℤ} {B : G.Mat}

/-- Weil operator in the given coordinates. -/
def J (h : Hodge G) := G.mat (h iDel)

def Alto (h : Hodge G) (j : ℤ) : Prop :=
  ∀ z : ℂˣ, G.mat (h (z,z)) = ((z : ℂ) ^ (-j)) • 1

lemma Alto.cog (a : h.Alto j) (r : G.gal cc (h iDel) = h iDel) : WeilSquare j h.J := by
  refine ⟨congrArg G.mat r,?_⟩
  rw [J,← mat_mul, ← map_mul,iDel_sq,a (-1),Units.val_neg,Units.val_one]
  rw [← _root_.inv_zpow',inv_neg,inv_one]; rfl

/-- Polarized of weight j (realness is separate). -/
structure Polar (h : Hodge G) (j : ℤ) (B : G.Mat) : Prop where
  alto : h.Alto j
  arc (z) : Paired B (G.mat (h (arc z)))
  felt : SignedForm j h.J B

lemma CartanDatum.polar (ch : h.CartanDatum) (f : G.Hom H)
    (e : ∀ t, k t = f (h t)) (a : k.Alto j) (m : f.CoreMixed) :
    ∃ B, k.Polar j B ∧ ∀ x ∈ G.charter.inside, Paired B (H.mat (f x)) := by
  have s := ch.silver
  have r : H.gal cc (k iDel) = k iDel := by rw [e,← f.gal,s.real_i]
  obtain ⟨P,hp,d,c⟩ := s.cool.heart s.conn s.red ch.chilly m
  let K := P.map f.rep
  have kc : IsCompact (closure (SetLike.coe K)) :=
    (c.image continuous_subtype_val).closure_of_subset (by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,subset_closure ⟨x,hx,rfl⟩,rfl⟩)
  have ke : ∀ g ∈ K, (k iDel).val * twist cc g = g * (k iDel).val := by
    rintro _ ⟨x,hx,rfl⟩
    rw [e]
    have t := f.chill_mem (hp hx)
    exact congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp t)
  let T := f.push G.charter
  have tm {x} (hx : x ∈ G.charter.inside) : (f x).val ∈ T.sub :=
    (f.mem_push ..).mpr ⟨x,hx,rfl⟩
  have z : SetLike.coe T.sub ⊆ zClosure (SetLike.coe K) := by
    intro g hg
    obtain ⟨x,hx,hxg⟩ := (f.mem_push G.charter ⟨g,T.le hg⟩).mp hg
    rw [← show f.rep x = g from congrArg Subtype.val hxg]
    exact f.regular_rep.mapsTo_zClosure (u := SetLike.coe K) (fun y hy => ⟨y,hy,rfl⟩) (d hx)
  obtain ⟨B,b,t⟩ := of_twisted (J := (k iDel).val) (a.cog r) T.rational
    (by rw [e]; exact tm s.charter_i) K kc ke z
  exact ⟨B,⟨a,fun _ => by rw [e]; exact t _ (tm (s.charter_arc _)),b⟩,
    fun x hx => t _ (tm hx)⟩

lemma Slab.alto {T S : G.QSub} (l : h.Slab T S j) (p : LieSubquotient T S) : (h.map p.rep).Alto j := by
  intro z
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [smul_mulVec,one_mulVec,← stdOp_eq]
  exact l.diag p z _

lemma HodgeLaws.polar {U T S : G.QSub} (m : h.HodgeLaws U)
    (l : Layer U T S j) (p : LieSubquotient T S) :
    ∃ B, (h.map p.rep).Polar j B ∧ ∀ x ∈ G.charter.inside, Paired B (p.rep.rep x).val := by
  obtain ⟨R,q,hq⟩ := G.exists_red_quotient
  have s := l.slab m.varnish
  obtain ⟨r,hr⟩ := s.descend p m.varnish hq
  have e (x) : p.rep x = r (q x) := by rw [← hr]; rfl
  obtain ⟨B,b,t⟩ := (m.varnish.chrome m.frost hq).polar r
    (fun _ => e _) (s.alto p) (m.coreMixed l p hq hr)
  refine ⟨B,b,fun x hx => ?_⟩
  change Paired _ (p.rep x).val.val
  rw [e]
  exact t _ (q.charter_mem hx)
