module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Law
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Ends
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Point

/-!
# Valuation on a row

Use arbitrary frame coordinates over the local ring lifted to the
Laurent series field; the ambiguity consists of units. Thus comparison
with integral frames defines an order function on extension points
lying over integral model points.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD Line La Depth

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {p : ℕ} [Fact p.Prime]
  {A D : AGp (Sp (G p))} {H : AGp (B p).X}
  {c : Cart (j p) A H} {Q : Biext D A} {y : D.ratPt}
  {R S : Type} [Field R] [Field S]

def Cart.Through (c : Cart (j p) A H) (P : ProbeEnd p R)
    (x : A.pt (Sp.pt P.r)) (z : H.pt P.s) : Prop :=
  c.pt P.comm x = H.map (invU R) rfl z

def Cart.Extends (c : Cart (j p) A H) (P : ProbeEnd p R)
    (x : A.pt (Sp.pt P.r)) : Prop :=
  ∃ z, c.Through P x z

lemma Cart.Through.map {P : ProbeEnd p R} {x z} (h : c.Through P x z)
    {P' : ProbeEnd p S} {g : R →+* S} (e : P.Maps P' g) :
    c.Through P' (A.map _ e.pt x) (H.map _ e.s z) := by
  rw [Through,c.pt_map P.comm _ _ _ e.si,h,map_map,map_map]
  exact DFunLike.congr_fun (map_congr (Lmap_invU g)) _

namespace RowLaw

variable (J : RowLaw Q y c) (E : Depot.Skein Q y) (P : ProbeEnd p R)

def val (a : E.G.pt (Sp.pt P.r)) : ℤ :=
  let z := Classical.epsilon (c.Through P (E.p.pt _ a))
  Branch.ord (E.ink a - tr J.L (invU R) z.val)

lemma val_eq {a : E.G.pt (Sp.pt P.r)} {z} (h : c.Through P (E.p.pt _ a) z) :
    J.val E P a = Branch.ord (E.ink a - tr J.L (invU R) z.val) := by
  have w : c.Extends P (E.p.pt _ a) := ⟨_,h⟩
  have e : Classical.epsilon (c.Through P (E.p.pt _ a)) = z :=
    agp_injective (f := invU R) (IsFractionRing.injective ..) H rfl
      ((Classical.epsilon_spec w).symm.trans h)
  rw [val,e]

lemma val_map {P' : ProbeEnd p S} {g : R →+* S} (e : P.Maps P' g)
    (a : E.G.pt (Sp.pt P.r)) (h : c.Extends P (E.p.pt _ a)) :
    J.val E P' (E.G.map _ e.pt a) = J.val E P a := by
  obtain ⟨z,h⟩ := h
  have h' := h.map e
  rw [← E.p.naturality] at h'
  rw [J.val_eq E P' h',J.val_eq E P h,E.ink_local,AGp.val_map,
    ← tr_through _ (Lmap_invU g), ← map_sub,Branch.ord_map]

lemma val_toric (u : (GmGroup (G p)).pt (Sp.pt P.r)) :
    J.val E P (E.i.pt _ u) = Branch.ord (Ink.toric _ u) := by
  have hz : c.Through P (E.p.pt _ (E.i.pt _ u)) 0 := by
    rw [Cart.Through, E.seq.zero_pt,map_zero,map_zero]
  rw [J.val_eq E P hz,E.ink_i,J.tr_zero, sub_zero]

private lemma agree' {s : (Sp (G p)).pt R} {t} (e : (j p).pt s = t) (x z : A.pt s) :
    J.r (c.pt e x) (c.pt e z) = Q.r (D.ratMap s y) x z := by
  subst t; exact J.agree x z

lemma val_add (a b : E.G.pt (Sp.pt P.r)) (ha : c.Extends P (E.p.pt _ a))
    (hb : c.Extends P (E.p.pt _ b)) :
    J.val E P (a+b) = J.val E P a + J.val E P b := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨z,hz⟩ := hb
  have h : c.Through P (E.p.pt _ (a+b)) (x+z) := by
    rw [Cart.Through,map_add,map_add,map_add,hx,hz]
  rw [J.val_eq E P h,J.val_eq E P hx,J.val_eq E P hz,E.ink_add,
    ← J.agree' P.comm,hx,hz,J.move]
  simp only [map_add,map_sub,Branch.ord_invU]
  abel

/-- Sum of orders of a global lift. -/
theorem sum (a : E.G.ratPt) (z : Sec H (𝟙 _))
    (hz : Sec.base c z = Sec.ofRat (E.p.pt _ a)) :
    ∑ v, J.val E (geo p v) (E.G.ratMap _ a) =
      (B p).absDeg (z.hom.picMap (H.alg.X.pic J.L)) := by
  have h {T : Type} [CommRing T] (s : (Sp (G p)).pt T) :
      c.alg.hom.pt (E.p.pt _ (E.G.ratMap s a)).val = z.hom.pt ((j p).pt s) := by
    rw [pt_ratMap,val_ratMap, ← Scheme.pt.pt_hom, Sp.pt_toRingHom,
      ← s.pt_comp, ← s.pt_comp, ← Sec.base_hom c,hz]
    rfl
  let b : BasisOn (z.hom.lineMap J.L) := {
    ink s := E.ink (E.G.ratMap s a)
    move φ s := by
      rw [← map_ratMap φ rfl,E.ink_map,tr_pull, ← h, ← tr_pull,J.base,Depot.tr_cut]
  }
  change _ = (B p).absDeg ((B p).X.pic (z.hom.lineMap J.L))
  rw [b.degree]
  refine Finset.sum_congr rfl fun v _ => ?_
  generalize geo p v = P
  have e : c.Through P (E.p.pt _ (E.G.ratMap _ a)) (Sec.atPt P.s (by simp) z) := by
    rw [Cart.Through]
    apply pt.ext
    rw [AGp.val_map,Sec.atPt_val, ← Scheme.pt.pt_map]
    exact (h _).trans (congrArg _ P.comm)
  rw [J.val_eq E P e, BasisOn.value,Sec.atPt_val,tr_pull]

end OAI.NumberTheory.Transcendence.AGp.RowLaw
