module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Branch

/-!
# Degree as sum over omitted places
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Base.V

variable {B : Base} (v : B.V)

lemma weight (L : B.X.Line) :
    L.weight v.x = (tr L v.incl v.localPt).val := by
  obtain ⟨s,hs,e⟩ := L.exists_regAt (x := v.x) 1
  have h : v.localPt.eval s = 1 := (Scheme.pt.eval_ptOs ..).trans e
  have t := LineBundle.eval_travel v.localPt v.incl (by rwa [v.support_localPt] : L.RegAt _ s)
  rw [localPt_incl,h,map_one,mul_one] at t
  exact (hs.eq_weight e).symm.trans ((Scheme.pt.eval_ptOs ..).symm.trans t)

lemma order (L : B.X.Line) (a : Ink B.K) :
    B.order L a.val v = v.orderInk (a - tr L v.incl v.localPt) := by
  have h : L.fiberValue v.x a.val = (a - tr L v.incl v.localPt).val := by
    have hval : a.val / (tr L v.incl v.localPt).val = (a - tr L v.incl v.localPt).val := by
      simp only [Ink.val, Ink.un_sub, Units.val_div_eq_div_val]
    let m : B.X.functionField := a.val
    change m / L.weight v.x = (a - tr L v.incl v.localPt).val
    rw [weight]
    exact hval
  rw [Base.order,h]
  rfl

end Base.V

namespace Line

open La Depth

variable {p : ℕ} [Fact p.Prime] {M : (B p).X.Line}

/-- A frame of `M` on the open, on local-ring points. -/
structure BasisOn (M : (B p).X.Line) where
  ink {R : Type} [CommRing R] [IsLocalRing R] (s : (Sp (G p)).pt R) : Ink R
  move {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (φ : R →+* S) (s : (Sp (G p)).pt R) :
    ink (s.map φ) = tr M φ ((j p).pt s) + Ink.map φ (ink s)

lemma _root_.OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.tr_through
    {X : Scheme.{0}} (L : X.Line)
    {A C D E : Type} [CommRing A] [CommRing C] [CommRing D] [CommRing E]
    [IsLocalRing A] [IsLocalRing C] [IsLocalRing D] [IsLocalRing E]
    {i : A →+* C} {k : D →+* E}
    {f : A →+* D} [IsLocalHom f] {g : C →+* E} [IsLocalHom g]
    (h : g.comp i = k.comp f) (x : X.pt A) :
    Ink.map g (tr L i x) = tr L k (x.map f) := by
  have e := congrArg (tr L · x) h
  simpa [tr_comp] using e

namespace BasisOn

variable (b : BasisOn M)

def value {R : Type} [Field R] (P : ProbeEnd p R) : ℤ :=
  Branch.ord (b.ink (Sp.pt P.r) - tr M (invU R) P.s)

lemma interior (w : (B p).V) (h : w.x ∈ Set.range (j p)) :
    (B p).order M (b.ink (Sp.pt (generic p))).val w = 0 := by
  let s := w.localPt.lift (j p) (by rwa [w.support_localPt])
  have hs : (j p).pt s = w.localPt := Scheme.pt.pt_lift ..
  have e : s.map w.incl = Sp.pt (generic p) := by
    apply (j p).pt_injective
    rw [Scheme.pt.pt_map,hs,w.localPt_incl]
    exact Scheme.pt.ext (generic_j p).symm
  rw [w.order, ← e,b.move,hs,add_sub_cancel_left,w.orderInk_incl]

lemma ar_value (v : Bool) :
    (B p).order M (b.ink (Sp.pt (generic p))).val (endpt p v) = b.value (ar p v) := by
  have h : (Sp.pt (generic p)).map (Branch.frac p v) = Sp.pt (ar p v).r := by
    rw [Sp.pt_map,Branch.frac_generic]
  rw [Base.V.order, ← Branch.ord_frac,map_sub,tr_through M (Branch.square p v),
    Branch.ints_pt,value,← h,b.move,tr_local _ (Branch.frac p v),zero_add]

variable {R S : Type} [Field R] [Field S]

lemma value_map {P : ProbeEnd p R} {P' : ProbeEnd p S} {g : R →+* S} (h : P.Maps P' g) :
    b.value P = b.value P' := by
  rw [value,value, ← Branch.ord_map g,map_sub,tr_through M (Lmap_invU g),h.s,
    ← h.pt,b.move,tr_local _ (Lmap g),zero_add]

/-- Absolute degree from the orders on geometric branches. -/
theorem degree : (B p).absDeg ((B p).X.pic M) = ∑ v, b.value (geo p v) := by
  rw [(B p).absDeg_eq M _ (Ink.un (b.ink (Sp.pt (generic p)))).ne_zero,
    finsum_eq_sum_of_support_subset _ (s := ends p),ends,Finset.sum_map]
  · refine Finset.sum_congr rfl (fun v _ => ?_)
    change (endpt p v).deg * (B p).order M (b.ink _).val (endpt p v) = _
    rw [Branch.deg_endpt,Nat.cast_one,one_mul,b.ar_value,b.value_map (maps_geo p v)]
  · intro w hw
    exact (mem_ends p w).mpr fun h => (right_ne_zero_of_mul hw) (b.interior w h)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Line.BasisOn
