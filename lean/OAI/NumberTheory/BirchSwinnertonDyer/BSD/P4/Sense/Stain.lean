module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TransportAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseTxn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EtaFixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor

/-!
# Scalarized coordinates

Points swept through transactions admit scalar étale coordinate
readings upon clearing. Keeping certificates for one coordinate at a
time avoids having to track equalities of degrees in separate diagrams.
This is also compatible with eliminating the word via `eta`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose]
public section
noncomputable section

namespace BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable (T : Sense R p J) (U : Sense R p K)
variable {x : Wrd I} {y : Wrd J} {z : Wrd K}
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

variable {S} {l : I → Leg} {k : I → ℕ}

def tiltPt (S : Sense R p I) (v : Pt (S.slice x l)) : Pt (S.X x) :=
  ⟨⟨v.deg,l⟩, v.val⟩

theorem exists_tiltPt (v : Pt (S.X x)) : ∃ l, ∃ (w : Pt (S.slice x l)), S.tiltPt w = v :=
  ⟨v.deg.leg, ⟨v.deg.twist,v.val⟩, rfl⟩

variable (S)

def stainPt (v : Pt (S.X x)) (h : S.Pass x v.deg k) (a : x.ι) : Pt S.mat :=
  ⟨S.price v.deg k, v.val.ap (S.pointer h rfl a)⟩

theorem stain_price (v : Pt (S.X x)) (h : S.Pass x v.deg k)
    {b} (e : S.price v.deg k = b) (a : x.ι) :
    S.stainPt v h a = ⟨b, v.val.ap (S.pointer h e a)⟩ := by
  subst b
  rfl

theorem stain_tilt (v : Pt (S.slice x l)) (h : (S.grid x l).Clears k) (a) :
    S.stainPt (S.tiltPt v) h a = ((S.fixed x l).out k h a).pt v :=
  rfl

/-- Cleared coordinate certificate. -/
structure Stain (v : Pt (S.X x)) (k : I → ℕ) (a : x.ι) (w : Pt S.mat) : Prop where
  pass : S.Pass x v.deg k
  eq : S.stainPt v pass a = w

theorem exists_stain (v : Pt (S.X x)) (a) : ∃ k w, S.Stain v k a w :=
  let ⟨k,h,_⟩ := S.pass_above x v.deg 0
  ⟨k, _, h, rfl⟩

theorem stain_cancel {v v' : Pt (S.X x)} (e : v.deg = v'.deg)
    (h : S.Pass x v.deg k) (h' : S.Pass x v'.deg k)
    (he : ∀ a, S.stainPt v h a = S.stainPt v' h' a) : v = v' := by
  rcases v with ⟨d,r⟩
  rcases v' with ⟨d',r'⟩
  cases e
  apply Pt.mk_eq_mk.mpr
  apply Vec.ext
  exact S.pointer_detects h rfl fun a => congrArg Vec.hom (Pt.mk_eq_mk.mp (he a))

variable {S} {v : Pt (S.X x)} {a : x.ι} {t : Pt S.mat}

theorem Stain.deg (h : S.Stain v k a t) : t.deg = S.price v.deg k := by
  rw [← h.eq]; rfl

theorem stain_unit_cancel {v v' : Pt (S.X 1)} (e : v.deg.leg = v'.deg.leg)
    (h : S.Stain v k () t) (h' : S.Stain v' k () t) : v = v' :=
  S.stain_cancel (LegTwist.ext (add_right_cancel (h.deg.symm.trans h'.deg)) e)
    h.pass h'.pass (fun _ => h.eq.trans h'.eq.symm)

variable {j : I → ℕ}

theorem stain_mono (h : S.Pass x v.deg k) (m : k ≤ j) (a) :
    S.stainPt v h a ≤ S.stainPt v (h.mono m) a := by
  obtain ⟨_,w,rfl⟩ := exists_tiltPt v
  rw [S.stain_tilt, S.stain_tilt]
  exact Splice.out_pt_le _ _ m _ _

variable (S) (v) (a)

theorem eta_pt_tilt (w : Pt (S.slice x l)) (g : (S.basis x).Clears j) :
    ((S.eta x).out j g a).pt (S.tiltPt w) =
      S.tiltPt ((((S.eta x).pull (LegTwist.slice l) S.unet).out j g a).pt w) := by
  have e := (S.unet.add_cost (LegTwist.slice l) j w.deg).symm
  exact Pt.eq_of_le (Sat.pt_le_iff _ |>.mpr ⟨e.le, rfl⟩) e

theorem leg_eta (g : (S.basis x).Clears j) :
    (((S.eta x).out j g a).pt v).deg.leg = v.deg.leg := by
  obtain ⟨_,w,rfl⟩ := exists_tiltPt v
  rw [eta_pt_tilt]
  rfl

variable {S} {v} {a}

theorem Stain.eta {g : (S.basis x).Clears j}
    (h : S.Stain (((S.eta x).out j g a).pt v) k () t) :
    S.Stain v (j+k) a t := by
  obtain ⟨l,w,rfl⟩ := exists_tiltPt v
  rw [eta_pt_tilt] at h
  have st := S.stitch_eta_fixed x l
  refine ⟨st.clear g h.pass, ?_⟩
  refine Eq.trans ?_ h.eq
  rw [stain_tilt, stain_tilt, ← Sat.pt_comp, st.out]
  apply Pt.eq_of_le (Sat.pt_relax ..)
  simp only [Sat.deg_pt, Net.cost_add]; rfl

theorem Stain.eq_eta (g : (S.basis x).Clears j)
    {r : Pt (S.X 1)} (h : S.Stain r k () t)
    (e : v.deg.leg = r.deg.leg)
    (s : S.Stain v (j+k) a t) :
    ((S.eta x).out j g a).pt v = r := by
  have e' := (S.leg_eta v a g).trans e
  have hp : S.Pass 1 (((S.eta x).out j g a).pt v).deg k := by
    unfold Pass; rw [e']; exact h.pass
  have hs : S.Stain _ k () _ := ⟨hp,rfl⟩
  exact stain_unit_cancel e' ⟨hp, hs.eta.eq.symm.trans s.eq⟩ h


theorem mirror_stain {x' : Wrd I} {v' : Pt (S.X x')} {θ : x.ι ≃ x'.ι}
    (e : v.deg = v'.deg) (h : S.Pass x v.deg k) (h' : S.Pass x' v'.deg k)
    (he : ∀ a, S.stainPt v h a = S.stainPt v' h' (θ a)) :
    S.Mirror v v' θ := by
  refine ⟨e, fun j g g' a => ?_⟩
  let t := ((S.eta x').out j g' (θ a)).pt v'
  have e' : v.deg.leg = t.deg.leg := by dsimp only [t]; rw [leg_eta, e]
  obtain ⟨l,p,m⟩ := S.pass_above 1 t.deg k
  have hs : S.Stain t l () _ := ⟨p,rfl⟩
  refine hs.eq_eta g e' ⟨h.mono (m.trans le_add_self), ?_⟩
  refine Eq.trans ?_ hs.eta.eq
  have n : k ≤ j + l := m.trans le_add_self
  exact Pt.eq_of_common (stain_mono h n a) ((he a).le.trans (stain_mono h' n _))
    (congrArg (S.price · (j+l)) e)

variable (S)

theorem stain_base (w : Pt S.mat) : S.Stain (S.basePt w) 0 () w := by
  have e : S.basePt w = S.tiltPt (w.ap S.base.hom) :=
    congrArg (Pt.mk _) (S.val_basePt w)
  rw [e]
  refine ⟨S.clears_base, ?_⟩
  rw [stain_tilt]
  trans (w.ap S.base.hom).ap S.base.inv
  · rw [base_inv, Splice.out0, Sat.ap_nat]
    apply Pt.eq_of_le (Sat.pt_relax ..)
    simp [Net.cost_zero]
  · rw [← Pt.ap_comp, Iso.hom_inv_id, Pt.ap_id]

variable {S U} {e : I ↪ K}

section
variable {F : Obj S.P ⥤ Obj U.P} [Vec.Push F]
variable {τ : TMap (SBase p I) (SBase p K)} {σ : TMap (STw p I) (STw p K)}
variable {θ : x.ι ≃ z.ι} {A : Txn F τ S.mat U.mat}
variable {G : Txn F σ (S.X x) (U.X z)}

theorem Stamp.stain (r : S.Stamp U e θ A G) (h : S.Stain v k a t) :
    U.Stain (G.pt v) (carry e k) (θ a) (A.pt t) := by
  obtain ⟨p,h⟩ := h
  subst t
  obtain ⟨q,c,w⟩ := r p
  refine ⟨q, ?_⟩
  rw [stain_price _ _ _ c, Txn.val_pt]
  dsimp only [stainPt, Txn.pt, Txn.vec]
  rw [← Vec.ap_comp, w, Vec.ap_comp, Vec.push_ap]

end

variable {T} {f : J ↪ K} {m : J → ℕ} {b : y.ι}

section
variable {μ : BiAdd (Obj S.P) (Obj T.P) (Obj U.P)} [Vec.Prod μ]
variable {τ : TMap₂ (SBase p I) (SBase p J) (SBase p K)}
variable {σ : TMap₂ (STw p I) (STw p J) (STw p K)}
variable {θ : x.ι × y.ι ≃ z.ι} {A : Stack μ τ S.mat T.mat U.mat}
variable {G : Stack μ σ (S.X x) (T.X y) (U.X z)}

theorem Stamp₂.stain (r : S.Stamp₂ T U e f θ A G)
    (h : S.Stain v k a t) {v' t'} (h' : T.Stain v' m b t') :
    U.Stain (G.pt v v') (carry e k + carry f m) (θ (a,b)) (A.pt t t') := by
  obtain ⟨p,h⟩ := h
  obtain ⟨p',h'⟩ := h'
  subst t t'
  obtain ⟨q,c,w⟩ := r p p'
  refine ⟨q, ?_⟩
  rw [stain_price _ _ _ c, Stack.val_pt]
  dsimp only [stainPt, Stack.pt, Stack.vec]
  rw [← Vec.ap_comp, w, Vec.ap_comp, Vec.prod_ap]

end

variable (g : S.B.Sub e C) (g' : B.Sub f C) (hd : Disjoint S.B.s B.s)
variable {n} (hn : n ≤ S.n)

variable (S)

theorem stamp_grow (x) :
    S.Stamp (S.withB C) e (.refl _) (S.matGrow e g) (S.grow e g x) := by
  rw [grow_impl]
  exact (S.issue_grow e g x).choose_spec

theorem stamp_red (x) :
    S.Stamp (S.withN n) (.refl _) (.refl _) (S.matReduce hn) (S.red hn x) := by
  rw [red_impl]
  exact (S.issue_red hn x).choose_spec

theorem stamp_stack (x y) :
    S.Stamp₂ (S.withB B) (S.withB C) e f (.refl _) (S.matStack e f g g' hd)
      (S.stack e f g g' hd x y) := by
  rw [stack_impl]
  exact (S.issue_stack e f g g' hd x y).choose_spec

theorem stamp_square :
    S.Stamp₂ (S.withB B) (S.withB C) e f (Equiv.prodPUnit _) (S.matStack e f g g' hd)
      (S.square e f g g' hd) := by
  rw [square_impl]
  exact (S.issue_square e f g g' hd).choose_spec


theorem leg_grow (v : Pt (S.X x)) :
    ((S.grow e g x).pt v).deg.leg = carry e v.deg.leg := rfl

theorem leg_red (v : Pt (S.X x)) :
    ((S.red hn x).pt v).deg.leg = v.deg.leg := rfl

theorem leg_stack (v : Pt (S.X x)) (w : Pt ((S.withB B).X y)) :
    ((S.stack e f g g' hd x y).pt v w).deg.leg = carry e v.deg.leg + carry f w.deg.leg := rfl

theorem leg_square (v : Pt (S.X 1)) (w : Pt ((S.withB B).X 1)) :
    ((S.square e f g g' hd).pt v w).deg.leg = carry e v.deg.leg + carry f w.deg.leg := rfl

variable {S}

theorem Stain.red (h : S.Stain v k a t) :
    (S.withN n).Stain ((S.red hn x).pt v) k a ((S.matReduce hn).pt t) := by
  simpa only [carry_refl, Equiv.refl_apply] using Stamp.stain (S.stamp_red hn x) h

variable (S)

theorem red_base_impl (w : Pt S.mat) :
    (S.red hn 1).pt (S.basePt w) = (S.withN n).basePt ((S.matReduce hn).pt w) :=
  stain_unit_cancel rfl ((S.stain_base w).red hn) ((S.withN n).stain_base _)

end BSD.P4.Sense

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
