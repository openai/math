module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Response
/-!
# The lift torsor

`Q` is the subgroup reducing into the special UVE.
We establish the map to the special point and the description of
its kernel in D-coordinates.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber
open scoped Matrix

variable {p : ℕ} {T T' S S' : Type} [CommRing T] [CommRing T'] [CommRing S] [CommRing S']
  {X Y : Base p} {s : X.R →+* T} {s' : X.R →+* T'} {t : Y.R →+* T}
  {ρ : T →+* S} {a : X.K →+* S} {b : Y.K →+* S}

section
variable {I : Type} [Fintype I] [DecidableEq I]

lemma vmap_D (φ : T →+* T') (x : I ⊕ I → T) :
    φ ∘ (D p *ᵥ x) = D p *ᵥ (φ ∘ x) := by funext i; cases i <;> simp

lemma red_D (ρ : T →+* S) (z : (p : S) = 0) (x : I ⊕ I → T) :
    ρ ∘ (D p *ᵥ x) = rightV (ρ ∘ x ∘ Sum.inr) := by funext i; cases i <;> simp [z]

lemma exists_D (r : Reduction p ρ) {x : I ⊕ I → T} (h : ρ ∘ x ∘ Sum.inl = 0) :
    ∃ v, x = D p *ᵥ v := by
  obtain ⟨u,hu⟩ := r.vDiv h
  refine ⟨Sum.elim u (x ∘ Sum.inr),?_⟩
  funext i
  cases i with
  | inl i => simpa using congrFun hu i
  | inr i => simp

end

namespace Initial

open Shell

variable (H : Initial X) (K : Initial Y)

/-- Subgroup reducing into the special UVE. -/
def Q (s : X.R →+* T) : AddSubgroup (H.H s) where
  carrier := { x | ∀ (g : WTest p T) {S : Type} [CommRing S] (ρ : T →+* S)
      (z : (p : S) = 0) {a : X.K →+* S} (e : ρ.comp s = a.comp X.π),
    H.map g (.of_char z) ρ rfl x ∈ (H.sp z e).range }
  zero_mem' := by intro g _ _ ρ z a e; rw [map_zero]; exact zero_mem _
  add_mem' := by
    intro _ _ hx hy g _ _ ρ z a e
    rw [map_add]
    exact add_mem (hx g ρ z e) (hy g ρ z e)
  neg_mem' := by
    intro _ hx g _ _ ρ z a e
    rw [map_neg]
    exact neg_mem (hx g ρ z e)

section
variable {A B C : Type} [AddZeroClass A] [AddGroup B] [AddZeroClass C]

def liftThrough (f : A →+ C) (i : B →+ C) (hi : Injective i)
    (h : ∀ a, ∃ b, i b = f a) : A →+ B :=
  AddMonoidHom.mk' (fun a => (h a).choose) (by
    intro x y
    apply hi
    rw [map_add i,(h _).choose_spec,(h _).choose_spec,(h _).choose_spec,map_add])

lemma liftThrough_spec (f : A →+ C) (i : B →+ C) (hi : Injective i)
    (h : ∀ a, ∃ b, i b = f a) (a : A) :
    i (liftThrough f i hi h a) = f a := (h a).choose_spec

end

def reduce (g : WTest p T) (ρ : T →+* S) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π) : H.Q s →+ X.U.E.atPt a :=
  liftThrough ((H.map g (.of_char z) ρ rfl).comp (H.Q s).subtype)
    (H.sp z e) (H.sp_inj z e) (fun q => q.property g ρ z e)

lemma map_q (g : WTest p T) (ρ : T →+* S) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π) (q : H.Q s) :
    H.map g (.of_char z) ρ rfl q.val = H.sp z e (H.reduce g ρ z e q) :=
  (liftThrough_spec ((H.map g (.of_char z) ρ rfl).comp (H.Q s).subtype)
    (H.sp z e) (H.sp_inj z e) (fun q => q.property g ρ z e) q).symm

lemma map_q' (g : WTest p T) (ρ : T →+* S) (z : (p : S) = 0)
    {u : X.R →+* S} (e : ρ.comp s = a.comp X.π) (hs : ρ.comp s = u) (q : H.Q s) :
    H.map g (.of_char z) ρ hs q.val =
      H.sp z (hs.symm.trans e) (H.reduce g ρ z e q) := by subst u; exact H.map_q g ρ z e q

lemma reduce_surj (g : WTest p T) (r : Reduction p ρ)
    (e : ρ.comp s = a.comp X.π) : Surjective (H.reduce g ρ r.kill e) := by
  intro x
  obtain ⟨y,hy⟩ := H.red_surj g r rfl (H.sp r.kill e x)
  have hy' : y ∈ H.Q s := by
    intro _ S' _ ρ' z' a' e'
    have l := r.lift_comp ρ' z'
    have w := X.square e e' l
    refine ⟨X.U.E.mapPt _ w x,?_⟩
    rw [← H.map_sp r.kill e e' _ (by rw [← RingHom.comp_assoc,l]),← hy,map_map]
    exact H.map_congr l y
  refine ⟨⟨y,hy'⟩,H.sp_inj r.kill e ?_⟩
  rw [← map_q]
  exact hy

def ins (g : WTest p T) (s : X.R →+* T) : X.M T →+ H.Q s :=
  AddMonoidHom.mk' (fun v => ⟨H.vec g s (D p *ᵥ v),by
    intro _ S _ ρ z a e
    refine ⟨X.U.i _ (ρ ∘ v ∘ Sum.inr),?_⟩
    rw [map_vec,red_D ρ z,sp_i]⟩) (by
    intro x y
    apply Subtype.ext
    simp [Matrix.mulVec_add])

lemma val_ins (g : WTest p T) (s : X.R →+* T) (v : X.M T) :
    (H.ins g s v).val = H.vec g s (D p *ᵥ v) := rfl

lemma ins_inj (g : GoodTest p T) (s : X.R →+* T) :
    Injective (H.ins g.wTest s) :=
  fun _ _ h => D_mulVec_injective g.regular (H.vec_inj _ s (congrArg Subtype.val h))

lemma reduce_ins (g : WTest p T) (ρ : T →+* S) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π) (v : X.M T) :
    H.reduce g ρ z e (H.ins g s v) = X.U.i _ (ρ ∘ v ∘ Sum.inr) := by
  apply H.sp_inj z e
  rw [← map_q,val_ins,map_vec,sp_i,red_D ρ z]

def point (g : WTest p T) (ρ : T →+* S) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π) : H.Q s →+ X.A.atPt a :=
  (X.U.p.pt _).comp (H.reduce g ρ z e)

lemma point_surj (g : WTest p T) (r : Reduction p ρ)
    (e : ρ.comp s = a.comp X.π) : Surjective (H.point g ρ r.kill e) :=
  (X.U.surj _).comp (H.reduce_surj g r e)

lemma exact (g : WTest p T) (r : Reduction p ρ)
    (e : ρ.comp s = a.comp X.π) : Exact (H.ins g s) (H.point g ρ r.kill e) := by
  intro q
  rw [point,AddMonoidHom.comp_apply]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (X.U.exact _ _).mp h
    have hm := H.map_q g ρ r.kill e q
    rw [← hw,sp_i] at hm
    obtain ⟨v,hv⟩ := H.red_vec g r rfl hm
    rw [hv,map_vec] at hm
    have he : ρ ∘ v ∘ Sum.inl = 0 := funext fun i => congrFun (H.vec_inj _ _ hm) (.inl i)
    obtain ⟨u,rfl⟩ := exists_D r he
    exact ⟨u,Subtype.ext hv.symm⟩
  · rintro ⟨v,rfl⟩
    rw [reduce_ins,UVBase.p_i]

def mapQ (g : WTest p T) (g' : WTest p T') (φ : T →+* T') (hs : φ.comp s = s') :
    H.Q s →+ H.Q s' :=
  ((H.map g g' φ hs).comp (H.Q s).subtype).codRestrict _ (by
    intro q _ _ _ ρ z a e
    have w : (ρ.comp φ).comp s = ρ.comp s' := by rw [RingHom.comp_assoc,hs]
    refine ⟨H.reduce g (ρ.comp φ) z (w.trans e) q,?_⟩
    change _ = H.map _ _ _ _ (H.map g g' φ hs q.val)
    rw [map_map,H.map_q' g _ z (w.trans e)])

lemma val_mapQ (g : WTest p T) (g' : WTest p T') (φ : T →+* T')
    (hs : φ.comp s = s') (q : H.Q s) :
    (H.mapQ g g' φ hs q).val = H.map g g' φ hs q.val := rfl

lemma mapQ_ins (g : WTest p T) (g' : WTest p T') (φ : T →+* T')
    (hs : φ.comp s = s') (v : X.M T) :
    H.mapQ g g' φ hs (H.ins g s v) = H.ins g' s' (φ ∘ v) := by
  apply Subtype.ext
  rw [val_mapQ,val_ins,val_ins,map_vec,vmap_D]

lemma mapQ_id (g : WTest p T) (q : H.Q s) :
    H.mapQ g g (.id T) (RingHom.id_comp s) q = q := Subtype.ext (H.map_id g q.val)

lemma mapQ_mapQ (g : WTest p T) (g' : WTest p T') (g'' : WTest p S)
    {s'' : X.R →+* S} (φ : T →+* T') (hs : φ.comp s = s')
    (ψ : T' →+* S) (hs' : ψ.comp s' = s'') (q : H.Q s) :
    H.mapQ g' g'' ψ hs' (H.mapQ g g' φ hs q) =
      H.mapQ g g'' (ψ.comp φ) (by rw [RingHom.comp_assoc,hs,hs']) q :=
  Subtype.ext (H.map_map g g' g'' φ hs ψ hs' q.val)

lemma reduce_mapQ (g : WTest p T) (g' : WTest p T') (φ : T →+* T')
    (hs : φ.comp s = s') (ρ : T →+* S) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π)
    (ρ' : T' →+* S') {a' : X.K →+* S'} (e' : ρ'.comp s' = a'.comp X.π)
    (ψ : S →+* S') (hψ : ψ.comp a = a') (w : ψ.comp ρ = ρ'.comp φ) (q : H.Q s) :
    H.reduce g' ρ' (zero_map z ψ) e' (H.mapQ g g' φ hs q) =
      X.U.E.mapPt ψ hψ (H.reduce g ρ z e q) := by
  apply H.sp_inj _ e'
  have he : ψ.comp (ρ.comp s) = ρ'.comp s' := by
    rw [← RingHom.comp_assoc,w,RingHom.comp_assoc,hs]
  rw [← map_q,← H.map_sp z e e' ψ he,← map_q,val_mapQ,map_map,map_map]
  exact H.map_congr w.symm _

lemma map_send_q (g : WTest p T) (f : Arrow X Y s t)
    (ρ : T →+* S) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π) (d : ρ.comp t = b.comp Y.π)
    (q : H.Q s) :
    K.map g (.of_char z) ρ rfl (H.send K g f q.val) =
      K.sp z d ((X.U.mapOver Y.U (f.eval ρ z e d)).here (H.reduce g ρ z e q)) := by
  rw [H.map_send K g _ f ρ rfl,H.map_q g ρ z e,H.send_sp K z _ e d]
  rfl

def sendQ (g : WTest p T) (f : Arrow X Y s t) : H.Q s →+ K.Q t :=
  ((H.send K g f).comp (H.Q s).subtype).codRestrict _ (by
    intro q _ _ _ ρ z b d
    obtain ⟨a,e⟩ := X.lifts (ρ.comp s) z
    exact ⟨_,(H.map_send_q K g f ρ z e d q).symm⟩)

lemma val_sendQ (g : WTest p T) (f : Arrow X Y s t) (q : H.Q s) :
    (H.sendQ K g f q).val = H.send K g f q.val := rfl

lemma reduce_sendQ (g : WTest p T) (f : Arrow X Y s t)
    (ρ : T →+* S) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π) (d : ρ.comp t = b.comp Y.π)
    (q : H.Q s) :
    K.reduce g ρ z d (H.sendQ K g f q) =
      (X.U.mapOver Y.U (f.eval ρ z e d)).here (H.reduce g ρ z e q) := by
  apply K.sp_inj z d
  rw [← map_q,val_sendQ,H.map_send_q K g f ρ z e d]

lemma thick_square (e : ρ.comp s = a.comp X.π) :
    (mapCoeff ρ).comp (thickOver s) = (thickOver a).comp X.π :=
  (mapCoeff_thickOver ρ e).trans (RingHom.comp_assoc ..).symm

lemma exists_jet_q (g : WTest p T) (q : H.Q (thickOver s))
    (hq : H.mapQ g.dualNumber g _ (red_thickOver s) q = 0) :
    ∃ v, q.val = H.jet g s v := by
  obtain ⟨S,_,ρ,r⟩ := exists_reduction p T
  obtain ⟨a,e⟩ := X.lifts (ρ.comp s) r.kill
  exact H.exists_jet g r rfl e q.val (congrArg Subtype.val hq)
    (H.map_q' g.dualNumber _ r.dual.kill (thick_square e) _ q)

lemma reduce_jet (g : WTest p T) (ρ : T →+* S) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π) (q : H.Q (thickOver s))
    (v : X.M T) (hv : q.val = H.jet g s v) :
    H.reduce g.dualNumber (mapCoeff ρ) (zero_dual z) (thick_square e) q =
      X.coord.eBasis.jet a (ρ ∘ v) := by
  apply H.sp_inj (zero_dual z) (X.thick e)
  have := H.map_q' g.dualNumber (mapCoeff ρ) (zero_dual z) (thick_square e)
    (mapCoeff_thickOver ρ rfl) q
  rw [← this,hv,H.map_jet g (.of_char z) ρ rfl,H.jet_sp z e]

end Initial
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
