module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions

/-!
# Galois action on rational paths

Reindexing and continuity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.TruncPath
open scoped Analytic

open Topology Filter

namespace Stable

variable {K : Type} [Field K] {X : Sch K}

structure Coords (X : Sch K) where
  R : Type
  [comm : CommRing R]
  a : K →+* R
  iso : X ≅ Sch.spec a
  n : ℕ
  var : Fin n → R
  gen : Sch.Generates a var

attribute [instance] Coords.comm

lemma exists_coords (X : Sch K) [IsAffineHom X.scheme.hom] [LocallyOfFiniteType X.scheme.hom] :
    Nonempty (Coords X) := by
  have : X.Aff := ⟨isAffine_of_isAffineHom X.scheme.hom⟩
  have h : LocallyOfFiniteType (spMap (algebraMap K X.Func)) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso (@LocallyOfFiniteType) X.funcProbe,
      Sch.funcProbe_over]
    infer_instance
  obtain ⟨n,x,g⟩ := Sch.exists_generates
    ((HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mp h)
  exact ⟨⟨_,_,X.affIso,n,x,g⟩⟩

namespace Coords

open MvPolynomial

variable (c : Coords X)

def val {S : Type} [CommRing S] {e : K →+* S} (x : X.pt e) : c.R →+* S :=
  (c.iso.hom.app e x).1

def read {S : Type} [CommRing S] {e : K →+* S} (x : X.pt e) (i : Fin c.n) : S :=
  c.val x (c.var i)

lemma read_map {S T : Type} [CommRing S] [CommRing T] {e : K →+* S} {e' : K →+* T}
    (j : S →+* T) (h : j.comp e = e') (x : X.pt e) (i : Fin c.n) :
    c.read (X.map j h x) i = j (c.read x i) := by
  unfold read val
  rw [c.iso.hom.naturality]; rfl

lemma eval (p : MvPolynomial (Fin c.n) K) {e : K →+* ℂ} (x : X.pt e) :
    eval₂Hom e (c.read x) p = c.val x (eval₂Hom c.a c.var p) :=
  Sch.eval_evalCoords c.var (c.iso.hom.app _ x) p

lemma embeds (e : K →+* ℂ) : IsEmbedding (c.read (e:=e)) :=
  (c.gen.isEmbedding e).comp (Sch.isoPtHomeo c.iso e).isEmbedding

def anyPoint : X.pt c.a :=
  c.iso.inv.app c.a ⟨RingHom.id _, rfl⟩

lemma universal {e : K →+* ℂ} (x : X.pt e) :
    X.map (c.val x) (c.iso.hom.app e x).2 c.anyPoint = x := by
  unfold anyPoint; rw [← c.iso.inv.naturality]
  exact (Sch.isoPt c.iso e).left_inv x


lemma range_read (e : K →+* ℂ) (v : Fin c.n → ℂ) :
    v ∈ Set.range (c.read (e:=e)) ↔
      RingHom.ker (eval₂Hom c.a c.var) ≤ RingHom.ker (eval₂Hom e v) := by
  change v ∈ Set.range (Sch.evalCoords c.var ∘ Sch.isoPt c.iso e) ↔ _
  rw [Set.range_comp,(Sch.isoPt c.iso e).surjective.range_eq,Set.image_univ]
  exact c.gen.range_evalCoords v

variable {ι : Type*} {l : Filter ι} {e : K →+* ℂ} {f : ι → K →+* ℂ}
    (h : ∀ z, ∀ᶠ i in l, f i z = e z)

include h

lemma eventually_eval {μ : Type} (p : MvPolynomial μ K) :
    ∀ᶠ i in l, ∀ v, eval₂Hom (f i) v p = eval₂Hom e v p := by
  induction p using MvPolynomial.induction_on with
  | C z => filter_upwards [h z]; simp
  | add _ _ hp hq => filter_upwards [hp,hq] with _ hp hq v; rw [map_add,map_add,hp,hq]
  | mul_X _ j hp => filter_upwards [hp] with _ hp v; rw [map_mul,map_mul,hp]; simp

lemma eventually_value (z : c.R) :
    ∀ᶠ i in l, ∀ (x : X.pt e) (y : X.pt (f i)), c.read y = c.read x → c.val y z = c.val x z := by
  obtain ⟨p,rfl⟩ := c.gen z
  filter_upwards [eventually_eval h p] with i hi x y eq
  rw [← c.eval, ← c.eval, eq, hi]

lemma eventually_same (x : X.pts K) :
    ∀ᶠ i in l, c.read (X.geometric (f i) x) = c.read (X.geometric e x) := by
  filter_upwards [eventually_all.mpr (fun j => h (c.read x j))] with i hi
  funext j
  rw [Sch.geometric,Sch.geometric,c.read_map,c.read_map,hi]

lemma eventually_map :
    ∀ᶠ i in l, ∃ j : C(X.pt e, X.pt (f i)), ∀ x, c.read (j x) = c.read x := by
  obtain ⟨s,hs⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker (eval₂Hom c.a c.var))
  filter_upwards [eventually_all.mpr (fun p : ↥s => eventually_eval h p.val)] with i hi
  have hr (x : X.pt e) : c.read x ∈ Set.range (c.read (e:=f i)) := by
    have := (c.range_read e (c.read x)).mp (Set.mem_range_self _)
    rw [c.range_read]
    rw [← hs,Submodule.span_le] at this ⊢
    intro p hp
    exact (hi ⟨p,hp⟩ (c.read x)).trans (this hp)
  choose j hj using hr
  refine ⟨⟨j,?_⟩,hj⟩
  exact (c.embeds _).continuous_iff.mpr ((c.embeds _).continuous.congr (fun x => (hj x).symm))

end Coords

end Stable

variable {X : Sch ℚ} {d m : ℕ} {a b c : X.pts ℚ} {e f : Ω →+* ℂ}


def sent (e : Ω →+* ℂ) :
    RatArc X a b ≃ SectArc (base X) (basept X a) (basept X b) e where
  toFun := send (sect X e) (sect_basept ..) (sect_basept ..)
  invFun := send (sect X e).symm
    ((sect X e).symm_apply_eq.mpr (sect_basept ..).symm)
    ((sect X e).symm_apply_eq.mpr (sect_basept ..).symm)
  left_inv := send_cancel (sect X e).symm_apply_apply
  right_inv := send_cancel (sect X e).apply_symm_apply

lemma ratSect_cls {R : Type*} [CommRing R] (e : Ω →+* ℂ) (p : RatArc X a b) :
    ratSect X R d a b e (cls _ _ p) = cls _ _ (sent e p) :=
  mapTo_cls ..

namespace Switch

def change (X : Sch ℚ) {S : Type} [CommRing S] (e f : Ω →+* S) :
    (base X).pt e → (base X).pt f :=
  X.map (.id S) (Subsingleton.elim _ _)

def reindex (X : Sch ℚ) (e f : Ω →+* ℂ) : C((base X).pt e,(base X).pt f) :=
  ⟨change X e f, X.continuous_map (.id _) _ continuous_id⟩

lemma change_point {S : Type} [CommRing S] (e f : Ω →+* S) (a : X.pts ℚ) :
    change X e f ((base X).map e rfl (basept X a)) =
      (base X).map f rfl (basept X a) := by
  change X.map _ _ (X.map _ _ (X.map _ _ _)) = X.map _ _ (X.map _ _ _)
  rw [X.map_map,X.map_map,X.map_map]
  exact X.map_congr (Subsingleton.elim _ _) _

lemma change_sect (x : X.pt incQ) :
    change X e f (sect X e x) = sect X f x :=
  X.map_map_eq rfl x

lemma send_reindex (p : RatArc X a b) :
    send (reindex X e f) (change_point e f a) (change_point e f b)
      (sent e p) = sent f p :=
  send_comp (ha:=sect_basept ..) (hb:=sect_basept ..)
    (ha'':=sect_basept ..) (hb'':=sect_basept ..) change_sect _


variable (D : Cover (base X)) (σ : Ω →+* Ω)

def twistProj (X : Sch ℚ) (σ : Ω →+* Ω) : (base X).bc σ ⟶ base X where
  app i := change X (i.comp σ) i
  naturality j h x := by
    change X.map _ _ (X.map _ _ x) = X.map _ _ (X.map _ _ x)
    rw [X.map_map,X.map_map]
    rfl

instance : IsIso (twistProj X σ).scheme.left :=
  (Sch.isIso_scheme_iff _).mpr ((Sch.isIso_iff_app _).mpr (fun i =>
    (X.transport (Subsingleton.elim ((i.comp σ).comp (algebraMap ℚ Ω))
      (i.comp (algebraMap ℚ Ω)))).bijective))

def twist : Cover (base X) where
  Y := D.Y.bc σ
  f := D.f.bc σ ≫ twistProj X σ
  etale := by
    have := Sch.prop_bc (@Etale) D.f D.etale σ
    rw [Sch.scheme_comp,Over.comp_left]; infer_instance
  fin := by
    have := Sch.prop_bc (@IsFinite) D.f D.fin σ
    rw [Sch.scheme_comp,Over.comp_left]; infer_instance

def fiber (y : D.fiber (basept X a)) : (twist D σ).fiber (basept X a) := by
  refine ⟨D.Y.map σ rfl y.1, ?_⟩
  change change X σ (.id Ω) (D.f.app _ _) = _
  rw [D.f.naturality,y.2,change_point, (base X).map_id]

lemma injective :
    Function.Injective (fiber (a:=a) D σ) :=
  fun _ _ h => Subtype.ext (D.Y.map_injective σ rfl congr($(h).1))


variable [X.IsAffineCurve]

lemma twist_walk (p : RatArc X a b) (y : D.fiber (basept X a)) :
    (twist D σ).walk (sent e p) (fiber D σ y) =
      fiber D σ (D.walk (sent (e.comp σ) p) y) := by
  let j : C(D.Y.pt (e.comp σ),(twist D σ).Y.pt e) := ContinuousMap.id _
  have hj (a) (z : D.fiber (basept X a)) :
      j (D.Y.geometric (e.comp σ) z.1) =
        (twist D σ).Y.geometric e (fiber D σ z).1 :=
    (D.Y.map_map σ rfl e rfl z.1).symm
  rw [← send_reindex (e:=e.comp σ)]
  exact D.walk_square _ _ j (fun _ => rfl) _ _ rfl (hj _ _) (hj _ _)

end Switch

open Switch


namespace RatFinite

variable [X.IsAffineCurve] [NeZero m]

def move (X : Sch ℚ) [X.IsAffineCurve] (d m : ℕ) [NeZero m] (a b : X.pts ℚ)
    (e f : Ω →+* ℂ) : Module.End (ZMod m) (RatP X (ZMod m) d a b) :=
  (ratSect X _ d a b f).symm.toLinearMap.comp
    ((galM (base X) d m _ _ _ _).comp (ratSect X _ d a b e).toLinearMap)

lemma sect_move (e f : Ω →+* ℂ) (x : RatP X (ZMod m) d a b) :
    ratSect X _ d a b f (move X d m a b e f x) =
      galM (base X) d m _ _ e f (ratSect X _ d a b e x) :=
  (ratSect X _ d a b f).apply_symm_apply _

lemma of_walk {D : Cover (base X)} {y : D.fiber (basept X a)} (h : D.Detects d m f y)
    {p q : RatArc X a b}
    (w : D.walk (sent e p) y = D.walk (sent f q) y) :
    move X d m a b e f (cls _ _ p) = cls _ _ q := by
  rw [← (ratSect X _ d a b f).injective.eq_iff, sect_move, ratSect_cls, ratSect_cls]
  exact (galM_spec _ _ _ _ _ _ _).of_walk h w


lemma realize (D : Cover (base X)) (y : D.fiber (basept X a)) (p : RatArc X a b) :
    ∃ q : RatArc X a b, D.walk (sent e p) y = D.walk (sent f q) y ∧
      move X d m a b e f (cls _ _ p) = cls _ _ q := by
  obtain ⟨q,h,hq⟩ := galM_spec _ d m _ _ e f (sent e p) [D]
  obtain ⟨q,rfl⟩ := (sent f).surjective q
  refine ⟨q,h.walk D (by simp) y,?_⟩
  rw [← (ratSect X _ d a b f).injective.eq_iff, sect_move, ratSect_cls, ratSect_cls,hq]

lemma twist_invariance (e f : Ω →+* ℂ) (σ : Ω →+* Ω) :
    move X d m a b (e.comp σ) (f.comp σ) = move X d m a b e f := by
  obtain ⟨D,y,-,h⟩ := Cover.exists_detector (base X) d m (basept X a) (f.comp σ)
  refine ext fun p => ?_
  obtain ⟨q,w,k⟩ := realize (d:=d) (m:=m) (e:=e) (f:=f) (twist D σ) (fiber D σ y) p
  rw [k]
  exact of_walk h (injective D σ (by rwa [← twist_walk,← twist_walk]))

lemma trans (e f g : Ω →+* ℂ) (x : RatP X (ZMod m) d a b) :
    move X d m a b f g (move X d m a b e f x) = move X d m a b e g x := by
  apply (ratSect X _ d a b g).injective
  rw [sect_move,sect_move,sect_move,galM.trans]

lemma refl (e : Ω →+* ℂ) (x : RatP X (ZMod m) d a b) :
    move X d m a b e e x = x := by
  apply (ratSect X _ d a b e).injective
  rw [sect_move,galM.refl]


section

open Stable

variable {ι : Type*} {l : Filter ι} {g : ι → Ω →+* ℂ}
    (h : ∀ z, ∀ᶠ i in l, g i z = f z)

include h

lemma stable_walk (D : Cover (base X)) (y : D.fiber (basept X a)) (p : RatArc X a b) :
    ∀ᶠ i in l, D.walk (sent (g i) p) y = D.walk (sent f p) y := by
  obtain ⟨c⟩ := exists_coords D.Y
  obtain ⟨s⟩ := exists_coords X
  let z := D.walk (sent f p) y
  let read {S : Type} [CommRing S] {e : Ω →+* S} (x : (base X).pt e) :=
    s.read (e:=e.comp (algebraMap ℚ Ω)) x
  let F := read (D.f.app _ c.anyPoint)
  have formula (e : Ω →+* ℂ) (x : D.Y.pt e) (i) :
      read (D.arch e x) i = c.val x (F i) := by
    change read (D.f.app _ x) i = _
    conv_lhs => rw [← c.universal x,D.f.naturality]
    exact s.read_map _ _ _ _
  filter_upwards [c.eventually_map h, c.eventually_same h y.1, c.eventually_same h z.1,
    eventually_all.mpr (fun i => c.eventually_value h (F i))]
    with i ⟨j,hj⟩ hy hz hv
  have square (x : D.Y.pt f) :
      D.arch (g i) (j x) = reindex X f (g i) (D.arch f x) := by
    apply (s.embeds _).injective
    funext k
    suffices read (D.arch (g i) (j x)) k = read (D.arch f x) k from
      this.trans (s.read_map (.id ℂ) (Subsingleton.elim _ _) _ _).symm
    rw [formula,formula,hv k _ _ (hj x)]
  rw [← send_reindex (e:=f) (f:=g i)]
  apply D.walk_square D _ j square _ _ (p:=sent f p) (y:=y) rfl
  · exact (c.embeds _).injective ((hj _).trans hy.symm)
  · exact (c.embeds _).injective ((hj _).trans hz.symm)


lemma stable_move (e : Ω →+* ℂ) (x : RatP X (ZMod m) d a b) :
    ∀ᶠ i in l, move X d m a b e (g i) x = move X d m a b e f x := by
  induction x using P.inductionOn with
  | cls p =>
    obtain ⟨D,y,-,hd⟩ := Cover.exists_detector (base X) d m (basept X a) f
    obtain ⟨q,w,k⟩ := realize (d:=d) (m:=m) (e:=e) (f:=f) D y p
    filter_upwards [stable_walk h D y q] with i hi
    exact (of_walk (hd.all (g i)) (w.trans hi.symm)).trans k.symm
  | zero => simp
  | add _ _ hx hy =>
    filter_upwards [hx,hy] with _ hx hy
    rw [map_add,map_add,hx,hy]
  | smul _ _ hx =>
    filter_upwards [hx] with _ hx
    rw [map_smul,map_smul,hx]

end

lemma isLocallyConstant (e : Ω →+* ℂ) (x : RatP X (ZMod m) d a b) :
    IsLocallyConstant (fun g => move X d m a b e (emb g) x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have hs (z : Ω) : ∀ᶠ g in 𝓝 σ, emb g z = emb σ z :=
    (gal_isLocallyConstant z).eventually_eq σ |>.mono (fun _ eq => congrArg qbarComplex eq)
  exact stable_move hs e x

end RatFinite


variable [X.IsAffineCurve]

open Spool

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace RatIntegral

def move (X : Sch ℚ) [X.IsAffineCurve] (d : ℕ) (a b : X.pts ℚ) (ℓ : ℕ) [Fact ℓ.Prime]
    (e f : Ω →+* ℂ) : Module.End ℤ_[ℓ] (RatP X ℤ_[ℓ] d a b) :=
  (ratSect X _ d a b f).symm.toLinearMap.comp
    ((galZ (base X) d _ _ ℓ _ _).comp (ratSect X _ d a b e).toLinearMap)

lemma sect_move (e f : Ω →+* ℂ) (x : RatP X ℤ_[ℓ] d a b) :
    ratSect X _ d a b f (move X d a b ℓ e f x) =
      galZ (base X) d _ _ ℓ e f (ratSect X _ d a b e x) :=
  (ratSect X _ d a b f).apply_symm_apply _

lemma mod_eq (e f : Ω →+* ℂ) (n : ℕ) (x : RatP X ℤ_[ℓ] d a b) :
    extend (B ℓ n) (move X d a b ℓ e f x) =
      RatFinite.move X d (ℓ^n) a b e f (extend (B ℓ n) x) := by
  apply (ratSect X _ d a b f).injective
  rw [← extend_ratSect,sect_move,RatFinite.sect_move,galZ.mod_eq,extend_ratSect]

lemma twist_invariance (e f : Ω →+* ℂ) (σ : Ω →+* Ω) :
    move X d a b ℓ (e.comp σ) (f.comp σ) = move X d a b ℓ e f :=
  LinearMap.ext fun _ => ext_mod fun _ => by rw [mod_eq,mod_eq,RatFinite.twist_invariance]

lemma gal_ext (g : GalAbs ℚ) (x : RatP X ℤ_[ℓ] d a b) :
    galQ X d a b ℓ g (extend ℚ_[ℓ] x) =
      extend ℚ_[ℓ] (move X d a b ℓ baseEmb (emb g) x) := by
  simp only [galQ,move,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [← extend_ratSect,gal.integral,extend_ratSect_symm]

end RatIntegral

namespace galQ

omit [X.IsAffineCurve] in
lemma base_sect (g : GalAbs ℚ) (x : RatP X ℚ_[ℓ] d a b) :
    ratSect X _ d a b (emb g) (galQ X d a b ℓ g x) =
      gal (base X) d _ _ ℓ baseEmb (emb g) (ratSect X _ d a b baseEmb x) :=
  (ratSect X _ d a b (emb g)).apply_symm_apply _

lemma sect (g h : GalAbs ℚ) (x : RatP X ℚ_[ℓ] d a b) :
    ratSect X _ d a b (emb (g*h)) (galQ X d a b ℓ g x) =
      gal (base X) d _ _ ℓ _ _ (ratSect X _ d a b (emb h) x) := by
  induction x using gal.ind with
  | ext =>
    have eq : RatIntegral.move X d a b ℓ (emb h) (emb (g*h)) =
        RatIntegral.move X d a b ℓ baseEmb (emb g) :=
      RatIntegral.twist_invariance baseEmb (emb g) h.toAlgHom.toRingHom
    rw [RatIntegral.gal_ext,← extend_ratSect,← extend_ratSect,
      gal.integral,← eq,RatIntegral.sect_move]
  | _ => simp_all

lemma one (x : RatP X ℚ_[ℓ] d a b) : galQ X d a b ℓ 1 x = x := by
  apply (ratSect X _ d a b (emb 1)).injective
  rw [base_sect, show emb 1 = baseEmb from rfl, gal.refl]

lemma mul (g h : GalAbs ℚ) (x : RatP X ℚ_[ℓ] d a b) :
    galQ X d a b ℓ (g*h) x = galQ X d a b ℓ g (galQ X d a b ℓ h x) := by
  apply (ratSect X _ d a b (emb (g*h))).injective
  rw [base_sect,sect,base_sect,gal.trans]

lemma continuous (l : Module.Dual ℚ_[ℓ] (RatP X ℚ_[ℓ] d a b)) (x) :
    Continuous (fun g => l (galQ X d a b ℓ g x)) := by
  induction x using gal.ind with
  | ext y =>
    simp only [RatIntegral.gal_ext]
    refine continuous_iff_continuousAt.mpr (fun g => tendsto_dual (fun n => ?_) l)
    filter_upwards [(RatFinite.isLocallyConstant baseEmb (extend (B ℓ n) y)).eventually_eq g]
      with h hh
    rw [RatIntegral.mod_eq,RatIntegral.mod_eq]
    exact hh
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul _ _ hx => simp only [map_smul]; exact continuous_const.mul hx

end galQ

end BSD.Common.TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer
