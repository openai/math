module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.TestPoint
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Sample
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Rep
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Segre
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.GlobalAdapt
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Powers
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Packet
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Cube
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Initial

/-!
# The translation encoding

We construct a projective model Y encoding translation information
relative to an initial model X.
At each place v there is a test point z in X, and given coordinates of
a point in Y we can `readout` the result of adding/subtracting this point
to a point in X near z.
The formula is linear in the given coordinates; it uses a dominant packet
and there is some sample with unit determinant of evaluations.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open SFT PSpace

variable {B : Base} {A : AGp (Sp B.K)}
variable {X Y S : SFT B.X} {σ τ : Type}

/-- The two translations. -/
def shifts (m : Model A X) (f : AH S A) : Hor (S.prod X) (X.prod X) :=
  (m.translate f).join (m.translate (-f))

def readout {z : X.X} {r : ℕ} (g : Fin r → X.X.Os z)
    (slot : σ → Fin r → τ) {R : Type} [CommRing R]
    (φ : X.X.Os z →+* R) (T : τ → R) : σ → R :=
  fun a => ∑ i, φ (g i) * T (slot a i)

def Dominates (q : Y.X ⟶ PSpace τ) (v : B.V) {r : ℕ}
    (slot : σ → Fin r → τ) : Prop :=
  ∀ {S : SFT B.X} {R : Type} [CommRing R] [IsLocalRing R] [IsDomain R]
    {s : B.X.pt R} (hs : Over v s) (_ : HDense s) {f : Hor S Y}
    {x : S.pt s} {T}, f.Vec q x T → (∀ a i, hs.par ∣ T (slot a i)) → ∀ b, hs.par ∣ T b

def Works (m : Model A X) (n : Model A Y) (p : (X.prod X).X ⟶ PSpace σ)
    (q : Y.X ⟶ PSpace τ) {z : X.X} {r : ℕ} (g : Fin r → X.X.Os z)
    (slot : σ → Fin r → τ) : Prop :=
  ∀ {S : SFT B.X} (f : AH S A) {R : Type} [CommRing R] [IsLocalRing R]
    {s : B.X.pt R} (w : (S.prod X).pt s) (φ : X.X.Os z →+* R),
    (X.X.ptOs z).map φ = ((snd _ _).pt w).val →
    ∀ {T}, (f.land n).Vec q ((fst _ _).pt w) T →
      (shifts m f).Vec p w (readout g slot φ T)

/-- The model Y encodes translations. -/
def Encoding (m : Model A X) (n : Model A Y)
    (p : (X.prod X).X ⟶ PSpace σ) (q : Y.X ⟶ PSpace τ) : Prop :=
  ∀ v, ∃ (z : X.X) (r : ℕ) (g : Fin r → X.X.Os z) (slot : σ → Fin r → τ),
    TestPoint m v z ∧ Sample z g ∧ Dominates q v slot ∧ Works m n p q g slot

variable {R R' : Type} [CommRing R] [CommRing R']
variable {s : B.X.pt R} {t : B.X.pt R'} {v : B.V} {r : ℕ} {slot : σ → Fin r → τ}

lemma map_readout {z : X.X} (g : Fin r → X.X.Os z)
    (φ : X.X.Os z →+* R) (T : τ → R) (k : R →+* R') :
    k ∘ readout g slot φ T = readout g slot (k.comp φ) (k ∘ T) := by
  ext
  simp [readout]

lemma Over.center_incl [IsLocalRing R] (hs : Over v s) (k : R →+* R')
    (h : s.map k = t) (u : Horiz t) (a : v.O) :
    u.center.toRingHom (v.incl a) = k (hs.hom a) := by
  have e : u.center.toRingHom.comp v.incl = k.comp hs.hom :=
    localPt_inj v (by
      rw [← Scheme.pt.map_map, v.localPt_incl, ← Scheme.pt.map_map, map_hom, h]
      exact (congrArg B.η.hom.pt (Sp.pt_toRingHom u.center)).trans u.center_spec)
  exact DFunLike.congr_fun e a

lemma embPt_rd (n : Model A Y) (q : Y.X ⟶ PSpace τ)
    (u : Horiz s) (y : Y.pt s) :
    (n.hom ≫ q).pt (n.rd u y).val = embPt q y := by
  rw [Scheme.pt.pt_comp, n.rd_val]
  rfl

private lemma dominates (n : Model A Y) (q : Y.X ⟶ PSpace τ)
    (h : ∀ b : τ, (∃ i j, b = slot i j) ∨
      ∃ (a : σ) (c : Fin r → v.O),
        ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : A.alg.X.pt R) {T},
        Rep ((n.hom ≫ q).pt x) T →
        T b = ∑ j, (A.alg.π.pt x).toRingHom (v.incl (c j)) * T (slot a j)) :
    Dominates q v slot := by
  intro S R _ _ _ s hs d f x T vec dvd b
  rcases h b with ⟨i,j,rfl⟩|⟨a,c,w⟩
  · exact dvd i j
  have e : T b = ∑ j, hs.hom (c j) * T (slot a j) := by
    apply IsFractionRing.injective R (FractionRing R)
    let y := n.rd d.frac (f.app d.frac (mv _ rfl x))
    have hr : Rep ((n.hom ≫ q).pt y.val) (fr R ∘ T) := by
      rw [embPt_rd]
      exact vec _ rfl d.frac
    simpa only [y.property,hs.center_incl _ rfl,Function.comp_apply,map_sum,map_mul]
      using w _ hr
  rw [e]
  exact Finset.dvd_sum fun _ _ => dvd_mul_of_dvd_right (dvd ..) _

lemma embPt_shifts {ι : Type} (p : X.X ⟶ PSpace ι) (m : Model A X) (f : AH S A)
    [IsLocalRing R] (u : Horiz s) (w : (S.prod X).pt s) :
    embPt (twin p) ((shifts m f).app u w) =
    joinPt ((m.hom ≫ p).pt (m.rd u ((snd _ _).pt w) + f.app u ((fst _ _).pt w)).val)
      ((m.hom ≫ p).pt (m.rd u ((snd _ _).pt w) + -f.app u ((fst _ _).pt w)).val) := by
  rw [← AH.neg_app, ← m.rd_translate, ← m.rd_translate,
    embPt_rd,embPt_rd]
  let y := (m.translate f).app u w
  let z := (m.translate (-f)).app u w
  rw [embPt,pt_twin]
  change joinPt (p.pt ((fst _ _).pt (pairPt y z)).val)
    (p.pt ((snd _ _).pt (pairPt y z)).val) = _
  simp only [fst_pairPt,snd_pairPt]
  rfl

section

variable [AlgebraicGeometry.IsIntegral X.X] [Smooth X.π] {z : X.X}
variable {ι : Type} {port : ι × ι → Fin r → τ}

private lemma through_g (tz : FibTop X.π z) (hz : X.π z = v.x)
    (u : Horiz s) (x : X.pt s) (φ : X.X.Os z →+* R)
    (h : (X.X.ptOs z).map φ = x.val) :
    ∃ (ψ : Fr X →+* R) (k : (gBase X).map ψ = s),
      ψ.comp (toFr z) = φ ∧ mv ψ k (gPt X) = x := by
  have w : (osBase z).map φ = s := by rw [osBase, ← Scheme.pt.pt_map, h,x.property]
  obtain ⟨ψ,rfl⟩ := factor_toFr tz hz φ (by rwa [w])
  rw [← Scheme.pt.map_map, toFr_val] at h
  rw [← Scheme.pt.map_map,toFr_base] at w
  exact ⟨ψ,w,rfl,Subtype.ext h⟩

private lemma works (tz : FibTop X.π z) (hz : X.π z = v.x)
    (m : Model A X) (n : Model A Y) (p : X.X ⟶ PSpace ι) (q : Y.X ⟶ PSpace τ)
    (g : Fin r → X.X.Os z)
    (e : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp B.K).pt R}
      (ψ : Fr X →+* R) (b : (gHoriz X).center.map ψ = s) (y : A.pt s) {T},
      Rep ((n.hom ≫ q).pt y.val) T →
      let x := A.map ψ b (m.rd (gHoriz X) (gPt X))
      Rep (joinPt ((m.hom ≫ p).pt (x + y).val) ((m.hom ≫ p).pt (x + -y).val))
        (readout g port (ψ.comp (toFr z)) T)) :
    Works m n (twin p) q g port := by
  intro S f R _ _ s w φ h T vec R' _ _ t k b u
  obtain ⟨ψ,c,eq,x⟩ := through_g tz hz u ((snd _ _).pt (mv k b w)) (k.comp φ) (by
    rw [← Scheme.pt.map_map,h,pt_mv]; rfl)
  rw [embPt_shifts, ← x, m.rd_mv _ _ (gHoriz X), map_readout, ← eq]
  exact e _ _ _ (by rw [← f.rd_land n, embPt_rd, pt_mv]; exact vec _ _ u)

end

theorem encoding [AGp.DualTheory] [Smooth X.π] (a : A.AbVar)
    (m : Model A X) {ι : Type} [Finite ι] (p : X.X ⟶ PSpace ι)
    [Mono (prod.lift A.alg.π (m.hom ≫ p))] (test : ∀ v, ∃ z, TestPoint m v z) :
    ∃ (Y : SFT B.X) (n : Model A Y) (τ : Type) (_ : Finite τ) (q : Y.X ⟶ PSpace τ),
      Flat Y.π ∧ IsClosedImmersion (prod.lift Y.π q) ∧ Encoding m n (twin p) q := by
  have := a.geo
  have := a.projective
  have := IsProjective.isProper A.alg.π
  have := m.integral
  let s := (gHoriz X).center
  have sq := IsPullback.of_hasPullback A.alg.π s.hom
  obtain ⟨L,G,_,h,form⟩ :=
    cube_translate a (m.hom ≫ p) sq (m.rd (gHoriz X) (gPt X))
  have e : s.hom = Sp.map (algebraMap B.K (Fr X)) :=
    congrArg Scheme.pt.hom (show s = Sp.pt _ from
      B.η.hom.pt_injective ((gHoriz X).center_spec.trans (eta_Fr X).symm))
  obtain ⟨W,_,pack⟩ := packets (π := A.alg.π) (π' := pullback.snd _ _)
    (by rw [← e]; exact sq) h
  choose z t using test
  have := m.power_integral (Module.finrank B.K W)
  obtain ⟨I,_,_,u,c,c0,ad⟩ := global_adapt W.subtype Subtype.val_injective
    (Module.finBasis B.K W) z (fun v => (t v).base) (fun v => (t v).top)
  obtain ⟨f,mono,co,de⟩ := pack u c c0
  obtain ⟨Y,n,q,fl,cl,rfl⟩ := closure_model a f (closed_of_mono _ _ mono)
  refine ⟨Y,n,_,inferInstance,q,fl,cl,fun v => ?_⟩
  obtain ⟨i,⟨g,gval,sample⟩,dom⟩ := ad v
  refine ⟨z v, _, g, fun a k => (i,a,k), t v, sample, dominates n q ?_,
    works (t v).top (t v).base m n p q g ?_⟩
  · rintro ⟨j,b,k⟩
    by_cases h : j = i
    · subst j; exact .inl ⟨b,k,rfl⟩
    choose d w using dom j h k
    refine .inr ⟨b,d,?_⟩
    intro _ _ _ x T r
    simpa only [w] using co i j b k x r
  · intro _ _ _ _ ψ b y T r
    obtain ⟨x,xy,xψ,hx⟩ := form ψ b y
    have eq := de i x (T := T) (by rwa [xy])
    rw [xψ,hx] at eq
    unfold readout
    simpa only [RingHom.comp_apply,gval,Function.comp_apply,
      Submodule.coe_subtype] using eq

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
