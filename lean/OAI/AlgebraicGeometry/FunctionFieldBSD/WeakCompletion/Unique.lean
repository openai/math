module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Split
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.H1Descend

/-!
# Uniqueness and rigidity

A natural affine scalar-valued function on the universal extension, on the
WTest category, has a slope given by base elements. We can extend it to all
WC tests by affine-linearly extending its value at the tester and verifying
well-definedness using the probe pair tester. Then reduce to algebraic
uniqueness modulo every power of p.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Probe

open CategoryTheory _root_.AlgebraicGeometry AGp.UVBase

variable {K R T S : Type} [CommRing K] [CommRing R] [CommRing T] [CommRing S]
    {A : AGp (Sp K)}

variable {p : ℕ} {s : K →+* R} {U : A.UVBase}

def zeroCocy (A : AGp (Sp K)) (test : Test) (s : K →+* R) : Cocy A test s where
  val _ _ _ _ _ := 0
  zero _ _ _ _ := rfl
  comp := by intros; simp

abbrev FunctionOn (U : A.UVBase) (test : Test) (s : K →+* R) :=
  U.Split (zeroCocy A test s)

namespace FunctionOn

variable {test : Test}

lemma natural (f : FunctionOn U test s)
    {i : R →+* T} {j : R →+* S}
    (t : test T) (d : test S) (φ : T →+* S) (h : φ.comp i = j)
    (z : U.E.atPt (i.comp s)) :
    f.val d j (U.E.mapPt φ (over s h) z) = φ (f.val t i z) :=
  (f.naturality t d φ h z).trans (add_zero _)

variable {n : ℕ}

private def dot (l : Fin n → R) (i : R →+* T) : (Fin n → T) →ₗ[T] T where
  toFun v := ∑ j, v j * i (l j)
  map_add' := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by simp [mul_assoc,Finset.mul_sum]

private lemma dot_nat (l : Fin n → R) {i : R →+* T} {j : R →+* S}
    (φ : T →+* S) (h : φ.comp i = j) (v : Fin n → T) :
    φ (dot l i v) = dot l j (fun a => φ (v a)) := by
  subst j; simp [dot]

private def slope (f : FunctionOn U test s) (hR : test R) (j : Fin U.n) : R :=
  f.val hR (.id R) (U.i _ (Pi.single j 1))

private lemma add (f : FunctionOn U test s) (hR : test R)
    (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) (v : Fin U.n → T) :
    f.val t i (z + U.i _ v) = f.val t i z + dot (slope f hR) i v := by
  let lin : (Fin U.n → T) →ₗ[T] T := {
    toFun v := f.val t i (U.i _ v)
    map_add' v w := by
      simpa using f.affine t i (U.i _ v) 1 w
    map_smul' r v := by simpa [f.zero] using f.affine t i 0 r v }
  have eq : lin = dot (slope f hR) i := by
    apply (Pi.basisFun T (Fin U.n)).ext
    intro j
    simp [lin,dot, Pi.single_apply,slope]
    rw [← natural f hR t i (RingHom.comp_id i),mapPt_i]
    congr 2; ext; simp [Pi.single_apply,apply_ite i]
  rw [← eq]
  simpa [lin] using f.affine t i z 1 v

section

variable {P : Probe A} (F : Tester p s P.base)

private lemma factor_pair (hR : WTest p R)
    (t : WC p T) (i : R →+* T)
    (φ ψ : F.W →+* T) (h : φ.comp F.i = i) (k : ψ.comp F.i = i)
    (e : P.proj (φ.comp F.x) = P.proj (ψ.comp F.x)) :
    ∃ (D : Type) (_ : CommRing D) (_ : WTest p D) (j : R →+* D)
      (g u : F.W →+* D) (m : D →+* T),
      g.comp F.i = j ∧ u.comp F.i = j ∧
      P.proj (g.comp F.x) = P.proj (u.comp F.x) ∧
      m.comp j = i ∧ m.comp g = φ ∧ m.comp u = ψ := by
  obtain ⟨Q⟩ : Nonempty (Product P P) := inferInstance
  obtain ⟨G⟩ : Nonempty (Tester p s Q.obj.base) := inferInstance
  have hm := Q.matched G.over
  obtain ⟨g,gi,gx⟩ := F.exists_eval G.wc _ _ hm.left
  obtain ⟨u,ui,ux⟩ := F.exists_eval G.wc _ _ hm.right
  obtain ⟨m,mj,mx,my⟩ := Q.specialize G t i _ _
    ⟨by rw [← h]; exact over_comp F.over _,e⟩
  refine ⟨_,_,G.test Q.obj.flat hR,G.i,g,u,m,gi,ui,by rw [gx,ux,hm.proj],mj,?_,?_⟩
  · exact F.ext t (by rw [RingHom.comp_assoc,gi,mj,h])
      (by rw [RingHom.comp_assoc,gx,mx])
  · exact F.ext t (by rw [RingHom.comp_assoc,ui,mj,k])
      (by rw [RingHom.comp_assoc,ux,my])

variable (f : FunctionOn U (WTest p) s)
  (hR : WTest p R) (z : U.E.atPt (F.i.comp s))
  (hz : U.p.pt _ z = P.atPt _ F.over)

include hz

private lemma proj (φ : F.W →+* T) (i : R →+* T) (h : φ.comp F.i = i) :
    (U.p.pt _ (U.E.mapPt φ (over s h) z)).val.hom = P.proj (φ.comp F.x) := by
  rw [AGp.Hom.pt_mapPt,hz,proj_comp]; rfl

private lemma lift (t : WC p T) (i : R →+* T) (y : U.E.atPt (i.comp s)) :
    ∃ (φ : F.W →+* T) (h : φ.comp F.i = i) (v : Fin U.n → T),
      y = U.E.mapPt φ (over s h) z + U.i _ v := by
  obtain ⟨x,hx⟩ := P.proj_surjective (U.p.pt _ y).val.hom
  obtain ⟨φ,h,rfl⟩ := F.exists_eval t i x (P.base_of_proj hx)
  refine ⟨φ,h,U.exists_add_i (pt_ext ?_)⟩
  exact (proj F z hz φ i h).trans hx

private lemma agree (t : WC p T) (i : R →+* T)
    (φ ψ : F.W →+* T) (h : φ.comp F.i = i) (k : ψ.comp F.i = i)
    (v w : Fin U.n → T)
    (e : U.E.mapPt φ (over s h) z + U.i _ v =
      U.E.mapPt ψ (over s k) z + U.i _ w) :
    let c := f.val (F.test P.flat hR) F.i z
    φ c + dot (slope f hR) i v = ψ c + dot (slope f hR) i w := by
  have ep : P.proj (φ.comp F.x) = P.proj (ψ.comp F.x) := by
    rw [← proj F z hz φ i h, ← proj F z hz ψ i k]
    apply congrArg (fun x => (AGp.pt.val x).hom)
    simpa only [map_add,p_i,add_zero] using congrArg (U.p.pt _) e
  obtain ⟨D,_,d,j,g,u,m,gi,ui,eq,mj,rfl,rfl⟩ := factor_pair F hR t i φ ψ h k ep
  obtain ⟨a,ha⟩ := U.exists_add_i (pt_ext (by
    rw [proj F z hz g j gi,proj F z hz u j ui,eq]) :
    U.p.pt _ (U.E.mapPt g (over s gi) z) = U.p.pt _ (U.E.mapPt u (over s ui) z))
  have ev : v = (fun l => m (a l)) + w := by
    have hp := congrArg (U.E.mapPt m (over s mj)) ha
    rw [map_add,mapPt_i,AGp.mapPt_mapPt,AGp.mapPt_mapPt] at hp
    rw [hp,add_assoc,← map_add] at e
    exact U.inj _ (add_left_cancel e)
  dsimp only [RingHom.comp_apply]
  rw [← natural f _ d _ gi, ← natural f _ d _ ui, ha,
    add f hR, map_add, dot_nat _ _ mj, ev, map_add, add_assoc]

end

variable (f : FunctionOn U (WTest p) s) (hR : WTest p R)

include hR

private lemma extend (P : Probe A) :
    ∃ b : FunctionOn U (WC p) s,
      ∀ {T : Type} [CommRing T] (t : WTest p T) (i : R →+* T)
        (y : U.E.atPt (i.comp s)),
        b.val t.wc i y = f.val t i y := by
  obtain ⟨F⟩ : Nonempty (Tester p s P.base) := inferInstance
  obtain ⟨z,hz⟩ := U.surj _ (P.atPt _ F.over)
  let c := f.val (F.test P.flat hR) F.i z
  let l := slope f hR
  have ex {T : Type} [CommRing T] (t : WC p T) (i : R →+* T) (y : U.E.atPt (i.comp s)) :
      ∃ a : T, ∀ φ h v, y = U.E.mapPt φ (over s h) z + U.i _ v →
        a = φ c + dot l i v := by
    obtain ⟨φ,h,v,rfl⟩ := lift F z hz t i y
    exact ⟨_,fun ψ k w => agree F f hR z hz t i φ ψ h k v w⟩
  choose b hb using @ex
  have weak {T : Type} [CommRing T] (t : WTest p T) (i : R →+* T) (y : U.E.atPt (i.comp s)) :
      b t.wc i y = f.val t i y := by
    obtain ⟨φ,h,v,rfl⟩ := lift F z hz t.wc i y
    rw [hb _ _ _ φ h v rfl, add f hR, natural f (F.test P.flat hR) _ _ h]
  have nat {T S : Type} [CommRing T] [CommRing S] {i : R →+* T} {j : R →+* S}
      (t : WC p T) (d : WC p S) (m : T →+* S) (mi : m.comp i = j)
      (y : U.E.atPt (i.comp s)) :
      b d j (U.E.mapPt m (over s mi) y) = m (b t i y) := by
    obtain ⟨φ,h,v,rfl⟩ := lift F z hz t i y
    rw [hb t _ _ φ h v rfl,map_add m,dot_nat _ _ mi]
    exact hb _ _ _ (m.comp φ) (by rw [RingHom.comp_assoc,h,mi]) _ (by
      rw [map_add,mapPt_i,AGp.mapPt_mapPt])
  have zero {T : Type} [CommRing T] (t : WC p T) (i : R →+* T) : b t i 0 = 0 := by
    simpa only [map_zero,weak hR,f.zero] using nat hR.wc t i (RingHom.comp_id _) 0
  refine ⟨⟨b,zero,?_,fun t d m mi y => (nat t d m mi y).trans (add_zero _).symm⟩,weak⟩
  intro T _ t i y r v
  have plus (y : U.E.atPt (i.comp s)) (v) :
      b t i (y + U.i _ v) = b t i y + dot l i v := by
    obtain ⟨φ,h,w,e⟩ := lift F z hz t i y
    rw [hb _ _ _ φ h (w+v) (by rw [e,map_add,add_assoc]),hb _ _ _ φ h w e,map_add,add_assoc]
  have vec := plus 0 v
  rw [zero_add,zero,zero_add] at vec
  rw [plus,map_smul,smul_eq_mul,vec]

end FunctionOn

private lemma wc_nil {n : ℕ} (h : (p : T)^n = 0) : WC p T := by
  let f : DaggerRing p T →+* T := (ModPower.factor p (.id _) h).comp (Weak.reduce p _ n)
  apply (DaggerRing.wc p T).of_surjective f (fun x => ⟨DaggerRing.unit p _ x,rfl⟩)
  apply (ModPower.hausdorff_iff p).mpr
  exact fun _ _ e => congrArg (ModPower.factor p (.id _) h) (e n)

variable (V : A.UVE)

private lemma eq_zero_nil (f : FunctionOn V.toUVBase (WC p) s)
    {n : ℕ} (h : (p : T)^n = 0) (i : R →+* T) (y : V.E.atPt (i.comp s)) :
    f.val (wc_nil h) i y = 0 := by
  have test {S : Type} [CommRing S] (j : T →+* S) : WC p S :=
    wc_nil (n := n) (by rw [← map_natCast j,← map_pow,h,map_zero])
  let g : FunctionOn V.toUVBase allTest (i.comp s) := {
    val _ j z := f.val (test j) (j.comp i) z
    zero _ _ := f.zero ..
    affine _ _ _ _ _ := f.affine ..
    naturality := fun _ _ φ k _ => f.naturality _ _ φ (over i k) _ }
  let u : FunctionOn V.toUVBase allTest (i.comp s) := {
    val _ _ _ := 0
    zero _ _ := rfl
    affine := by intros; simp
    naturality := by intros; simp [zeroCocy] }
  exact congrArg (fun e => e.val trivial (.id T) y)
    ((V.universal _).unique_split g u)

private lemma eq_zero (hR : WTest p R) (f : FunctionOn V.toUVBase (WTest p) s)
    (t : WTest p T) (i : R →+* T) (y : V.E.atPt (i.comp s)) :
    f.val t i y = 0 := by
  obtain ⟨P⟩ := nonempty V.abVar
  obtain ⟨b,hb⟩ := FunctionOn.extend f hR P
  have := t.wc.hausdorff
  rw [← hb]
  apply ModPower.ext p
  intro n
  have h := ModPower.pow_eq_zero p T n
  rw [← FunctionOn.natural b _ (wc_nil h) _ rfl, map_zero]
  exact eq_zero_nil V b h _ _

lemma split_unique (hR : WTest p R) {c : Cocy A (WTest p) s}
    (f g : V.toUVBase.Split c) : f = g := by
  let u : FunctionOn V.toUVBase (WTest p) s := {
    val t i y := f.val t i y - g.val t i y
    zero t i := by rw [f.zero,g.zero,sub_self]
    affine t i z r v := by rw [f.affine,g.affine,mul_sub,add_sub_add_comm]
    naturality := fun t d φ h y => by
      rw [f.naturality t d φ h,g.naturality t d φ h,map_sub]
      simp [zeroCocy] }
  exact Split.ext (fun t i y => sub_eq_zero.mp (eq_zero V hR u t i y))

include V in
private lemma constant (hR : WTest p R)
    (f : ∀ {T : Type} [CommRing T] (_ : WTest p T) (i : R →+* T),
      A.atPt (i.comp s) → T)
    (nat : ∀ {T S : Type} [CommRing T] [CommRing S] {i : R →+* T} {j : R →+* S}
      (t : WTest p T) (d : WTest p S) (φ : T →+* S)
      (h : φ.comp i = j) (x : A.atPt (i.comp s)),
      f d j (A.mapPt φ (over s h) x) = φ (f t i x))
    (x : A.atPt s) :
    f hR (.id R) x = f hR (.id R) 0 := by
  let g : FunctionOn V.toUVBase (WTest p) s := {
    val t i y := f t i (V.p.pt _ y) - f t i 0
    zero _ _ := by simp
    affine := by intros; simp
    naturality := fun t d φ h y => by
      rw [map_sub, ← nat _ d φ h, ← nat _ d φ h, AGp.Hom.pt_mapPt, map_zero]
      exact (add_zero _).symm }
  obtain ⟨y,rfl⟩ := V.surj _ x
  exact sub_eq_zero.mp (eq_zero V hR g hR (.id R) y)

/-- Universality, conditional only on algebraization of H¹ over dagger-finite bases. -/
lemma universal (hK : DagFinite p K)
    (H : ∀ (P : Probe A) {B : Type} [CommRing B], DagFinite p B →
      ∀ (s : K →+* B), P.H1Surj (WC p) s)
    (hR : WTest p R) : V.toUVBase.IsUniversal (WTest p) s := by
  obtain ⟨P⟩ := nonempty V.abVar
  refine ⟨fun c => split V hR c (h1_descend hK hR (H P)),
    fun f g => split_unique V hR f g,?_⟩
  intro f nat T _ t i x y
  have a := constant (s := i.comp s) V t
      (fun d j z => f d (j.comp i) z (A.mapPt j (RingHom.comp_assoc s i j).symm y)) (by
        intro X Y _ _ j k u d φ h z
        rewrite [← nat u d φ (over i h)]
        subst k
        exact congrArg _ (AGp.mapPt_mapPt ..).symm)
      x
  rw [AGp.mapPt_id] at a
  refine a.trans (constant (s := i.comp s) V t
      (fun d j z => f d (j.comp i) 0 z) ?_ y)
  intro X Y _ _ j k u d φ h z
  rw [← nat u d φ (over i h),map_zero]

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Probe
