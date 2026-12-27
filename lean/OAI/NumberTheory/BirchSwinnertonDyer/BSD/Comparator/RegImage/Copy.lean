module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Parcel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.InflateBij

/-!
# Copies and flights

* Zigzags: reflect and preserve (theories in degrees ≥ 0)
* `copy`: copying pages with change of coefficients (compatibility
  between Reader.Maps and Betti coefficients)
* uniqueness of reductions
* `read_iff`: Read criterion via tensor separation
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

public section

namespace RdAux
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage



private lemma qi_iff {A B : DG} (h : A.GE 0) (k : B.GE 0) (f : A.Hom B) :
    Reader.QI (cochains A h) (cochains B k) f.toAddMonoidHom ↔ f.QI := by
  rw [DG.Hom.qi_iff, f.H_injective_iff, f.H_surjective_iff]
  exact ⟨fun hf => ⟨hf.inj,hf.surj⟩,
    fun hf => ⟨fun _ _ => f.deg₀,fun x => (f.d_apply₀ x).symm,hf.1,hf.2⟩⟩

abbrev site (X : QP Ω) : Reader.Site := ⟨_,onSite X⟩

private def siteHom {X Y : QP Ω} (f : X ⟶ Y) :
    (site X).val.Hom (site Y).val := spaceHom f.hom

private def dg (C : Reader.Cochains) : DG :=
  ⟨C.A,C.d,C.part,C.sq,C.shift,C.proj,C.span⟩

private lemma ge (C : Reader.Cochains) : (dg C).GE 0 :=
  fun i h x d => d.symm.trans (C.low i h x)

private def liftTheory (T : Reader.Theory) : Theory (QP Ω) where
  obj X := dg (T.obj (site X))
  pull g := DG.Hom.mkZero (T.pull _ _ (siteHom g))
    (fun _ _ => T.deg _ _ (siteHom g) _ _) (fun _ => (T.chain _ _ (siteHom g) _).symm)
  pull_id _ := T.id _
  pull_comp f g := T.comp _ _ _ (siteHom f) (siteHom g)

private lemma lift_pos (T : Reader.Theory) : Pos (liftTheory T) := fun _ => ge _

abbrev root : QP Ω := QP.trivial _
abbrev pt : Dia (QP Ω) := Dia.of root

end RdAux

open BSD.Plate BSDSpec.RegImage
open RdAux
namespace Layout

variable {D : Dia (QP Ω)} (L : Layout D)
variable {T U : Theory (QP Ω)} (h : Pos T) (k : Pos U) {n : ℤ}

@[expose, instance_reducible]
def stage (x : Leaf (D.eval T) n) (u : Leaf (pt.eval T) 0) :
    Reader.Stage L.test (site root) n where
  T := theory h
  x := L.see h x.val
  cocycle := L.see_leaf h x
  u := u.val
  zeroCocycle := ⟨u.deg, u.cycle⟩

private lemma stages (a : Reader.Stage L.test (site root) n) :
    ∃ (T : Theory (QP Ω)) (h : Pos T), ∃ x u, L.stage h x u = a := by
  rcases a with ⟨T,x,hx,u,hu⟩
  obtain ⟨y,rfl⟩ := L.see_leaf_surj (lift_pos T) hx
  exact ⟨_,lift_pos T,y,⟨u,hu.1,hu.2⟩,rfl⟩

private lemma cx (f : T.Hom U) (x : Leaf (D.eval T) n) (y : Leaf (D.eval U) n) :
    (theory k).Boundary L.test n
        ((fun i => f.app (D.X i) (L.see h x.val i)) - L.see k y.val) ↔
      f.pass D x.cl = y.cl := by
  have e : (fun i => f.app (D.X i) (L.see h x.val i)) =
      L.see k (x.map (f.eval D)).val := funext fun i => (f.get_eval₀ D x.val i).symm
  rw [e, see_same, Leaf.cl_map]; rfl

include k in
private lemma cu (f : T.Hom U) (u : Leaf (pt.eval T) 0) (v : Leaf (pt.eval U) 0) :
    f.app root u.val = v.val ↔ f.pass pt u.cl = v.cl := by
  change (u.map (f.eval pt)).val = v.val ↔ (f.eval pt).H _ = _
  rw [← Leaf.cl_map]
  exact ⟨fun e => DG.cl_congr e, Leaf.val_eq (k root)⟩

private lemma step_iff (x : Leaf (D.eval T) n) (u : Leaf (pt.eval T) 0)
    (y : Leaf (D.eval U) n) (v : Leaf (pt.eval U) 0) :
    Reader.Step (L.stage h x u) (L.stage k y v) ↔
      ∃ f : T.Hom U, f.pass.Iso ∧ f.pass D x.cl = y.cl ∧ f.pass pt u.cl = v.cl := by
  constructor
  · rintro ⟨g,q,s,ex,eu⟩
    let f : T.Hom U :=
      ⟨fun X => DG.Hom.mkZero (g (site X))
        (fun _ _ => (q (site X)).deg _ _) (fun _ => ((q (site X)).chain _).symm),
        fun i => s _ _ (siteHom i)⟩
    have hf (X) : (f.app X).QI := (qi_iff (h X) (k X) _).mp (q (site X))
    exact ⟨f, fun _ => f.eval_qi _ (fun _ => hf _), (L.cx h k f x y).mp ex, (cu k f u v).mp eu⟩
  · rintro ⟨f,hf,ex,eu⟩
    exact ⟨fun X => (f.app (venue X)).toAddMonoidHom,
      fun _ => (qi_iff (h _) (k _) _).mpr (hf.vertex ..),
      fun _ _ g => f.natural (wrapHom g), (L.cx h k f x y).mpr ex, (cu k f u v).mpr eu⟩

lemma joined {p : T.Pass U} (hp : T.Connect U p)
    (x : Leaf (D.eval T) n) (u : Leaf (pt.eval T) 0)
    (y : Leaf (D.eval U) n) (v : Leaf (pt.eval U) 0)
    (ex : p D x.cl = y.cl) (eu : p pt u.cl = v.cl) :
    Reader.Joined (L.stage hp.ge.1 x u) (L.stage hp.ge.2 y v) := by
  induction hp with
  | direct f h k hf => exact .rel _ _ ((L.step_iff h k x u y v).mpr ⟨f,hf,ex,eu⟩)
  | @comp T V U p q _ _ hh kk =>
    obtain ⟨z,ez⟩ := Leaf.cl_surj _ ((q D).deg₀ x.cl_deg)
    obtain ⟨w,ew⟩ := Leaf.cl_surj _ ((q pt).deg₀ u.cl_deg)
    refine .trans _ _ _ (kk x u z w ez.symm ew.symm) (hh z w y v ?_ ?_)
    · rw [ez]; exact ex
    · rw [ew]; exact eu
  | @inv T U p _ e hh =>
    rw [Theory.Pass.inv_eq_iff] at ex eu
    exact .symm _ _ (hh y v x u ex.symm eu.symm)

private def Link (a b : Reader.Stage L.test (site root) n) : Prop :=
  ∀ T (h : Pos T) x u, L.stage h x u = a →
  ∀ U (k : Pos U) y v, L.stage k y v = b →
  ∃ p, T.Connect U p ∧ p D x.cl = y.cl ∧ p pt u.cl = v.cl

private lemma step_link {a b : Reader.Stage L.test (site root) n} (e : Reader.Step a b) :
    L.Link a b := by
  rintro T h x u rfl U k y v rfl
  obtain ⟨f,hf,ex,eu⟩ := (L.step_iff h k x u y v).mp e
  exact ⟨_,.direct f h k hf,ex,eu⟩

private lemma link {a b : Reader.Stage L.test (site root) n} (e : Reader.Joined a b) :
    L.Link a b := by
  induction e with
  | rel _ _ e => exact L.step_link e
  | refl a =>
    obtain ⟨T,h,x,u,rfl⟩ := L.stages a
    apply L.step_link
    rw [step_iff]
    refine ⟨T.id,?_⟩
    rw [Theory.pass_id]
    exact ⟨Theory.Pass.iso_id _,rfl,rfl⟩
  | symm _ _ _ ih =>
    intro T h x u ea U k y v eb
    obtain ⟨p,hp,ey,ev⟩ := ih _ _ _ _ eb _ _ _ _ ea
    exact ⟨_,hp.inv hp.iso,(p.inv_eq_iff ..).mpr ey.symm,(p.inv_eq_iff ..).mpr ev.symm⟩
  | trans _ b _ _ _ i j =>
    intro T h x u ea U k y v ec
    obtain ⟨V,l,z,w,eb⟩ := L.stages b
    obtain ⟨p,hp,ex,eu⟩ := i _ _ _ _ ea _ _ _ _ eb
    obtain ⟨q,hq,ez,ew⟩ := j _ _ _ _ eb _ _ _ _ ec
    refine ⟨_,hq.comp hp, ?_, ?_⟩
    · rw [Theory.Pass.comp_apply, ex, ez]
    · rw [Theory.Pass.comp_apply, eu, ew]

theorem joined_iff (x : Leaf (D.eval T) n) (u : Leaf (pt.eval T) 0)
    (y : Leaf (D.eval U) n) (v : Leaf (pt.eval U) 0) :
    Reader.Joined (L.stage h x u) (L.stage k y v) ↔
      ∃ p, T.Connect U p ∧ p D x.cl = y.cl ∧ p pt u.cl = v.cl :=
  ⟨fun e => L.link e T h x u rfl U k y v rfl,
   fun ⟨_,hp,ex,eu⟩ => L.joined hp x u y v ex eu⟩

end Layout

end

@[expose] public section

namespace RdAux
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage

abbrev floorQ (j : Ω →+* ℂ) := j.comp (algebraMap ℚ Ω)

abbrev story (D : Dia (QP ℚ)) (j : Ω →+* ℂ) := D.pt (floorQ j)

variable {D : Dia (QP ℚ)} (L : Layout D)
variable {j j' : Ω →+* ℂ}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {n : ℤ}


/-- Change the floor via its uniqueness. -/
def rehome (D : Dia (QP ℚ)) {r : ℚ →+* ℂ} (s : ℚ →+* ℂ) :
    ((D.pt r).B M).Hom ((D.pt s).B M) :=
  Subsingleton.elim r s ▸ (show ((D.pt r).B M).Hom ((D.pt r).B M) from DG.id _)

lemma rehome_self (D : Dia (QP ℚ)) (r : ℚ →+* ℂ) (x : (D.pt r).B M) :
    rehome D r x = x := rfl

lemma rehome_coeff (D : Dia (QP ℚ)) (r s : ℚ →+* ℂ) (u : M →+ N) (x : (D.pt r).B M) :
    rehome D s ((D.pt r).coeff u x) = (D.pt s).coeff u (rehome D s x) := by
  cases Subsingleton.elim r s; rfl


open Sm Sing
namespace Floor

variable (D : Dia (QP ℚ))

abbrev viewD (r : ℚ →+* ℂ) := D.map (lens r)

abbrev sheet (r : ℚ →+* ℂ) (M : Type) [AddCommGroup M] (n : ℤ) :=
  Leaf ((viewD D r).eval (SmRawTh M)) n

def eval {r : ℚ →+* ℂ} (x : sheet D r M n) (i : D.I) (b : ℕ) :=
  look (shape r (D.X i)) b ((viewD D r).get (SmRawTh M) x.val i)

lemma copy (r s : ℚ →+* ℂ) (f : M →+ N) (x : sheet D r M n) :
    ∃ y : sheet D s N n,
      (∀ i b c, f (eval D x i b ((D.X i).space.map (.id _) (Subsingleton.elim _ _) ∘ c)) =
        eval D y i b c) ∧
      bridge N (viewD D s) y.cl =
        rehome D s ((D.pt r).coeff f (bridge M (viewD D r) x.cl)) := by
  cases Subsingleton.elim r s
  refine ⟨x.map ((SmRawTh.coeff f).eval _), ?_, ?_⟩
  · intro i b c
    have e : (D.X i).space.map (g := r) (.id _) (Subsingleton.elim _ _) ∘ c = c :=
      funext fun _ => (D.X i).space.map_id _
    erw [e]
    unfold eval Leaf.map
    dsimp only
    rw [Theory.Hom.get_eval₀]
    exact (look_coeff _ f _ c).symm
  · rw [Leaf.cl_map]
    exact bridge_coeff _ f x.cl

end Floor

lemma copy (j' : Ω →+* ℂ) (f : M →+ N) (x : Page (over D) j M n) :
    ∃ y : Page (over D) j' N n,
      Reader.Maps models j j' L.diagram f (L.geo.total x) (L.geo.total y) ∧
      value y = rehome D (floorQ j') ((story D j).coeff f (value x)) := by
  obtain ⟨y,hy,e⟩ := Floor.copy D (floorQ j) (floorQ j') f x
  exact ⟨y, fun i b c _ => hy i b c, e⟩

lemma eval_inj (X : Reader.Site) (x y : ((models.T j M).obj X).A)
    (h : ∀ b c, X.val.SmoothCube j c →
      (models.singular j M).eval X b x c = (models.singular j M).eval X b y c) : x = y := by
  apply Shape.raw_ext
  intro b c
  rw [← look_good, ← look_good]
  exact h _ _ ((plots _ _ _ _).mpr c.good)

variable {L}

lemma maps_unique {f : M → N} {x y z}
    (h : Reader.Maps models j j' L.diagram f x y)
    (k : Reader.Maps models j j' L.diagram f x z) : y = z :=
  funext fun i => eval_inj _ _ _ (fun b c hc => (h i b c hc).symm.trans (k i b c hc))

private lemma normalized_unique (X : Reader.Site) (m : M)
    (x y : ((models.T j M).obj X).A)
    (dx : ((models.T j M).obj X).Deg 0 x)
    (dy : ((models.T j M).obj X).Deg 0 y)
    (hx : ∀ c, X.val.SmoothCube j c → (models.singular j M).eval X 0 x c = m)
    (hy : ∀ c, X.val.SmoothCube j c → (models.singular j M).eval X 0 y c = m) :
    x = y := by
  apply ((models.singular j M).bijective X 0 (fun _ => m)
    (fun _ _ ⟨i,_⟩ => Fin.elim0 i)).unique ⟨dx,hx⟩ ⟨dy,hy⟩

lemma reduction_unique {f : M → N} {m x}
    (r s : Reader.Reduction models j L.diagram n f m x) : r = s := by
  rcases r with ⟨_,_,h,u,du,hu⟩
  rcases s with ⟨_,_,k,v,dv,hv⟩
  obtain rfl := maps_unique h k
  obtain rfl := normalized_unique _ m u v du.1 dv.1 hu hv
  rfl

variable (L)

abbrev pin (j : Ω →+* ℂ) (m : M) : Page pt j M 0 :=
  anchor ((lens j).obj root) m

lemma value_pin (m : M) : value (pin j m) = bCnst (root.pt j) M m :=
  bridge_anchor ((lens j).obj root) m

abbrev hop (x : Page (over D) j M n) (m : M) :
    Reader.Stage L.diagram.geo models.pt n :=
  L.geo.stage (positive j M) x (pin j m)

lemma reduce (f : M →+ N) (m : N) (x : Page (over D) j M n) :
    ∃ (y : Page (over D) j N n)
      (r : Reader.Reduction models j L.diagram n f m (L.geo.total x)),
      r.stage = hop L y m ∧ value y = (story D j).coeff f (value x) := by
  obtain ⟨y,h,e⟩ := copy L j f x
  rw [rehome_self] at e
  let u := pin j m
  exact ⟨y,⟨_, L.geo.total_cocycle y, h, u.val, ⟨u.deg,u.cycle⟩,
    fun _ hc => look_cnst _ m ((plots _ root _ _).mp hc)⟩, rfl, e⟩

open scoped TensorProduct
variable {K : Type} [Field K] [CharZero K]

private lemma coeff_inflateN (S : Dia TopCat.{0}) (v : K ⊗[ℚ] (S.B ℚ).slice n)
    (l : K →ₗ[ℚ] ℚ) :
    S.coeff l.toAddMonoidHom (S.inflateN K n v) =
      (TensorProduct.lid ℚ _) ((l.rTensor _) v) := by
  induction v with
  | add _ _ u w => simp only [map_add, AddSubgroup.coe_add, u, w]
  | tmul a x =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Dia.inflateN_tmul]
    change S.coeff _ (a • S.extB (algebraMap ℚ K) x) = l a • (x : S.B ℚ)
    rw [← S.coeff_scale, ← S.coeff_scale, Dia.extB, Dia.coeff_coeff, Dia.coeff_coeff]
    have h : l.toAddMonoidHom.comp ((AddMonoidHom.smul a).comp
        (algebraMap ℚ K).toAddMonoidHom) = AddMonoidHom.smul (l a) := by
      ext q : 1
      change l (a * algebraMap ℚ K q) = _ * _
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [← h]; rfl

private lemma criterion (t) (u v : K ⊗[ℚ] ((story D inc).B ℚ).slice n)
    (c : M →+ K) (x : Page (over D) j M n)
    (hu : rehome D (floorQ inc) ((story D j).coeff c (value x)) =
      (story D inc).inflateN K n u) :
    (L.basis n t).Read j v c (L.geo.total x) ↔ u = v := by
  have key (l : K →ₗ[ℚ] ℚ) :
      ∃ y : Page (over D) inc ℚ n,
        Reader.Maps models j inc L.diagram (l ∘ c) (L.geo.total x) (L.geo.total y) ∧
        value y = BC.coeff l u := by
    obtain ⟨y,hy,e⟩ := copy L inc (l.toAddMonoidHom.comp c) x
    refine ⟨y,hy,?_⟩
    rw [e, ← Dia.coeff_coeff, rehome_coeff, hu]
    exact coeff_inflateN _ u l
  constructor
  · intro h
    apply BC.coeff_ext
    intro l
    obtain ⟨y,hy,e⟩ := key l
    obtain ⟨z,hz,hb⟩ := h.2 l
    obtain rfl := maps_unique hz hy
    exact Subtype.ext (e.symm.trans ((L.geo.rep_boundary y _).mp hb))
  · rintro rfl
    refine ⟨L.geo.total_cocycle x, ?_⟩
    intro l
    obtain ⟨y,hy,e⟩ := key l
    exact ⟨_,hy,(L.geo.rep_boundary y _).mpr e⟩

lemma read_iff (t) (v : K ⊗[ℚ] ((story D inc).B ℚ).slice n)
    (c : M →+ K) (x : Page (over D) j M n) :
    (L.basis n t).Read j v c (L.geo.total x) ↔
      rehome D (floorQ inc) ((story D j).coeff c (value x)) =
        (story D inc).inflateN K n v := by
  have d := (rehome D (floorQ inc)).deg₀ (((story D j).coeff c).deg₀ (value_deg x))
  obtain ⟨u,e⟩ := (D.inflateN_bijective K (floorQ inc) n).2 ⟨_,d⟩
  rw [criterion L t u v c x (congrArg Subtype.val e.symm)]
  constructor
  · rintro rfl
    exact congrArg Subtype.val e.symm
  · intro h
    exact (story D inc).inflateN_injective K n (e.trans (Subtype.ext h))

lemma read_id {K : Type} [Field K] [CharZero K] (t)
    (v : K ⊗[ℚ] ((story D inc).B ℚ).slice n) (x : Page (over D) inc K n) :
    (L.basis n t).Read inc v id (L.geo.total x) ↔
      value x = (story D inc).inflateN K n v := by
  refine (read_iff L t v (.id K) x).trans ?_
  rw [rehome_self, Dia.coeff_id]
  rfl

end RdAux

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
