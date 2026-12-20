module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Edge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.CocyClass

/-! # Universality from a cohomology basis -/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.UVBase

variable {K R T D : Type} [CommRing K] [CommRing R] [CommRing T] [CommRing D]
  {A : AGp (Sp K)} {s : K →+* R}

structure Ruler (U : A.UVBase) where
  c : Fin U.n → A.alg.X.Cocy
  coord {T : Type} [CommRing T] {t : (Sp K).pt T} (z : U.E.pt t) : Fin U.n → T
  move {T : Type} [CommRing T] {t : (Sp K).pt T} (z : U.E.pt t) (v : Fin U.n → T) :
    coord (z + U.i _ v) = coord z + v
  nat {T D : Type} [CommRing T] [CommRing D] {t : (Sp K).pt T} {t' : (Sp K).pt D}
    (φ : T →+* D) (h : t.map φ = t') (z : U.E.pt t) (m : Fin U.n) :
    coord (U.E.map φ h z) m = φ (coord z m) + (c m).val (U.p.pt _ z).val φ

variable {U : A.UVBase}

namespace Ruler

variable (r : Ruler U) (e : Edge A s)

private def combo (a : Fin U.n → R) : e.X.Cocy :=
  ∑ m, ((r.c m).pull e.p).scale e.q (a m)

def BasisOK : Prop :=
  letI := e.q.osc
  Function.Bijective (fun a : Fin U.n → R => ∑ m, a m • e.p.pullO 1 (Scheme.Cocy.cl (r.c m)))

private lemma bij (b : r.BasisOK e) :
    Function.Bijective (fun a => Scheme.Cocy.cl (r.combo e a)) := by
  unfold combo
  let := e.q.osc
  simp_rw [map_sum,Scheme.Cocy.cl_scale,Scheme.Cocy.cl_pull]
  exact b

variable {i : R →+* T} {j : R →+* D}

private def lin {n : ℕ} (a : Fin n → R) (i : R →+* T) : (Fin n → T) →ₗ[T] T :=
  ∑ m, i (a m) • LinearMap.proj m

private lemma lin_apply {n : ℕ} (a : Fin n → R) (v : Fin n → T) :
    lin a i v = ∑ m, i (a m) * v m := by
  simp [lin,LinearMap.sum_apply]

private lemma change_vars (a : Fin U.n → R) (φ : T →+* D) (h : φ.comp i = j)
    (z : U.E.atPt (i.comp s)) :
    lin a j (r.coord (U.E.mapPt φ (over s h) z)) =
      φ (lin a i (r.coord z)) + (r.combo e a).val (e.lift i (U.p.pt _ z)) φ := by
  subst j
  simp [lin_apply,combo,mapPt_eq,r.nat,mul_add,Finset.sum_add_distrib]

private lemma existence (b : r.BasisOK e) (c : Cocy A allTest s) :
    Nonempty (U.Split c) := by
  obtain ⟨d,hd⟩ := e.cocy c
  obtain ⟨a,ha⟩ := (r.bij e b).2 (Scheme.Cocy.cl d)
  dsimp only at ha
  obtain ⟨t⟩ := (Scheme.Cocy.cl_eq_zero (d - r.combo e a)).mp (by rw [map_sub,ha,sub_self])
  let f {T : Type} [CommRing T] (i : R →+* T) (z : U.E.atPt (i.comp s)) :=
    lin a i (r.coord z) + t.val (e.lift i (U.p.pt _ z))
  have nat {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
      (φ : T →+* D) (h : φ.comp i = j) (z : U.E.atPt (i.comp s)) :
      f j (U.E.mapPt φ (over s h) z) =
        φ (f i z) + c.val trivial trivial φ h (U.p.pt _ z) := by
    unfold f
    rw [r.change_vars e a φ h,U.p.pt_mapPt, ← e.map_lift φ h,
        t.nat,Scheme.Cocy.sub_val,hd φ h,map_add]
    abel
  have aff {T : Type} [CommRing T] (i : R →+* T) (z : U.E.atPt (i.comp s)) (v) :
      f i (z + U.i _ v) = f i z + lin a i v := by
    unfold f
    rw [r.move,map_add,map_add,p_i,add_zero]
    abel
  refine ⟨⟨fun _ i z => f i z - f i 0, fun _ _ => sub_self _,?_,?_⟩⟩
  · intro T _ _ i z k v
    have w := aff i 0 v
    rw [zero_add] at w
    rw [aff,map_smul,w]
    simp
    abel
  · intro T D _ _ i j _ _ φ h z
    have w := nat φ h 0
    rw [map_zero,map_zero,c.zero,add_zero] at w
    rw [nat φ h,w,map_sub]
    abel

structure Difference (U : A.UVBase) (s : K →+* R) where
  f {T : Type} [CommRing T] (i : R →+* T) (z : U.E.atPt (i.comp s)) : T
  zero {T : Type} [CommRing T] (i : R →+* T) : f i 0 = 0
  nat {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
    (φ : T →+* D) (h : φ.comp i = j) (z : U.E.atPt (i.comp s)) :
    f j (U.E.mapPt φ (over s h) z) = φ (f i z)
  aff {T : Type} [CommRing T] (i : R →+* T) (z : U.E.atPt (i.comp s))
    (k : T) (v : Fin U.n → T) :
    f i (z + U.i _ (k • v)) = f i z + k * f i (U.i _ v)

namespace Difference

variable (d : Difference U s)

private lemma add_vec {i : R →+* T} (z : U.E.atPt (i.comp s)) (v : Fin U.n → T) :
    d.f i (z + U.i _ v) = d.f i z + d.f i (U.i _ v) := by
  simpa using d.aff i z 1 v

private def vec (i : R →+* T) : (Fin U.n → T) →ₗ[T] T where
  toFun v := d.f i (U.i _ v)
  map_add' _ _ := by rw [map_add,add_vec]
  map_smul' k v := by simpa [d.zero] using d.aff i 0 k v

private def a : Fin U.n → R :=
  fun m => d.vec (.id R) (Pi.single m 1)

private lemma vec_eq (i : R →+* T) : d.vec i = lin d.a i := by
  apply (Pi.basisFun ..).ext
  intro m
  rw [Pi.basisFun_apply,lin_apply]
  simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold a
  change d.f i (U.i _ _) = i (d.f _ (U.i _ _))
  rw [← d.nat i (RingHom.comp_id i),mapPt_i]
  congr
  funext m'
  simp [Pi.single_apply,apply_ite i]

private def t (i : R →+* T) (x : A.atPt (i.comp s)) : T :=
  let z := (U.surj _ x).choose
  lin d.a i (r.coord z) - d.f i z

private lemma value (i : R →+* T) (z : U.E.atPt (i.comp s)) :
    d.t r i (U.p.pt _ z) = lin d.a i (r.coord z) - d.f i z := by
  unfold t
  obtain ⟨v,h⟩ := U.exists_add_i (U.surj _ (U.p.pt _ z)).choose_spec.symm
  dsimp only
  rw [h,r.move,map_add,d.add_vec]
  have : d.f i (U.i _ v) = lin d.a i v := by rw [← d.vec_eq]; rfl
  rw [this]
  abel

private lemma t_nat (φ : T →+* D) (h : φ.comp i = j) (x : A.atPt (i.comp s)) :
    d.t r j (A.mapPt φ (over s h) x) =
      φ (d.t r i x) + (r.combo e d.a).val (e.lift i x) φ := by
  obtain ⟨z,rfl⟩ := U.surj _ x
  rw [← U.p.pt_mapPt,value,value,d.nat φ h,r.change_vars e _ φ h,map_sub]
  abel

private lemma combo_zero : r.combo e 0 = 0 := by
  ext
  simp [combo]

private lemma vanishes (b : r.BasisOK e) (h : Rigid A)
    (i : R →+* T) (z : U.E.atPt (i.comp s)) : d.f i z = 0 := by
  have az : d.a = 0 := by
    apply (r.bij e b).1
    dsimp only
    rw [combo_zero,map_zero,Scheme.Cocy.cl_eq_zero]
    exact e.triv _ (d.t r) (fun φ h x => d.t_nat r e φ h x)
  have k := h.one s (d.t r) (fun φ h x => by
    rw [d.t_nat r e φ h,az,combo_zero,Scheme.Cocy.zero_val,add_zero]) i (U.p.pt _ z)
  rw [value, ← map_zero (U.p.pt _), value, d.zero, az,lin_apply,lin_apply] at k
  simpa using k

end Difference

lemma universal (b : r.BasisOK e) (h : Rigid A) :
    U.IsUniversal allTest s where
  exists_split := r.existence e b
  unique_split f g := by
    let d : Difference U s := {
      f := fun i z => f.val trivial i z - g.val trivial i z
      zero := fun i => by rw [f.zero,g.zero,sub_self]
      nat := fun φ h z => by
        rw [f.naturality trivial trivial φ h,g.naturality trivial trivial φ h,
            map_sub,add_sub_add_right_eq_sub]
      aff := fun _ _ _ _ => by rw [f.affine,g.affine,mul_sub]; abel
    }
    exact Split.ext (fun _ i z => sub_eq_zero.mp (d.vanishes r e b h i z))
  rigidity f nat _ _ _ i x y :=
    h.two s (f trivial) (fun φ h => nat trivial trivial φ h) i x y

end Ruler

end OAI.NumberTheory.Transcendence.AGp.UVBase
