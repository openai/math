module

public import OAI.NumberTheory.Langlands.AG.Net
import OAI.NumberTheory.Langlands.AG.Bind
import OAI.NumberTheory.Langlands.AG.GD.Geometry
import OAI.NumberTheory.Langlands.AG.Net.Modules

/-!
# Passing to the net

Basic API theorems (support aside).
-/


open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Fluid.Cover Mesh BComplex

namespace Net
open K

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {A B C : CommAlgCat.{0} k}

section Modules

variable (m : Mark G.token) {M N : MD (mesh m)}

def md (M : MD (mesh m)) : Diag m.shape (modules k) where
  obj {_ x} _ := M.obj x
  arr f _ _ := ⟨_, M.map f.2⟩
  base _ _ _ := rfl
  comp f g _ _ _ := Modules.ext rfl fun v => (M.comp f.2 g.2 v).symm

lemma md_surjective (D : Diag m.shape (modules k)) : ∃ M, md m M = D := by
  let M : MD (mesh m) := {
    obj x := D.val x
    map a := Modules.sl _ (D.base_map ⟨_, a⟩)
    comp a b v := congrArg (fun t => Modules.run t v)
      (D.map_comp ⟨_, a⟩ ⟨_, b⟩).symm }
  refine ⟨M, ?_⟩
  change Diagram.mk D.obj _ _ _ = Diagram.mk D.obj D.arr D.base D.comp
  congr 1
  funext A B x y a h i
  exact Modules.ext (D.base a h i).symm fun _ => rfl

lemma mgood : (md m M).Good (Modules.pool k) :=
  fun _ _ _ => Modules.ok _

lemma mstrong : (md m M).Strong ↔ M.Cart :=
  ⟨fun h _ _ _ _ _ a => Modules.bc (h ⟨_, a⟩ trivial trivial),
   fun h _ _ _ _ a _ _ => Modules.cart (h a.2)⟩

lemma mwet (w : M.Wet) : (md m M).AlongFlat :=
  fun _ _ _ _ a _ _ h => Modules.cart (w a.2 h)

def mh (f : M ⟶ N) : (md m M).Nat (md m N) where
  app {_ x} _ := ⟨𝟙 _, f.app x⟩
  base _ := rfl
  nat a _ _ := Modules.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    fun v => (f.nat a.2 v).symm

lemma mh_surj (a : (md m M).Nat (md m N)) : ∃ f, mh m f = a :=
  ⟨⟨fun x => Modules.sl _ (a.base_eval x), fun b v =>
    congrArg (fun t => Modules.run t v) (a.naturality ⟨_, b⟩).symm⟩,
    Diagram.Nat.ext fun _ _ h => Modules.ext (a.base h).symm fun _ => rfl⟩

lemma mh_inj {f g : M ⟶ N} (h : mh m f = mh m g) : f = g :=
  MD.Hom.ext (by
    funext A x
    exact LinearMap.ext fun v => congrArg (fun a : (md m M).Nat (md m N) => Modules.run (a.eval x) v) h)

lemma mh_bij {f : M ⟶ N} (h : (mh m f).Iso) : MD.Bij f :=
  fun _ x => IsBC.bijective_iff.mp (Modules.bc (h (x := x) trivial))

end Modules

lemma kwet (m : Mark G.token) {P : CD (mesh m)} (w : P.Wet) : (kd m P).AlongFlat :=
  fun _ _ _ _ a _ _ h => (hit_cart ..).mpr (w a.2 h)

public lemma cart_md (h : G.CanNet) {M : MD G.net} (w : M.Wet) : M.Cart :=
  (mstrong G.flatMark).mp ((GD.dense h).strong (fun e => GD.selected_legs e h)
    (mgood _) (mwet _ w))

lemma cart_cd (h : G.CanNet) {P : CD G.net} (p : P.Perf) (w : P.Wet) : P.Cart :=
  (kd_strong G.flatMark).mp ((GD.dense h).strong (fun e => GD.selected_legs e h)
    ((kd_good _).mpr p) (kwet _ w))

lemma md_ext (h : G.CanNet) {M : MD G.net} (c : M.Cart) :
    ∃ N : EQC G, ∃ f : N.net ⟶ M, MD.Bij f := by
  obtain ⟨D, _, s, a, t⟩ := (GD.dense h).extend (mgood _) ((mstrong _).mpr c)
  obtain ⟨N, rfl⟩ := md_surjective (full G) D
  change MD G.mesh at N
  have k : N.Cart := (mstrong (full G)).mp s
  refine ⟨k.eqc, ?_⟩
  unfold EQC.net
  rw [k.eqc_md]
  change (md G.flatMark N.net).Nat (md G.flatMark M) at a
  obtain ⟨_, rfl⟩ := mh_surj _ a
  exact ⟨_, mh_bij _ t⟩

lemma cd_ext (h : G.CanNet) {P : CD G.net} (p : P.Perf) (c : P.Cart) :
    ∃ Q : WPerf X G.steps, ∃ f : Q.net ⟶ P, CD.Eqv f := by
  obtain ⟨D, d, t⟩ := dense_extend (GD.dense h) ((kd_whole _).mpr ⟨p, c⟩)
  obtain ⟨Q, rfl⟩ := WPerf.realize d
  exact ⟨Q, (kd_like G.flatMark).mp t⟩

lemma md_hom (h : G.CanNet) {M N : MD G.mesh}
    (m : M.Cart) (n : N.Wet) :
    Function.Bijective (MD.Hom.net : (M ⟶ N) → _) := by
  have e := (GD.dense h).bijective (mgood (full G)) ((mstrong _).mpr m) (mwet (full G) n)
  constructor
  · intro f g t
    exact mh_inj _ (e.1 (congrArg (mh G.flatMark) t))
  · intro f
    obtain ⟨a, r⟩ := e.2 (mh G.flatMark f)
    obtain ⟨g, rfl⟩ := mh_surj _ a
    exact ⟨g, mh_inj G.flatMark r⟩

lemma cd_hom (h : G.CanNet) {P Q : CD G.mesh}
    (p : P.Perf) (c : P.Cart) (w : Q.Wet) :
    (∀ f : P.net ⟶ Q.net, ∃ g : P ⟶ Q, CD.HRel g.net f) ∧
    ∀ f g : P ⟶ Q, CD.HRel f.net g.net → CD.HRel f g := by
  have e := (GD.dense h).bijective ((kd_good (full G)).mpr p)
    ((kd_strong _).mpr c) (kwet (full G) w)
  constructor
  · intro f
    obtain ⟨a, r⟩ := e.2 (kh G.flatMark f)
    obtain ⟨g, rfl⟩ := kh_surjective _ a
    exact ⟨g, (kh_eq G.flatMark).mp r⟩
  · intro f g t
    exact (kh_eq (full G)).mp (e.1 ((kh_eq G.flatMark).mpr t))

lemma triangle (h : G.CanNet) {P Q R : WPerf X G.steps} (t : CD.Triangle P.net Q.net R.net) :
    WPerf.Triangle P Q R :=
  WPerf.round_iff.mp (dense_round (GD.dense h) P.whole Q.whole R.whole
    ((kd_round G.flatMark P.perf_net Q.perf_net).mpr t))

lemma bounded (h : G.CanNet) {P : CD G.net} (w : ∀ n, (P.H n).Wet) : P.Bounded := by
  obtain ⟨A, x, fx, sx⟩ := h.atlas
  let i : G.net.pt A := ⟨x, fx⟩
  obtain ⟨l, u, b⟩ := (P.obj i).bound
  refine ⟨l, u, fun n e B y v => eq_local (A := B) ((sx y.val).mono ?_)⟩
  let M := P.H n
  have vanish (x : M.obj i) : x = 0 := vanishes (b n e) x
  have c : M.Cart := cart_md h (w n)
  rintro C φ ⟨ψ, r⟩ ff
  let z : G.net.pt C := ⟨_, GD.Pair.flat_map y.property ff⟩
  let a : G.net.arr φ y z := G.step rfl
  let g : G.net.arr ψ i z := G.step r
  have zero : (LinearMap.id : M.obj z →ₗ[C] M.obj z) = 0 := (c g).ext fun x => by
    rw [vanish x, map_zero, map_zero, map_zero]
  exact ⟨_, _, c a, (LinearMap.congr_fun zero _).trans (map_zero _).symm⟩

public lemma meshFlatAPI (k : Type) [CommRing k] : MeshFlatAPI k where
  h_bc := by
    intro _ _ φ ff _ _ a c n
    rw [← onH_hit φ]
    exact onH_bc _ _ ff ((hit_cart ..).mpr c) _
  cart_of_h := by
    intro _ _ φ ff _ _ a p q h
    exact (hit_cart φ a).mp (cart_of_onH _ (base_hit ..) ff p q fun n => by rw [onH_hit]; exact h n)

public lemma meshAPI (k : Type) [CommRing k]
    (support : ∀ {X : Space k} {G : GD X} (_ : G.CanNet) (P : WPerf X G.steps) (s : Set X.Pt),
      P.Supp s ↔ ∀ n, (P.net.H n).NetSupp s) : MeshAPI k where
  toMeshFlatAPI := meshFlatAPI k
  cart_md := cart_md
  cart_cd := cart_cd
  md_ext := md_ext
  md_hom := md_hom
  cd_ext := cd_ext
  cd_hom := cd_hom
  triangle := triangle
  bounded := bounded
  support := support

end Net
end OAI.NumberTheory.Langlands.AG
