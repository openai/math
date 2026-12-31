module

public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Coho
public import OAI.NumberTheory.Langlands.AG.Dormant.Euler
public import OAI.NumberTheory.Langlands.AG.WK.EulerEW
public import OAI.NumberTheory.Langlands.PerfModule.Perf

/-!
# Euler characteristic of dressed complexes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Dormant.Sleep

open Space Mesh

variable {k : Type} [Field k]
variable {X Y : Room k} {A B : CommAlgCat.{0} k}

def OK (X : Room k) (M : MD X.gd.net) :=
  ∃ L, Clad X L ∧ Nonempty (L.net ≅ M)

variable {L M : MD X.gd.net}

lemma ok_net {N : EQC X.gd} (n : Clad X N) : OK X N.net :=
  ⟨N,n,⟨Iso.refl _⟩⟩

lemma ok_iso (l : OK X L) (e : L ≅ M) : OK X M :=
  let ⟨_,n,⟨i⟩⟩ := l
  ⟨_,n,⟨i ≪≫ e⟩⟩

lemma ok_wet (m : OK X M) : M.Wet :=
  let ⟨N,_,⟨i⟩⟩ := m
  N.cart_net.wet.bij (MD.bij_iso i)

lemma ok_supp (m : OK X M) : M.NetSupp X.cap := by
  obtain ⟨_,n,⟨i⟩⟩ := m
  intro A _ x hx
  have := netSupp n.held n.fp.isFinite x hx
  exact (MD.isoApp i.symm x).injective.subsingleton

lemma ok_res (m : OK X M) (x : X.gd.net.pt A) :
    (BComplex.single (M.obj x) 0).Res :=
  let ⟨_,n,⟨i⟩⟩ := m
  ((n.len x.val x.property).congr (MD.isoApp i x)).perfModule.res 0

variable [AtlasInput k] [ChartedAPI k] [ChartedExtra k] [MeshAPI k]

omit [MeshAPI k] in
lemma van_iso {N : EQC X.gd} (m : M.Vanish) (i : N.net ≅ M) : Van N :=
  van_net (can X) (fun _ x _ => (MD.isoApp i x).injective ((m x _).trans (m x _).symm))

lemma resolving (X : Room k) : Resolving (OK X) where
  vanish m := by
    obtain ⟨_,⟨i⟩⟩ := m.cart.wet.exists_net (can X)
    exact ⟨_,clad_van (van_iso m i),⟨i⟩⟩
  bij b := ⟨fun m => ok_iso m b.iso,fun m => ok_iso m b.iso.symm⟩
  left s m n := by
    obtain ⟨_,⟨i⟩⟩ := ((ok_wet m).left (ok_wet n) s).exists_net (can X)
    obtain ⟨_,m,⟨j⟩⟩ := m
    obtain ⟨_,n,⟨k⟩⟩ := n
    obtain ⟨_,_,e⟩ := short_of_ses (can X) (s.iso i.symm j.symm k.symm)
    exact ⟨_,clad_kernel e m n,⟨i⟩⟩

lemma good {P : X.Gen} (p : Dress X P) : CD.Good (OK X) P.val.net := by
  have ok n : OK X (P.val.net.H n) := ⟨_,p n,iso_net P n⟩
  exact ⟨MeshAPI.bounded (can X) (fun n => ok_wet (ok n)),ok⟩

variable {V : Type*} [AddCommGroup V]

lemma liftTotal {R : EQC X.gd → V} (t : Total X R) :
    ∃ a, MD.Additive (OK X) a ∧ ∀ N, Clad X N → R N = a N.net := by
  let : Nonempty (EQC X.gd) := ⟨EQC.unit _⟩
  choose! N n using (fun M (m : OK X M) =>
    (show ∃ _, _ from m))
  refine ⟨fun M => R (N M),⟨?_,?_,?_⟩,?_⟩
  · intro M v
    obtain ⟨_,⟨i⟩⟩ := n M ((resolving X).vanish v)
    exact t.van (van_iso v i)
  · intro A B C u v w s
    obtain ⟨u,⟨i⟩⟩ := n _ u
    obtain ⟨v,⟨j⟩⟩ := n _ v
    obtain ⟨w,⟨l⟩⟩ := n _ w
    obtain ⟨_,_,e⟩ := short_of_ses (can X) (s.iso i.symm j.symm l.symm)
    exact t.ses u v w e
  · intro A B f m b
    obtain ⟨u,⟨i⟩⟩ := n _ m
    obtain ⟨_,⟨j⟩⟩ := n _ (ok_iso m b.iso)
    exact t.iso u (EQC.ofNetIso (can X) (i ≪≫ b.iso ≪≫ j.symm))
  · intro A u
    obtain ⟨_,⟨i⟩⟩ := n _ (ok_net u)
    exact t.iso u (EQC.ofNetIso (can X) i.symm)

omit [AtlasInput k] [ChartedAPI k] [ChartedExtra k] [MeshAPI k] in
lemma ofAdditive {a : MD X.gd.net → V} (ha : MD.Additive (OK X) a) :
    Total X (fun N => a N.net) where
  van h := ha.vanish (fun _ x _ => (h x.val).allEq ..)
  iso m e := ha.eq (ok_net m) (MD.bij_iso ((EQC.netFunctor _).mapIso e))
  ses l m n e := ha.ses (ok_net l) (ok_net m) (ok_net n) (ses e)

variable [Module ℚ V]

lemma euler_eq {R : EQC X.gd → V} {a : MD X.gd.net → V} (ha : MD.Additive (OK X) a)
    (h : ∀ N, Clad X N → R N = a N.net) {P : X.Gen} (p : Dress X P) :
    euler X R P = CD.euler a P.val.net :=
  congrArg CD.alt (funext fun n =>
    let ⟨e⟩ := iso_net P n
    (h _ (p n)).trans (ha.eq (ok_net (p n)) (MD.bij_iso e)))

lemma triangle {R : EQC X.gd → V} (t : Total X R) {P Q S : X.Gen}
    (p : Dress X P) (q : Dress X Q) (s : Dress X S)
    (e : WPerf.Triangle P.val Q.val S.val) :
    euler X R Q = euler X R P + euler X R S := by
  obtain ⟨_,ha,h⟩ := liftTotal t
  rw [euler_eq ha h p,euler_eq ha h q,euler_eq ha h s]
  exact (CD.additive_euler_of_resolving (resolving X) ha).triangle (good p) (good q)
    (good s) ((WPerf.triangle_iff_cd.mp e).pull _)

lemma recordEuler (X : Room k) : ∃ R, Total X R ∧ Reads X R := by
  have a := WK.additive_netClass (can X) (resolving X).toReplete ok_wet ok_supp
    (fun m _ => ok_res m)
  have b := a.single_of_replete (resolving X).toReplete
  refine ⟨_,ofAdditive b,fun P p => (euler_eq b (fun _ _ => rfl) p).trans ?_⟩
  rw [← a.euler_of_resolving (resolving X) (good p)]
  exact WK.netClass_net (can X) P.property

end OAI.NumberTheory.Langlands.AG.Dormant.Sleep
