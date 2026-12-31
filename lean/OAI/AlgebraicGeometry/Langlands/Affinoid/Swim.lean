module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Pool
import OAI.AlgebraicGeometry.Langlands.PerturbationOfAffinoidGenerators
import OAI.AlgebraicGeometry.Langlands.Affinoid.FinitePush

/-!
# Constant degree in a parametric family by residue matching
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open TateAlg IsScalarTower

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {Y : Type} [NormedCommRing Y] [NormedAlgebra K Y] [IsUltrametricDist Y]
    [CompleteSpace Y] [Affinoid K Y]
  {S : Type} [NormedCommRing S] [NormedAlgebra K S] [IsUltrametricDist S]
    [CompleteSpace S] [Affinoid K S]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]
  {W : Type} [NormedCommRing W] [NormedAlgebra K W] [IsUltrametricDist W]
    [CompleteSpace W] [Affinoid K W]
  {ι : Type} [Finite ι]

abbrev IsPair (a : A →ₐ[K] S) (b : B →ₐ[K] S) : Prop :=
  IsPushout (Algebra.ofId K A) (Algebra.ofId K B) a b

lemma IsPair.lift {a : A →ₐ[K] S} {b : B →ₐ[K] S} (h : IsPair a b)
    (u : A →ₐ[K] W) (v : B →ₐ[K] W) :
    ∃ w : S →ₐ[K] W, (∀ x, w (a x) = u x) ∧ (∀ x, w (b x) = v x) := by
  obtain ⟨w,h,j⟩ := h.exists_lift u v (Subsingleton.elim ..)
  exact ⟨_,DFunLike.congr_fun h,DFunLike.congr_fun j⟩

lemma IsPair.uniq {a : A →ₐ[K] S} {b : B →ₐ[K] S} (h : IsPair a b)
    {u v : S →ₐ[K] W} (e : ∀ x, u (a x) = v (a x)) (e' : ∀ x, u (b x) = v (b x)) :
    u = v :=
  h.ext (DFunLike.ext _ _ e) (DFunLike.ext _ _ e')


variable {a : A →ₐ[K] S} {b : B →ₐ[K] S} {f : ι → S}
  {q : A →ₐ[K] C} {x : ι → C} {p : C →ₐ[K] pool K f}
  {J : Type} [Finite J] {y : J → Y}

/-- `p` is the projection (parameters and our functions). Finite provided
the source sector has a finite map whose coordinates are residue-controlled
by the parameters. -/
lemma finite_swim (h : IsPair a b)
    (ha : ∀ i, p (q i) = poolIn K f (a i))
    (hx : ∀ i, PowerBounded (x i)) (hp : ∀ i, p (x i) = poolIn K f (f i))
    (u : Y →ₐ[K] B) (hu : u.Finite) (v : Y →ₐ[K] A)
    (hy : Generates (Algebra.ofId K Y) y)
    (match_y : ∀ (z : S →ₐ[K] K), (∀ i, ‖z (f i)‖ ≤ 1) →
      ∀ j, ‖z (b (u (y j))) - z (a (v (y j)))‖ < 1) :
    p.Finite := by
  obtain ⟨E,l,r,g⟩ := exists_pushout (Algebra.ofId K Y) (Algebra.ofId K C)
  change IsPair l r at g
  let b₀ := (poolIn K f).comp b
  obtain ⟨i,il,ir⟩ := g.lift (b₀.comp u) p
  have fin : i.Finite := by
    obtain ⟨D,t,s,H⟩ := exists_pushout u l
    obtain ⟨k,kt,ks⟩ := H.exists_lift b₀ i (DFunLike.ext _ _ il).symm
    have sk (x) : k (s (r x)) = p x := (DFunLike.congr_fun ks _).trans (ir x)
    rw [← ks]
    refine (AlgHom.Finite.of_surjective k ?_).comp (H.finite hu)
    obtain ⟨n,na,nb⟩ := h.lift ((s.comp r).comp q) t
    have en : k.comp n = poolIn K f := h.uniq (by simp [na,sk,ha]) (fun x => by
      rw [AlgHom.comp_apply, nb]
      exact DFunLike.congr_fun kt x)
    apply (pool_dom K f).cut_generates.surjective k n en
    exact fun j => ⟨s (r (x j)), power_map (hx j) (s.comp r), (sk _).trans (hp j)⟩
  have ei : i.comp r = p := DFunLike.ext _ _ ir
  rw [← ei]
  have tr := (g.base_change_gen hy).translate (fun j => q (v (y j)))
    (fun j => power_map (hy.power j) (q.comp v))
  apply tr.comp_finite i fin
  intro z j
  apply pt_small (K := K)
  intro z'
  rw [map_sub, il, ir, ha, map_sub]
  exact match_y (z'.comp (poolIn K f)) (pool_le K f z') j

/-- Slice the finite map over a parameter. -/
lemma Degree.slice (h : IsPair a b) {t : TateAlg ι K →ₐ[K] C} (hc : IsPair q t)
    (ha : ∀ i, p (q i) = poolIn K f (a i))
    (hp : p.comp t = pulse K f)
    {d} (hd : Degree p d)
    (r : A →ₐ[K] K) (w : S →ₐ[K] B)
    (wa : ∀ i, w (a i) = algebraMap K _ (r i)) (wb : ∀ i, w (b i) = i)
    {g : ι → B} (e : ∀ i, w (f i) = g i) :
    Stroke K g d := by
  obtain ⟨i,en,H,onD⟩ := pool_map w e
  obtain ⟨j,jq,jt⟩ := hc.lift ((Algebra.ofId K _).comp r) (AlgHom.id ..)
  replace jq : ∀ x, j (q x) = algebraMap K _ (r x) := jq
  replace jt : ∀ x, j (t x) = x := jt
  refine hd.base_change (g := j) (i := i) ?_
  have eq : i.comp p = (pulse K g).comp j :=
    hc.uniq (by simp [ha,en,wa,jq]) (fun x => by
      simp only [AlgHom.comp_apply, jt]
      rw [← onD, ← hp]
      rfl)
  apply pushout_of_lifts eq
  intro T _ _ _ _ _ u v hv
  let y := (u.comp (poolIn K f)).comp b
  have sq : y.comp w = u.comp (poolIn K f) := h.uniq (fun x => by
    simp only [AlgHom.comp_apply, wa, AlgHom.commutes, ← ha]
    simpa only [AlgHom.comp_apply, jq, AlgHom.commutes] using
      (DFunLike.congr_fun hv (q x)).symm) (by simp [wb,y])
  obtain ⟨z,zn,zi⟩ := H.exists_lift y u sq
  have zz (x) : z (i x) = u x := DFunLike.congr_fun zi x
  refine ⟨z, ⟨zi, DFunLike.ext _ _ fun x => ?_⟩, ?_⟩
  · rw [← onD, ← hp, AlgHom.comp_apply, AlgHom.comp_apply, zz]
    exact (DFunLike.congr_fun hv _).trans (congrArg v (jt x))
  · rintro k ⟨ki,-⟩
    apply pool_ext
    intro x
    rw [← wb x, ← en, zz]
    exact DFunLike.congr_fun ki _

variable (ι K A) in
lemma disk_pair : ∃ t : TateAlg ι K →ₐ[K] TateAlg ι A,
    IsPair (toAlgHom K A _) t := by
  exact ⟨_, (tate_isPushout ι (Algebra.ofId K A))⟩

/-- If the residue of a finite coordinate system (`Y`) of the testing factor
`B` is controlled by the residue of some functions of the parameter factor `A`,
on the pool of a family `f` (unit preimage), then each slice family has a degree,
uniform in the parameter. -/
lemma stroke_constant (h : IsPair a b) [IsDomain A]
    {n : ℕ} (pa : Parameters A n) (ps : Parameters S (n + Nat.card ι))
    (u : Y →ₐ[K] B) (hu : u.Finite) (v : Y →ₐ[K] A)
    (hy : Generates (Algebra.ofId K Y) y)
    (match_y : ∀ (z : S →ₐ[K] K), (∀ i, ‖z (f i)‖ ≤ 1) →
      ∀ j, ‖z (b (u (y j))) - z (a (v (y j)))‖ < 1) :
    ∃ d : ℕ, ∀ (r : A →ₐ[K] K) (w : S →ₐ[K] B),
      (∀ i, w (a i) = algebraMap K _ (r i)) → (∀ i, w (b i) = i) →
      Stroke K (w ∘ f) d := by
  obtain ⟨t,hc⟩ := disk_pair (ι := ι) K A
  obtain ⟨p,ha,hp⟩ := hc.lift ((poolIn K f).comp a) (pulse K f)
  replace ha : ∀ i, p (toAlgHom K A _ i) = poolIn K f (a i) := ha
  have fin := finite_swim h ha (x := t ∘ X)
    (fun i => power_map (powerBounded_X i) t)
    (fun i => (hp _).trans (pulse_X ..)) u hu v hy match_y
  obtain ⟨d,hd⟩ := degree_exists (pa.tate K ι) (ps.dom (pool_dom K f)) fin
  exact ⟨d,fun r w wa wb => hd.slice h hc ha (DFunLike.ext _ _ hp) r w wa wb (fun _ => rfl)⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
