module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.TraceFundamental
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Directed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bredon
import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Algebra.Module.Injective

@[expose] public noncomputable section

/-!
# Duality via oppositely paired squares

Diagram chase for duality over Mayer--Vietoris squares. For two
bicartesian squares going in opposite directions, suppose their terms
are paired, with all the opposing arrows adjoint under the pairing.
We get an adjunction (up to sign) for the connecting maps, provided
the pairings and adjunction were at cochain level (`δ_adjoint`).
And we get a five-lemma transfer for duality at a corner of the squares,
when the pairing is valued in an injective module (`dual_corner`).

Then the actual duality proof follows by Bredon induction (`duality_impl`).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.DG.Bicart

open Function

variable {A B C D A' B' C' D' : DG}
  {p : A.Hom B} {q : A.Hom C} {i : B.Hom D} {j : C.Hom D}
  {p' : B'.Hom A'} {q' : C'.Hom A'} {i' : D'.Hom B'} {j' : D'.Hom C'}
  (s : Bicart p q i j) (s' : Bicart i' j' p' q')

theorem δ_adjoint {E : DG}
    (a : A.Pair A' E) (b : B.Pair B' E) (c : C.Pair C' E) (d : D.Pair D' E)
    (hp : ∀ x y, b (p x) y = a x (p' y)) (hq : ∀ x y, c (q x) y = a x (q' y))
    (hi : ∀ x y, d (i x) y = b x (i' y)) (hj : ∀ x y, d (j x) y = c x (j' y))
    (x : D.H) (y : A'.H) :
    a.H (s.δ x) y = -d.H (D.H.odd x) (s'.δ y) := by
  obtain ⟨u,⟨x₁,x₂⟩,_,_,hx,rfl,ex⟩ := s.triangle.representatives x
  obtain ⟨v,⟨y₁,y₂⟩,_,_,hy,rfl,ey⟩ := s'.triangle.representatives y
  unfold δ
  rw [← ex, ← ey, odd_cl,Pair.H_cl,Pair.H_cl, eq_neg_iff_add_eq_zero,
    ← cl_add, cl_eq_zero]
  have xp : p u = B.d x₁ := congrArg Prod.fst hx
  have xq : q u = C.d x₂ := congrArg Prod.snd hx
  have yi : i' v = B'.d y₁ := congrArg Prod.fst hy
  have yj : j' v = C'.d y₂ := congrArg Prod.snd hy
  refine ⟨b x₁ y₁ - c x₂ y₂, ?_⟩
  simp [← xp, ← xq, ← yi, ← yj, hp,hq,hi,hj]
  abel

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Injective R M]

private theorem factor {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] (f : X →ₗ[R] Y) (g : X →ₗ[R] M)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ k : Y →ₗ[R] M, ∀ x, k (f x) = g x := by
  have inj : Injective (f.ker.liftQ f le_rfl) := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := f.ker.mkQ_surjective x
    exact fun e => (Submodule.Quotient.mk_eq_zero _).mpr e
  obtain ⟨k,hk⟩ := Module.Injective.out _ inj (f.ker.liftQ g (fun x => h x))
  exact ⟨k,fun x => hk (f.ker.mkQ x)⟩

variable [Module R A] [Module R B] [Module R C] [Module R D]
  [A.Linear R] [B.Linear R] [C.Linear R] [D.Linear R]

/-- Duality at three corners gives it at the fourth. -/
theorem dual_corner
    (lp : p.Linear R) (lq : q.Linear R)
    (li : i.Linear R) (lj : j.Linear R)
    (a : A'.H →+ A.H →ₗ[R] M)
    (b : B'.H →+ B.H →ₗ[R] M)
    (c : C'.H →+ C.H →ₗ[R] M)
    (d : D'.H →+ D.H →ₗ[R] M)
    (hp : ∀ x y, b y (p.H x) = a (p'.H y) x)
    (hq : ∀ x y, c y (q.H x) = a (q'.H y) x)
    (hi : ∀ x y, d y (i.H x) = b (i'.H y) x)
    (hj : ∀ x y, d y (j.H x) = c (j'.H y) x)
    (hδ : ∀ x y, a y (s.δ x) = -d (s'.δ y) (D.H.odd x))
    (ha : Bijective a) (hb : Bijective b) (hc : Bijective c) :
    Bijective d := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y dy
    have iy : i'.H y = 0 := hb.1 (LinearMap.ext fun _ => by rw [← hi,dy,map_zero]; rfl)
    have jy : j'.H y = 0 := hc.1 (LinearMap.ext fun _ => by rw [← hj,dy,map_zero]; rfl)
    obtain ⟨t,rfl⟩ := (s'.exact_left y).mp ⟨iy,jy⟩
    -- Extend the functional a(t) across (p,q); exactly the obstruction vanishes.
    obtain ⟨k,hk⟩ := factor (lp.H.map.prod lq.H.map) (a t) (fun x e => by
      obtain ⟨x,rfl⟩ := (s.exact_left x).mp ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
      simp [hδ,dy])
    obtain ⟨u,eu⟩ := hb.2 (k.comp (LinearMap.inl ..))
    obtain ⟨v,ev⟩ := hc.2 (k.comp (LinearMap.inr ..))
    refine (s'.exact_right t).mpr ⟨u,-v,ha.1 (LinearMap.ext fun x => ?_)⟩
    rw [map_neg,sub_neg_eq_add,map_add,LinearMap.add_apply,← hp,← hq,eu,ev,← hk]
    change k (p.H x,0) + k (0,q.H x) = k (p.H x,q.H x)
    rw [← map_add]; simp
  · intro t
    -- First glue over B and C.
    obtain ⟨u,eu⟩ := hb.2 (t.comp li.H.map)
    obtain ⟨v,ev⟩ := hc.2 (t.comp lj.H.map)
    have e : p'.H u = q'.H v := ha.1 (LinearMap.ext fun x => by
      rw [← hp,← hq,eu,ev]
      exact congrArg t (Hom.H_comm s.comm x))
    obtain ⟨y,rfl,rfl⟩ := s'.glue e
    -- Remaining functional (twisted by parity) factors through δ.
    let par : D.H →ₗ[R] D.H :=
      { D.H.odd with map_smul' := fun r x => D.H.odd_smul r x }
    have vi (x) : d y (i.H x) = t (i.H x) := by rw [hi,eu]; rfl
    have vj (x) : d y (j.H x) = t (j.H x) := by rw [hj,ev]; rfl
    obtain ⟨k,hk⟩ := factor (s.δ_linear lp lq li lj).map ((d y - t).comp par) (fun x h => by
      change d y (D.H.odd x) - t (D.H.odd x) = 0
      obtain ⟨b,c,rfl⟩ := (s.exact_right x).mp h
      rw [map_sub,i.H.odd_apply₀,j.H.odd_apply₀,map_sub,map_sub,vi,vj,sub_self])
    obtain ⟨w,rfl⟩ := ha.2 k
    refine ⟨y + s'.δ w, LinearMap.ext fun x => ?_⟩
    specialize hk (D.H.odd x)
    change a w (s.δ (D.H.odd x)) = d y (D.H.odd (D.H.odd x)) - t (D.H.odd (D.H.odd x)) at hk
    rw [hδ,D.H.odd_odd] at hk
    rw [map_add,LinearMap.add_apply,neg_eq_iff_eq_neg.mp hk,neg_sub,add_sub_cancel]

end BSD.Plate.DG.Bicart

namespace BSD.Plate.Stage.Orientation

open Function Set _root_.Topology Topology TopologicalSpace Sing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Stage X} {B : Stage Y} (o : A.Orientation) (p : B.Orientation)
  (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
  {n : ℕ} {U V W : Opens X}

/-- The induction property. -/
def Duality : Prop :=
  Bijective (o.pdOver R M).flip

/-- Adjunction used in the induction. -/
theorem pdIncl (hd : ∀ x, A.dim x = n) (h : U ≤ V)
    (x : CompactBetti U R) (y : Betti V M) :
    (o.cut V).pdOver R M (bCompactIncl h R x) y =
    (o.cut U).pdOver R M x (bPull (oeIncl h).continuous M y) :=
  pdWith_push _ _ (fun z => hd z.val) _ (o.preserves_inclusion h)
    (.smul : R →+ M →+ M) x y

/-- The pairings before trace, with output pushed to the ambient space. -/
private def raw (U : Opens X) : DG.Pair (CoCompact U R) (Sing.Co U M) (CoCompact X M) :=
  (kRightWith _ .smul).post (compactPush U.isOpenEmbedding' M)

private theorem adj_raw [MetrizableSpace X] (h : U ≤ V) (x : CoCompact U R) (y : Sing.Co V M) :
    raw R M V (compactIncl h R x) y =
    raw R M U x (Sing.pull (oeIncl h).continuous M y) := by
  unfold raw
  rw [DG.Pair.post_apply, DG.Pair.post_apply,
    ← compactPush_kRightWith, compactPush_compactPush]

private theorem pd_raw (hd : ∀ x, A.dim x = n) (x : CompactBetti U R) (y : Betti U M) :
    (o.cut U).pdOver R M x y = o.trace M ((raw R M U).H x y) := by
  rw [raw,DG.Pair.H_post,DG.Pair.post_apply,
    (o.cut U).trace_push o hd _ (o.preserves_cut U), pdOver_eq]

private theorem merge [Module.Injective R M] (hd : ∀ x, A.dim x = n)
    (hu : (o.cut U).Duality R M) (hv : (o.cut V).Duality R M)
    (hw : (o.cut (U ⊓ V)).Duality R M) :
    (o.cut (U ⊔ V)).Duality R M := by
  have := A.metrizableSpace
  have p : U ⊓ V ≤ U := inf_le_left
  have q : U ⊓ V ≤ V := inf_le_right
  have i : U ≤ U ⊔ V := le_sup_left
  have j : V ≤ U ⊔ V := le_sup_right
  have s := compactIncl_bicart U V R
  have mv : MV (Opens.inclusion p) (Opens.inclusion q)
      (Opens.inclusion i) (Opens.inclusion j) :=
    MV.union U.isOpen V.isOpen
  have s' := mv.co M
  have L {U V : Opens X} (h : U ≤ V) : (compactIncl h R).Linear R :=
    compactPush_linear _ R R
  let k (T : Opens X) := ((o.cut T).pdOver R M).flip.toAddMonoidHom
  refine s.dual_corner s' (L p) (L q) (L i) (L j)
    (k _) (k _) (k _) (k _)
    (o.pdIncl R M hd p) (o.pdIncl R M hd q)
    (o.pdIncl R M hd i) (o.pdIncl R M hd j) ?_ hw hu hv
  intro x y
  change (o.cut _).pdOver R M _ _ = -(o.cut _).pdOver R M _ _
  rw [pd_raw o R M hd, pd_raw o R M hd,← map_neg]
  rw [s.δ_adjoint s' (raw R M _) (raw R M _) (raw R M _) (raw R M _)
    (adj_raw R M p) (adj_raw R M q) (adj_raw R M i) (adj_raw R M j)]

private abbrev res {U V : Opens X} (h : U ≤ V) (M : Type) [AddCommGroup M] :=
  bPull (oeIncl h).continuous M

section

variable {M₀ : Type} [AddCommGroup M₀] {s : Set (Opens X)}

/-- Apply directed-gluing of Betti classes, with a uniform degree support bound. -/
private theorem glue (d : DirCover s) (hm : AddLimits M₀) :
    (∀ x : Betti ↥(sSup s) M₀,
      (∀ U (w : U ∈ s), res (le_sSup w) M₀ x = 0) → x = 0) ∧
    (∀ (t : Finset ℤ) (f : ∀ i : s, Betti i.val M₀),
      (∀ i j (h : i.val ≤ j.val), res h M₀ (f j) = f i) →
      (∀ i, ∑ k ∈ t, (Betti i.val M₀).part k (f i) = f i) →
      ∃ x : Betti ↥(sSup s) M₀, ∀ i, res (le_sSup i.2) M₀ x = f i) := by
  have : Nonempty s := d.ne.to_subtype
  let W := sSup s
  let T (i : s) : Set W := Subtype.val ⁻¹' (i.val : Set X)
  have op (i) : IsOpen (T i) := i.val.isOpen.preimage continuous_subtype_val
  have cov : ⋃ i, T i = univ := eq_univ_of_forall fun x => by
    obtain ⟨U,w,h⟩ := Opens.mem_sSup.mp x.2
    exact mem_iUnion.mpr ⟨⟨U,w⟩,h⟩
  have dir : Directed (· ⊆ ·) T := fun i j => by
    obtain ⟨k,h,h'⟩ := d.dir.directed_val i j
    exact ⟨k, preimage_mono h, preimage_mono h'⟩
  let c (i : s) := Opens.inclusion (le_sSup i.2)
  let a (i : s) (x : T i) : i.1 := ⟨_,x.2⟩
  have ha (i) : Continuous (a i) := by unfold a; fun_prop
  let p (i : s) (x : i.1) : T i := ⟨c i x,x.2⟩
  have hp (i) : Continuous (p i) := (oeIncl _).continuous.subtype_mk _
  constructor
  · intro x hx
    apply hm.bRes_ext T dir op cov
    intro i
    rw [map_zero]
    exact (bPull_bPull (ha i) (oeIncl (le_sSup i.2)).continuous x).symm.trans
      (by rw [hx i.1 i.2,map_zero])
  · intro t f hf fs
    have e (k : ℤ) : ∃ x : Betti W M₀, ∀ i,
        res (le_sSup i.2) M₀ x = (Betti i.val M₀).part k (f i) := by
      obtain ⟨x,_,hx⟩ := hm.exists_bRes T dir op cov
        (fun i => bPull (ha i) M₀ ((Betti i.val M₀).part k (f i)))
        (fun i => DG.Hom.deg₀ _ (DG.deg_part ..)) (by
          intro i j hij
          have h : i.val ≤ j.val := fun x hx => hij (p i ⟨x,hx⟩).2
          rw [← hf i j h, DG.Hom.part_apply₀,bPull_bPull,bPull_bPull])
      refine ⟨x,fun i => (bPull_bPull (hp i) continuous_subtype_val x).symm.trans ?_⟩
      rw [hx,bPull_bPull]
      change bPull continuous_id M₀ _ = _; simp
    choose x hx using e
    exact ⟨∑ k ∈ t, x k, fun i => by simp [hx,fs]⟩
end

private theorem dual_bound (hd : ∀ x, A.dim x = n) (h : o.Duality R M)
    (x : Betti X M) :
    ∑ i ∈ Finset.Icc 0 (n:ℤ), (Betti X M).part i x = x := by
  rw [DG.sum_part_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  obtain d|d := lt_or_ge i 0
  · exact Betti_GE X M d (DG.deg_part ..)
  have l : (n:ℤ) - i < 0 := by omega
  apply h.1
  rw [map_zero]
  refine LinearMap.ext fun y => ?_
  change o.pdOver R M y ((Betti X M).part i x) = 0
  rw [← pdOver_parts o hd (sub_add_cancel ..),
    (KCo_GE _ _).H l (DG.deg_part ..), map_zero]
  rfl

private theorem union [Module.Injective R M] (hd : ∀ x, A.dim x = n)
    {s : Set (Opens X)} (d : DirCover s)
    (h : ∀ U ∈ s, (o.cut U).Duality R M) :
    (o.cut (sSup s)).Duality R M := by
  have := A.metrizableSpace
  have g := glue d (AddLimits.of_injective (M := M) R)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    apply g.1
    intro U w
    apply (h U w).1
    rw [map_zero]
    refine LinearMap.ext fun x => ?_
    exact (o.pdIncl R M hd (le_sSup w) x y).symm.trans (DFunLike.congr_fun hy _)
  · intro t
    have e (i : s) : ∃ y, ∀ x, (o.cut i.1).pdOver R M x y =
        t (bCompactIncl (le_sSup i.2) R x) := by
      obtain ⟨y,hy⟩ := (h i.1 i.2).2
        (t.comp (bCompactPush_linear (oeIncl (le_sSup i.2)) R R).map)
      exact ⟨y,DFunLike.congr_fun hy⟩
    choose y hy using e
    obtain ⟨z,hz⟩ := g.2 _ y
      (fun i j k => (h i.1 i.2).1 (LinearMap.ext fun x => by
        exact (o.pdIncl R M hd k x (y j)).symm.trans (by
          change _ = (o.cut i.1).pdOver R M x (y i)
          rw [hy,hy,bCompactIncl_bCompactIncl])))
      (fun i => dual_bound _ _ _ (fun x => hd x.val) (h i.1 i.2) _)
    refine ⟨z,LinearMap.ext fun x => ?_⟩
    obtain ⟨U,w,x,rfl⟩ := d.lift x
    exact (o.pdIncl R M hd (le_sSup w) x z).trans (by rw [hz ⟨U,w⟩]; exact hy ⟨U,w⟩ x)

private theorem dual_cell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : ∀ x, A.dim x = n) (e : X ≃ₜ E) :
    o.Duality R M := by
  have := e.contractibleSpace
  let x : X := e.symm 0
  have eq (m : M) (r : R) :
      (o.pdOver R M).flip (bCnst X M m) (o.pointC x r) = r • m := by
    change o.pdWith (.smul : R →+ M →+ M) _ _ = _
    rw [pdWith_bCnst,o.trace_pointC hd]; rfl
  constructor
  · intro a b hab
    obtain ⟨m,rfl⟩ := (bCnst_bijective X M).surjective a
    obtain ⟨l,rfl⟩ := (bCnst_bijective X M).surjective b
    have : m = l := by simpa only [eq,one_smul] using DFunLike.congr_fun hab (o.pointC x (1:R))
    rw [this]
  · intro t
    refine ⟨bCnst X M (t (o.pointC x (1:R))),LinearMap.ext fun b => ?_⟩
    obtain ⟨r,rfl⟩ := (o.pointC_bijective_euclidean e x R).surjective b
    rw [eq,← map_smul,← pointC_smul,smul_eq_mul,mul_one]

private theorem dual_empty [IsEmpty X] : o.Duality R M := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a _
    obtain ⟨a,_,rfl⟩ := DG.exists_cl _ a
    obtain rfl : a = 0 := supp_eq_empty.mp (Subsingleton.elim _ _)
    rw [DG.cl_zero]
  · intro t
    refine ⟨0,LinearMap.ext fun x => ?_⟩
    obtain ⟨x,_,rfl⟩ := DG.exists_cl _ x
    obtain rfl : x = 0 := Subtype.ext (supp_eq_empty.mp (Subsingleton.elim _ _))
    rw [DG.cl_zero,map_zero t,map_zero]

theorem duality_impl [Module.Injective R M] (hd : ∀ x, A.dim x = n) :
    Bijective (o.pdOver R M).flip := by
  have : IsEmpty ↥(⊥ : Opens X) := ⟨fun x => x.2⟩
  have b : Bredon (fun U => (o.cut U).Duality R M) :=
    ⟨dual_empty _ _ _,fun {_ _} => merge o R M hd, fun ne dir => union o R M hd ⟨ne,dir⟩⟩
  let U : Opens X := ⊤
  have d (x) : A.dim x = Module.finrank ℝ (Fin n → ℝ) := by simp [hd]
  have v := A.bredon d b (fun _ => dual_cell _ R M (fun z => hd z.val)) U
  have := A.metrizableSpace
  have hf := U.isOpenEmbedding'
  have s : Surjective (bCompactPush hf R) :=
    (bCompactPush_bijective hf (fun x => ⟨⟨x,trivial⟩,rfl⟩) R).2
  have r : Bijective (bPull hf.continuous M) := by
    have g : Continuous (fun x : X => (⟨x,trivial⟩ : U)) := continuous_id.subtype_mk _
    refine bijective_iff_has_inverse.mpr ⟨bPull g M, fun a => ?_, fun a => ?_⟩
    all_goals rw [bPull_bPull]; change bPull continuous_id M a = a; simp
  have e (x y) : (o.pdOver R M).flip y (bCompactPush hf R x) =
      ((o.cut U).pdOver R M).flip (bPull hf.continuous M y) x :=
    pdWith_push _ _ hd hf (o.preserves_cut U) (.smul : R →+ M →+ M) x y
  constructor
  · intro a b h
    apply r.1
    exact v.1 (LinearMap.ext fun x => by rw [← e,← e,h])
  · intro t
    obtain ⟨z,hz⟩ := v.2 (t.comp (bCompactPush_linear hf R R).map)
    obtain ⟨y,rfl⟩ := r.2 z
    refine ⟨y,LinearMap.ext fun x => ?_⟩
    obtain ⟨x,rfl⟩ := s x
    rw [e,hz]; rfl

end BSD.Plate.Stage.Orientation

end OAI.NumberTheory.BirchSwinnertonDyer
