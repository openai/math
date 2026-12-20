module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.AdjDegree
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenyProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Degree
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ImageAV

/-!
# Biduality, descent, products and splitting
-/

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable [RigidTheory] [DualExistence]

variable {k : Type} [Field k] {A B D E : AGp (Sp k)} {P : Bi A D}

omit [RigidTheory] [DualExistence] in
public lemma IsDual.pull_iff (p : IsDual A D P) (h : B.AbVar) (f : B ⟶ D) :
    IsDual A B (P.pull (𝟙 _) f) ↔ IsIso f := by
  rw [← Bi.Rep.pull_right_iff p.rep]
  exact ⟨IsDual.rep, fun r => ⟨p.left,h,r⟩⟩

public lemma IsDual.swap_core (p : IsDual A D P) : IsDual D A P.swap := by
  obtain ⟨C,Q,q⟩ := DualExistence.exists_dual p.right
  obtain ⟨L,hl⟩ := p.left.ample_exists
  obtain ⟨f,hf⟩ := Bi.Rep.polar p.rep p.left (A.alg.X.pic L)
  have jf := p.isogeny_polar hl hf
  obtain ⟨g,hg⟩ := p.adj_exists_core q f
  obtain ⟨jg,d⟩ := PairAdj.isogeny_degree p q hg jf
  have := p.left.geo
  obtain ⟨v,hv,-⟩ := Bi.Rep.universal q.rep _ p.bi_core.swap
  have e : v ≫ g = f := Bi.Faithful.hom_ext p.faithful (fun x y => by
    rw [Sec.map_comp,hg.eval,← Sec.map_id (Sec.map f x),← Bi.eval_pull,hv,Bi.eval_swap,hf,hf,
      add_comm y x,sub_right_comm])
  have : IsFinite (v.alg.hom ≫ g.alg.hom) := by
    rw [← SFT.comp_hom,← comp_alg,e]; exact jf.finite
  have jv := p.left.isogeny_of_finite q.right.toGood v (IsFinite.of_comp _ g.alg.hom)
    ((DualExistence.dim q).trans (DualExistence.dim p)).le
  rw [← hv,q.pull_iff p.left,jv.isIso_iff]
  exact Nat.eq_of_mul_eq_mul_right jg.degree_pos (by rw [← jv.degree_comp jg,e,one_mul,d])

public lemma split_core (a : A.AbVar) (b : B.AbVar) (i : A ⟶ B)
    (hi : IsClosedImmersion i.alg.hom) :
    ∃ (n : ℕ) (r : B ⟶ A), n ≠ 0 ∧ i ≫ r = n • 𝟙 A := by
  obtain ⟨U,P,p⟩ := DualExistence.exists_dual a
  obtain ⟨V,Q,q⟩ := DualExistence.exists_dual b
  obtain ⟨L,hl⟩ := b.ample_exists
  obtain ⟨f,hf⟩ := Bi.Rep.polar q.rep b (B.alg.X.pic L)
  obtain ⟨g,hg⟩ := p.adj_exists_core q i
  have j := p.isogeny_polar (hl.pull_affine i.alg.hom) (f := i ≫ f ≫ g) (by
    rw [← Scheme.Hom.picMap_pic]
    intro X s x y
    rw [Sec.map_comp,Sec.map_comp,hg.eval,hf, ← map_add]
    simp only [Sec.map_hom,Scheme.Hom.picMap_picMap])
  obtain ⟨n,r,hn,e,-⟩ := IsogenyTheory.quasiInv j
  exact ⟨n, (f ≫ g) ≫ r, hn, (Category.assoc ..).symm.trans e⟩

public lemma descent_core
    (hA : A.AbVar) (hD : D.AbVar) (hP : IsBi A D P)
    {K : Type} [Field K] {u : Sp K ⟶ Sp k} {A' D' : AGp (Sp K)}
    (a : Cart u A' A) (d : Cart u D' D) (h : IsDual A' D' (P.base a d)) :
    IsDual A D P := by
  have := hD.geo
  obtain ⟨B,Q,q⟩ := DualExistence.exists_dual hA
  obtain ⟨f,e,-⟩ := Bi.Rep.universal q.rep _ hP
  let b := B.cart u
  let g := d.liftMap b f
  have hg : d.Comm b g f := d.comm_liftMap ..
  have j : PairAdj Q P (𝟙 _) f := PairAdj.iff_pull.mpr (by rw [e,Bi.pull_id])
  have e' := PairAdj.iff_pull.mp (j.base a.comm_id hg)
  rw [Bi.pull_id] at e'
  rw [← e'] at h
  have ig := ((q.pair_core.fiber a b).pull_iff h.right g).mp h
  have : IsIso f.alg.hom :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hg.alg.pb.flip
      ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) b.alg.pb.flip inferInstance,
          MorphismProperty.of_isPullback (P := @Flat) b.alg.pb.flip inferInstance⟩,
        MorphismProperty.of_isPullback (P := @QuasiCompact) b.alg.pb.flip inferInstance⟩
      (inferInstanceAs (IsIso g.alg.hom))
  have := SFT.isIso_of_hom f.alg
  rw [← e,q.pull_iff hD]
  exact isIso_of_alg f

omit [RigidTheory] [DualExistence] in
lemma right_sum {P : Bi A D} (bi : IsBi A D P) {ι : Type} [Fintype ι] (t : ι → (B ⟶ D))
    {X : Scheme} {s : X ⟶ Sp k} (x : Sec A s) (y : Sec B s) :
    P.eval x (Sec.map (∑ i, t i) y) = ∑ i, P.eval x (Sec.map (t i) y) :=
  map_sum ((bi.rightHom x).comp (Sec.mapAt y)) _ _

public lemma product_core
    (hA : A.AbVar) (hD : D.AbVar)
    {ι : Type} [Fintype ι] {X Y : ι → AGp (Sp k)}
    (Q : ∀ i, Bi (X i) (Y i)) (h : ∀ i, IsDual (X i) (Y i) (Q i))
    (f : ∀ i, A ⟶ X i) (g : ∀ i, D ⟶ Y i)
    (hf : IsProductFamily f) (hg : IsProductFamily g) :
    IsDual A D (∑ i, (Q i).pull (f i) (g i)) := by
  obtain ⟨E,P,p⟩ := DualExistence.exists_dual hA
  obtain ⟨l,ll,ll',fl⟩ := hf
  obtain ⟨m,mm,mm',gm⟩ := hg
  choose a adj using (fun i => p.adj_exists_core (h i) (f i))
  choose b adj' using (fun i => (h i).adj_exists_core p (l i))
  let t := ∑ i, g i ≫ a i
  let w := ∑ i, b i ≫ m i
  have wt (j) : w ≫ g j = b j := by
    rw [Preadditive.sum_comp,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Category.assoc,mm,Category.comp_id]
    · intro i _ ij
      rw [Category.assoc,mm' _ _ ij,Limits.comp_zero]
  have pair {T : Scheme} {s : T ⟶ Sp k} (x : Sec A s) (y : Sec D s) :
      P.eval x (Sec.map t y) = ∑ i, (Q i).eval (Sec.map (f i) x) (Sec.map (g i) y) := by
    rw [right_sum p.bi_core]
    exact Finset.sum_congr rfl fun i _ => by rw [Sec.map_comp,(adj i).eval]
  have tw (j) : t ≫ b j = g j := by
    apply Bi.Faithful.hom_ext (h j).faithful
    intro T s x y
    rw [Sec.map_comp,(adj' j).eval,pair,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [← Sec.map_comp,ll,Sec.map_id]
    · intro i _ ij
      rw [← Sec.map_comp,ll' _ _ ij.symm,Sec.map_zeroHom,(h i).bi_core.zero_left]
  have e : P.pull (𝟙 _) t = ∑ i, (Q i).pull (f i) (g i) :=
    Bi.ext fun x y => by simp [pair]
  rw [← e,p.pull_iff hD]
  refine ⟨w,?_,?_⟩
  · change t ≫ (∑ i, _) = _
    rw [Preadditive.comp_sum,← gm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc,tw]
  · apply Bi.Faithful.hom_ext p.faithful
    intro T s x y
    rw [Sec.map_comp,pair,Sec.map_id]
    calc
      _ = ∑ i, P.eval (Sec.map (f i ≫ l i) x) y :=
        Finset.sum_congr rfl fun i _ => by rw [← Sec.map_comp,wt,(adj' i).eval,Sec.map_comp]
      _ = P.eval (Sec.map (∑ i, f i ≫ l i) x) y :=
        (map_sum ((p.bi_core.leftHom y).comp (Sec.mapAt x)) _ _).symm
      _ = _ := by rw [fl,Sec.map_id]

end OAI.NumberTheory.Transcendence.AGp
