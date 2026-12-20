module
public import OAI.NumberTheory.BSD.AG.Coh.VB
import OAI.NumberTheory.BSD.AG.Coh.Restrict
import OAI.NumberTheory.BSD.AG.QC.Open

/-!
# Čech arguments

For computations on sections and H¹ we often have sections represented
in frames, and need to use Čech cocycles in these coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

variable {X : Space} {U V : Open X}

theorem VB.mv (E : VB X) (cov : ∀ x, x ∈ U ∨ x ∈ V) :
    Sh.MV (E.shPull U.incl) (E.shPull V.incl)
      ((E.pull U.incl).shPull (Open.map (inf_le_left (b := V))))
      ((E.pull V.incl).shPull (Open.map (inf_le_right (a := U)))) :=
  Sh.MV.of_open cov (E.isPull_shPull U.incl) (E.isPull_shPull V.incl)
    ((E.pull U.incl).isPull_shPull (Open.map (inf_le_left (b := V))))
    ((E.pull V.incl).isPull_shPull (Open.map (inf_le_right (a := U))))
    ((E.shPull_comp U.incl (Open.map (inf_le_left (b := V)))).symm.trans
      (E.shPull_comp V.incl (Open.map (inf_le_right (a := U)))))

namespace Line

open Filter Topology

variable {L : Line X} {ι : Type*}

theorem cechCoboundary (U : ι → Open X) (cover : ∀ x, ∃ i, x ∈ U i)
    (z : ι → ι → Val X)
    (hz : ∀ i j, L.SectionOn (U i ∩ U j) (z i j))
    (closed : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      z i k x.x = z i j x.x + z j k x.x)
    (h : Subsingleton (L.H 1)) :
    ∃ y : ι → Val X, (∀ i, L.SectionOn (U i) (y i)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → z i j x.x = y j x.x - y i x.x := by
  have c (i j k x) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
      L.up (z i k) x = L.up (z i j) x + L.up (z j k) x := by
    rw [← up_add (hz i j x ⟨hi,hj⟩) (hz j k x ⟨hj,hk⟩)]
    apply up_congr
    filter_upwards [(U i).2.mem_nhds hi, (U j).2.mem_nhds hj, (U k).2.mem_nhds hk]
    exact closed i j k
  obtain ⟨r,hr,e⟩ := Sh.cechCoboundary h _ (fun i ↦ (U i).2) cover
    (fun i j ↦ L.up (z i j)) (fun i j x hi hj ↦ (hz i j x ⟨hi,hj⟩).up) c
  refine ⟨fun i ↦ L.down (r i),fun i x hx ↦ regAt_down (hr i x hx),fun i j x hi hj ↦ ?_⟩
  rw [← Val.sub_apply, ← map_sub, ← down_up (hz i j x ⟨hi,hj⟩)]
  exact down_congr (e i j x hi hj)

theorem exists_sectionOn_sub (h : Subsingleton (L.H 1)) (U : ι → Open X)
    (r : ι → Val X) (cover : ∀ x, ∃ i, x ∈ U i)
    (hz : ∀ i j, L.SectionOn (U i ∩ U j) (r i - r j)) :
    ∃ c, ∀ i, L.SectionOn (U i) (c - r i) := by
  obtain ⟨y,hy,e⟩ := cechCoboundary U cover (fun i j ↦ r i - r j) hz
    (fun i j k x _ _ _ ↦ (sub_add_sub_cancel _ _ _).symm) h
  choose k hk using cover
  refine ⟨⟨fun {R} x ↦ (r (k ⟨R,x⟩) + y (k ⟨R,x⟩)) x⟩,fun i ↦ (hy i).congr (U i).2 ?_⟩
  intro x hx
  change y i x.x = r (k x) x.x + y (k x) x.x - r i x.x
  rw [add_sub_right_comm, ← Val.sub_apply (r _) (r _), e _ _ x (hk x) hx, sub_add_cancel]

theorem exists_sectionOn_restrict (s : (L.pull U.incl).Γ) :
    ∃ t, L.SectionOn U t ∧ U.incl.val t = s.val := by
  have hp := L.isPull_shPull U.incl
  obtain ⟨u,hu⟩ := hp.act_surjective U.isOpenImmersion_incl ((L.pull U.incl).shΓ s).val
  refine ⟨L.down u, ?_, ?_⟩
  · intro x hx
    apply regAt_down
    apply (hp.reg_iff U.isOpenImmersion_incl ⟨x.R,x.x,hx⟩ u).mp
    rw [hu]
    exact ((L.pull U.incl).shΓ s).property _
  · rw [← down_shPull, hu, ← shΓ_symm_val, LinearEquiv.symm_apply_apply]

theorem sectionOn_open_iff {s : Val X} :
    L.SectionOn U s ↔ (L.pull U.incl).Section (U.incl.val s) := by
  refine ⟨SectionOn.restrict,fun h ↦ ?_⟩
  obtain ⟨t,ht,e⟩ := exists_sectionOn_restrict (U := U) (L := L) ⟨_,h⟩
  exact ht.congr U.2 (fun x hx ↦ congrArg (fun s : Val U.space ↦ s (R := x.R) ⟨x.x,hx⟩) e)

@[implicit_reducible] def Γrestr (L : Line X) (h : U ≤ V) :
    (L.pull V.incl).Γ →ₛₗ[(Open.map h).reg] (L.pull U.incl).Γ :=
  (L.pull V.incl).Γpull (Open.map h)

@[implicit_reducible] def Hrestr (L : Line X) (h : U ≤ V) (n : ℕ) :
    (L.pull V.incl).H n →ₛₗ[(Open.map h).reg] (L.pull U.incl).H n :=
  (L.pull V.incl).Hpull (Open.map h) n

theorem acyclic_iff_Γ (cov : ∀ x, x ∈ U ∨ x ∈ V)
    (hU : (L.pull U.incl).Acyclic) (hV : (L.pull V.incl).Acyclic)
    (hI : (L.pull (U ⊓ V).incl).Acyclic) :
    L.Acyclic ↔ ∀ t : (L.pull (U ⊓ V).incl).Γ,
      ∃ s : (L.pull U.incl).Γ, ∃ r : (L.pull V.incl).Γ,
        t = L.Γrestr (inf_le_left (b := V)) s + L.Γrestr (inf_le_right (a := U)) r := by
  let L₁ := L.pull U.incl
  let L₂ := L.pull V.incl
  let P := L.pull (U ⊓ V).incl
  have i : U ⊓ V ≤ U := inf_le_left
  have j : U ⊓ V ≤ V := inf_le_right
  refine ((L.vb.mv cov).acyclic_iff hU hV hI).trans ?_
  change (∀ x : P.H 0, ∃ y : L₁.H 0 × L₂.H 0,
    L.Hrestr i 0 y.1 - L.Hrestr j 0 y.2 = x) ↔ ∀ t : P.Γ, ∃ s r,
    t = L.Γrestr i s + L.Γrestr j r
  have h₁ (x) : P.Hzero (L.Hrestr i 0 x) = L.Γrestr i (L₁.Hzero x) := Hzero_Hpull (Open.map i) x
  have h₂ (x) : P.Hzero (L.Hrestr j 0 x) = L.Γrestr j (L₂.Hzero x) := Hzero_Hpull (Open.map j) x
  constructor
  · intro h t
    obtain ⟨y,hy⟩ := h (P.Hzero.symm t)
    refine ⟨L₁.Hzero y.1,-L₂.Hzero y.2,?_⟩
    rw [map_neg, ← sub_eq_add_neg, ← h₁, ← h₂, ← map_sub, hy, LinearEquiv.apply_symm_apply]
  · intro h x
    obtain ⟨s,r,e⟩ := h (P.Hzero x)
    refine ⟨(L₁.Hzero.symm s,L₂.Hzero.symm (-r)),P.Hzero.injective ?_⟩
    dsimp only
    rw [map_sub, h₁, h₂, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      map_neg, sub_neg_eq_add, e]

theorem acyclic_iff_sectionOn (cov : ∀ x, x ∈ U ∨ x ∈ V)
    [Affine U.space] [Affine V.space] [Affine (U ⊓ V).space] :
    L.Acyclic ↔ ∀ t : Val X, L.SectionOn (U ∩ V) t →
      ∃ s r : Val X, L.SectionOn U s ∧ L.SectionOn V r ∧
        ∀ p, p ∈ U → p ∈ V → t p.x = s p.x + r p.x := by
  rw [acyclic_iff_Γ cov (acyclic_affine _) (acyclic_affine _) (acyclic_affine _)]
  constructor
  · intro h t ht
    obtain ⟨s,r,e⟩ := h ⟨_,ht.restrict (U := U ⊓ V)⟩
    obtain ⟨s',hs,es⟩ := exists_sectionOn_restrict s
    obtain ⟨r',hr,er⟩ := exists_sectionOn_restrict r
    refine ⟨_,_,hs,hr,fun p hu hv ↦ ?_⟩
    change t p.x = U.incl.val s' (R := p.R) ⟨p.x,hu⟩ + V.incl.val r' (R := p.R) ⟨p.x,hv⟩
    rw [es, er]
    exact congrArg (fun z : (L.pull (U ⊓ V).incl).Γ ↦ z.val (R := p.R) ⟨p.x,hu,hv⟩) e
  · intro h t
    obtain ⟨t',ht,et⟩ := exists_sectionOn_restrict t
    obtain ⟨s,r,hs,hr,e⟩ := h t' ht
    refine ⟨⟨_,hs.restrict⟩,⟨_,hr.restrict⟩,Subtype.ext ?_⟩
    rw [← et]
    exact Val.ext _ _ (fun x ↦ e ⟨_,x.val⟩ x.property.1 x.property.2)

end Line
end OAI.NumberTheory.BSD.AG
