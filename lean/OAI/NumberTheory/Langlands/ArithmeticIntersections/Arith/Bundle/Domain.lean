module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Saturated graph as maximal roof

For rational f, roofs are precisely pairs landing in the saturated
graph. Characterization of `domain` and `im` in terms of roofs.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (A B : R.Bundle) (f : Mor A.gen B.gen)

theorem lift_src_tgt : bip.lift (A.src B f) (A.tgt B f) = (A.graph B f).incl := by
  simp [src,tgt]

theorem range_src : (A.src B f).range = A.domain B f := by
  rw [src, Mor.range_seq, Sb.range_incl]; rfl

theorem range_tgt : (A.tgt B f).range = A.im B f := by
  rw [tgt, Mor.range_seq, Sb.range_incl]; rfl

variable {A B f} {D : R.C} {u : Mor D A.obj} {w : Mor D B.obj}

namespace Rat

theorem rational (hf : A.Rat B f) : (A.bip B).Rational f.graph := hf

theorem fiber_graph (hf : A.Rat B f) : (A.bip B).fiber (A.graph B f) = f.graph := hf.rational.fiber_sat

theorem roof_iff (hf : A.Rat B f) :
    A.Roof B f u w ↔ (bip.lift u w).range ≤ A.graph B f := by
  rw [←fiber_le_graph_iff]
  exact hf.rational.le_sat_iff.symm

private theorem aux (hf : A.Rat B f) :
    A.Roof B f (A.src B f) (A.tgt B f) ∧ (R.η.map (A.src B f)).Epic :=
  fiber_graph_iff.mp (by rw [lift_src_tgt,Sb.range_incl]; exact hf.fiber_graph)

theorem roof (hf : A.Rat B f) : A.Roof B f (A.src B f) (A.tgt B f) := hf.aux.1


theorem factors (hf : A.Rat B f) (h : A.Roof B f u w) :
    ∃ i, i ≫ₐ A.src B f = u ∧ i ≫ₐ A.tgt B f = w :=
  ⟨(A.graph B f).lift _ (hf.roof_iff.mp h),
    by rw [src,← Mor.seq_assoc,Sb.lift_incl,bip.lift_fst],
    by rw [tgt,← Mor.seq_assoc,Sb.lift_incl,bip.lift_snd]⟩

theorem src_monic (hf : A.Rat B f) : (A.src B f).Monic := by
  apply Mor.monic_of_cancel
  intro D x y h
  have hr := hf.roof.pre x
  rw [h] at hr
  apply (A.graph B f).incl_monic.cancel.mp
  apply bip.ext_in
  · rw [Mor.seq_assoc, Mor.seq_assoc]; exact h
  · rw [Mor.seq_assoc, Mor.seq_assoc]; exact hr.unique (hf.roof.pre y)

theorem range_le_domain_iff (hf : A.Rat B f) :
    u.range ≤ A.domain B f ↔ ∃ w, A.Roof B f u w := by
  rw [← range_src]
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := hf.src_monic.exists_lift _ h
    exact ⟨_, hf.roof.pre i⟩
  · rintro ⟨w, hw⟩
    obtain ⟨i,rfl,-⟩ := hf.factors hw
    exact Mor.range_seq_le ..

theorem le_domain_iff (hf : A.Rat B f) (U : Sb A.obj) :
    U ≤ A.domain B f ↔ ∃ w, A.Roof B f U.incl w := by
  rw [← hf.range_le_domain_iff, Sb.range_incl]

def eval (hf : A.Rat B f) : Mor (A.domain B f).obj B.obj :=
  ((hf.le_domain_iff _).mp le_rfl).choose


theorem roof_eval (hf : A.Rat B f) : A.Roof B f (A.domain B f).incl hf.eval :=
  ((hf.le_domain_iff _).mp le_rfl).choose_spec

theorem le_domain (hf : A.Rat B f) (h : A.Roof B f u w) : u.range ≤ A.domain B f :=
  hf.range_le_domain_iff.mpr ⟨_,h⟩

theorem le_im (hf : A.Rat B f) (h : A.Roof B f u w) : w.range ≤ A.im B f := by
  obtain ⟨i,-,rfl⟩ := hf.factors h
  rw [← range_tgt]
  exact Mor.range_seq_le ..

theorem range_eval (hf : A.Rat B f) : hf.eval.range = A.im B f := by
  refine (hf.le_im hf.roof_eval).antisymm ?_
  rw [← range_tgt]
  let i := (A.domain B f).lift (A.src B f) (A.range_src B f).le
  have h := hf.roof_eval.pre i
  rw [Sb.lift_incl] at h
  rw [← h.unique hf.roof]
  exact Mor.range_seq_le ..

def domainIso (hf : A.Rat B f) : IsoA (A.graph B f).obj (A.domain B f).obj :=
  hf.src_monic.iso (A.domain B f).incl_monic (by rw [Sb.range_incl,range_src])

theorem fiber_domain (hf : A.Rat B f) : A.fiber (A.domain B f) = ⊤ := by
  rw [← range_src, ← mapIn_range]
  exact ((A.mapIn_epic _).mpr hf.aux.2).range

theorem fiber_im (hf : A.Rat B f) : B.fiber (A.im B f) = f.range := by
  have h := hf.roof
  unfold Roof at h
  rw [← range_tgt, ← mapIn_range, ← h, ((A.mapIn_epic _).mpr hf.aux.2).range_seq]


theorem d_graph (hf : A.Rat B f) :
    (A.bip B).d f.graph = R.deg (A.domain B f).obj := by
  rw [hf.rational.d_eq]
  exact congrArg _ (R.deg_iso hf.domainIso)

theorem domain_eq_top (hf : A.Rat B f) :
    A.domain B f = ⊤ ↔ A.Integral B f := by
  rw [eq_top_iff, ← (Mor.range_aid (X := A.obj)), hf.range_le_domain_iff]
  simp only [roof_aid_iff,Integral]

theorem im_eq_domain {e : IsoA A.gen B.gen} (he : A.Rat B e.hom) :
    A.im B e.hom = B.domain A e.inv := by
  apply le_antisymm
  · rw [← range_tgt]; exact he.inv.le_domain he.roof.inv
  · rw [← range_src]; exact he.le_im (he.inv.roof.inv (e := e.symm))

variable {C : R.Bundle}

theorem domain_pre (hf : A.Rat B f) (i : Mor C.obj A.obj) :
    C.domain B (C.map A i ≫ₐ f) = i.pull (A.domain B f) := by
  have hr := (C.rat_map A i).seq hf
  apply eq_of_forall_le_iff
  intro U
  rw [hr.le_domain_iff, ← Mor.push_le_iff]
  have h : i.push U = (U.incl ≫ₐ i).range := by rw [Mor.range_seq,Sb.range_incl]
  simp only [h,hf.range_le_domain_iff,Roof,← Mor.seq_assoc,mapIn_seq_map]

theorem inf_le_domain_add {g : Mor A.gen B.gen} (hf : A.Rat B f) (hg : A.Rat B g) :
    A.domain B f ⊓ A.domain B g ≤ A.domain B (f + g) := by
  obtain ⟨_,h⟩ := (hf.le_domain_iff _).mp (inf_le_left (b := A.domain B g))
  obtain ⟨_,k⟩ := (hg.le_domain_iff _).mp (inf_le_right (a := A.domain B f))
  exact ((hf.add hg).le_domain_iff _).mpr ⟨_,h.add k⟩

/-- The part of the new domain inside the first domain. -/
theorem pull_domain_seq {g : Mor B.gen C.gen} (hf : A.Rat B f) (hg : B.Rat C g)
    (hr : A.Roof B f u w) :
    u.pull (A.domain C (f ≫ₐ g)) = w.pull (B.domain C g) := by
  apply eq_of_forall_le_iff
  intro U
  rw [← Mor.push_le_iff, ← Mor.push_le_iff, ← U.range_incl,
    ← Mor.range_seq, ← Mor.range_seq, (hf.seq hg).range_le_domain_iff, hg.range_le_domain_iff]
  unfold Roof
  simp only [mapIn_seq,Mor.seq_assoc]
  unfold Roof at hr
  rw [← hr,Mor.seq_assoc]

end Rat

theorem Integral.domain_eq_top (hf : A.Integral B f) : A.domain B f = ⊤ :=
  hf.rat.domain_eq_top.mpr hf

variable (A B)

theorem im_map (i : Mor A.obj B.obj) : A.im B (A.map B i) = i.range := by
  have h := A.rat_map B i
  refine le_antisymm ?_ (h.le_im (roof_aid_iff.mpr rfl))
  rw [← range_tgt, ← roof_map_iff.mp h.roof]
  exact Mor.range_seq_le ..


namespace Rat

variable {A B} {C D' : R.Bundle}

theorem domain_post_le (hf : A.Rat B f) {i} (hi : B.Integral C i) :
    A.domain B f ≤ A.domain C (f ≫ₐ i) := by
  obtain ⟨i,rfl⟩ := hi
  exact ((hf.seq (B.rat_map C i)).le_domain_iff _).mpr
    ⟨_, hf.roof_eval.seq (roof_map_iff.mpr rfl)⟩

theorem domain_post_iso (hf : A.Rat B f) (e : IsoA B.obj C.obj) :
    A.domain C (f ≫ₐ B.map C e.hom) = A.domain B f := by
  refine le_antisymm ?_ (hf.domain_post_le (B.integral_map _ _))
  simpa [map_seq_map] using
    (hf.seq (B.rat_map C e.hom)).domain_post_le (C.integral_map _ e.inv)

theorem domain_neg (hf : A.Rat B f) :
    A.domain B (-f) = A.domain B f := by
  apply le_antisymm
  · simpa using hf.neg.domain_post_le (B.integral_map B (-aid _))
  · simpa using hf.domain_post_le (B.integral_map B (-aid _))

variable {g : Mor A.gen C.gen}

theorem lift (hf : A.Rat B f) (hg : A.Rat C g) :
    A.Rat (B.bip C) (bip.lift f g) := by
  simpa [bip.lift] using
    (hf.seq (B.rat_map (B.bip C) bip.inl)).add (hg.seq (C.rat_map _ bip.inr))

theorem bip {g : Mor C.gen D'.gen} (hf : A.Rat B f) (hg : C.Rat D' g) :
    (A.bip C).Rat (B.bip D') (bip.map f g) := by
  simpa [bip.map] using
    (((A.bip C).rat_map A bip.fst).seq hf).lift (((A.bip C).rat_map C bip.snd).seq hg)

theorem domain_lift (hf : A.Rat B f) (hg : A.Rat C g) :
    A.domain (B.bip C) (bip.lift f g) = A.domain B f ⊓ A.domain C g := by
  apply le_antisymm
  · apply le_inf
    · simpa using (hf.lift hg).domain_post_le ((B.bip C).integral_map B bip.fst)
    · simpa using (hf.lift hg).domain_post_le ((B.bip C).integral_map C bip.snd)
  · obtain ⟨x,h⟩ := (hf.le_domain_iff _).mp (inf_le_left (b := A.domain C g))
    obtain ⟨y,k⟩ := (hg.le_domain_iff _).mp (inf_le_right (a := A.domain B f))
    refine ((hf.lift hg).le_domain_iff _).mpr ⟨bip.lift x y, ?_⟩
    rw [Roof,mapIn_lift]
    apply bip.ext_in <;> rw [Mor.seq_assoc]
    · simpa [Roof] using h
    · simpa [Roof] using k

theorem domain_bip {g : Mor C.gen D'.gen} (hf : A.Rat B f) (hg : C.Rat D' g) :
    (A.bip C).domain (B.bip D') (bip.map f g) = (A.domain B f).prod (C.domain D' g) := by
  have h := (((A.bip C).rat_map A bip.fst).seq hf).domain_lift
    (((A.bip C).rat_map C bip.snd).seq hg)
  rw [hf.domain_pre,hg.domain_pre,map_fst,map_snd] at h
  exact h


theorem src_gen_epic (hf : A.Rat B f) : (R.η.map (A.src B f)).Epic := hf.aux.2

end Rat

variable {A B}

structure MaxRoof (A B : R.Bundle) (f : Mor A.gen B.gen)
    (u : Mor D A.obj) (w : Mor D B.obj) : Prop where
  roof : A.Roof B f u w
  gen : (R.η.map u).Epic
  sat : IsBundle (bip.lift u w).range.quot

theorem Rat.maxRoof (hf : A.Rat B f) :
    A.MaxRoof B f (A.src B f) (A.tgt B f) where
  roof := hf.roof
  gen := hf.src_gen_epic
  sat := by rw [lift_src_tgt,Sb.range_incl]; exact hf.rational.isSat.2

namespace MaxRoof

variable (h : A.MaxRoof B f u w)
include h

theorem rat : A.Rat B f := h.roof.rat h.gen

theorem graph : A.graph B f = (bip.lift u w).range :=
  IsSat.sat_eq ⟨fiber_graph_iff.mpr ⟨h.roof,h.gen⟩, h.sat⟩

theorem domain : A.domain B f = u.range := by
  change bip.fst.push (A.graph B f) = _
  rw [h.graph,← Mor.range_seq,bip.lift_fst]

theorem im : A.im B f = w.range := by
  rw [Bundle.im,h.graph,← Mor.range_seq,bip.lift_snd]


theorem map_sat {S : Arith} {F : AF R.C S.C} (he : F.Exact)
    (hb : ∀ X : R.C, IsBundle X → IsBundle (F X)) :
    IsBundle (bip.lift (F.map u) (F.map w)).range.quot := by
  rw [← F.bipIso_lift, Mor.range_seq, ← he.sub_range, IsoA.push_eq_pull]
  apply S.isBundle_quot_pull
  have ht := hb _ h.sat
  exact IsBundle.of_iso (he.rightExact.quotComp_isIso _).iso

end MaxRoof


/-! ## Tensoring graphs with identities -/
theorem roof_id (A : R.Bundle) : A.Roof A (aid _) (aid _) (aid _) :=
  roof_aid_iff.mpr A.map_aid

private theorem epi {X Y Z T : R.C} {i : Mor X Y} {j : Mor Z T}
    (hi : (R.η.map i).Epic) (hj : (R.η.map j).Epic) :
    (R.η.map (i ⊗ₐ j)).Epic := by
  apply Mor.Epic.of_seq (f := (R.ηT.mul _ _).hom)
  rw [← R.ηT.mul_nat, ← wr_seq_wl]
  exact (((tRight_exact _).map_epic hi).seq ((tLeft_exact _).map_epic hj)).seq
    (IsoA.hom_epic _)

private theorem epi_id (V : R.Bundle) : (R.η.map (aid V.obj)).Epic := by
  rw [AF.map_aid]; exact (IsoA.refl _).hom_epic


theorem MaxRoof.wr (h : A.MaxRoof B f u w) (V : R.Bundle) :
    (A.tensor V).MaxRoof (B.tensor V) (f ▷ₐ V.gen)
      (u ▷ₐ V.obj) (w ▷ₐ V.obj) where
  roof := h.roof.tensor V.roof_id
  gen := epi h.gen (epi_id V)
  sat := h.map_sat (R.exact_right V.obj)
    (fun X _ => inferInstanceAs (IsBundle (X ⊗ₒ V.obj)))

theorem Rat.wr (h : A.Rat B f) (V : R.Bundle) :
    (A.tensor V).Rat (B.tensor V) (f ▷ₐ V.gen) :=
  (h.maxRoof.wr V).rat


theorem Rat.domain_wr (h : A.Rat B f) (V : R.Bundle) :
    (A.tensor V).domain (B.tensor V) (f ▷ₐ V.gen) =
      (tRight V.obj).sub (A.domain B f) := by
  rw [(h.maxRoof.wr V).domain,← range_src,(R.exact_right _).sub_range]
  rfl


theorem Rat.im_wr (h : A.Rat B f) (V : R.Bundle) :
    (A.tensor V).im (B.tensor V) (f ▷ₐ V.gen) =
      (tRight V.obj).sub (A.im B f) := by
  rw [(h.maxRoof.wr V).im,← range_tgt,(R.exact_right _).sub_range]
  rfl


theorem MaxRoof.wl (h : A.MaxRoof B f u w) (V : R.Bundle) :
    (V.tensor A).MaxRoof (V.tensor B) (V.gen ◁ₐ f)
      (V.obj ◁ₐ u) (V.obj ◁ₐ w) where
  roof := V.roof_id.tensor h.roof
  gen := epi (epi_id V) h.gen
  sat := h.map_sat (R.exact_left V.obj)
    (fun X _ => inferInstanceAs (IsBundle (V.obj ⊗ₒ X)))

theorem Rat.wl (h : A.Rat B f) (V : R.Bundle) :
    (V.tensor A).Rat (V.tensor B) (V.gen ◁ₐ f) :=
  (h.maxRoof.wl V).rat


theorem Rat.domain_wl (h : A.Rat B f) (V : R.Bundle) :
    (V.tensor A).domain (V.tensor B) (V.gen ◁ₐ f) =
      (tLeft V.obj).sub (A.domain B f) := by
  rw [(h.maxRoof.wl V).domain,← range_src,(R.exact_left _).sub_range]
  rfl


theorem Rat.im_wl (h : A.Rat B f) (V : R.Bundle) :
    (V.tensor A).im (V.tensor B) (V.gen ◁ₐ f) =
      (tLeft V.obj).sub (A.im B f) := by
  rw [(h.maxRoof.wl V).im,← range_tgt,(R.exact_left _).sub_range]
  rfl

