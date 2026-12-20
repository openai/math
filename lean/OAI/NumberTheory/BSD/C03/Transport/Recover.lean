module
public import OAI.NumberTheory.BSD.C03.Transport.Link
public import OAI.NumberTheory.BSD.C03.Strict

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

namespace Link

variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}
variable {P} (l : P.Link X x) (m : P.Link Y y)

@[xfer]
theorem recover_bot : l.Recover (fun _ => ⊥) ⊥ :=
  ⟨fun i => (X i).good_bot, l.fiber.rel_bot, x.good_bot, by simp⟩

@[xfer]
theorem recover_top : l.Recover (fun _ => ⊤) ⊤ :=
  ⟨fun i => (X i).good_top, l.fiber.rel_top, x.good_top, by simpa using l.tendsto_mass⟩

variable {U : ∀ i, (X i).Cut} {V : ∀ i, (Y i).Cut} {u₀ : x.Cut} {v₀ : y.Cut}

@[xfer]
theorem Recover.prod {l : P.Link X x} {m : P.Link Y y}
    (h : l.Recover U u₀) (k : m.Recover V v₀) :
    (l.prod m).Recover (fun i => (U i).prod (V i)) (u₀.prod v₀) :=
  ⟨fun i => (h.all i).prod (k.all i), h.rel.prod k.rel, h.good.prod k.good, by
    rw [x.price_prod y h.good k.good]
    exact (h.tendsto.add k.tendsto).congr
      (fun i => ((X i).price_prod (Y i) (h.all i) (k.all i)).symm)⟩

@[xfer]
theorem Recover.pi {κ : Type} [Finite κ]
    {X : κ → ∀ i, (A i).Bundle} {x : κ → B.Bundle} {l : ∀ j, P.Link (X j) (x j)}
    {U : ∀ j i, (X j i).Cut} {u₀ : ∀ j, (x j).Cut}
    (h : ∀ j, (l j).Recover (U j) (u₀ j)) :
    (Link.pi l).Recover (fun i => Cut.pi (fun j => U j i)) (Cut.pi u₀) := by
  refine ⟨fun i => (Bundle.good_pi _).mpr (fun j => (h j).all i),
    Stage.Transport.Link.rel_pi_cut (fun j => (h j).rel),
    (Bundle.good_pi _).mpr (fun j => (h j).good), ?_⟩
  let := Fintype.ofFinite κ
  rw [Bundle.price_pi _ (fun j => (h j).good)]
  exact (tendsto_finsetSum _ (fun j _ => (h j).tendsto)).congr
    (fun i => (Bundle.price_pi _ (fun j => (h j).all i)).symm)

section
variable (h : l.Recover U u₀)
include h

theorem exists_sub_quot :
    (∃ s : P.Link (fun i => (X i).sub (U i) (h.all i)) (x.sub u₀ h.good),
      s.relHom l (fun i => (X i).incl (U i) (h.all i)) (x.incl u₀ h.good)) ∧
    (∃ t : P.Link (fun i => (X i).quot (U i) (h.all i)) (x.quot u₀ h.good),
      l.relHom t (fun i => (X i).proj (U i) (h.all i)) (x.proj u₀ h.good)) := by
  obtain ⟨a, ⟨s⟩⟩ := P.has h.ui_sub
  obtain ⟨b, ⟨t⟩⟩ := P.has h.ui_quot
  let f := s.map l (fun i => (X i).incl _ (h.all i))
  let g := l.map t (fun i => (X i).proj _ (h.all i))
  have hf : s.relHom l _ f := s.rel_map l _
  have hg : l.relHom t _ g := l.rel_map t _
  have hs := hf.short hg (fun i => ((X i).sat _).short)
  have hr : f.obj.range = x.sat u₀ := by
    have e : f.fiber.range = u₀ :=
      hf.fiber.range.congr_eq h.rel (fun i => (U i).range_incl)
    rw [← e]
    exact (f.isStrict_of_exact hs.exact).sat_range.symm
  constructor
  · let e := f.obj.subIso hs.injective hr
    refine ⟨s.relink (a.ofIso _ e), ?_⟩
    apply (s.obj.rel_relink e).hom.of_comp_surjective e.surjective
    exact hf.obj.eq.trans (Hom.ext (f.obj.incl_subIso hs.injective hr)).symm
  · have hk := hs.exact.range.symm.trans hr
    let e := g.obj.quotIso hs.surjective hk
    refine ⟨t.relink (b.ofIso _ e.symm), ?_⟩
    apply ((t.obj.rel_relink e.symm).hom.comp hg.obj).eq.trans
    refine Hom.ext (fun x => e.injective ?_)
    exact (e.apply_symm_apply (g.obj x)).trans (g.obj.quotIso_proj hs.surjective hk x).symm

@[implicit_reducible, xfer]
def sub : P.Link (fun i => (X i).sub (U i) (h.all i)) (x.sub u₀ h.good) :=
  (l.exists_sub_quot h).1.choose.copy _
    (l.fiber.eq_sub h.rel (l.exists_sub_quot h).1.choose_spec.fiber)

@[implicit_reducible, xfer]
def quot : P.Link (fun i => (X i).quot (U i) (h.all i)) (x.quot u₀ h.good) :=
  (l.exists_sub_quot h).2.choose.copy _
    (l.fiber.eq_quot h.rel (l.exists_sub_quot h).2.choose_spec.fiber)

@[acproj] theorem sub_fiber : (l.sub h).fiber = l.fiber.sub h.rel := rfl
@[acproj] theorem quot_fiber : (l.quot h).fiber = l.fiber.quot h.rel := rfl

@[xfer]
theorem rel_incl :
    (l.sub h).relHom l (fun i => (X i).incl _ (h.all i)) (x.incl _ h.good) :=
  (l.exists_sub_quot h).1.choose_spec

@[xfer]
theorem rel_proj :
    l.relHom (l.quot h) (fun i => (X i).proj _ (h.all i)) (x.proj _ h.good) :=
  (l.exists_sub_quot h).2.choose_spec

theorem recover_incl_map (W : ∀ i, (U i).sub.Cut) (w : u₀.sub.Cut) :
    l.Recover (fun i => (U i).incl.map (W i)) (u₀.incl.map w) ↔
    (l.sub h).Recover W w := by
  have ep := x.price_incl_map h.good w
  have e := funext fun i => (X i).price_incl_map (h.all i) (W i)
  constructor
  · intro r
    refine ⟨fun i => ((X i).good_incl_map (h.all i) _).mp (r.all i), ?_,
      (x.good_incl_map h.good _).mp r.good, by rw [← ep, ← e]; exact r.tendsto⟩
    have g := (l.fiber.rel_incl h.rel).comap r.rel
    rw [Hom.comap_map_of_injective u₀.incl_injective] at g
    exact g.congr (fun i => (U i).incl.comap_map_of_injective (U i).incl_injective _)
  · intro r
    exact ⟨fun i => ((X i).good_incl_map (h.all i) _).mpr (r.all i),
      (l.fiber.rel_incl h.rel).map r.rel,
      (x.good_incl_map h.good _).mpr r.good, by rw [ep, e]; exact r.tendsto⟩

theorem recover_proj_comap (W : ∀ i, (U i).quot.Cut) (w : u₀.quot.Cut) :
    l.Recover (fun i => (U i).proj.comap (W i)) (u₀.proj.comap w) ↔
    (l.quot h).Recover W w := by
  constructor
  · intro r
    have hh (i) := ((X i).good_proj_comap (h.all i) _).mp (r.all i)
    have hh' := (x.good_proj_comap h.good _).mp r.good
    refine ⟨hh, ?_, hh', ?_⟩
    · have g := (l.fiber.rel_proj h.rel).map r.rel
      rw [Hom.map_comap_of_surjective u₀.proj_surjective] at g
      exact g.congr (fun i => (U i).proj.map_comap_of_surjective (U i).proj_surjective _)
    · have e := r.tendsto.sub h.tendsto
      rw [x.price_proj_comap h.good hh', add_sub_cancel_left] at e
      exact e.congr (fun i => by rw [(X i).price_proj_comap (h.all i) (hh i), add_sub_cancel_left])
  · intro r
    refine ⟨fun i => ((X i).good_proj_comap (h.all i) _).mpr (r.all i),
      (l.fiber.rel_proj h.rel).comap r.rel, (x.good_proj_comap h.good _).mpr r.good, ?_⟩
    rw [x.price_proj_comap h.good r.good]
    exact (h.tendsto.add r.tendsto).congr
      (fun i => ((X i).price_proj_comap (h.all i) (r.all i)).symm)

theorem recover_incl_comap (W : ∀ i, (X i).Cut) (w : x.Cut) :
    (l.sub h).Recover (fun i => (U i).incl.comap (W i)) (u₀.incl.comap w) ↔
    l.Recover (fun i => U i ⊓ W i) (u₀ ⊓ w) := by
  rw [← l.recover_incl_map h, Hom.map_comap, Cut.range_incl]
  apply iff_of_eq
  congr 1
  funext i
  rw [Hom.map_comap, Cut.range_incl]

theorem recover_proj_map (W : ∀ i, (X i).Cut) (w : x.Cut) :
    (l.quot h).Recover (fun i => (U i).proj.map (W i)) (u₀.proj.map w) ↔
    l.Recover (fun i => U i ⊔ W i) (u₀ ⊔ w) := by
  rw [← l.recover_proj_comap h, Hom.comap_map, Cut.ker_proj]
  apply iff_of_eq
  congr 1
  funext i
  rw [Hom.comap_map, Cut.ker_proj]

variable [P.IsOnto]

theorem lift_recover_le {w : x.Cut} (hw : x.Good w) (he : w ≤ u₀) :
    ∃ W, l.Recover W w ∧ ∀ i, W i ≤ U i := by
  have hg := (x.good_incl_comap h.good w).mpr ((inf_eq_right.mpr he).symm ▸ hw)
  obtain ⟨W,hr⟩ := (l.sub h).lift_recover hg
  have hr' := (l.recover_incl_map h _ _).mpr hr
  rw [Hom.map_comap, Cut.range_incl, inf_eq_right.mpr he] at hr'
  exact ⟨_, hr', fun i =>
    ((U i).incl.map_le_range _).trans_eq (U i).range_incl⟩

theorem lift_recover_between {V : ∀ i, (X i).Cut} {v w : x.Cut}
    (hv : l.Recover V v) (hUV : ∀ i, U i ≤ V i)
    (hw : x.Good w) (h₁ : u₀ ≤ w) (h₂ : w ≤ v) :
    ∃ W, l.Recover W w ∧ (∀ i, U i ≤ W i) ∧ (∀ i, W i ≤ V i) := by
  have hw' := (x.good_proj_map h.good w).mpr ((sup_eq_right.mpr h₁).symm ▸ hw)
  have hv' : l.Recover (fun i => U i ⊔ V i) (u₀ ⊔ v) := by
    rw [funext (fun i => sup_eq_right.mpr (hUV i)), sup_eq_right.mpr (h₁.trans h₂)]
    exact hv
  obtain ⟨W,hr,he⟩ := (l.quot h).lift_recover_le
    ((l.recover_proj_map h V v).mpr hv') hw' (u₀.proj.map_mono h₂)
  have hr' := (l.recover_proj_comap h _ _).mpr hr
  rw [Hom.comap_map, Cut.ker_proj, sup_eq_right.mpr h₁] at hr'
  refine ⟨_, hr', fun i => (U i).ker_proj.ge.trans ((U i).proj.ker_le_comap _), fun i => ?_⟩
  exact ((U i).proj.comap_mono (he i)).trans_eq
    (by rw [Hom.comap_map, Cut.ker_proj, sup_eq_right.mpr (hUV i)])

theorem lift_recover_ge {w : x.Cut} (hw : x.Good w) (he : u₀ ≤ w) :
    ∃ W, l.Recover W w ∧ ∀ i, U i ≤ W i := by
  obtain ⟨_,r,e,_⟩ := l.lift_recover_between h l.recover_top (fun _ => le_top) hw he le_top
  exact ⟨_,r,e⟩

end
end Link
end Transport
end OAI.NumberTheory.BSD.AC
