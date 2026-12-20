module

public import OAI.NumberTheory.BSD.Cat.Env.Realization
import OAI.NumberTheory.BSD.Cat.Env.Mass
import OAI.NumberTheory.BSD.C03.Faithful

noncomputable section

namespace OAI.NumberTheory.BSD.Envelope

open ShaFiniteness Stage Obj Function HeckeWeil.AR

variable {G C : Stage} [G.Full] {P : Palette G}

-- We formulate the recognition criterion with a chart as our intended list
-- of bundles with specified fibers, morphisms and cut costs.
public structure Gate (D : Chart P) (F : AddFun C G)
    (X : P.Expr → C.Obj) (l : ∀ i, F.Link (X i) (P.obj i)) : Prop where
  closed : D.Closed
  cover (W : C.Obj) : ∃ (j : P.Expr) (q : X j ⟶ₒ W), Surjective q
  subobject {i} (U : (X i).Cut) : ∃ j, Nonempty (X j ≅ₒ U.sub)
  vol (i) : (X i).vol = (P.obj i).vol
  faithful {i j} : Injective ((l i).map (l j))
  integral (i j) (g) : (∃ f, (l i).map (l j) f = g) ↔ D.Integral i j g
  additive {i j k} {f : X i ⟶ₒ X j} {g : X j ⟶ₒ X k}
    (h : f.Short g) : (D.d j).d ⊤ = (D.d i).d ⊤ + (D.d k).d ⊤
  range {i j} {f : X i ⟶ₒ X j} (h : Injective f) :
    (D.d i).extd ⊤ ≤ (D.d j).extd ((l i).map (l j) f).range
  surj {i j} {f : X i ⟶ₒ X j} (h : Injective f)
    (hg : Surjective ((l i).map (l j) f)) (he : (D.d j).d ⊤ ≤ (D.d i).d ⊤) :
    Surjective f
  realizable {j} {U : (P.obj j).Cut} (hu : (D.d j).reg U) :
    ∃ (i k : P.Expr) (f : X i ⟶ₒ X j) (g : X j ⟶ₒ X k),
      f.Short g ∧ ((l i).map (l j) f).range = U ∧ (D.d j).d U = (D.d i).d ⊤

namespace Gate

variable {D : Chart P} {F : AddFun C G} {X : P.Expr → C.Obj}
  {l : ∀ i, F.Link (X i) (P.obj i)} (h : Gate D F X l)
variable {i j k : P.Expr}

public def degree : C.Obj → ℝ :=
  (Mass.extend h.subobject h.cover h.additive).choose

include h

public theorem mass (i) : h.degree (X i) = (D.d i).d ⊤ :=
  (Mass.extend h.subobject h.cover h.additive).choose_spec.1 i

public theorem degree_iso {W W' : C.Obj} (e : W ≅ₒ W') : h.degree W = h.degree W' :=
  (Mass.extend h.subobject h.cover h.additive).choose_spec.2.1 e

private theorem degree_short {W W' W'' : C.Obj} {f : W ⟶ₒ W'} {g : W' ⟶ₒ W''}
    (hs : f.Short g) : h.degree W' = h.degree W + h.degree W'' :=
  (Mass.extend h.subobject h.cover h.additive).choose_spec.2.2 hs

private theorem represented {W : C.Obj} {f : W ⟶ₒ X i} (hf : Injective f) :
    ∃ j, Nonempty (X j ≅ₒ W) := by
  obtain ⟨j, ⟨e⟩⟩ := h.subobject f.range
  exact ⟨j, ⟨e.trans (f.subIso hf rfl).symm⟩⟩

public theorem tf (i) : TF (X i) := by
  intro U hu
  obtain ⟨j, ⟨e⟩⟩ := h.subobject U
  have hvol : (P.obj j).vol = 0 :=
    (h.vol j).symm.trans (e.vol_eq.trans (U.vol_sub.trans hu))
  have hid : (X j).id = 0 := by
    apply h.faithful
    rw [AddFun.Link.map_id, AddFun.Link.map_zero]
    apply Hom.rk_eq_zero.mp
    exact Hom.rk_id.trans hvol
  apply bot_unique
  intro x hx
  have : (⟨x, hx⟩ : U.sub) = 0 := e.symm.injective (by
    rw [map_zero]
    exact DFunLike.congr_fun hid _)
  exact Cut.mem_bot.mpr (congrArg U.incl this)

private theorem present (W : C.Obj) :
    ∃ (i j : P.Expr) (f : X i ⟶ₒ X j) (g : X j ⟶ₒ W), f.Short g := by
  obtain ⟨j, g, hg⟩ := h.cover W
  obtain ⟨i, ⟨e⟩⟩ := h.subobject g.ker
  refine ⟨i, j, g.ker.incl ∘ₒ e.hom, g, g.ker.incl_injective.comp e.injective, ?_, hg⟩
  rw [Hom.Exact, Hom.range_comp, Iso.range_hom, Hom.map_top, Cut.range_incl]

private theorem vol_x (i) : (F.obj (X i)).vol = (X i).vol :=
  (l i).iso.vol_eq.trans (h.vol i).symm

private theorem reg_range {f : X i ⟶ₒ X j} (hf : Injective f) :
    (D.d j).reg ((l i).map (l j) f).range ∧
      h.degree (X i) ≤ (D.d j).d ((l i).map (l j) f).range := by
  rw [h.mass, ← Degree.coe_le_extd, ← Degree.extd_top]
  exact h.range hf

variable [F.Exact]

public theorem vol_obj (W : C.Obj) : (F.obj W).vol = W.vol := by
  obtain ⟨i, j, f, g, hs⟩ := h.present W
  have h' : (F.map f).Short (F.map g) :=
    ⟨F.map_injective hs.injective, F.map_rexact hs.rexact⟩
  exact add_left_cancel <| calc
    (X i).vol + (F.obj W).vol = (X j).vol := by rw [← h.vol_x, ← h'.vol, h.vol_x]
    _ = (X i).vol + W.vol := hs.vol

public theorem degree_pos {W : C.Obj} (hw : W.vol = 0)
    (hw' : ¬ Subsingleton W) : 0 < h.degree W := by
  by_contra! hle
  obtain ⟨i, j, f, g, hs⟩ := h.present W
  have hf : Surjective f := by
    apply h.surj hs.injective
    · rw [← Hom.rk_eq_tgt,
        Hom.rk_of_injective ((l i).map_injective (l j) hs.injective),
        ← h.vol i, ← h.vol j, hs.vol, hw, add_zero]
    · rw [← h.mass, ← h.mass, h.degree_short hs]
      exact add_le_of_nonpos_right hle
  have hz (x : W) : x = 0 := by
    obtain ⟨a, rfl⟩ := hs.surjective x
    obtain ⟨b, rfl⟩ := hf a
    exact hs.exact.apply_eq_zero b
  exact hw' ⟨fun x y => (hz x).trans (hz y).symm⟩

omit h [F.Exact] in
private theorem descend {W W' W'' : C.Obj} (f : W ⟶ₒ W') (hf : Surjective f)
    (g : W ⟶ₒ W'') (hg : f.ker ≤ g.ker) :
    ∃ k : W' ⟶ₒ W'', k ∘ₒ f = g := by
  let e := f.quotIso hf rfl
  refine ⟨(g.descend f.ker hg) ∘ₒ e.symm.hom, Hom.ext fun x => ?_⟩
  have t : e.symm.hom (f x) = f.ker.proj x :=
    e.injective ((e.apply_symm_apply _).trans (f.quotIso_proj hf rfl x).symm)
  rw [Hom.comp_apply, Hom.comp_apply, t, Hom.descend_proj]

private theorem eliminate (W : C.Obj) :
    ∃ (i : P.Expr) (t : W ⟶ₒ X i), Surjective t ∧ len t.ker = 0 := by
  obtain ⟨i, j, f, q, hs⟩ := h.present W
  obtain ⟨k, k', a, b, hs', hr, -⟩ := h.realizable (h.reg_range hs.injective).1
  have he : (X k).vol = (X i).vol := by
    rw [h.vol, h.vol,
      ← Hom.rk_of_injective ((l k).map_injective (l j) hs'.injective),
      ← Hom.rk_of_injective ((l i).map_injective (l j) hs.injective),
      Hom.rk, hr]
    rfl
  have hz : b ∘ₒ f = 0 := by
    apply h.faithful
    rw [AddFun.Link.map_zero, AddFun.Link.map_comp (l i) (l j), ← Hom.range_le_ker,
      ← hr, Hom.range_le_ker, ← AddFun.Link.map_comp, hs'.exact.comp_zero,
      AddFun.Link.map_zero]
  obtain ⟨t, ht⟩ := descend q hs.surjective b
    (by rw [← hs.exact.range, Hom.range_le_ker, hz])
  have hsurj : Surjective t := fun y => by
    obtain ⟨x, rfl⟩ := hs'.surjective y
    exact ⟨q x, DFunLike.congr_fun ht x⟩
  refine ⟨k', t, hsurj, ?_⟩
  rw [Hom.len_ker_eq_sub, Hom.rk_of_surjective hsurj, sub_eq_zero]
  exact add_left_cancel (hs.vol.symm.trans (hs'.vol.trans (congrArg (· + _) he)))

public theorem exists_torsion (W : C.Obj) :
    ∃ U : W.Cut, len U = 0 ∧ TF U.quot := by
  obtain ⟨i, t, ht, h'⟩ := h.eliminate W
  let e := t.quotIso ht rfl
  exact ⟨_, h', (h.tf i).of_injective e.hom e.injective⟩

public theorem all_tf {W : C.Obj} (hw : TF W) : ∃ i, Nonempty (W ≅ₒ X i) := by
  obtain ⟨i, t, ht, h'⟩ := h.eliminate W
  exact ⟨i, ⟨⟨t, Hom.ker_eq_bot.mp (hw _ h'), ht⟩⟩⟩

/-! ## The metric tests -/

section
variable {W : C.Obj} (e : W ≅ₒ X j)

omit h [F.Exact] in
private def reindex (l : ∀ i, F.Link (X i) (P.obj i)) : F.obj W ≅ₒ P.obj j :=
  (F.mapIso e).trans (l j).iso

omit h [F.Exact] [G.Full] in
private theorem range_calc (U : W.Cut) (a : X i ≅ₒ U.sub) :
    ((l i).map (l j) (e.hom ∘ₒ U.incl ∘ₒ a.hom)).range =
      (reindex e l).cut (F.cut U) := by
  rw [AddFun.Link.map, AddFun.map_comp, AddFun.map_comp, Hom.range_comp,
    Hom.range_comp, Iso.range_hom, Hom.map_top, Hom.range_comp, Hom.range_comp,
    show (F.map a.hom).range = ⊤ from (F.mapIso a).range_hom, Hom.map_top]
  exact ((F.mapIso e).trans_cut (l j).iso (F.cut U)).symm

omit [F.Exact] in
private theorem bound (U : W.Cut) :
    (D.d j).reg ((reindex e l).cut (F.cut U)) ∧
      h.degree U.sub ≤ (D.d j).d ((reindex e l).cut (F.cut U)) := by
  obtain ⟨i, ⟨a⟩⟩ := h.represented (f := e.hom ∘ₒ U.incl)
    (e.injective.comp U.incl_injective)
  rw [← h.degree_iso a, ← range_calc e U a]
  exact h.reg_range (e.injective.comp (U.incl_injective.comp a.injective))

omit [F.Exact] in
private theorem realize {v : (P.obj j).Cut} (hv : (D.d j).reg v) :
    ∃ U : W.Cut, TF U.quot ∧ (reindex e l).cut (F.cut U) = v ∧
      h.degree U.sub = (D.d j).d v := by
  obtain ⟨i, k, f, g, hs, hr, hm⟩ := h.realizable hv
  let g' := g ∘ₒ e.hom
  let U := g'.ker
  let p := g'.quotIso (hs.surjective.comp e.surjective) rfl
  let f' := e.symm.hom ∘ₒ f
  have h' : f'.range = U := by
    rw [Hom.range_comp, hs.exact.range, show U = e.hom.comap g.ker from rfl, Iso.comap_eq_cut]
    rfl
  let a := f'.subIso (e.symm.injective.comp hs.injective) h'
  refine ⟨U, (h.tf k).of_injective p.hom p.injective, ?_,
    (h.degree_iso a).symm.trans ((h.mass i).trans hm.symm)⟩
  have he : e.hom ∘ₒ U.incl ∘ₒ a.hom = f :=
    Hom.ext fun x => e.apply_symm_apply (f x)
  rw [← range_calc e U a, he]
  exact hr
end

public theorem degree_bdd {W : C.Obj} (hw : TF W) :
    ∃ M, ∀ U : W.Cut, h.degree U.sub ≤ M := by
  obtain ⟨j, ⟨e⟩⟩ := h.all_tf hw
  obtain ⟨M, hb⟩ := (D.d j).bdd_all
  exact ⟨M, fun U => (h.bound e U).2.trans (hb _)⟩

public theorem degree_closed {W : C.Obj} (hw : TF W) (c : ℝ) :
    IsClosed {x | ∃ U : W.Cut, TF U.quot ∧ F.cut U = x ∧ c ≤ h.degree U.sub} := by
  obtain ⟨j, ⟨e⟩⟩ := h.all_tf hw
  refine Eq.mp (congrArg IsClosed ?_)
    (((h.closed j).level c).preimage (reindex e l).continuous_cut)
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    obtain ⟨U, hu, he, hm⟩ := h.realize e hx
    exact ⟨U, hu, (reindex e l).cut.injective he, hc.trans_eq hm.symm⟩
  · rintro ⟨U, -, rfl, hc⟩
    exact ⟨(h.bound e U).1, hc.trans (h.bound e U).2⟩

omit [F.Exact] in
public theorem degree_seq {W : C.Obj} (U : W.Cut) :
    h.degree U.sub + h.degree U.quot = h.degree W :=
  (h.degree_short U.short).symm

variable [G.Bounded] [C.Bounded]

@[expose, instance_reducible] public def over : AC.Over G where
  C := C
  η := F
  vol_η := h.vol_obj
  degree := h.degree
  degree_iso := h.degree_iso
  degree_seq := h.degree_seq
  degree_pos := h.degree_pos
  exists_torsion := h.exists_torsion
  exists_cover W := by
    obtain ⟨i, q, hq⟩ := h.cover W
    exact ⟨X i, h.tf i, q, hq⟩
  degree_bdd := h.degree_bdd
  degree_closed := h.degree_closed

omit h [F.Exact] [G.Bounded] [C.Bounded] [G.Full] in
private theorem sat_unique {A : AC} (B : A.Bundle) (U V : B.obj.Cut)
    (hv : TF V.quot) (he : B.generic U = B.generic V) :
    U ≤ V := by
  rw [← U.range_incl, ← V.ker_proj, Hom.range_le_ker]
  apply A.η_injective hv
  rw [A.η.map_comp, A.η.map_zero, ← Hom.range_le_ker]
  rw [(B.link.iso.cut.injective he :
    (A.η.map U.incl).range = (A.η.map V.incl).range)]
  exact (A.η.map_rexact V.short.rexact).exact.range.le

@[expose, implicit_reducible] public def bundle (i : P.Expr) : h.over.toAC.Bundle :=
  ⟨_, _, l i, h.tf i⟩

private theorem reindex_refl (U : (X i).Cut) :
    (reindex (.refl (X i)) l).cut (F.cut U) = (h.bundle i).generic U := by
  have e : reindex (.refl (X i)) l = (l i).iso := by
    apply Iso.ext_hom
    rw [reindex, Iso.trans_hom, AddFun.mapIso_hom, Iso.refl_hom, F.map_id, Hom.comp_id]
  rw [e]
  rfl

public theorem deg (i : P.Expr) (v : (P.obj i).Cut) :
    (h.bundle i).deg v = (D.d i).extd v := by
  by_cases hv : (D.d i).reg v
  · obtain ⟨U, hu, he, hm⟩ := h.realize (.refl (X i)) hv
    rw [h.reindex_refl] at he
    have hg : (h.bundle i).Good v := ⟨U, hu, he⟩
    have he' := ((h.bundle i).generic_sat hg).trans he.symm
    have eq := le_antisymm (sat_unique _ _ _ hu he')
      (sat_unique _ _ _ ((h.bundle i).free_sat_quot hg) he'.symm)
    rw [AC.Bundle.deg_eq _ hg, Degree.extd_eq _ hv, AC.Bundle.price, eq]
    exact congrArg _ hm
  · rw [Degree.extd_not _ hv, AC.Bundle.deg_eq_bot]
    rintro ⟨U, -, he⟩
    apply hv
    rw [← he, ← h.reindex_refl]
    exact (h.bound _ _).1

@[expose, implicit_reducible] public def realization : Realization h.over.toAC D where
  obj := X
  link := l
  free := h.tf
  degree := h.mass
  deg' := h.deg
  integral_iff' := h.integral

end Gate
end OAI.NumberTheory.BSD.Envelope
