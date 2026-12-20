module

public import OAI.NumberTheory.BSD.C09.Chart.SubquotPi
public import OAI.NumberTheory.BSD.Cat.Cyl.CorrLink
public import OAI.NumberTheory.BSD.Cat.LinkPre

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

open Obj

variable {C D E : Stage} {F : AddFun C D} [F.LExact] [F.RExact]
variable {X Y Z X₂ Y₂ : C.Obj} {x y z x₂ y₂ : D.Obj}

namespace Link

section
variable (l : F.Link X x) (m : F.Link Y y)

def subquot (q : X.Subquot Y) : x.Subquot y := ⟨l.corr m q.r, l.corr_cover m q.cover⟩

theorem subquot_r (q : X.Subquot Y) : (l.subquot m q).r = l.corr m q.r := rfl

def relSubquot (q : X.Subquot Y) (q' : x.Subquot y) : Prop := l.subquot m q = q'

theorem rel_subquot (q : X.Subquot Y) : l.relSubquot m q (l.subquot m q) := rfl

end

variable {l : F.Link X x} {m : F.Link Y y} {n : F.Link Z z}
variable {l₂ : F.Link X₂ x₂} {m₂ : F.Link Y₂ y₂}
variable {p q : X.Subquot Y} {p' q' : x.Subquot y} {q₂ : X₂.Subquot Y₂} {q₂' : x₂.Subquot y₂}
variable {U : X.Cut} {u : x.Cut} {V : Y.Cut} {v : y.Cut}

theorem relSubquot_iff : l.relSubquot m q q' ↔ l.relCorr m q.r q'.r :=
  ⟨fun h => congrArg Subquot.r h, fun h => Subquot.extR h⟩

namespace relSubquot

theorem eq (h : l.relSubquot m q q') : l.subquot m q = q' := h

theorem unique (h : l.relSubquot m q q') (k : l.relSubquot m q p') : q' = p' :=
  h.eq.symm.trans k.eq

theorem congr_eq (h : l.relSubquot m q q') (k : l.relSubquot m p p') (e : q = p) : q' = p' :=
  h.unique (e.symm ▸ k)

@[xfer] theorem r (h : l.relSubquot m q q') : l.relCorr m q.r q'.r :=
  relSubquot_iff.mp h

theorem eq_iff [F.Faithful] (h : l.relSubquot m q q') (k : l.relSubquot m p p') :
    q' = p' ↔ q = p :=
  ⟨fun e => Subquot.extR ((h.r.eq_iff k.r).mp (congrArg Subquot.r e)), h.congr_eq k⟩

@[xfer] def span (h : l.relSubquot m q q') : F.Link q.span q'.span :=
  (l.prod m).sub h.r.cut

@[xfer] theorem incl (h : l.relSubquot m q q') : h.span.relHom l q.incl q'.incl :=
  (l.rel_fst m).comp ((l.prod m).rel_incl h.r.cut)

@[xfer] theorem proj (h : l.relSubquot m q q') : h.span.relHom m q.proj q'.proj :=
  (l.rel_snd m).comp ((l.prod m).rel_incl h.r.cut)

@[xfer] theorem pull (h : l.relSubquot m q q') (hv : m.relCut V v) :
    l.relCut (q.pull V) (q'.pull v) := h.incl.map (h.proj.comap hv)

@[xfer] theorem part (h : l.relSubquot m q q') (hu : l.relCut U u) :
    m.relCut (q.part U) (q'.part u) := h.proj.map (h.incl.comap hu)

theorem eq_span (h : l.relSubquot m q q') {k : F.Link q.span q'.span}
    (i : k.relHom l q.incl q'.incl) : k = h.span :=
  eq_of_rel_id (h.incl.cancel_left q'.incl_injective i)

theorem unique_link {m' : F.Link Y y} (h : l.relSubquot m q q') (k : l.relSubquot m' q q') :
    m = m' := by
  have d := h.proj
  rw [k.eq_span h.incl] at d
  exact eq_of_rel_id (d.cancel_right q'.proj_surjective k.proj)

@[xfer] theorem trans {p : Y.Subquot Z} {p' : y.Subquot z}
    (h : l.relSubquot m q q') (k : m.relSubquot n p p') :
    l.relSubquot n (q.trans p) (q'.trans p') :=
  relSubquot_iff.mpr (h.r.trans k.r)

end relSubquot

@[xfer] theorem relCorr.subquot {r : Corr X Y} {r' : Corr x y}
    (h : l.relCorr m r r') (c : r.Cover) : l.relSubquot m ⟨r,c⟩ ⟨r',h.cover c⟩ :=
  relSubquot_iff.mpr h

@[xfer] theorem rel_subquot_refl (l : F.Link X x) :
    l.relSubquot l (.refl _) (.refl _) :=
  l.rel_diag.subquot _

@[xfer] theorem relHom.epi {f : X ⟶ₒ Y} {f' : x ⟶ₒ y} (h : l.relHom m f f')
    (hf : Function.Surjective f) :
    l.relSubquot m (.epi f hf) (.epi f' (h.surjective hf)) :=
  h.corr.subquot _

@[xfer] theorem relHom.mono {f : X ⟶ₒ Y} {f' : x ⟶ₒ y} (h : l.relHom m f f')
    (hf : Function.Injective f) :
    m.relSubquot l (.mono f hf) (.mono f' (h.injective hf)) :=
  h.corr.rev.subquot _

@[xfer] theorem relIso.subquot {e : X ≅ₒ Y} {e' : x ≅ₒ y} (h : l.relIso m e e') :
    l.relSubquot m (.iso e) (.iso e') :=
  h.hom.epi e.surjective

@[xfer] theorem relHom.ofSpan {i : Z ⟶ₒ X} {i' : z ⟶ₒ x} {p : Z ⟶ₒ Y} {p' : z ⟶ₒ y}
    (h : n.relHom l i i') (k : n.relHom m p p')
    (hi : Function.Injective i) (hp : Function.Surjective p) :
    l.relSubquot m (.ofSpan i p hi hp) (.ofSpan i' p' (h.injective hi) (k.surjective hp)) :=
  (h.mono hi).trans (k.epi hp)

namespace relSubquot

@[xfer] theorem prod (h : l.relSubquot m q q') (k : l₂.relSubquot m₂ q₂ q₂') :
    (l.prod l₂).relSubquot (m.prod m₂) (q.prod q₂) (q'.prod q₂') :=
  (h.incl.prodMap k.incl).ofSpan (h.proj.prodMap k.proj) _ _

section
variable {f : X ⟶ₒ X₂} {f' : x ⟶ₒ x₂} {g : Y ⟶ₒ Y₂} {g' : y ⟶ₒ y₂}

private theorem sq_iff_map_le : q.Sq q₂ f g ↔ (f.prodMap g).map q.r.cut ≤ q₂.r.cut := by
  rw [Hom.map_le]
  exact ⟨fun h u hu => h hu, fun h a b he => @h (a,b) he⟩

theorem sq (h : l.relSubquot m q q') (k : l₂.relSubquot m₂ q₂ q₂')
    (hf : l.relHom l₂ f f') (hg : m.relHom m₂ g g') (t : q.Sq q₂ f g) :
    q'.Sq q₂' f' g' :=
  sq_iff_map_le.mpr ((hf.prodMap hg).map_le h.r.cut k.r.cut (sq_iff_map_le.mp t))

theorem sq_iff [F.Faithful] (h : l.relSubquot m q q') (k : l₂.relSubquot m₂ q₂ q₂')
    (hf : l.relHom l₂ f f') (hg : m.relHom m₂ g g') :
    q'.Sq q₂' f' g' ↔ q.Sq q₂ f g := by
  rw [sq_iff_map_le, sq_iff_map_le]
  exact (hf.prodMap hg).map_le_iff h.r.cut k.r.cut

end

variable {e : X ≅ₒ X₂} {e' : x ≅ₒ x₂} {d : Y ≅ₒ Y₂} {d' : y ≅ₒ y₂}

@[xfer] theorem along (h : l₂.relSubquot m₂ q₂ q₂')
    (he : l.relIso l₂ e e') (hd : m.relIso m₂ d d') :
    l.relSubquot m (q₂.along e d) (q₂'.along e' d') :=
  (he.hom.epi e.surjective).trans (h.trans (hd.hom.mono d.injective))

theorem sqIso (h : l.relSubquot m q q') (k : l₂.relSubquot m₂ q₂ q₂')
    (he : l.relIso l₂ e e') (hd : m.relIso m₂ d d') (t : q.SqIso q₂ e d) :
    q'.SqIso q₂' e' d' := by
  rw [← Subquot.eq_along_iff]
  exact h.congr_eq (k.along he hd) t.eq_along

theorem sqIso_iff [F.Faithful] (h : l.relSubquot m q q') (k : l₂.relSubquot m₂ q₂ q₂')
    (he : l.relIso l₂ e e') (hd : m.relIso m₂ d d') :
    q'.SqIso q₂' e' d' ↔ q.SqIso q₂ e d := by
  rw [← Subquot.eq_along_iff, ← Subquot.eq_along_iff]
  exact h.eq_iff (k.along he hd)

theorem pre (h : l₂.relSubquot m₂ q₂ q₂') (e : X ≅ₒ X₂) (d : Y ≅ₒ Y₂) :
    (l₂.pre e).relSubquot (m₂.pre d) (q₂.along e d) q₂' := by
  simpa only [Subquot.along_refl] using h.along (l₂.rel_pre e) (m₂.rel_pre d)

theorem relink (h : l.relSubquot m q q') (e' : x ≅ₒ x₂) (d' : y ≅ₒ y₂) :
    (l.relink e').relSubquot (m.relink d') q (q'.along e'.symm d'.symm) := by
  simpa only [Iso.symm_refl, Subquot.along_refl] using
    h.along (l.rel_relink e').symm (m.rel_relink d').symm

end relSubquot

section
variable {ι : Type} [Finite ι] {X Y : ι → C.Obj} {x y : ι → D.Obj}
variable {l : ∀ i, F.Link (X i) (x i)} {m : ∀ i, F.Link (Y i) (y i)}

@[xfer] theorem rel_subquot_pi {q : ∀ i, (X i).Subquot (Y i)}
    {q' : ∀ i, (x i).Subquot (y i)}
    (h : ∀ i, (l i).relSubquot (m i) (q i) (q' i)) :
    (pi l).relSubquot (pi m) (.pi q) (.pi q') := by
  have a := rel_pi fun i => (rel_eval l i).prodMap (rel_eval m i)
  have b := a.comap (rel_pi_cut fun i => (h i).r.cut)
  exact relSubquot_iff.mpr b.ofCut

variable (l m)

theorem subquot_pi (q : ∀ i, (X i).Subquot (Y i)) :
    (pi l).subquot (pi m) (.pi q) = .pi (fun i => (l i).subquot (m i) (q i)) :=
  rel_subquot_pi fun i => (l i).rel_subquot (m i) _

end

/-! ### Composition, natural isomorphism -/

variable {K : AddFun D E} {G : AddFun C D} {a b : E.Obj}
variable [K.LExact] [K.RExact] [G.LExact] [G.RExact]

theorem id_rel_subquot (q : X.Subquot Y) : (id X).relSubquot (id Y) q q :=
  relSubquot_iff.mpr (id_rel_corr _)

namespace relSubquot

variable {i : K.Link x a} {j : K.Link y b} {q'' : a.Subquot b}

theorem trans_link (h : l.relSubquot m q q') (k : i.relSubquot j q' q'') :
    (i.comp l).relSubquot (j.comp m) q q'' :=
  relSubquot_iff.mpr (h.r.trans_link k.r)

theorem pull_link (h : l.relSubquot m q q') (e : G.NatIso F) :
    (l.pull e).relSubquot (m.pull e) q q' :=
  relSubquot_iff.mpr (h.r.pull e)

theorem span_comp (h : l.relSubquot m q q') (k : i.relSubquot j q' q'') :
    k.span.comp h.span = (h.trans_link k).span :=
  (h.trans_link k).eq_span (h.incl.trans k.incl)

theorem span_pull (h : l.relSubquot m q q') (e : G.NatIso F) :
    h.span.pull e = (h.pull_link e).span :=
  (h.pull_link e).eq_span (h.incl.pull e)

theorem span_id (q : X.Subquot Y) :
    (id_rel_subquot q).span = id _ :=
  ((id_rel_subquot q).eq_span (id_rel_map q.incl)).symm

end relSubquot

theorem comp_subquot (i : K.Link x a) (j : K.Link y b)
    (l : F.Link X x) (m : F.Link Y y) (q : X.Subquot Y) :
    (i.comp l).subquot (j.comp m) q = i.subquot j (l.subquot m q) :=
  (l.rel_subquot m q).trans_link (i.rel_subquot j _)

variable (l m n)

@[simp] theorem pull_subquot (e : G.NatIso F) (q : X.Subquot Y) :
    (l.pull e).subquot (m.pull e) q = l.subquot m q :=
  (l.rel_subquot m q).pull_link e

@[simp] theorem pull_relSubquot (e : G.NatIso F) :
    (l.pull e).relSubquot (m.pull e) q q' ↔ l.relSubquot m q q' := by
  simp only [relSubquot, pull_subquot]

@[simp] theorem id_subquot (q : X.Subquot Y) :
    (id X).subquot (id Y) q = q := id_rel_subquot _

/-! ### Other wrappers -/

theorem injective_subquot [F.Faithful] : Function.Injective (l.subquot m) :=
  fun _ _ => ((l.rel_subquot m _).eq_iff (l.rel_subquot m _)).mp

@[simp] theorem pre_subquot_along (e : X₂ ≅ₒ X) (d : Y₂ ≅ₒ Y) (q : X.Subquot Y) :
    (l.pre e).subquot (m.pre d) (q.along e d) = l.subquot m q :=
  (l.rel_subquot m q).pre e d

theorem relink_subquot (e : x ≅ₒ x₂) (d : y ≅ₒ y₂) (q : X.Subquot Y) :
    (l.relink e).subquot (m.relink d) q = (l.subquot m q).along e.symm d.symm :=
  (l.rel_subquot m q).relink e d

theorem subquot_pull (q : X.Subquot Y) (V : Y.Cut) :
    (l.subquot m q).pull (m.cut V) = l.cut (q.pull V) :=
  ((l.rel_subquot m q).pull (m.rel_cut V)).eq.symm

@[simp] theorem subquot_pull_top (q : X.Subquot Y) :
    (l.subquot m q).pull ⊤ = l.cut (q.pull ⊤) :=
  ((l.rel_subquot m q).pull m.rel_top).eq.symm

@[simp] theorem subquot_pull_bot (q : X.Subquot Y) :
    (l.subquot m q).pull ⊥ = l.cut (q.pull ⊥) :=
  ((l.rel_subquot m q).pull m.rel_bot).eq.symm

theorem subquot_part (q : X.Subquot Y) (U : X.Cut) :
    (l.subquot m q).part (l.cut U) = m.cut (q.part U) :=
  ((l.rel_subquot m q).part (l.rel_cut U)).eq.symm

@[simp] theorem subquot_refl :
    l.subquot l (.refl _) = .refl _ :=
  l.rel_subquot_refl

theorem subquot_trans (q : X.Subquot Y) (p : Y.Subquot Z) :
    l.subquot n (q.trans p) = (l.subquot m q).trans (m.subquot n p) :=
  (l.rel_subquot m q).trans (m.rel_subquot n p)

theorem subquot_epi (f : X ⟶ₒ Y) (hf) :
    l.subquot m (.epi f hf) = .epi (l.map m f) (l.map_surjective m hf) :=
  (l.rel_map m f).epi hf

theorem subquot_mono (f : Y ⟶ₒ X) (hf) :
    l.subquot m (.mono f hf) = .mono (m.map l f) (m.map_injective l hf) :=
  (m.rel_map l f).mono hf

theorem subquot_iso (e : X ≅ₒ Y) :
    l.subquot m (.iso e) = .iso (l.mapIso m e) :=
  (l.rel_mapIso m e).subquot

variable (l₂ m₂)

theorem subquot_prod (q : X.Subquot Y) (q₂ : X₂.Subquot Y₂) :
    (l.prod l₂).subquot (m.prod m₂) (q.prod q₂) =
      (l.subquot m q).prod (l₂.subquot m₂ q₂) :=
  (l.rel_subquot m q).prod (l₂.rel_subquot m₂ q₂)

theorem subquot_along (q : X₂.Subquot Y₂) (e : X ≅ₒ X₂) (d : Y ≅ₒ Y₂) :
    l.subquot m (q.along e d) =
      (l₂.subquot m₂ q).along (l.mapIso l₂ e) (m.mapIso m₂ d) :=
  (l₂.rel_subquot m₂ q).along (l.rel_mapIso l₂ e) (m.rel_mapIso m₂ d)

end Link

namespace Link

theorem subquot_of_id (l : (AddFun.id C).Link X X₂) (m : (AddFun.id C).Link Y Y₂)
    (q : X.Subquot Y) :
    l.subquot m q = q.along l.iso.symm m.iso.symm :=
  (id_rel_subquot q).relink l.iso m.iso

theorem relSubquot_of_id_iff {l : (AddFun.id C).Link X X₂}
    {m : (AddFun.id C).Link Y Y₂} {q : X.Subquot Y} {q₂ : X₂.Subquot Y₂} :
    l.relSubquot m q q₂ ↔ q.SqIso q₂ l.iso m.iso := by
  rw [relSubquot, subquot_of_id, eq_comm, Subquot.eq_along_iff]
  exact ⟨fun h => by simpa only [Iso.symm_symm] using h.symm, fun h => h.symm⟩

end Link

namespace Square.Compat

variable {A B : Stage}
variable {L : AddFun A C} {R : AddFun B D} {T : AddFun A B} {S : AddFun C D}
variable {σ : Square L R T S}
variable {a a' : A.Obj} {b b' : B.Obj} {c c' : C.Obj} {d d' : D.Obj}
variable {l : L.Link a c} {r : R.Link b d} {t : T.Link a b} {s : S.Link c d}
variable {l' : L.Link a' c'} {r' : R.Link b' d'} {t' : T.Link a' b'} {s' : S.Link c' d'}
variable [L.LExact] [R.LExact] [S.LExact] [T.LExact]
variable [L.RExact] [R.RExact] [S.RExact] [T.RExact]

theorem subquot (h : σ.Compat l r t s) (k : σ.Compat l' r' t' s') (u : a.Subquot a') :
    r.subquot r' (t.subquot t' u) = s.subquot s' (l.subquot l' u) :=
  Subquot.extR (h.corr k u.r)

variable {u : a.Subquot a'} {v : b.Subquot b'} {w : c.Subquot c'} {p : d.Subquot d'}

theorem relSubquot (h : σ.Compat l r t s) (k : σ.Compat l' r' t' s')
    (hl : l.relSubquot l' u w) (ht : t.relSubquot t' u v) :
    r.relSubquot r' v p ↔ s.relSubquot s' w p := by
  rw [Link.relSubquot_iff, Link.relSubquot_iff]
  exact h.relCorr k hl.r ht.r

theorem of_subquot (h : σ.Compat l r t s)
    (hl : l.relSubquot l' u w) (hr : r.relSubquot r' v p)
    (ht : t.relSubquot t' u v) (hs : s.relSubquot s' w p) :
    σ.Compat l' r' t' s' :=
  (h.of_mono hl.incl hr.incl ht.incl hs.incl p.incl_injective).of_epi
    hl.proj hr.proj ht.proj hs.proj p.proj_surjective

end Square.Compat
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
