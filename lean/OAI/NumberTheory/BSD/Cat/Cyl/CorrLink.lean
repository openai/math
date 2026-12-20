module

public import OAI.NumberTheory.BSD.Cat.Cyl.Corr
public import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-!
# Transport of correspondences

Correspondences between objects transport through an additive functor.
Exactness isn't needed for e.g. graphs and reversals. One-sided exactness
suffices to transport some operations like domain or kernel.

As with arrows, the main API uses `Link`: one can use any model for each
object. This works also with composition of functors and natural isomorphisms.
The `relCorr` API parallels `relHom` and `relCut`. Also see non-relational
wrappers towards the end.

For operations like composition, we just unpack a formula for the graph cut
itself in terms of arrows, projections and meets.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

open Obj
open scoped Obj.Corr

variable {C D E : Stage} {F : AddFun C D}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {r s : Corr X Y} {r' s' : Corr x y}
variable {U : X.Cut} {u : x.Cut} {V : Y.Cut} {v : y.Cut}

namespace Link
variable {l : F.Link X x} {m : F.Link Y y} {n : F.Link Z z}

section
variable (l m)

theorem corr_cut (r : Corr X Y) : (l.corr m r).cut = (l.prod m).cut r.cut := rfl

theorem corr_ofCut (U : (X ×ₒ Y).Cut) :
    l.corr m (.ofCut U) = .ofCut ((l.prod m).cut U) := rfl

theorem rel_corr (r : Corr X Y) : l.relCorr m r (l.corr m r) := rfl

end

theorem relCorr_iff : l.relCorr m r r' ↔ (l.prod m).relCut r.cut r'.cut := .rfl

namespace relCorr

theorem eq (h : l.relCorr m r r') : l.corr m r = r' := h

theorem unique (h : l.relCorr m r r') (k : l.relCorr m r s') : r' = s' :=
  h.eq.symm.trans k.eq

theorem congr_eq (h : l.relCorr m r r') (k : l.relCorr m s s') (e : r = s) : r' = s' :=
  h.unique (e.symm ▸ k)

@[xfer] theorem cut (h : l.relCorr m r r') : (l.prod m).relCut r.cut r'.cut :=
  relCorr_iff.mp h

theorem le (h : l.relCorr m r r') (k : l.relCorr m s s') (a : r ≤ s) : r' ≤ s' :=
  h.cut.le k.cut a

theorem le_iff [F.Faithful] (h : l.relCorr m r r') (k : l.relCorr m s s') :
    r' ≤ s' ↔ r ≤ s := h.cut.le_iff k.cut

theorem eq_iff [F.Faithful] (h : l.relCorr m r r') (k : l.relCorr m s s') :
    r' = s' ↔ r = s := h.cut.eq_iff k.cut

@[xfer] theorem inf [F.LExact] (h : l.relCorr m r r') (k : l.relCorr m s s') :
    l.relCorr m (r ⊓ s) (r' ⊓ s') := h.cut.inf k.cut

@[xfer] theorem sup [F.RExact] (h : l.relCorr m r r') (k : l.relCorr m s s') :
    l.relCorr m (r ⊔ s) (r' ⊔ s') := h.cut.sup k.cut

end relCorr

@[xfer] theorem relCut.ofCut {U : (X ×ₒ Y).Cut} {U' : (x ×ₒ y).Cut}
    (h : (l.prod m).relCut U U') : l.relCorr m (.ofCut U) (.ofCut U') := h

@[xfer] theorem relHom.corr {f : X ⟶ₒ Y} {f' : x ⟶ₒ y} (h : l.relHom m f f') :
    l.relCorr m f.corr f'.corr := h.graph.ofCut

theorem relCorr.of_corr {f : X ⟶ₒ Y} {f' : x ⟶ₒ y} (h : l.relCorr m f.corr f'.corr) :
    l.relHom m f f' := Hom.corr_injective ((l.rel_map m f).corr.unique h)

section
variable (l m)

@[xfer] theorem rel_corr_top : l.relCorr m ⊤ ⊤ := (l.prod m).rel_top.ofCut

@[xfer] theorem rel_corr_bot : l.relCorr m ⊥ ⊥ := (l.prod m).rel_bot.ofCut

@[xfer] theorem rel_corr_zero : l.relCorr m 0 0 := (l.rel_zero m).corr

@[xfer] theorem rel_diag : l.relCorr l (.diag _) (.diag _) := l.rel_id.corr

end

private theorem band_cut (U : X.Cut) : (Corr.band U).cut = (⊤ : X.Cut).prod U := by
  ext p
  change (_ ↔ True ∧ _)
  exact true_and _ |>.symm.to_iff

@[xfer] theorem relCut.band (h : l.relCut U u) : l.relCorr l (.band U) (.band u) := by
  rw [relCorr_iff, band_cut, band_cut]
  exact l.rel_top.prod h

private theorem rev_cut (r : Corr X Y) :
    r.rev.cut = ((snd X Y).prod (fst X Y)).map r.cut := by
  ext p
  rw [Hom.mem_map]
  exact ⟨fun hp => ⟨(p.2,p.1),hp,rfl⟩, fun ⟨_,hq,e⟩ => e ▸ hq⟩

private theorem neg_cut (r : Corr X Y) :
    (-r).cut = ((fst X Y).prod (-snd X Y)).map r.cut := by
  ext p
  rw [Hom.mem_map, Corr.mem_cut, Corr.neg_apply]
  constructor
  · intro hp
    exact ⟨(p.1,-p.2), hp, Prod.ext rfl (neg_neg _)⟩
  · rintro ⟨q,hq,rfl⟩
    change r q.1 (- - q.2)
    rw [neg_neg]
    exact hq

namespace relCorr

@[xfer] theorem rev (h : l.relCorr m r r') : m.relCorr l r.rev r'.rev := by
  rw [relCorr_iff, rev_cut, rev_cut]
  exact ((l.rel_snd m).prod (l.rel_fst m)).map_of_injective
    (fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)) h.cut

@[xfer] theorem neg (h : l.relCorr m r r') : l.relCorr m (-r) (-r') := by
  rw [relCorr_iff, neg_cut, neg_cut]
  exact ((l.rel_fst m).prod (l.rel_snd m).neg).map_of_injective
    (fun _ _ e => Prod.ext (without_expected_type congrArg Prod.fst e)
      (neg_injective (without_expected_type congrArg Prod.snd e))) h.cut

@[xfer] theorem ker [F.LExact] (h : l.relCorr m r r') : l.relCut r.ker r'.ker := by
  rw [r.ker_def, r'.ker_def]
  exact (l.rel_inl m).comap h.cut

@[xfer] theorem indet [F.LExact] (h : l.relCorr m r r') : m.relCut r.indet r'.indet :=
  h.rev.ker

@[xfer] theorem range [F.RExact] (h : l.relCorr m r r') : m.relCut r.range r'.range := by
  rw [r.range_def, r'.range_def]
  exact (l.rel_snd m).map h.cut

@[xfer] theorem dom [F.RExact] (h : l.relCorr m r r') : l.relCut r.dom r'.dom :=
  h.rev.range

section
variable [F.LExact] [F.RExact]

@[xfer] theorem map (h : l.relCorr m r r') (k : l.relCut U u) :
    m.relCut (r.map U) (r'.map u) :=
  (l.rel_snd m).map (h.cut.inf ((l.rel_fst m).comap k))

@[xfer] theorem comap (h : l.relCorr m r r') (k : m.relCut V v) :
    l.relCut (r.comap V) (r'.comap v) := h.rev.map k

omit [F.LExact] in
private theorem rel_ex {P : (X ×ₒ Y).Cut} {p : (x ×ₒ y).Cut}
    (h : (l.prod m).relCut P p)
    (e : ∀ a, a ∈ U ↔ ∃ b, (a,b) ∈ P)
    (e' : ∀ a, a ∈ u ↔ ∃ b, (a,b) ∈ p) :
    l.relCut U u := by
  have c : U = (fst X Y).map P := by
    ext a
    rw [e, Hom.mem_map]
    exact ⟨fun ⟨b,hb⟩ => ⟨(a,b),hb,rfl⟩, fun ⟨q,hq,d⟩ => d ▸ ⟨q.2,hq⟩⟩
  have c' : u = (fst x y).map p := by
    ext a
    rw [e', Hom.mem_map]
    exact ⟨fun ⟨b,hb⟩ => ⟨(a,b),hb,rfl⟩, fun ⟨q,hq,d⟩ => d ▸ ⟨q.2,hq⟩⟩
  rw [c, c']
  exact (l.rel_fst m).map h

@[xfer] theorem trans {s : Corr Y Z} {s' : Corr y z}
    (h : l.relCorr m r r') (k : m.relCorr n s s') :
    l.relCorr n (r ;;ₒ s) (r' ;;ₒ s') := by
  have a := (l.prod n).rel_fst m
  have b := (l.prod n).rel_snd m
  have p := (((l.rel_fst n).comp a).prod b).comap h.cut
  have q := (b.prod ((l.rel_snd n).comp a)).comap k.cut
  exact relCorr_iff.mpr (rel_ex (p.inf q) (fun _ => .rfl) (fun _ => .rfl))

@[xfer] theorem add (h : l.relCorr m r r') (k : l.relCorr m s s') :
    l.relCorr m (r+s) (r'+s') := by
  have a := (l.prod m).rel_fst m
  have b := (l.prod m).rel_snd m
  have i := (l.rel_fst m).comp a
  have p := (i.prod b).comap h.cut
  have q := (i.prod (((l.rel_snd m).comp a).sub b)).comap k.cut
  exact relCorr_iff.mpr (rel_ex (p.inf q) (fun _ => .rfl) (fun _ => .rfl))

@[xfer] theorem sub (h : l.relCorr m r r') (k : l.relCorr m s s') :
    l.relCorr m (r-s) (r'-s') := h.add k.neg

theorem cover (h : l.relCorr m r r') (hr : r.Cover) : r'.Cover :=
  (h.rev.trans h).congr_eq m.rel_diag hr

theorem cover_iff [F.Faithful] (h : l.relCorr m r r') : r'.Cover ↔ r.Cover :=
  (h.rev.trans h).eq_iff m.rel_diag

end
end relCorr

@[xfer] theorem relCut.interval_corr [F.LExact] [F.RExact] {N : X.Cut} {n : x.Cut}
    (h : l.relCut U u) (k : l.relCut N n) :
    l.relCorr (l.interval h k) (.interval U N) (.interval u n) :=
  (l.rel_incl k).corr.rev.trans (rel_cls h k).corr

/-! ### Composition, natural isomorphism -/

variable {K : AddFun D E} {G : AddFun C D} {a b : E.Obj}

theorem relCorr.trans_link [CompCut K F] {i : K.Link x a} {j : K.Link y b}
    {r'' : Corr a b} (h : l.relCorr m r r') (k : i.relCorr j r' r'') :
    (i.comp l).relCorr (j.comp m) r r'' := by
  rw [relCorr_iff, ← prod_comp]
  exact h.cut.trans k.cut

theorem relCorr.pull (h : l.relCorr m r r') (e : G.NatIso F) :
    (l.pull e).relCorr (m.pull e) r r' := by
  rw [relCorr_iff, ← prod_pull]
  exact h.cut.pull e

theorem id_rel_corr (r : Corr X Y) : (id X).relCorr (id Y) r r := by
  rw [relCorr_iff, prod_id]
  exact id_rel_cut _

theorem comp_corr [CompCut K F] (i : K.Link x a) (j : K.Link y b)
    (l : F.Link X x) (m : F.Link Y y) (r : Corr X Y) :
    (i.comp l).corr (j.comp m) r = i.corr j (l.corr m r) :=
  (l.rel_corr m r).trans_link (i.rel_corr j _)

variable (l m n)

@[simp] theorem pull_corr (e : G.NatIso F) (r : Corr X Y) :
    (l.pull e).corr (m.pull e) r = l.corr m r :=
  (l.rel_corr m r).pull e

@[simp] theorem pull_relCorr (e : G.NatIso F) :
    (l.pull e).relCorr (m.pull e) r r' ↔ l.relCorr m r r' := by
  simp only [relCorr, pull_corr]

@[simp] theorem id_corr (r : Corr X Y) : (id X).corr (id Y) r = r := id_rel_corr _

/-! ### Non-relational API -/

theorem corr_mono : Monotone (l.corr m) :=
  fun _ _ => (l.rel_corr m _).le (l.rel_corr m _)

@[simp] theorem corr_le_corr [F.Faithful] : l.corr m r ≤ l.corr m s ↔ r ≤ s :=
  (l.rel_corr m _).le_iff (l.rel_corr m _)

theorem injective_corr [F.Faithful] : Function.Injective (l.corr m) :=
  fun _ _ => ((l.rel_corr m _).eq_iff (l.rel_corr m _)).mp

@[simp] theorem corr_top : l.corr m ⊤ = ⊤ :=
  l.rel_corr_top m

@[simp] theorem corr_bot : l.corr m ⊥ = ⊥ :=
  l.rel_corr_bot m

@[simp] theorem corr_zero : l.corr m 0 = 0 :=
  l.rel_corr_zero m

@[simp] theorem corr_hom (f : X ⟶ₒ Y) : l.corr m f.corr = (l.map m f).corr :=
  (l.rel_map m _).corr

@[simp] theorem corr_diag : l.corr l (.diag X) = .diag _ :=
  l.rel_diag

@[simp] theorem corr_band (U : X.Cut) : l.corr l (.band U) = .band (l.cut U) :=
  (l.rel_cut _).band

@[simp] theorem corr_rev (r : Corr Y X) : l.corr m r.rev = (m.corr l r).rev :=
  (m.rel_corr l _).rev

@[simp] theorem corr_neg (r : Corr X Y) : l.corr m (-r) = -l.corr m r :=
  (l.rel_corr m _).neg

theorem ker_corr [F.LExact] (r : Corr X Y) : (l.corr m r).ker = l.cut r.ker :=
  (l.rel_corr m _).ker.eq.symm

theorem indet_corr [F.LExact] (r : Corr X Y) : (l.corr m r).indet = m.cut r.indet :=
  (l.rel_corr m _).indet.eq.symm

theorem dom_corr [F.RExact] (r : Corr X Y) : (l.corr m r).dom = l.cut r.dom :=
  (l.rel_corr m _).dom.eq.symm

theorem range_corr [F.RExact] (r : Corr X Y) : (l.corr m r).range = m.cut r.range :=
  (l.rel_corr m _).range.eq.symm

@[simp] theorem corr_inf [F.LExact] (r s : Corr X Y) :
    l.corr m (r ⊓ s) = l.corr m r ⊓ l.corr m s :=
  (l.rel_corr m r).inf (l.rel_corr m s)

@[simp] theorem corr_sup [F.RExact] (r s : Corr X Y) :
    l.corr m (r ⊔ s) = l.corr m r ⊔ l.corr m s :=
  (l.rel_corr m r).sup (l.rel_corr m s)

@[simp] theorem corr_add [F.LExact] [F.RExact] (r s : Corr X Y) :
    l.corr m (r + s) = l.corr m r + l.corr m s :=
  (l.rel_corr m r).add (l.rel_corr m s)

@[simp] theorem corr_sub [F.LExact] [F.RExact] (r s : Corr X Y) :
    l.corr m (r - s) = l.corr m r - l.corr m s :=
  (l.rel_corr m r).sub (l.rel_corr m s)

theorem corr_trans [F.LExact] [F.RExact] (r : Corr X Y) (s : Corr Y Z) :
    l.corr n (r ;;ₒ s) = l.corr m r ;;ₒ m.corr n s :=
  (l.rel_corr m r).trans (m.rel_corr n s)

theorem map_corr [F.LExact] [F.RExact] (r : Corr X Y) (U : X.Cut) :
    (l.corr m r).map (l.cut U) = m.cut (r.map U) :=
  ((l.rel_corr m r).map (l.rel_cut U)).eq.symm

theorem comap_corr [F.LExact] [F.RExact] (r : Corr X Y) (V : Y.Cut) :
    (l.corr m r).comap (m.cut V) = l.cut (r.comap V) :=
  ((l.rel_corr m r).comap (m.rel_cut V)).eq.symm

theorem corr_cover [F.LExact] [F.RExact] (h : r.Cover) : (l.corr m r).Cover :=
  (l.rel_corr m r).cover h

end Link

variable (F)

theorem root_rel_corr (r : Corr X Y) :
    (F.root X).relCorr (F.root Y) r (F.corr r) := rfl

@[simp] theorem root_corr (r : Corr X Y) :
    (F.root X).corr (F.root Y) r = F.corr r := rfl

theorem comp_corr (K : AddFun D E) (F : AddFun C D) [CompCut K F] (r : Corr X Y) :
    (K.comp F).corr r = K.corr (F.corr r) := by
  rw [← root_corr, root_comp, root_comp, Link.comp_corr]
  rfl

@[simp] theorem id_corr (r : Corr X Y) : (id C).corr r = r := Link.id_corr _

theorem corr_mono : Monotone (F.corr (X := X) (Y := Y)) :=
  fun _ _ => (F.root_rel_corr _).le (F.root_rel_corr _)

@[simp] theorem corr_le_corr [F.Faithful] : F.corr r ≤ F.corr s ↔ r ≤ s :=
  (F.root_rel_corr _).le_iff (F.root_rel_corr _)

theorem injective_corr [F.Faithful] : Function.Injective (F.corr (X := X) (Y := Y)) :=
  fun _ _ => ((F.root_rel_corr _).eq_iff (F.root_rel_corr _)).mp

@[simp] theorem corr_top (X Y : C.Obj) : F.corr (X := X) (Y := Y) ⊤ = ⊤ :=
  (F.root X).rel_corr_top (F.root Y)

@[simp] theorem corr_bot (X Y : C.Obj) : F.corr (X := X) (Y := Y) ⊥ = ⊥ :=
  (F.root X).rel_corr_bot (F.root Y)

@[simp] theorem corr_zero (X Y : C.Obj) : F.corr (X := X) (Y := Y) 0 = 0 :=
  (F.root X).rel_corr_zero (F.root Y)

@[simp] theorem corr_hom (f : X ⟶ₒ Y) : F.corr f.corr = (F.map f).corr := by
  simpa only [root_corr, root_map] using (F.root X).corr_hom (F.root Y) f

@[simp] theorem corr_diag (X : C.Obj) : F.corr (.diag X) = .diag _ :=
  (F.root X).rel_diag

@[simp] theorem corr_band (U : X.Cut) : F.corr (.band U) = .band (F.cut U) := by
  simpa only [root_corr, root_cut] using (F.root X).corr_band U

@[simp] theorem corr_rev (r : Corr Y X) : F.corr r.rev = (F.corr r).rev :=
  (F.root_rel_corr _).rev

@[simp] theorem corr_neg (r : Corr X Y) : F.corr (-r) = -F.corr r :=
  (F.root_rel_corr _).neg

theorem ker_corr [F.LExact] (r : Corr X Y) : (F.corr r).ker = F.cut r.ker := by
  simpa only [root_corr, root_cut] using (F.root X).ker_corr (F.root Y) r

theorem indet_corr [F.LExact] (r : Corr X Y) : (F.corr r).indet = F.cut r.indet := by
  simpa only [root_corr, root_cut] using (F.root X).indet_corr (F.root Y) r

theorem dom_corr [F.RExact] (r : Corr X Y) : (F.corr r).dom = F.cut r.dom := by
  simpa only [root_corr, root_cut] using (F.root X).dom_corr (F.root Y) r

theorem range_corr [F.RExact] (r : Corr X Y) : (F.corr r).range = F.cut r.range := by
  simpa only [root_corr, root_cut] using (F.root X).range_corr (F.root Y) r

@[simp] theorem corr_inf [F.LExact] (r s : Corr X Y) : F.corr (r ⊓ s) = F.corr r ⊓ F.corr s :=
  (F.root_rel_corr r).inf (F.root_rel_corr s)

@[simp] theorem corr_sup [F.RExact] (r s : Corr X Y) : F.corr (r ⊔ s) = F.corr r ⊔ F.corr s :=
  (F.root_rel_corr r).sup (F.root_rel_corr s)

@[simp] theorem corr_add [F.LExact] [F.RExact] (r s : Corr X Y) :
    F.corr (r + s) = F.corr r + F.corr s :=
  (F.root_rel_corr r).add (F.root_rel_corr s)

@[simp] theorem corr_sub [F.LExact] [F.RExact] (r s : Corr X Y) :
    F.corr (r - s) = F.corr r - F.corr s :=
  (F.root_rel_corr r).sub (F.root_rel_corr s)

theorem corr_trans [F.LExact] [F.RExact] (r : Corr X Y) (s : Corr Y Z) :
    F.corr (r ;;ₒ s) = F.corr r ;;ₒ F.corr s :=
  (F.root_rel_corr r).trans (F.root_rel_corr s)

theorem map_corr [F.LExact] [F.RExact] (r : Corr X Y) (U : X.Cut) :
    (F.corr r).map (F.cut U) = F.cut (r.map U) := by
  simpa only [root_corr, root_cut] using (F.root X).map_corr (F.root Y) r U

theorem comap_corr [F.LExact] [F.RExact] (r : Corr X Y) (V : Y.Cut) :
    (F.corr r).comap (F.cut V) = F.cut (r.comap V) := by
  simpa only [root_corr, root_cut] using (F.root X).comap_corr (F.root Y) r V

theorem corr_cover [F.LExact] [F.RExact] (h : r.Cover) : (F.corr r).Cover :=
  (F.root_rel_corr r).cover h


namespace Square.Compat

variable {A B : Stage}
variable {L : AddFun A C} {R : AddFun B D} {T : AddFun A B} {S : AddFun C D}
variable {σ : Square L R T S}
variable {a a' : A.Obj} {b b' : B.Obj} {c c' : C.Obj} {d d' : D.Obj}
variable {l : L.Link a c} {r : R.Link b d} {t : T.Link a b} {s : S.Link c d}
variable {l' : L.Link a' c'} {r' : R.Link b' d'} {t' : T.Link a' b'} {s' : S.Link c' d'}
variable [CompCut R T] [CompCut S L]

theorem corr (h : σ.Compat l r t s) (k : σ.Compat l' r' t' s') (u : Corr a a') :
    r.corr r' (t.corr t' u) = s.corr s' (l.corr l' u) :=
  (h.prod k).cut u.cut

theorem relCorr {u : Corr a a'} {v : Corr b b'} {w : Corr c c'} {p : Corr d d'}
    (h : σ.Compat l r t s) (k : σ.Compat l' r' t' s')
    (hl : l.relCorr l' u w) (ht : t.relCorr t' u v) :
    r.relCorr r' v p ↔ s.relCorr s' w p :=
  (h.prod k).relCut hl.cut ht.cut

end Square.Compat

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
