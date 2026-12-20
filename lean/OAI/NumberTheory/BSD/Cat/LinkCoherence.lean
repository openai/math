module
public import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Coherence for links through composition and natural isomorphism
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj

variable {C D E : Stage}
variable {F G : AddFun C D} {K : AddFun D E}
variable {X Y : C.Obj} {x y : D.Obj} {a b : E.Obj}

/-- Condition to compose on cuts. Holds if F left-exact or K right-exact. -/
class CompCut (K : AddFun D E) (F : AddFun C D) : Prop where
  eq {X : C.Obj} {x : D.Obj} {a : E.Obj} (k : K.Link x a) (l : F.Link X x) (U : X.Cut) :
    (k.comp l).cut U = k.cut (l.cut U)

instance (priority := low) compCut_of_lexact [F.LExact] : CompCut K F where
  eq k l U := by
    have t := l.rel_incl (l.rel_cut U)
    let v := K.root (l.cut U).sub
    rw [(k.comp l).cut_eq_map_incl (v.comp (l.sub (l.rel_cut U))), k.cut_eq_map_incl v,
      Link.comp_map, t.eq]

instance (priority := low) compCut_of_rexact [K.RExact] : CompCut K F where
  eq k l U := by
    let u := F.root U.sub
    let v := K.root (F.obj U.sub)
    rw [(k.comp l).cut_eq_map_incl (v.comp u), l.cut_eq_map_incl u, Link.comp_map,
      k.cut_range v]

namespace Link

theorem comp_cut_le (k : K.Link x a) (l : F.Link X x) (U : X.Cut) :
    (k.comp l).cut U ≤ k.cut (l.cut U) := by
  let u := F.root U.sub
  let v := K.root (F.obj U.sub)
  rw [(k.comp l).cut_eq_map_incl (v.comp u), l.cut_eq_map_incl u, comp_map]
  exact (v.rel_map k _).range_le (k.rel_cut _) le_rfl

theorem comp_cut [CompCut K F] (k : K.Link x a) (l : F.Link X x) (U : X.Cut) :
    (k.comp l).cut U = k.cut (l.cut U) := CompCut.eq ..

theorem relCut.trans [CompCut K F] {l : F.Link X x} {k : K.Link x a}
    {U : X.Cut} {u : x.Cut} {v : a.Cut} (h : l.relCut U u) (h' : k.relCut u v) :
    (k.comp l).relCut U v := by
  unfold relCut
  rw [comp_cut,h.eq,h'.eq]

end Link

theorem root_comp (K : AddFun D E) (F : AddFun C D) (X : C.Obj) :
    (K.comp F).root X = (K.root _).comp (F.root X) := by
  apply Link.ext
  rw [Link.comp_iso,root_iso,root_iso,root_iso,mapIso_refl]
  rfl

theorem comp_cut (K : AddFun D E) (F : AddFun C D) [CompCut K F] (U : X.Cut) :
    (K.comp F).cut U = K.cut (F.cut U) := by
  rw [← root_cut,root_comp,Link.comp_cut,root_cut,root_cut]

namespace Link

section

variable {l : F.Link X x} {m : F.Link Y y} {k : K.Link x a} {k' : K.Link y b}

/-- Characterize product link by the projections. -/
theorem eq_prod {p : F.Link (X ×ₒ Y) (x ×ₒ y)}
    (hf : p.relHom l (fst X Y) (fst x y)) (hs : p.relHom m (snd X Y) (snd x y)) :
    p = l.prod m := eq_of_rel_id (rel_into_prod hf hs)

theorem prod_comp (k : K.Link x a) (k' : K.Link y b) (l : F.Link X x) (m : F.Link Y y) :
    (k.prod k').comp (l.prod m) = (k.comp l).prod (k'.comp m) :=
  eq_prod ((l.rel_fst m).trans (k.rel_fst k')) ((l.rel_snd m).trans (k.rel_snd k'))

theorem prod_pull (l : F.Link X x) (m : F.Link Y y) (e : G.NatIso F) :
    (l.prod m).pull e = (l.pull e).prod (m.pull e) := by
  apply eq_prod
  · simpa using l.rel_fst m
  · simpa using l.rel_snd m

theorem prod_id (X Y : C.Obj) : (id X).prod (id Y) = id _ := by
  symm; apply eq_prod <;> exact id_map _

end

section
variable {ι : Type} [Finite ι] {X : ι → C.Obj} {x : ι → D.Obj} {a : ι → E.Obj}

theorem eq_pi {p : F.Link (C.pi X) (D.pi x)} {l : ∀ i, F.Link (X i) (x i)}
    (he : ∀ i, p.relHom (l i) (eval X i) (eval x i)) :
    p = pi l := eq_of_rel_id (rel_into_pi he)

theorem pi_comp (k : ∀ i, K.Link (x i) (a i)) (l : ∀ i, F.Link (X i) (x i)) :
    (pi k).comp (pi l) = pi (fun i => (k i).comp (l i)) :=
  eq_pi (fun i => (rel_eval l i).trans (rel_eval k i))

theorem pi_pull (l : ∀ i, F.Link (X i) (x i)) (e : G.NatIso F) :
    (pi l).pull e = pi (fun i => (l i).pull e) := by
  apply eq_pi; intro i
  simpa using rel_eval l i

theorem pi_id (X : ι → C.Obj) :
    pi (fun i => id (X i)) = id _ := by
  symm; apply eq_pi; intro; exact id_map _

end

variable {U : X.Cut} {u : x.Cut} {v : a.Cut}

theorem relCut.pull {l : F.Link X x} (h : l.relCut U u) (e : G.NatIso F) :
    (l.pull e).relCut U u := by simpa

theorem relHom.pull {l : F.Link X x} {m : F.Link Y y}
    {f : X ⟶ₒ Y} {f' : x ⟶ₒ y} (h : l.relHom m f f') (e : G.NatIso F) :
    (l.pull e).relHom (m.pull e) f f' := by simpa

theorem relIso.pull {l : F.Link X x} {m : F.Link Y y}
    {f : X ≅ₒ Y} {f' : x ≅ₒ y} (h : l.relIso m f f') (e : G.NatIso F) :
    (l.pull e).relIso (m.pull e) f f' := h.hom.pull e

theorem id_rel_cut (U : X.Cut) : (id X).relCut U U := id_cut U

theorem id_rel_map (f : X ⟶ₒ Y) : (id X).relHom (id Y) f f := id_map f

theorem eq_sub [F.LExact] {p : F.Link U.sub u.sub} {l : F.Link X x}
    (h : p.relHom l U.incl u.incl) (hu : l.relCut U u) :
    p = l.sub hu := eq_of_rel_id ((l.rel_incl hu).cancel_left u.incl_injective h)

theorem eq_quot [F.RExact] {p : F.Link U.quot u.quot} {l : F.Link X x}
    (h : l.relHom p U.proj u.proj) (hu : l.relCut U u) :
    p = l.quot hu := eq_of_rel_id (h.cancel_right u.proj_surjective (l.rel_proj hu))

theorem sub_comp [F.LExact] [K.LExact] (k : K.Link x a) (l : F.Link X x)
    (hk : k.relCut u v) (hl : l.relCut U u) :
    (k.sub hk).comp (l.sub hl) = (k.comp l).sub (hl.trans hk) :=
  eq_sub ((l.rel_incl hl).trans (k.rel_incl hk)) _

theorem sub_pull [F.LExact] [G.LExact] (l : F.Link X x) (h : l.relCut U u)
    (e : G.NatIso F) :
    (l.sub h).pull e = (l.pull e).sub (h.pull e) :=
  eq_sub ((l.rel_incl h).pull e) _

theorem sub_id (U : X.Cut) : (id X).sub (id_rel_cut U) = id _ :=
  (eq_sub (id_rel_map U.incl) _).symm

theorem quot_comp [F.RExact] [K.RExact] (k : K.Link x a) (l : F.Link X x)
    (hk : k.relCut u v) (hl : l.relCut U u) :
    (k.quot hk).comp (l.quot hl) = (k.comp l).quot (hl.trans hk) :=
  eq_quot ((l.rel_proj hl).trans (k.rel_proj hk)) _

theorem quot_pull [F.RExact] [G.RExact] (l : F.Link X x) (h : l.relCut U u)
    (e : G.NatIso F) :
    (l.quot h).pull e = (l.pull e).quot (h.pull e) :=
  eq_quot ((l.rel_proj h).pull e) _

theorem quot_id (U : X.Cut) : (id X).quot (id_rel_cut U) = id _ :=
  (eq_quot (id_rel_map U.proj) _).symm

end Link

namespace Square.Compat

variable {A B : Stage}
variable {L : AddFun A C} {R : AddFun B D} {T : AddFun A B} {S : AddFun C D}
variable {σ : Square L R T S}

theorem pi {ι : Type} [Finite ι]
    {a : ι → A.Obj} {b : ι → B.Obj} {c : ι → C.Obj} {d : ι → D.Obj}
    {l : ∀ i, L.Link (a i) (c i)} {r : ∀ i, R.Link (b i) (d i)}
    {t : ∀ i, T.Link (a i) (b i)} {s : ∀ i, S.Link (c i) (d i)}
    (h : ∀ i, σ.Compat (l i) (r i) (t i) (s i)) :
    σ.Compat (.pi l) (.pi r) (.pi t) (.pi s) := by
  unfold Compat
  rw [Link.pi_comp,Link.pi_comp,Link.pi_pull]
  exact congrArg Link.pi (funext (fun i => (h i).eq))

variable {a a' : A.Obj} {b b' : B.Obj} {c c' : C.Obj} {d d' : D.Obj}
variable {l : L.Link a c} {r : R.Link b d} {t : T.Link a b} {s : S.Link c d}
variable {l' : L.Link a' c'} {r' : R.Link b' d'} {t' : T.Link a' b'} {s' : S.Link c' d'}

theorem prod (h : σ.Compat l r t s) (h' : σ.Compat l' r' t' s') :
    σ.Compat (l.prod l') (r.prod r') (t.prod t') (s.prod s') := by
  unfold Compat
  rw [Link.prod_comp,Link.prod_comp,Link.prod_pull,h.eq,h'.eq]

variable {u : a.Cut} {v : b.Cut} {w : c.Cut} {p : d.Cut}

theorem cut_le [CompCut R T] (h : σ.Compat l r t s) (u : a.Cut) :
    r.cut (t.cut u) ≤ s.cut (l.cut u) := by
  rw [← Link.comp_cut,h.eq,Link.pull_cut]
  exact Link.comp_cut_le ..

theorem cut [CompCut R T] [CompCut S L] (h : σ.Compat l r t s) (u : a.Cut) :
    r.cut (t.cut u) = s.cut (l.cut u) :=
  (h.cut_le u).antisymm (h.symm.cut_le u)

theorem relCut [CompCut R T] [CompCut S L] (h : σ.Compat l r t s)
    (hl : l.relCut u w) (ht : t.relCut u v) :
    r.relCut v p ↔ s.relCut w p := by
  unfold Link.relCut
  rw [← hl.eq, ← ht.eq, h.cut]

variable {fa : a ⟶ₒ a'} {fb : b ⟶ₒ b'} {fc : c ⟶ₒ c'} {fd : d ⟶ₒ d'}

theorem of_mono (h : σ.Compat l' r' t' s')
    (hl : l.relHom l' fa fc) (hr : r.relHom r' fb fd)
    (ht : t.relHom t' fa fb) (hs : s.relHom s' fc fd)
    (inj : Function.Injective fd) : σ.Compat l r t s := by
  apply Link.eq_of_rel_id
  apply ((hl.trans hs).pull σ.toNatIso).cancel_left inj
  rw [← h.eq]
  exact ht.trans hr

theorem of_epi (h : σ.Compat l r t s)
    (hl : l.relHom l' fa fc) (hr : r.relHom r' fb fd)
    (ht : t.relHom t' fa fb) (hs : s.relHom s' fc fd)
    (surj : Function.Surjective fd) : σ.Compat l' r' t' s' := by
  apply Link.eq_of_rel_id
  apply (ht.trans hr).cancel_right surj
  rw [h.eq]
  exact (hl.trans hs).pull σ.toNatIso

theorem sub [L.LExact] [R.LExact] [T.LExact] [S.LExact] (h : σ.Compat l r t s)
    (hl : l.relCut u w) (hr : r.relCut v p)
    (ht : t.relCut u v) (hs : s.relCut w p) :
    σ.Compat (l.sub hl) (r.sub hr) (t.sub ht) (s.sub hs) :=
  h.of_mono (l.rel_incl hl) (r.rel_incl hr) (t.rel_incl ht) (s.rel_incl hs)
    p.incl_injective

theorem quot [L.RExact] [R.RExact] [T.RExact] [S.RExact] (h : σ.Compat l r t s)
    (hl : l.relCut u w) (hr : r.relCut v p)
    (ht : t.relCut u v) (hs : s.relCut w p) :
    σ.Compat (l.quot hl) (r.quot hr) (t.quot ht) (s.quot hs) :=
  h.of_epi (l.rel_proj hl) (r.rel_proj hr) (t.rel_proj ht) (s.rel_proj hs)
    p.proj_surjective

end Square.Compat


/-! ## Map on endomorphism rings -/

def mapEnd (F : AddFun C D) (X : C.Obj) :
    (X ⟶ₒ X) →+* (F.obj X ⟶ₒ F.obj X) where
  toFun := F.map
  map_zero' := F.map_zero
  map_add' := F.map_add
  map_one' := F.map_id X
  map_mul' := F.map_comp

@[simp] theorem mapEnd_apply (F : AddFun C D) (f : X ⟶ₒ X) :
    F.mapEnd X f = F.map f := rfl

def Link.mapEnd (l : F.Link X x) : (X ⟶ₒ X) →+* (x ⟶ₒ x) where
  toFun := l.map l
  map_zero' := l.map_zero l
  map_add' := l.map_add l
  map_one' := l.map_one
  map_mul' := l.map_mul

@[simp] theorem Link.mapEnd_apply (l : F.Link X x) (f : X ⟶ₒ X) :
    l.mapEnd f = l.map l f := rfl

@[simp] theorem root_mapEnd (F : AddFun C D) (X : C.Obj) :
    (F.root X).mapEnd = F.mapEnd X :=
  RingHom.ext (fun _ => F.root_map _)

@[simp] theorem Link.comp_mapEnd (k : K.Link x a) (l : F.Link X x) :
    (k.comp l).mapEnd = k.mapEnd.comp l.mapEnd :=
  RingHom.ext (fun _ => Link.comp_map k k l l _)

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
