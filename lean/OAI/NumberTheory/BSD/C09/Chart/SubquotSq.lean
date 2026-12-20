module

public import OAI.NumberTheory.BSD.C09.Chart.SubquotPi
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Interval
import OAI.NumberTheory.BSD.Cat.CutProd

/-!
# Commutative squares of subquotients

In particular `q.induced p f hb ht` descends `f` when compatible on
denominator and numerator. With a uniqueness lemma this lets us
reason without choosing identifications with concrete intervals.
For the interval recognition itself see `Subquot.intervalIso`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
open Function HeckeWeil.AR

variable {C : Stage} {A B G X Y Z : C.Obj}
variable (q : A.Subquot X) (p : B.Subquot Y)

/-! ### More about parts and pulls -/

theorem part_le (U V) :
    q.part U ≤ V ↔ q.pull ⊤ ⊓ U ≤ q.pull V := by
  rw [← q.pull_le_pull, pull_part, sup_le_iff, and_iff_right (q.pull_mono bot_le)]

theorem len_part (U) :
    len (q.part U) = gap (q.pull ⊤ ⊓ U) (q.pull ⊥) := by
  rw [← q.len_pull, ← gap_of_ge (q.pull_mono bot_le), pull_part, gap_sup']

theorem len_part_sub (U) :
    len (q.part U) = len (q.pull ⊤ ⊓ U) - len (q.pull ⊥ ⊓ U) := by
  rw [len_part, gap_eq, inf_right_comm, inf_eq_right.mpr (q.pull_mono bot_le)]

@[simp] theorem part_top : q.part ⊤ = ⊤ :=
  top_unique ((q.part_pull ⊤).ge.trans (q.part_mono le_top))

@[simp] theorem part_bot : q.part ⊥ = ⊥ :=
  bot_unique ((q.part_mono bot_le).trans (q.part_pull ⊥).le)

@[fun_prop] theorem continuous_part [C.Full] : Continuous q.part :=
  q.proj.continuous_map.comp q.incl.continuous_comap

theorem trans_part (r : X.Subquot Z) (U) :
    (q.trans r).part U = r.part (q.part U) := by
  ext
  simp only [mem_part_iff, trans_r]
  constructor
  · rintro ⟨a,⟨x,hx,hz⟩,ha⟩; exact ⟨x,hz,a,hx,ha⟩
  · rintro ⟨x,hz,a,hx,ha⟩; exact ⟨a,⟨x,hx,hz⟩,ha⟩

theorem prod_pull_bot :
    (q.prod p).pull ⊥ = (q.pull ⊥).prod (p.pull ⊥) := by
  rw [← prod_pull_prod, Cut.prod_bot_bot]

theorem prod_pull_top :
    (q.prod p).pull ⊤ = (q.pull ⊤).prod (p.pull ⊤) := by
  rw [← prod_pull_prod, Cut.prod_top_top]

/-! ### Squares -/

theorem sq_id : q.Sq q A.id X.id := fun _ _ h => h
theorem sq_zero : q.Sq p 0 0 := fun _ _ _ => p.r.zeros

theorem sq_refl (f : A ⟶ₒ B) : (refl A).Sq (refl B) f f :=
  fun _ _ h => congrArg f h

theorem sq_fst : (q.prod p).Sq q (A.fst B) (X.fst Y) :=
  fun _ _ h => ((prod_r ..).mp h).1

theorem sq_snd : (q.prod p).Sq p (A.snd B) (X.snd Y) :=
  fun _ _ h => ((prod_r ..).mp h).2

theorem sqIso_refl : q.SqIso q (.refl A) (.refl X) := fun _ _ => .rfl

theorem refl_sqIso (e : A ≅ₒ B) : (refl A).SqIso (refl B) e e :=
  fun _ _ => e.injective.eq_iff.symm

variable {q p} {r : G.Subquot Z} {f f' : A ⟶ₒ B} {g g' : X ⟶ₒ Y}

theorem Sq.unique (h : q.Sq p f g) (k : q.Sq p f g') : g = g' := by
  apply Hom.ext
  intro x
  obtain ⟨a,ha⟩ := q.cover.hit x
  exact p.cover.unique (h ha) (k ha)

theorem Sq.comp {d : B ⟶ₒ G} {u : Y ⟶ₒ Z}
    (k : p.Sq r d u) (h : q.Sq p f g) :
    q.Sq r (d.comp f) (u.comp g) :=
  fun _ _ hx => k (h hx)

theorem Sq.prod {d : A ⟶ₒ G} {u : X ⟶ₒ Z}
    (h : q.Sq p f g) (k : q.Sq r d u) :
    q.Sq (p.prod r) (f.prod d) (g.prod u) :=
  fun _ _ hx => (prod_r ..).mpr ⟨h hx,k hx⟩

variable {A' B' X' Y' : C.Obj}

theorem Sq.prodMap {q' : A'.Subquot X'} {p' : B'.Subquot Y'} {d : A' ⟶ₒ B'} {u : X' ⟶ₒ Y'}
    (h : q.Sq p f g) (k : q'.Sq p' d u) :
    (q.prod q').Sq (p.prod p') (f.prodMap d) (g.prodMap u) :=
  (h.comp (sq_fst ..)).prod (k.comp (sq_snd ..))

theorem Sq.vcomp {q' : X.Subquot X'} {p' : Y.Subquot Y'} {u : X' ⟶ₒ Y'}
    (h : q.Sq p f g) (k : q'.Sq p' g u) :
    (q.trans q').Sq (p.trans p') f u :=
  fun _ _ ⟨_,hx,hx'⟩ => ⟨_,h hx,k hx'⟩

theorem Sq.add (h : q.Sq p f g) (k : q.Sq p f' g') : q.Sq p (f + f') (g + g') :=
  fun _ _ hx => Corr.add (h hx) (k hx)

theorem Sq.sub (h : q.Sq p f g) (k : q.Sq p f' g') : q.Sq p (f - f') (g - g') :=
  fun _ _ hx => Corr.sub (h hx) (k hx)

theorem Sq.neg (h : q.Sq p f g) : q.Sq p (-f) (-g) := by
  simpa only [zero_sub] using (q.sq_zero p).sub h

theorem Sq.sum {ι : Type*} {F : ι → (A ⟶ₒ B)} {G : ι → (X ⟶ₒ Y)}
    {s : Finset ι} (h : ∀ i ∈ s, q.Sq p (F i) (G i)) :
    q.Sq p (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using q.sq_zero p
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {e : A ≅ₒ B} {d : X ≅ₒ Y}

theorem SqIso.of_hom (h : q.Sq p e.hom d.hom) (k : p.Sq q e.symm.hom d.symm.hom) :
    q.SqIso p e d := fun _ _ =>
  ⟨fun hx => h hx, fun hy => by simpa only [Iso.hom_apply, Iso.symm_apply_apply] using k hy⟩

theorem SqIso.unique {d' : X ≅ₒ Y} (h : q.SqIso p e d) (k : q.SqIso p e d') :
    d = d' :=
  Iso.ext fun x => show d.hom x = d'.hom x from h.hom.unique k.hom ▸ rfl

theorem SqIso.trans {i : B ≅ₒ G} {j : Y ≅ₒ Z}
    (h : q.SqIso p e d) (k : p.SqIso r i j) :
    q.SqIso r (e.trans i) (d.trans j) :=
  fun _ _ => (h _ _).trans (k _ _)

theorem SqIso.vcomp {q' : X.Subquot X'} {p' : Y.Subquot Y'} {j : X' ≅ₒ Y'}
    (h : q.SqIso p e d) (k : q'.SqIso p' d j) :
    (q.trans q').SqIso (p.trans p') e j :=
  .of_hom (h.hom.vcomp k.hom) (h.symm.hom.vcomp k.symm.hom)

theorem SqIso.prod {q' : A'.Subquot X'} {p' : B'.Subquot Y'} {e' : A' ≅ₒ B'} {d' : X' ≅ₒ Y'}
    (h : q.SqIso p e d) (k : q'.SqIso p' e' d') :
    (q.prod q').SqIso (p.prod p') (e.prod e') (d.prod d') := by
  intro a x
  rw [prod_r, prod_r]
  exact and_congr (h ..) (k ..)

/-! ### Images and preimages -/

theorem SqIso.cut_bot (h : q.SqIso p e d) : e.cut (q.pull ⊥) = p.pull ⊥ := by
  rw [h.cut_pull, map_bot]

theorem SqIso.cut_top (h : q.SqIso p e d) : e.cut (q.pull ⊤) = p.pull ⊤ := by
  rw [h.cut_pull, map_top]

theorem SqIso.cut_part (h : q.SqIso p e d) (U) :
    d.cut (q.part U) = p.part (e.cut U) := by
  apply p.pull_injective
  rw [← h.cut_pull, pull_part, pull_part, map_sup, map_inf, h.cut_bot, h.cut_top]

namespace Sq
variable (h : q.Sq p f g)
include h

theorem pull_comap (V) :
    q.pull (g.comap V) = q.pull ⊤ ⊓ f.comap (p.pull V) := by
  ext a
  rw [mem_pull, Cut.mem_inf, mem_pull_top, Hom.mem_comap]
  exact ⟨fun ⟨_,hx,hx'⟩ => ⟨⟨_,hx⟩,(p.mem_pull_of (h hx)).mpr hx'⟩,
    fun ⟨⟨_,hx⟩,hy⟩ => ⟨_,hx,(p.mem_pull_of (h hx)).mp hy⟩⟩

theorem map_le_iff (U V) :
    g.map U ≤ V ↔ f.map (q.pull U) ≤ p.pull V := by
  rw [g.gc, ← q.pull_le_pull, h.pull_comap, le_inf_iff,
    and_iff_right (q.pull_mono le_top), ← f.gc]

theorem map_bot : f.map (q.pull ⊥) ≤ p.pull ⊥ :=
  (h.map_le_iff ..).mp g.map_bot.le

theorem map_top : f.map (q.pull ⊤) ≤ p.pull ⊤ :=
  (h.map_le_iff ..).mp le_top

theorem map_eq (U) :
    g.map U = p.part (f.map (q.pull U)) := by
  apply eq_of_forall_ge_iff
  intro V
  rw [h.map_le_iff, part_le,
    inf_eq_right.mpr ((f.map_mono (q.pull_mono le_top)).trans h.map_top)]

theorem pull_map (U) :
    p.pull (g.map U) = p.pull ⊥ ⊔ f.map (q.pull U) := by
  rw [h.map_eq, pull_part,
    inf_eq_right.mpr ((f.map_mono (q.pull_mono le_top)).trans h.map_top)]

theorem pull_range : p.pull g.range = p.pull ⊥ ⊔ f.map (q.pull ⊤) := h.pull_map ⊤
theorem pull_ker : q.pull g.ker = q.pull ⊤ ⊓ f.comap (p.pull ⊥) := h.pull_comap ⊥

theorem map_part_le (U) :
    g.map (q.part U) ≤ p.part (f.map U) := by
  refine Hom.map_le.mpr fun x hx => ?_
  obtain ⟨a,hx,ha⟩ := q.mem_part_iff.mp hx
  exact p.mem_part_iff.mpr ⟨_,h hx,f.map_mem ha⟩

theorem graph_eq :
    g.graph = (q.prod p).part f.graph := by
  ext xy
  rw [mem_part_iff, Hom.mem_graph]
  obtain ⟨x,y⟩ := xy
  change g x = y ↔ _
  simp only [prod_r, Hom.mem_graph]
  constructor
  · rintro rfl
    obtain ⟨a,ha⟩ := q.cover.hit x
    exact ⟨(a, f a),⟨ha,h ha⟩,rfl⟩
  · rintro ⟨ab,⟨hx,hy⟩,he⟩
    exact p.cover.unique (h hx) (he.symm ▸ hy)

end Sq

/-! ### Induced maps -/

open scoped Corr in
theorem exists_induced (q : A.Subquot X) (p : B.Subquot Y) (f : A ⟶ₒ B)
    (hb : f.map (q.pull ⊥) ≤ p.pull ⊥)
    (ht : f.map (q.pull ⊤) ≤ p.pull ⊤) :
    ∃ g, q.Sq p f g := by
  let r := q.r.rev ;;ₒ f.corr ;;ₒ p.r
  have total {a x} (ha : q.r a x) : ∃ y, p.r (f a) y :=
    p.mem_pull_top.mp (Hom.map_le.mp ht (q.mem_pull_top.mpr ⟨x,ha⟩))
  have intro {a x y} (ha : q.r a x) (hy : p.r (f a) y) : r x y :=
    ⟨a,ha,f a,rfl,hy⟩
  obtain ⟨g,hg⟩ : ∃ g : X ⟶ₒ Y, g.corr = r := by
    rw [Corr.exists_corr_iff, Corr.le_def, Corr.le_def]
    constructor
    · intro x x' he
      obtain rfl := Corr.diag_apply.mp he
      obtain ⟨a,ha⟩ := q.cover.hit x
      obtain ⟨y,hy⟩ := total ha
      exact ⟨y,intro ha hy,intro ha hy⟩
    · simp only [r, Corr.trans_apply, Corr.rev_apply, Hom.corr_apply]
      rintro y y' ⟨x,⟨a,ha,_,rfl,hy⟩,a',ha',_,rfl,hy'⟩
      have hd : a - a' ∈ q.pull ⊥ :=
        q.mem_pull_bot.mpr (sub_self x ▸ Corr.sub (r := q.r) ha ha')
      have hd' := p.mem_pull_bot.mp (Hom.map_le.mp hb hd)
      rw [map_sub] at hd'
      exact sub_eq_zero.mp (p.cover.unique (Corr.sub hy hy') hd')
  refine ⟨g,fun a x ha => ?_⟩
  obtain ⟨y,hy⟩ := total ha
  rwa [show g x = y from Hom.corr_apply.mp (hg.symm ▸ intro ha hy)]

def induced (q : A.Subquot X) (p : B.Subquot Y) (f : A ⟶ₒ B)
    (hb : f.map (q.pull ⊥) ≤ p.pull ⊥)
    (ht : f.map (q.pull ⊤) ≤ p.pull ⊤) : X ⟶ₒ Y :=
  (q.exists_induced p f hb ht).choose

theorem sq_induced (q : A.Subquot X) (p : B.Subquot Y) (f : A ⟶ₒ B)
    (hb : f.map (q.pull ⊥) ≤ p.pull ⊥)
    (ht : f.map (q.pull ⊤) ≤ p.pull ⊤) :
    q.Sq p f (q.induced p f hb ht) :=
  (q.exists_induced p f hb ht).choose_spec

theorem Sq.bijective (h : q.Sq p e.hom g)
    (hb : e.cut (q.pull ⊥) = p.pull ⊥) (ht : e.cut (q.pull ⊤) = p.pull ⊤) :
    Bijective g := by
  constructor
  · refine Hom.ker_eq_bot.mp (q.pull_injective ?_)
    rw [h.pull_ker, ← hb, e.comap_eq_cut, e.symm_cut_cut,
      inf_eq_right.mpr (q.pull_mono bot_le)]
  · refine Hom.range_eq_top.mp (p.pull_injective ?_)
    rw [h.pull_range, ← e.cut_eq_map, ht, sup_eq_right.mpr (p.pull_mono bot_le)]

theorem SqIso.of_top (h : q.Sq p e.hom d.hom)
    (ht : e.cut (q.pull ⊤) = p.pull ⊤) :
    q.SqIso p e d := by
  refine fun a x => ⟨fun ha => h ha, fun hb => ?_⟩
  have ha : a ∈ q.pull ⊤ := by
    rw [← e.apply_mem_cut, ht]
    exact p.mem_pull_top.mpr ⟨_,hb⟩
  obtain ⟨x',hx⟩ := q.mem_pull_top.mp ha
  have he : x' = x := d.injective (p.cover.unique (h hx) hb)
  exact he ▸ hx

section
variable (q p e) (hb : e.cut (q.pull ⊥) = p.pull ⊥) (ht : e.cut (q.pull ⊤) = p.pull ⊤)

def inducedIso : X ≅ₒ Y :=
  ⟨_,(q.sq_induced p e.hom hb.le ht.le).bijective hb ht⟩

theorem sqIso_inducedIso : q.SqIso p e (q.inducedIso p e hb ht) :=
  .of_top (q.sq_induced p e.hom hb.le ht.le) ht

end

section Interval
variable (D N : A.Cut) (E M : B.Cut)

/-- The subquotient associated to a concrete `Cut.interval`. No need `D ≤ N`;
the effective denominator is `N ⊓ D`. -/
def interval : A.Subquot (D.interval N) where
  r := Corr.interval D N
  cover := Corr.cover_interval D N

theorem r_interval (a x) :
    (interval D N).r a x ↔ ∃ z, N.incl z = a ∧ D.cls N z = x := Iff.rfl

theorem r_interval_cls (z) : (interval D N).r (N.incl z) (D.cls N z) :=
  (r_interval ..).mpr ⟨z,rfl,rfl⟩

theorem pull_interval (U) :
    (interval D N).pull U = D.pre N U := by
  ext a
  rw [mem_pull, Cut.mem_pre]
  constructor
  · simp only [r_interval]
    rintro ⟨_,⟨z,rfl,rfl⟩,hu⟩
    exact ⟨z.2,hu⟩
  · rintro ⟨ha, hu⟩
    exact ⟨_,r_interval_cls D N ⟨a,ha⟩,hu⟩

theorem part_interval (V) :
    (interval D N).part V = D.part N V := by
  ext x
  rw [mem_part_iff, Cut.part, Hom.mem_map]
  constructor
  · simp only [r_interval]
    rintro ⟨_,⟨z,rfl,rfl⟩,hv⟩
    exact ⟨z,hv,rfl⟩
  · rintro ⟨z,hv,rfl⟩
    exact ⟨_,r_interval_cls D N z,hv⟩

theorem sq_intervalMap (f : A ⟶ₒ B) (D N : A.Cut) (E M : B.Cut)
    (hd : f.map D ≤ E) (hn : f.map N ≤ M) :
    (interval D N).Sq (interval E M) f (f.intervalMap D N E M hd hn) := by
  intro a x h
  obtain ⟨z,rfl,rfl⟩ := (r_interval ..).mp h
  exact r_interval_cls E M (f.subMap N M hn z)

end Interval

def intervalIso (q : A.Subquot X) :
    (q.pull ⊥).interval (q.pull ⊤) ≅ₒ X :=
  (interval (q.pull ⊥) (q.pull ⊤)).inducedIso q (Iso.refl A)
    (by rw [pull_interval, Cut.pre_bot, inf_eq_right.mpr (q.pull_mono bot_le)]
        exact Hom.id_map _)
    (by rw [pull_interval, Cut.pre_top]; exact Hom.id_map _)

theorem sqIso_intervalIso (q : A.Subquot X) :
    (interval (q.pull ⊥) (q.pull ⊤)).SqIso q (Iso.refl A) q.intervalIso :=
  by unfold intervalIso; exact sqIso_inducedIso _ _ _ _ _

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
