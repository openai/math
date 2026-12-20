module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Join
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Scaling
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.HomBox
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-! Symmetries of finite frames; constructing finite joins. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame

open Sheet

variable {T : Tower} {C : Sheet} {p q : Finset Pos} {A B F G : Frame T C}
  {u v : HMat ℕ} {x y : Pos} {i j : Set Pos}

variable {P : Pen T C}

structure Twist (p : Finset Pos) (P : Pen T C) (x y : Pos) (a : HMat ℕ → C.Arr) : Prop where
  on {u : HMat ℕ} : Ok p u → a u :ₒ P.obj u ⟶ P.obj (u.ren (swapAxes x y))
  natural {u v : HMat ℕ} {t} : Ok p u → Ok p v → t ∈ T.H (v-u) →
    P.map (u.ren (swapAxes x y)) (v.ren (swapAxes x y)) (T.ren (swapAxes x y) t) ⊚ a u =
      a v ⊚ P.map u v t
  iso {u : HMat ℕ} : Ok p u → (a u).Iso

section
variable [C.Linear KB]

structure OnBox (p : Finset Pos) (P : Pen T C) : Prop where
  supp : P.supp = marks p
  mem {u : HMat ℕ} : Ok p u → u ∈ P.dom
  ex : P.Ex
  linear : P.Linear

lemma OnBox.frame (h : OnBox p P) {a : Pos → Pos → HMat ℕ → C.Arr}
    (tw : ∀ {x y}, Sw p x y → Twist p P x y (a x y)) :
    ∃ F : Frame T C, F.Valid p ∧ F.obj = P.obj ∧ F.map = P.map ∧
      ∀ {x y u}, Sw p x y → Ok p u → F.sw x y u = a x y u := by
  let F := Frame.of P.obj P.map a
  have m : F.map = P.map := by
    funext u v t
    exact of_map (P.map_on ..)
  have sw {x y u} (s : Sw p x y) (hu : Ok p u) : F.sw x y u = a x y u :=
    of_sw ((tw s).on hu)
  have pe : F.pen p = P.over (box p) := by
    refine Pen.ext h.supp.symm rfl (fun _ => rfl) ?_
    intro u v t
    rw [pen_map,m]; rfl
  refine ⟨F, valid_fin ?_ ?_ ?_ ?_, rfl, m, sw⟩
  · rw [pe]
    exact h.ex.over (fun _ hu => h.mem hu) (by rw [h.supp]; exact box_domain _)
  · rw [pe]
    exact h.linear.over fun _ hu => h.mem hu
  · intro _ _ _ s hu
    rw [sw s hu]
    exact (tw s).iso hu
  · intro _ _ _ _ _ s hu hv ht
    rw [m, sw s hu, sw s hv]
    exact (tw s).natural hu hv ht

lemma Valid.twist (h : F.Valid p) (s : Sw p x y) : Twist p (F.pen p) x y (F.sw x y) where
  on _ := F.sw_on ..
  natural hu hv := h.sw_nat s (good_finset.mpr hu) (good_finset.mpr hv)
  iso hu := h.sw_iso s (good_finset.mpr hu)

lemma Valid.twist_away (_h : F.Valid p) (d : Disjoint q p) [T.BasicLaws] (s : Sw q x y) :
    Twist p (F.pen p) x y (fun u => (F.obj u).id) where
  on hu := by rw [ok_swap_away d s hu]; exact ⟨rfl,rfl⟩
  natural hu hv ht := by
    rw [ok_swap_away d s hu, ok_swap_away d s hv,
      T.ren_congr ht (hv.width.sub hu.width).on (swap_away d s), T.ren_id ht]
    simp
  iso _ := by simp

end

lemma ok_swap_local (s : Sw (↑p ∪ ↑q) x y) (d : Apart p q) (hu : Ok p u) :
    Ok p (u.ren (swapAxes x y)) := by
  rcases d.sw s with s|s
  · exact hu.swap s
  rwa [ok_swap_away (d.symm.disj subset_rfl subset_rfl) s hu]

lemma box_cofinal [Pen.Steps] (d : Disjoint p q) :
    Pen.Cofinal (marks (p ∪ q)) (Pen.boxDom (box p) (box q)) := by
  rw [marks_union]
  exact ((box_domain p).cofinal ⟨_, Ok.zero⟩).boxDom
    ((box_domain q).cofinal ⟨_, Ok.zero⟩) (disjoint_marks d)

section
variable [T.Laws] [Pen.Laws] [C.Linear KB] [C.Tensor]

private lemma extend_twist (d : Apart p q) (h : OnBox (p ∪ q) P)
    (j : P.Joint (A.pen p) (B.pen q))
    (s : Sw ↑(p ∪ q) x y) {a b}
    (ha : Twist p (A.pen p) x y a) (hb : Twist q (B.pen q) x y b) :
    ∃ t, Twist (p ∪ q) P x y t ∧
      ∀ {u v}, Ok p u → Ok q v → t (u+v) = a u * b v := by
  have dd := d.disj subset_rfl subset_rfl
  let R := P.ren (marks (p ∪ q)) (swapAxes x y)
  have r : R.Lex := h.ex.toLex.ren (fun _ _ => s.color _) (by
    rw [h.supp]
    exact axisMap_mapsTo s.shift.mapsTo)
  have ok {w} (hw : Ok (p ∪ q) w) : w ∈ P.dom ∩ R.dom :=
    ⟨h.mem hw, hw.width, h.mem (hw.swap s)⟩
  have box : P.IsoBox R (fun u v => a u * b v) (box p) (box q) := by
    have sl : Sw (↑p ∪ ↑q) x y := by simpa using s
    have sr : Sw (↑q ∪ ↑p) x y := Set.union_comm _ _ ▸ sl
    refine ⟨Pen.HomBox.of_mul ?_ ?_, fun hu hv => (ha.iso hu).mul (hb.iso hv)⟩
    · intro u v hu hv
      unfold R
      rw [j.obj hu hv, Pen.ren_obj, HMat.ren_add,
        j.obj (ok_swap_local sl d hu) (ok_swap_local sr d.symm hv)]
      exact (ha.on hu).mul (hb.on hv)
    · intro u u' v v' f g hu hu' hv hv' hf hg
      unfold R
      rw [j.map hu hu' hv hv' hf hg, Pen.ren_map, T.ren_mul hf hg, HMat.ren_add,
        HMat.ren_add, j.map (ok_swap_local sl d hu) (ok_swap_local sl d hu')
          (ok_swap_local sr d.symm hv) (ok_swap_local sr d.symm hv')
          (T.ren_mem_at hf s.color) (T.ren_mem_at hg s.color),
        ← Arr.comp_mul_comp, ← Arr.comp_mul_comp,
        ha.natural hu hu' hf, hb.natural hv hv' hg]
      all_goals simp [(ha.on hu').src, (hb.on hv').src, (ha.on hu).tgt, (hb.on hv).tgt]
  obtain ⟨iso,eq⟩ := box.extend (box_domain p).toWidths (box_domain q).toWidths
    (disjoint_marks dd) h.ex.toLex r
    (by rintro _ ⟨_,hu,_,hv,rfl⟩; exact ok (Ok.add hu hv dd)) (box_cofinal dd)
  exact ⟨_, ⟨fun hu => iso.on (ok hu), fun hu hv => iso.natural (ok hu) (ok hv),
    fun hu => iso.isIso (ok hu)⟩, @eq⟩

end

/-- Split a subpattern between two clouds. -/
lemma split_pat (hp : (↑p : Set Pos) ⊆ i ∪ j) :
    ∃ p₁ p₂ : Finset Pos, (↑p₁ : Set Pos) ⊆ i ∧ (↑p₂ : Set Pos) ⊆ j ∧ p₁ ∪ p₂ = p := by
  classical
  refine ⟨p.filter (· ∈ i), p.filter (· ∈ j),
    fun _ h => (Finset.mem_filter.mp h).2, fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]
  exact and_iff_left_of_imp (fun h => hp h)

private lemma tame_join [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    (d : Apart i j) (a : A.Tame i) (b : B.Tame j)
    (obj : ∀ {u v}, Good i u → Good j v → F.obj (u+v) = A.obj u * B.obj v) :
    F.Tame (i ∪ j) := by
  intro p h t ht
  obtain ⟨p,q,hp,hq,rfl⟩ := split_pat h
  have dj := d.disj hp hq
  unfold r
  rw [radial_union dj, obj ((ok_radial _ ht).good hp) ((ok_radial _ ht).good hq),
    ← zero_add (0 : HMat ℕ), obj .zero .zero, Ob.rk_mul, Ob.rk_mul,
    Finset.card_union_of_disjoint dj, pow_add, mul_mul_mul_comm _ _ (A.obj _).rk,
    ← a hp _ ht, ← b hq _ ht]

variable [T.Laws] [Pen.Laws] [C.Linear KB] [C.Tensor]

private lemma fin_pen [C.Biexact] [C.Reg] [C.Compatible KB]
    (d : Disjoint p q) (a : A.Valid p) (b : B.Valid q) :
    ∃ P : Pen T C, OnBox (p ∪ q) P ∧ P.Joint (A.pen p) (B.pen q) := by
  have ready : (A.pen p).Ready (B.pen q) :=
    .of_biexact (disjoint_marks d) (a.ex subset_rfl).toLex (b.ex subset_rfl).toLex
      (a.linear subset_rfl) (b.linear subset_rfl)
  have supp : ((A.pen p).prod (B.pen q)).supp = marks (p ∪ q) := by simp [marks_union]
  have joint := ready.product.toJoint
  have ex := ready.ex (a.ex subset_rfl) (b.ex subset_rfl)
  refine ⟨_, ⟨supp, ?_, ex, ready.linear⟩, joint⟩
  intro u hu
  obtain ⟨t,ht,e⟩ := hu.pdf.exists_sub_rat_smul (pd_base _).width
  have le : radial (p ∪ q) t ≤ u := sub_le_iff_le_add.mpr (sub_nonneg.mp e.nonneg)
  rw [radial_union d] at le
  exact ex.upper (joint.mem (ok_radial _ ht) (ok_radial _ ht))
    (by rw [supp]; exact hu.width) le

lemma fin_join [C.Biexact] [C.Reg] [C.Compatible KB]
    [C.Rectangle] [C.Length] [C.ProductLength]
    (d : Apart p q) (a : A.Ready p) (b : B.Ready q) :
    ∃ F, Join p q A B F := by
  have dj := d.disj subset_rfl subset_rfl
  obtain ⟨P,h,j⟩ := fin_pen dj a.valid b.valid
  have twist (x y : Pos) (s : Sw ↑(p ∪ q) x y) :
      ∃ t, Twist (p ∪ q) P x y t ∧ ∀ {u v}, Ok p u → Ok q v →
        (Sw p x y → t (u+v) = A.sw x y u * (B.obj v).id) ∧
        (Sw q x y → t (u+v) = (A.obj u).id * B.sw x y v) := by
    rcases d.sw (show Sw (↑p ∪ ↑q) x y by simpa using s) with s'|s'
    · obtain ⟨t,ht,e⟩ := extend_twist d h j s
        (a.valid.twist s') (b.valid.twist_away dj s')
      exact ⟨t,ht, fun hu hv => ⟨fun _ => e hu hv, fun sr => (d s'.left sr.left rfl).elim⟩⟩
    · obtain ⟨t,ht,e⟩ := extend_twist d h j s
        (a.valid.twist_away dj.symm s') (b.valid.twist s')
      exact ⟨t,ht, fun hu hv => ⟨fun sl => (d sl.left s'.left rfl).elim, fun _ => e hu hv⟩⟩
  choose! t ht eq using twist
  obtain ⟨F,hf,o,m,sw⟩ := h.frame (a := t) (fun s => ht _ _ s)
  have obj : ∀ {u v}, Good p u → Good q v → F.obj (u+v) = A.obj u * B.obj v := by
    simp only [good_finset, o]
    exact fun hu hv => j.obj hu hv
  rw [Finset.coe_union] at hf
  refine ⟨F, d, a, b, ⟨hf, tame_join d a.tame b.tame obj⟩, obj, ?_, ?_, ?_⟩
  · simp only [good_finset, m]
    exact fun hu hv hu' hv' => j.map hu hu' hv hv'
  · simp only [good_finset]
    intro x y u v s hu hv
    have su := s.mono (Finset.coe_subset.mpr (Finset.subset_union_left (s₂ := q)))
    rw [sw su (hu.add hv dj)]
    exact (eq x y su hu hv).1 s
  · simp only [good_finset]
    intro x y u v s hu hv
    have su := s.mono (Finset.coe_subset.mpr (Finset.subset_union_right (s₁ := p)))
    rw [sw su (hu.add hv dj)]
    exact (eq x y su hu hv).2 s

omit [C.Tensor] in
/-- Equivariance can be checked at the default. -/
lemma hom_finite (hf : F.Valid p) (hg : G.Valid p) {a}
    (ha : (F.pen p).Hom (G.pen p) a)
    (comm : ∀ {x y}, Sw p x y → G.sw x y 0 ⊚ a 0 = a 0 ⊚ F.sw x y 0) :
    F.Hom p G a where
  on hu := ha.on ⟨good_finset.mp hu, good_finset.mp hu⟩
  natural hu hv := ha.natural ⟨good_finset.mp hu, good_finset.mp hu⟩
    ⟨good_finset.mp hv, good_finset.mp hv⟩
  comm {x y u} s hu := by
    let R := (G.pen p).ren (marks p) (swapAxes x y)
    have r : R.Lex := (hg.ex subset_rfl).toLex.ren (fun _ _ => s.color _)
      (axisMap_mapsTo s.shift.mapsTo)
    have ok {u} (hu : Good p u) : u ∈ (F.pen p).dom ∩ R.dom := by
      have hu := good_finset.mp hu
      exact ⟨hu, hu.width, hu.swap s⟩
    have l : (F.pen p).Hom R (fun u => G.sw x y u ⊚ a u) := by
      refine ⟨fun h => (G.sw_on ..).comp (ha.on ⟨h.1,h.1⟩), ?_⟩
      intro u v t hu hv ht
      unfold R
      rw [Pen.ren_map, ← Arr.comp_assoc, (hg.twist s).natural hu.1 hv.1 ht,
        Arr.comp_assoc, ha.natural ⟨hu.1,hu.1⟩ ⟨hv.1,hv.1⟩ ht, Arr.comp_assoc]
    have k : (F.pen p).Hom R (fun u => a (u.ren (swapAxes x y)) ⊚ F.sw x y u) := by
      refine ⟨fun h => (ha.on ⟨h.2.2,h.2.2⟩).comp (F.sw_on ..), ?_⟩
      intro u v t hu hv ht
      unfold R
      rw [Pen.ren_map, ← Arr.comp_assoc,
        ha.natural ⟨hu.2.2,hu.2.2⟩ ⟨hv.2.2,hv.2.2⟩ (T.ren_mem_at ht s.color),
        Arr.comp_assoc, (hf.twist s).natural hu.1 hv.1 ht, Arr.comp_assoc]
    exact l.anchor k (hf.ex subset_rfl) r (ok .zero) (by simp [comm s]) (ok hu)

omit [C.Tensor] in
/-- An equivariant arrow can be given on split patterns with swaps just at default. -/
lemma ent_box (d : Disjoint p q)
    (hf : F.Valid (↑p ∪ ↑q)) (hg : G.Valid (↑p ∪ ↑q)) (a : HMat ℕ → HMat ℕ → C.Arr)
    (on : ∀ {u v}, Ok p u → Ok q v → a u v :ₒ F.obj (u+v) ⟶ G.obj (u+v))
    (nat : ∀ {u v u' v' s t}, Ok p u → Ok q v → Ok p u' → Ok q v' →
      s ∈ T.H (u'-u) → t ∈ T.H (v'-v) →
      G.map (u+v) (u'+v') (s*t) ⊚ a u v = a u' v' ⊚ F.map (u+v) (u'+v') (s*t))
    (comm : ∀ {x y}, Sw (↑p ∪ ↑q) x y →
      G.sw x y 0 ⊚ a 0 0 = a 0 0 ⊚ F.sw x y 0) :
    F.Ent (↑p ∪ ↑q) G (a 0 0) := by
  rw [← Finset.coe_union] at hf hg comm ⊢
  have box : (F.pen (p ∪ q)).HomBox (G.pen (p ∪ q)) a (box p) (box q) :=
    .of_mul on (fun hu hu' hv hv' => nat hu hv hu' hv')
  obtain ⟨hb,e⟩ := box.extend (box_domain p).toWidths (box_domain q).toWidths
    (disjoint_marks d) (hf.ex subset_rfl).toAct (hg.ex subset_rfl).toLex
    (by rintro _ ⟨_,hu,_,hv,rfl⟩; exact ⟨Ok.add hu hv d, Ok.add hu hv d⟩)
    (box_cofinal d)
  have e0 := e Ok.zero Ok.zero
  rw [add_zero] at e0
  exact ⟨_, hom_finite hf hg hb (fun s => by rw [e0, comm s]), e0⟩

end OAI.NumberTheory.BSD.RADCOM.SF.Frame
