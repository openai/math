module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Plus

/-!
# The degree on free intervals satisfies the chart laws

Descend matches along slices: the isomorphisms of slice hosts and
slice objects must commute with an isomorphism at the middle.
This gives the structural matches and also shows integral maps
descend (apply to shears).
-/

namespace OAI.NumberTheory.BSD.RADCOM.Chart.FreeProof
open Sheet Sheet.Ob Sheet.Arr

variable {G : Sheet}

public structure Over3 (s t : G.Slice) (f g : G.Arr) : Prop where
  arr : f :ₒ s.host ⟶ t.host
  obj : g :ₒ s.obj ⟶ t.obj
  iso : g.Iso
  sq : ∃ h : G.Arr, (h :ₒ s.mid ⟶ t.mid) ∧ h.Iso ∧
    f ⊚ s.i = t.i ⊚ h ∧ g ⊚ s.p = t.p ⊚ h

namespace Over3
variable {s t : G.Slice} {f g : G.Arr}

public lemma over (k : Over3 s t f g) (hs : s.Valid) (ht : t.Valid) :
    s.Over t f g := by
  obtain ⟨h,nh,_,a,b⟩ := k.sq
  exact ⟨hs,ht,k.arr,k.obj,h,nh,a,b⟩

lemma pull (k : Over3 s t f g) (hs : s.Valid) (ht : t.Valid)
    {X} (hx : X ≤ s.obj.full) : t.pull (g.map X) = f.map (s.pull X) := by
  obtain ⟨h,nh,ih,a,b⟩ := k.sq
  have ng := k.obj
  have sp := hs.p
  have tp := ht.p
  have p : h.comap (t.p.comap (g.map X)) = s.p.comap X := by
    rwₒ [← comap_comp, ← b, comap_comp, k.iso.mono.comap_map (by rwa [ng.src])]
  rw [Slice.pull,Slice.pull, ← map_comp,a,map_comp, ← p,ih.epi.map_comap]
  wt

public lemma ident (hs : s.Valid) : Over3 s s s.host.id s.obj.id := by
  refine ⟨by wt, by wt, by wt, s.mid.id, by wt, by wt, ?_, ?_⟩
  · rw [id_comp hs.i.tgt, comp_id hs.i.src]
  · rw [id_comp hs.p.tgt, comp_id hs.p.src]

lemma swap (hs : s.Valid) (ht : t.Valid) :
    Over3 (s ⊞ t) (t ⊞ s) (s.host.plusSwap t.host) (s.obj.plusSwap t.obj) :=
  ⟨by wt, by wt, by wt, s.mid.plusSwap t.mid, by wt, by wt,
    hs.i.plusSwap_nat ht.i, hs.p.plusSwap_nat ht.p⟩

lemma assoc {u : G.Slice} (hs : s.Valid) (ht : t.Valid) (hu : u.Valid) :
    Over3 ((s ⊞ t) ⊞ u) (s ⊞ t ⊞ u)
      (s.host.plusAssoc t.host u.host) (s.obj.plusAssoc t.obj u.obj) :=
  ⟨by wt, by wt, by wt, s.mid.plusAssoc t.mid u.mid, by wt, by wt,
    hs.i.plusAssoc_nat ht.i hu.i, hs.p.plusAssoc_nat ht.p hu.p⟩

lemma shear (k : s.Over t f g) :
    Over3 (s ⊞ t) (s ⊞ t) f.shear g.shear := by
  obtain ⟨hs,ht,nf,ng,h,nh,a,b⟩ := k
  have si := hs.i
  have ti := ht.i
  have sp := hs.p
  have tp := ht.p
  refine ⟨by wt, by wt, iso_shear _, h.shear, by wt, iso_shear _, ?_, ?_⟩
  · exact (shear_square (by wt) (by wt) a.symm).symm
  · exact (shear_square (by wt) (by wt) b.symm).symm

lemma swap23 {u : G.Slice} (hs : s.Valid) (ht : t.Valid) (hu : u.Valid) :
    Over3 (s ⊞ t ⊞ u) (s ⊞ u ⊞ t)
      (s.host.id ⊞ t.host.plusSwap u.host) (s.obj.id ⊞ t.obj.plusSwap u.obj) := by
  refine ⟨by wt, by wt, by wt, s.mid.id ⊞ t.mid.plusSwap u.mid, by wt, by wt, ?_, ?_⟩
  · have si := hs.i
    have ti := ht.i
    have ui := hu.i
    simp only [Slice.i_plus]
    rwₒ [plus_comp_plus, plus_comp_plus, id_comp, comp_id, ti.plusSwap_nat ui]
  · have sp := hs.p
    have tp := ht.p
    have up := hu.p
    simp only [Slice.p_plus]
    rwₒ [plus_comp_plus, plus_comp_plus, id_comp, comp_id, tp.plusSwap_nat up]

end Over3

variable {S : Shell G} {c : Chart S ℝ} {A B C : S.Free} {X Y : G.Cut}
    {f g : G.Arr}

public abbrev OK (c : Chart S ℝ) (A : S.Free) :=
  c.SliceOK A.base A.slice

public lemma OK.frame (a : OK c A) : (S.free c.Reg).Ok A :=
  .mk a.valid a.host a.lo a.hi

variable (hc : c.Law)
include hc

public lemma OK.base (a : OK c A) : S.Ok A.base :=
  hc.ok a.lo

public lemma OK.plus (a : OK c A) (b : OK c B) : OK c (A.plus B) where
  valid := a.valid.plus b.valid
  host := by
    change A.slice.host ⊞ B.slice.host = S.η (S.plus _ _)
    rw [S.eta_plus, a.host, b.host]
  lo := by
    change c.Reg _ (A.slice ⊞ B.slice).lo
    rw [a.valid.lo_plus b.valid, a.host, b.host]
    exact hc.box a.lo b.lo
  hi := by
    change c.Reg _ (A.slice ⊞ B.slice).hi
    rw [a.valid.hi_plus b.valid, a.host, b.host]
    exact hc.box a.hi b.hi

public lemma ok (a : (S.free c.Reg).Ok A) : OK c A := by
  induction a with
  | mk v e l u => exact ⟨v,e,l,u⟩
  | plus _ _ ih jh => exact ih.plus hc jh

omit hc in
public lemma OK.le (a : OK c A) (X) : A.slice.pull X ≤ (S.η A.base).full := by
  rw [←a.host]
  exact a.valid.pull_le X

omit hc in
lemma OK.full (a : OK c A) : c.free.Reg A A.obj.full :=
  ⟨a.frame, le_rfl, by rw [Shell.Free.obj,a.valid.pull_full]; exact a.hi⟩

omit hc in
public lemma OK.d (a : OK c A) :
    c.free.d A = c.deg A.base A.slice.hi - c.deg A.base A.slice.lo := by
  rw [Chart.d,free_deg, Shell.free_eta,Shell.Free.obj,a.valid.pull_full]

lemma OK.law (a : OK c A) : (c.free.D A).Law where
  sup hx hy := ⟨a.frame, sup_le hx.2.1 hy.2.1, by
    rw [a.valid.pull_sup]
    exact hc.sup hx.2.2 hy.2.2⟩
  inf hx hy := ⟨a.frame, le_trans inf_le_left hx.2.1, by
    rw [a.valid.pull_inf]
    exact hc.inf hx.2.2 hy.2.2⟩
  bot := ⟨a.frame, bot_le, a.lo⟩
  deg_bot := sub_self _
  supermod {X Y} hx hy := by
    change c.free.deg A X + c.free.deg A Y ≤
      c.free.deg A (X ⊓ Y) + c.free.deg A (X ⊔ Y)
    simp only [free_deg,a.valid.pull_inf,a.valid.pull_sup]
    rw [sub_add_sub_comm, sub_add_sub_comm]
    exact sub_le_sub_right (hc.supermod hx.2.2 hy.2.2) _

omit hc in
lemma OK.iff (a : OK c A) (hx : X ≤ A.obj.full) :
    c.free.Reg A X ↔ c.Reg A.base (A.slice.pull X) :=
  ⟨fun h => h.2.2, fun h => ⟨a.frame,hx,h⟩⟩

lemma OK.box (a : OK c A) (b : OK c B) (hx : X ≤ A.obj.full) (hy : Y ≤ B.obj.full) :
    c.free.Reg (A.plus B) (A.obj.box B.obj X Y) ↔
      c.free.Reg A X ∧ c.free.Reg B Y := by
  rw [a.iff hx, b.iff hy, (a.plus hc b).iff (box_le_full ..)]
  simp only [Shell.Free.plus]
  rw [a.valid.pull_box b.valid, a.host, b.host]
  exact hc.reg_box_iff (a.base hc) (b.base hc) (a.le X) (b.le Y)

lemma deg_box (hx : c.free.Reg A X) (hy : c.free.Reg B Y) :
    c.free.deg (A.plus B) (A.obj.box B.obj X Y) = c.free.deg A X + c.free.deg B Y := by
  have a := ok hc hx.1
  have b := ok hc hy.1
  simp only [free_deg,Shell.Free.plus,Shell.Free.obj]
  rw [a.valid.pull_box b.valid, a.valid.lo_plus b.valid, a.host, b.host,
    hc.deg_box hx.2.2 hy.2.2, hc.deg_box a.lo b.lo, sub_add_sub_comm]

omit hc in
public lemma descend (a : OK c A) (b : OK c B) (k : Over3 A.slice B.slice f g)
    (hf : c.Match A.base B.base f) :
    c.free.Match A B g := by
  refine ⟨a.frame,b.frame,k.obj,k.iso, ?_, ?_⟩
  · intro X hx
    have := k.obj
    have h : g.map X ≤ B.slice.obj.full := by wt
    rw [a.iff hx, b.iff h, k.pull a.valid b.valid hx]
    exact hf.iff (a.le X)
  · intro X hx
    have e : B.slice.lo = f.map A.slice.lo := by
      simpa using k.pull a.valid b.valid bot_le
    rw [free_deg, free_deg,k.pull a.valid b.valid hx.2.1,e,hf.eq hx.2.2,hf.eq a.lo]

public lemma integral (a : OK c A) (b : OK c B) (k : A.slice.Over B.slice f g)
    (hf : c.Integral A.base B.base f) : c.free.Integral A B g := by
  have p := a.plus hc b
  have m := descend p p (Over3.shear k) ((hf.shear hc).toMatch hc)
  have u := (a.box hc b le_rfl bot_le).mpr ⟨a.full,(b.law hc).bot⟩
  have on : g :ₒ A.obj ⟶ B.obj := k.obj
  have v := (m.iff u.2.1).mp u
  have δ := m.eq u
  rw [on.map_shear] at v δ
  refine ⟨⟨a.frame,b.frame,on,v⟩, ?_⟩
  rw [pole,Shell.free_plus,δ,deg_box hc a.full (b.law hc).bot]
  have : c.free.deg B ⊥ = 0 := (b.law hc).deg_bot
  rw [this,add_zero,Chart.d,Shell.free_eta,sub_self]

public theorem law : c.free.Law where
  ok hx := hx.1
  le hx := hx.2.1
  full a := (ok hc a).full
  law a := (ok hc a).law hc
  reg_box_iff a b hx hy := (ok hc a).box hc (ok hc b) hx hy
  deg_box := deg_box hc
  match_swap ha hb := by
    have a := ok hc ha
    have b := ok hc hb
    refine descend (a.plus hc b) (b.plus hc a) (.swap a.valid b.valid) ?_
    rw [a.host,b.host]
    exact hc.match_swap (a.base hc) (b.base hc)
  match_assoc ha hb hd := by
    have a := ok hc ha
    have b := ok hc hb
    have d := ok hc hd
    refine descend ((a.plus hc b).plus hc d) (a.plus hc (b.plus hc d))
      (.assoc a.valid b.valid d.valid) ?_
    rw [a.host,b.host,d.host]
    exact hc.match_assoc (a.base hc) (b.base hc) (d.base hc)
  match_swap23 ha hb hd := by
    have a := ok hc ha
    have b := ok hc hb
    have d := ok hc hd
    refine descend (a.plus hc (b.plus hc d)) (a.plus hc (d.plus hc b))
      (.swap23 a.valid b.valid d.valid) ?_
    rw [a.host,b.host,d.host]
    exact hc.match_swap23 (a.base hc) (b.base hc) (d.base hc)
  integral_id ha := by
    have a := ok hc ha
    refine integral hc a a a.valid.over_id ?_
    rw [a.host]
    exact hc.integral_id (a.base hc)

public lemma isom (a : OK c A) (b : OK c B) (k : Over3 A.slice B.slice f g)
    (hf : c.Isom A.base B.base f) : c.free.Isom A B g := by
  have m := descend a b k (hf.toMatch hc)
  exact (integral hc a b (k.over a.valid b.valid) hf.toIntegral).isom
    (law hc) m.iso (m.d_eq (law hc)).le

public lemma embed {D : S.F} (d : S.Ok D) : OK c (S.embed D) where
  valid := valid_whole _
  host := rfl
  lo := by simp only [Shell.embed,lo_whole]; exact hc.bot d
  hi := by simp only [Shell.embed,hi_whole]; exact hc.full d

public lemma embed_same (D : S.F) : (c.free.D (S.embed D)).Same (c.D D) where
  iff X := by
    change c.free.Reg (S.embed D) X ↔ c.Reg D X
    rw [free_reg,Shell.obj_embed]
    constructor
    · rintro ⟨-,hx,h⟩
      simpa only [Shell.embed,pull_whole,inf_eq_left.mpr hx] using h
    · intro h
      have hx := hc.le h
      exact ⟨(embed hc (hc.ok h)).frame,hx,by
        simpa only [Shell.embed,pull_whole,inf_eq_left.mpr hx]⟩
  eq {X} h := by
    change c.free.deg (S.embed D) X = c.deg D X
    have hx : X ≤ (S.η D).full := h.2.1
    have d : S.Ok D := (ok hc h.1).base hc
    simp only [free_deg,Shell.embed,pull_whole,inf_eq_left.mpr hx,lo_whole,hc.deg_bot d,sub_zero]

end OAI.NumberTheory.BSD.RADCOM.Chart.FreeProof
