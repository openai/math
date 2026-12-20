module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeLaw
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Flatten
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# The free extension has all intervals

Maps between interval frames induced by identity are tight if
the endpoints form a chain. In particular all the shape operations
produce tight maps.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Chart.FreeProof
open Sheet Sheet.Ob Sheet.Arr

variable {G : Sheet} {S : Shell G} {c : Chart S ℝ}
    {A B : S.Free} {s : G.Slice} {X : G.Cut}

variable (hc : c.Law)
include hc

lemma OK.tight (a : OK c A) (b : OK c B) (e : A.base = B.base)
    {f : G.Arr} {Z : G.Ob} (k : A.slice.Over B.slice Z.id f)
    (le : B.slice.lo ≤ A.slice.hi) : c.free.Tight A B f := by
  have u : A.slice.pull f.ker = B.slice.lo := by
    rw [k.pull_ker,k.host_tgt,comap_id,inf_eq_left.mpr b.valid.lo_le,inf_eq_left.mpr le]
  have v : B.slice.pull f.im = A.slice.hi := by
    rw [k.pull_im,k.host_src,map_id,inf_eq_left.mpr a.valid.hi_le,sup_eq_left.mpr le]
  refine ⟨integral hc a b k ?_,?_⟩
  · rw [e,k.host_tgt,b.host]
    exact hc.integral_id (b.base hc)
  · rw [free_deg, free_deg, a.d,u,v,e]
    abel

def lower (f : G.Arr) (Y Z : G.Ob) : G.Slice :=
  ⟨Z,Y,Y,f,Y.id⟩

omit hc in
lemma lower_spec {f : G.Arr} {Y Z} (n : f :ₒ Y ⟶ Z) (m : f.Mono) :
    (lower f Y Z).Over Z.whole Z.id f ∧ (lower f Y Z).lo = ⊥ := by
  constructor
  · exact ⟨⟨n,show Y.id :ₒ Y ⟶ Y by wt,m,show Y.id.Epi by wt⟩,valid_whole _,
      show Z.id :ₒ Z ⟶ Z by wt,n,f,n,rfl,(comp_id n.src).trans (id_comp n.tgt).symm⟩
  · change f.map (Y.id.comap ⊥) = ⊥
    rw [comap_id,bot_inf_eq,map_bot]

def upper (f : G.Arr) (Y Z : G.Ob) : G.Slice :=
  ⟨Y,Y,Z,Y.id,f⟩

omit hc in
lemma upper_spec {f : G.Arr} {Y Z} (n : f :ₒ Y ⟶ Z) (m : f.Epi) :
    Y.whole.Over (upper f Y Z) Y.id f ∧
      (upper f Y Z).lo = f.ker ∧ (upper f Y Z).hi = Y.full := by
  have i : Y.id :ₒ Y ⟶ Y := by wt
  refine ⟨⟨valid_whole _,⟨i,n,show Y.id.Mono by wt,m⟩,i,n,Y.id,i,rfl,rfl⟩,?_,?_⟩
  · change Y.id.map f.ker = f.ker
    rwₒ [map_id,inf_eq_left.mpr (by wt)]
  · exact im_id _


section
variable [G.Ab]

lemma lower_tight {f : G.Arr} {Y} (n : f :ₒ Y ⟶ A.obj) (m : f.Mono)
    (r : c.free.Reg A f.im) :
    c.free.Tight ⟨A.base, A.slice.thenDo (lower f Y A.obj)⟩ A f := by
  obtain ⟨k,l⟩ := lower_spec n m
  have a := ok hc r.1
  have t := a.valid.flatten k.src rfl
  have b : OK c ⟨A.base, A.slice.thenDo (lower f Y A.obj)⟩ := by
    refine ⟨t.tot, t.host.trans a.host, ?_, ?_⟩
    · dsimp only
      rw [t.lo,l]
      exact a.lo
    · dsimp only
      rw [t.hi]
      exact r.2.2
  exact b.tight hc a rfl (t.over a.valid.flatten_whole a.valid.over_id k)
    (t.lo_le.trans (Slice.lo_le_hi _))

lemma upper_tight {f : G.Arr} {Y} (n : f :ₒ A.obj ⟶ Y) (m : f.Epi)
    (r : c.free.Reg A f.ker) :
    c.free.Tight A ⟨A.base, A.slice.thenDo (upper f A.obj Y)⟩ f := by
  obtain ⟨k,l,u⟩ := upper_spec n m
  have a := ok hc r.1
  have t := a.valid.flatten k.tgt rfl
  have b : OK c ⟨A.base, A.slice.thenDo (upper f A.obj Y)⟩ := by
    refine ⟨t.tot,t.host.trans a.host,?_,?_⟩
    · dsimp only
      rw [t.lo,l]
      exact r.2.2
    · dsimp only
      rw [t.hi,u,Shell.Free.obj,a.valid.pull_full]
      exact a.hi
  exact a.tight hc b rfl (a.valid.flatten_whole.over t a.valid.over_id k)
    ((Slice.lo_le_hi _).trans t.hi_le)

public theorem full : c.free.Full (S.freeShapes c.Reg) where
  incl {A X} hx :=
    lower_tight hc (f := A.obj.incl X) (Y := A.obj.sub X) (by wt) (by wt)
      (by rw [im_incl hx.2.1]; exact hx)
  proj {A X} hx :=
    upper_tight hc (f := A.obj.proj X) (Y := A.obj.quot X) (by wt) (by wt)
      (by rw [ker_proj hx.2.1]; exact hx)
  move {A f} a n i :=
    ⟨upper_tight hc ⟨n,rfl⟩ i.epi (by rw [i.mono.ker]; exact (law hc).bot a),i⟩

end

public theorem sliced (h : (S.free c.Reg).Ok A) :
    c.free.Sliced (S.embed A.base) A.slice A := by
  have a := ok hc h
  have e := embed hc (a.base hc)
  obtain ⟨k,l⟩ := lower_spec a.valid.i a.valid.mono
  let B : S.Free := ⟨A.base, lower A.slice.i A.slice.mid A.slice.host⟩
  have b : OK c B := ⟨k.src,a.host,show c.Reg A.base (lower ..).lo from
    l.symm ▸ hc.bot (a.base hc),a.hi⟩
  have w : (S.embed A.base).slice = A.slice.host.whole := by rw [a.host]; rfl
  refine ⟨a.valid,B,b.tight hc e rfl (Z := A.slice.host) (by rw [w]; exact k)
    (by rw [w,lo_whole]; exact bot_le), b.tight hc a rfl (Z := A.slice.host) ?_
      (Slice.lo_le_hi _)⟩
  have id : A.slice.mid.id :ₒ A.slice.mid ⟶ A.slice.mid := by wt
  exact ⟨k.src,a.valid,⟨rfl,rfl⟩,a.valid.p,_,id,
    (id_comp a.valid.i.tgt).trans (comp_id a.valid.i.src).symm,rfl⟩

public theorem closed [G.Length] [G.Ranked] (g : c.Closed) : c.free.Closed := by
  intro A h
  have a := ok hc h
  have g' := g (a.base hc)
  let δ := c.deg A.base A.slice.lo
  refine ⟨(law hc).law h,?_,?_,A.obj.full,fun X hx => hx.2.1⟩
  · let f (p : G.Cut × ℝ) := (A.slice.pull p.1,p.2 + δ)
    have fc : Continuous f :=
      (A.slice.continuous_pull.comp continuous_fst).prodMk
        (continuous_snd.add continuous_const)
    have le : IsClosed {p : G.Cut × ℝ | p.1 ≤ A.obj.full} :=
      isClosed_le continuous_fst continuous_const
    refine Eq.mp (congrArg IsClosed (Set.ext ?_)) (le.inter (g'.closed.preimage fc))
    intro p
    exact ⟨fun ⟨u,x,r⟩ => ⟨⟨h,u,x⟩,le_sub_iff_add_le.mpr r⟩,
      fun ⟨⟨_,u,x⟩,r⟩ => ⟨u,x,le_sub_iff_add_le.mp r⟩⟩
  · obtain ⟨K,b⟩ := g'.bdd
    exact ⟨K - δ,fun X hx => sub_le_sub_right (b hx.2.2) _⟩

end OAI.NumberTheory.BSD.RADCOM.Chart.FreeProof
