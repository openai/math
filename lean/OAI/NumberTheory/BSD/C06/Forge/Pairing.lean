module

public import OAI.NumberTheory.BSD.C06.Forge.Scene
public import OAI.NumberTheory.BSD.AG.Widths.Add
public import OAI.NumberTheory.BSD.C06.Forge.TestDef
import OAI.NumberTheory.BSD.AG.Widths.Cross

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Scene

variable {s t : Scope} {i j k l : Color}

abbrev Knot := MarkRow × MarkRow

def Knotted (s : Scope) (knot : Knot) : Prop :=
  ∃ c, RealRowIn s c knot.1 ∧ RealRowIn s c knot.2

theorem Knotted.mono {z : Knot} : Knotted s z → s ⊆ t → Knotted t z
  | ⟨c,h,g⟩, e => ⟨c,RealRowIn.mono h e, RealRowIn.mono g e⟩

theorem Knotted.swap {z : Knot} : Knotted s z → Knotted s z.swap
  | ⟨c,h,g⟩ => ⟨c,g,h⟩

@[ext] structure Arr (A : Scene) (i j : Color) where
  p : A.Piece
  x : MarkRow
  y : MarkRow
  knots : List Knot
  xin : RealRowIn (A.scope p) i x
  yin : RealRowIn (A.scope p) j y
  knotted : ∀ z ∈ knots, Knotted (A.scope p) z

variable {A B : Scene}

def Hom.arr (H : A.Hom B) (a : A.Arr i j) : B.Arr i j where
  p := H.map a.p
  x := a.x
  y := a.y
  knots := a.knots
  xin := by rw [H.scope_map]; exact a.xin
  yin := by rw [H.scope_map]; exact a.yin
  knotted := by rw [H.scope_map]; exact a.knotted

namespace Arr

abbrev scope (a : A.Arr i j) : Scope := A.scope a.p

def bare (p : A.Piece) (x y : MarkRow)
    (hx : RealRowIn (A.scope p) i x) (hy : RealRowIn (A.scope p) j y) :
    A.Arr i j := ⟨p,x,y,[],hx,hy,by simp⟩

def rev (a : A.Arr i j) : A.Arr j i where
  p := a.p
  x := a.y
  y := a.x
  knots := a.knots.reverse.map Prod.swap
  xin := a.yin
  yin := a.xin
  knotted := by
    intro z hz
    obtain ⟨_,h,rfl⟩ := List.mem_map.mp hz
    exact (a.knotted _ (List.mem_reverse.mp h)).swap

@[simp] theorem rev_p (a : A.Arr i j) : a.rev.p = a.p := rfl
@[simp] theorem rev_x (a : A.Arr i j) : a.rev.x = a.y := rfl
@[simp] theorem rev_y (a : A.Arr i j) : a.rev.y = a.x := rfl
@[simp] theorem rev_knots (a : A.Arr i j) : a.rev.knots = a.knots.reverse.map Prod.swap := rfl
@[simp] theorem rev_scope (a : A.Arr i j) : a.rev.scope = a.scope := rfl

@[simp] theorem rev_rev (a : A.Arr i j) : a.rev.rev = a := by
  ext : 1 <;> simp [Function.comp_def]

section Raw

variable (a : A.Arr j k) (b : A.Arr i j) (d : Disjoint a.scope b.scope)

def raw (d : Disjoint a.scope b.scope) : A.Arr i k where
  p := A.join a.p b.p
  x := b.x
  y := a.y
  knots := b.knots ++ (b.y,a.x) :: a.knots
  xin := by rw [A.scope_join d]; exact RealRowIn.mono b.xin Finset.subset_union_right
  yin := by rw [A.scope_join d]; exact RealRowIn.mono a.yin Finset.subset_union_left
  knotted := by
    rw [A.scope_join d]
    intro z hz
    rcases List.mem_append.mp hz with hb | hm
    · exact (b.knotted z hb).mono Finset.subset_union_right
    rcases List.mem_cons.mp hm with rfl | ha
    · exact ⟨j, RealRowIn.mono b.yin Finset.subset_union_right,
        RealRowIn.mono a.xin Finset.subset_union_left⟩
    · exact (a.knotted z ha).mono Finset.subset_union_left

@[simp] theorem raw_p : (a.raw b d).p = A.join a.p b.p := rfl
@[simp] theorem raw_x : (a.raw b d).x = b.x := rfl
@[simp] theorem raw_y : (a.raw b d).y = a.y := rfl
@[simp] theorem raw_knots :
    (a.raw b d).knots = b.knots ++ (b.y,a.x) :: a.knots := rfl
@[simp] theorem raw_scope : (a.raw b d).scope = a.scope ∪ b.scope := A.scope_join d

set_option backward.isDefEq.respectTransparency false in
theorem rev_raw : (a.raw b d).rev = b.rev.raw a.rev d.symm := by
  refine Arr.ext (A.join_comm d) rfl rfl ?_
  simp

theorem raw_assoc (c : A.Arr l i)
    (e : Disjoint a.scope c.scope) (g : Disjoint b.scope c.scope) :
    (a.raw b d).raw c (by simp [e, g]) = a.raw (b.raw c g) (by simp [d,e]) := by
  refine Arr.ext (A.join_assoc d e g) rfl rfl ?_
  simp

end Raw
end Arr

variable {f g : Axis → Axis}

theorem rename_real {x : MarkRow} (h : RealRowIn s i x) (hf : Renames s f) :
    RealRowIn (s.image f) i (x.mapDomain f) := by
  have supp := Finsupp.mapDomain_support.trans (Finset.image_subset_image (f := f) h.2)
  have m : ∀ a ∈ s, x.mapDomain f (f a) = x a :=
    fun _ ha => Finsupp.mapDomain_apply' s x h.2 hf.inj ha
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, supp⟩
  · intro b hb
    by_contra hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (supp (Finsupp.mem_support_iff.mpr hn))
    rw [hf.color _ ha] at hb
    rw [m _ ha,h.1.cross hb] at hn
    exact hn rfl
  · intro he b
    by_cases hn : x.mapDomain f b = 0
    · rw [hn]; rfl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (supp (Finsupp.mem_support_iff.mpr hn))
    rw [m _ ha]
    exact h.1.real he _
  · intro b hb
    by_contra hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (supp (Finsupp.mem_support_iff.mpr hn))
    rw [hf.div _ ha] at hb
    rw [m _ ha,h.1.divided hb] at hn
    exact hn rfl

def renameKnot (f : Axis → Axis) (z : Knot) : Knot :=
  (z.1.mapDomain f, z.2.mapDomain f)

theorem Knotted.rename {z : Knot} : Knotted s z → Renames s f →
    Knotted (s.image f) (renameKnot f z)
  | ⟨c,h,g⟩, hf => ⟨c,rename_real h hf,rename_real g hf⟩

namespace Arr

section Rename

variable (a : A.Arr i j)

def rename (f : Axis → Axis) (hf : Renames a.scope f) : A.Arr i j where
  p := A.rename a.p f
  x := a.x.mapDomain f
  y := a.y.mapDomain f
  knots := a.knots.map (renameKnot f)
  xin := by rw [A.scope_rename hf]; exact rename_real a.xin hf
  yin := by rw [A.scope_rename hf]; exact rename_real a.yin hf
  knotted := by
    rw [A.scope_rename hf]
    intro z hz
    obtain ⟨_,h,rfl⟩ := List.mem_map.mp hz
    exact (a.knotted _ h).rename hf

variable (hf : Renames a.scope f)

@[simp] theorem rename_p : (a.rename f hf).p = A.rename a.p f := rfl
@[simp] theorem rename_x : (a.rename f hf).x = a.x.mapDomain f := rfl
@[simp] theorem rename_y : (a.rename f hf).y = a.y.mapDomain f := rfl
@[simp] theorem rename_knots :
    (a.rename f hf).knots = a.knots.map (renameKnot f) := rfl
@[simp] theorem rename_scope : (a.rename f hf).scope = a.scope.image f := A.scope_rename hf

set_option backward.isDefEq.respectTransparency false in
theorem rev_rename : (a.rename f hf).rev = a.rev.rename f hf := by
  refine Arr.ext rfl rfl rfl ?_
  simp [Function.comp_def, renameKnot]

theorem rename_id : a.rename id (.id _) = a := by
  refine Arr.ext (A.rename_id _) Finsupp.mapDomain_id Finsupp.mapDomain_id ?_
  simp [show renameKnot id = id by funext z; simp [renameKnot]]

theorem rename_comp (hg : Renames (a.scope.image f) g) :
    (a.rename f hf).rename g (by rwa [rename_scope]) = a.rename (g ∘ f) (hg.comp hf) := by
  refine Arr.ext (A.rename_comp hf hg) Finsupp.mapDomain_comp.symm Finsupp.mapDomain_comp.symm ?_
  simp [Function.comp_def, renameKnot, ← Finsupp.mapDomain_comp]

theorem rename_congr (e : Set.EqOn f g a.scope) :
    a.rename f hf = a.rename g (hf.congr fun _ h => e h) := by
  have m {x : MarkRow} (h : x.support ⊆ a.scope) : x.mapDomain f = x.mapDomain g :=
    Finsupp.mapDomain_congr fun _ hx => e (h hx)
  refine Arr.ext (A.rename_congr hf e) (m a.xin.2) (m a.yin.2) ?_
  apply List.map_congr_left
  intro z hz
  obtain ⟨_,h,g'⟩ := a.knotted _ hz
  exact Prod.ext (m h.2) (m g'.2)

end Rename

theorem rename_raw (a : A.Arr j k) (b : A.Arr i j) (d : Disjoint a.scope b.scope)
    (hf : Renames (a.scope ∪ b.scope) f) :
    (a.raw b d).rename f (by rwa [raw_scope]) =
      (a.rename f (hf.mono Finset.subset_union_left)).raw
        (b.rename f (hf.mono Finset.subset_union_right))
        (by simpa using hf.maps_disjoint d) := by
  refine Arr.ext (A.rename_join d hf) rfl rfl ?_
  simp [renameKnot]

def Alpha (a b : A.Arr i j) : Prop :=
  ∃ f, ∃ hf : Renames a.scope f, a.rename f hf = b

theorem alpha_rename (a : A.Arr i j) (hf : Renames a.scope f) : Alpha a (a.rename f hf) :=
  ⟨_,hf,rfl⟩

theorem raw_congr {a a' : A.Arr j k} {b b' : A.Arr i j}
    {d : Disjoint a.scope b.scope} {d' : Disjoint a'.scope b'.scope}
    (e : a = a') (e' : b = b') : a.raw b d = a'.raw b' d' := by
  subst a' b'
  rfl

namespace Alpha

@[refl] theorem refl (a : A.Arr i j) : Alpha a a :=
  ⟨_,_,a.rename_id⟩

theorem of_eq {a b : A.Arr i j} : a = b → Alpha a b
  | rfl => refl a

@[symm] theorem symm {a b : A.Arr i j} : Alpha a b → Alpha b a := by
  rintro ⟨f,hf,rfl⟩
  obtain ⟨g,hg,e⟩ := hf.redirect (.id _)
  exact ⟨_,_, (a.rename_comp hf hg).trans ((a.rename_congr _ e).trans a.rename_id)⟩

theorem trans {a b c : A.Arr i j} : Alpha a b → Alpha b c → Alpha a c := by
  rintro ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
  exact ⟨_,_, (a.rename_comp hf (by simpa using hg)).symm⟩

theorem rev {a b : A.Arr i j} : Alpha a b → Alpha a.rev b.rev := by
  rintro ⟨f,hf,rfl⟩
  exact ⟨_,_,(a.rev_rename hf).symm⟩

theorem raw {a a' : A.Arr j k} {b b' : A.Arr i j}
    {d : Disjoint a.scope b.scope} {d' : Disjoint a'.scope b'.scope} :
    Alpha a a' → Alpha b b' → Alpha (a.raw b d) (a'.raw b' d') := by
  rintro ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
  obtain ⟨_,h,e,e'⟩ := Renames.amalgamate d hf hg (by simpa using d')
  exact ⟨_,_, (rename_raw a b d h).trans
    (raw_congr (a.rename_congr _ e) (b.rename_congr _ e'))⟩

end Alpha

def fresh (a : A.Arr i j) (avoid : Scope) : A.Arr i j :=
  a.rename _ (off_renames _ avoid)

theorem disjoint (a : A.Arr i j) (avoid : Scope) : Disjoint (a.fresh avoid).scope avoid := by
  unfold fresh
  rw [rename_scope]
  exact off_disjoint ..

theorem alpha_fresh (a : A.Arr i j) (avoid : Scope) : Alpha a (a.fresh avoid) :=
  a.alpha_rename _

/-- Composition, freshening the arrow on the right. -/
def comp (a : A.Arr j k) (b : A.Arr i j) : A.Arr i k :=
  a.raw (b.fresh a.scope) (b.disjoint a.scope).symm

theorem Alpha.comp_raw {a a' : A.Arr j k} {b b' : A.Arr i j}
    (h : Alpha a a') (h' : Alpha b b') (d : Disjoint a'.scope b'.scope) :
    Alpha (a.comp b) (a'.raw b' d) :=
  h.raw ((b.alpha_fresh a.scope).symm.trans h')

theorem comp_raw (a : A.Arr j k) (b : A.Arr i j) (d : Disjoint a.scope b.scope) :
    Alpha (a.comp b) (a.raw b d) :=
  Alpha.comp_raw (.refl a) (.refl b) d

theorem Alpha.comp {a a' : A.Arr j k} {b b' : A.Arr i j}
    (h : Alpha a a') (h' : Alpha b b') :
    Alpha (a.comp b) (a'.comp b') :=
  h.comp_raw (h'.trans (b'.alpha_fresh a'.scope)) _

theorem rev_comp (a : A.Arr j k) (b : A.Arr i j) :
    Alpha (a.comp b).rev (b.rev.comp a.rev) := by
  rw [comp, rev_raw]
  exact ((b.alpha_fresh _).rev.comp_raw (.refl _) _).symm

theorem fresh_three (a : A.Arr i j) (b : A.Arr k l) {m n : Color} (c : A.Arr m n) :
    ∃ b' c', Alpha b b' ∧ Alpha c c' ∧ Disjoint a.scope b'.scope ∧
      Disjoint a.scope c'.scope ∧ Disjoint b'.scope c'.scope := by
  let b' := b.fresh a.scope
  exact ⟨b',_,b.alpha_fresh _, c.alpha_fresh (a.scope ∪ b'.scope), (b.disjoint _).symm,
    Finset.disjoint_union_left.mp (c.disjoint _).symm⟩

theorem comp_assoc (a : A.Arr k l) (b : A.Arr j k) (c : A.Arr i j) :
    Alpha ((a.comp b).comp c) (a.comp (b.comp c)) := by
  obtain ⟨b',c',hb,hc,d,e,g⟩ := a.fresh_three b c
  apply (((Alpha.refl a).comp_raw hb d).comp_raw hc (by simp [e,g])).trans
  rw [raw_assoc a b' d c' e g]
  exact ((Alpha.refl _).comp_raw (hb.comp_raw hc g) _).symm

end Arr

namespace Hom

variable (H : A.Hom B)

@[simp] theorem scope_arr (a : A.Arr i j) : (H.arr a).scope = a.scope := H.scope_map _

theorem arr_rev (a : A.Arr i j) : H.arr a.rev = (H.arr a).rev := rfl

theorem arr_rename (a : A.Arr i j) (hf : Renames a.scope f) :
    H.arr (a.rename f hf) = (H.arr a).rename f (by simpa) :=
  Arr.ext (H.map_rename hf) rfl rfl rfl

theorem arr_fresh (a : A.Arr i j) (avoid : Scope) :
    H.arr (a.fresh avoid) = (H.arr a).fresh avoid := by
  unfold Arr.fresh
  rw [H.arr_rename]
  apply Arr.rename_congr
  intro i _
  rw [H.scope_arr]

theorem arr_raw (a : A.Arr j k) (b : A.Arr i j) (d : Disjoint a.scope b.scope) :
    H.arr (a.raw b d) = (H.arr a).raw (H.arr b) (by simpa) :=
  Arr.ext (H.map_join d) rfl rfl rfl

theorem arr_comp (a : A.Arr j k) (b : A.Arr i j) :
    H.arr (a.comp b) = (H.arr a).comp (H.arr b) := by
  unfold Arr.comp
  rw [H.arr_raw]
  exact Arr.raw_congr rfl (by rw [H.scope_arr, H.arr_fresh])

end Hom

theorem cm {x : MarkRow} (h : RealRowIn s .M x) (z : ℂ) : RealRowIn s .M (z • x) := by
  refine ⟨⟨⟨?_, fun e => by cases e⟩,?_⟩,(Finsupp.support_smul).trans h.2⟩
  · intro i hi; rw [Finsupp.smul_apply,h.1.cross hi,smul_zero]
  · intro i hi; rw [Finsupp.smul_apply,h.1.divided hi,smul_zero]

/-- Multiply output by a quarter-turn. -/
def Arr.turn (a : A.Arr i .M) : A.Arr i .M where
  __ := a
  y := Complex.I • a.y
  yin := cm a.yin _

theorem Arr.turn_rename (a : A.Arr i .M) (hf : Renames a.scope f) :
    (a.rename f hf).turn = a.turn.rename f hf :=
  Arr.ext rfl rfl (Finsupp.mapDomain_smul _ _).symm rfl

theorem Arr.Alpha.turn {a b : A.Arr i .M} : Alpha a b → Alpha a.turn b.turn := by
  rintro ⟨f,hf,rfl⟩
  exact ⟨_,_,(a.turn_rename hf).symm⟩

theorem Hom.arr_turn (H : A.Hom B) (a : A.Arr i .M) : H.arr a.turn = (H.arr a).turn := rfl

namespace Pair

variable (z : A.Pair i j)

theorem ain : RealRowIn z.scope i z.a.row := .axis z.am z.ac z.adiv
theorem bin : RealRowIn z.scope j z.b.row := .axis z.bm z.bc z.bdiv

def arr : A.Arr i j := .bare z.p _ _ z.ain z.bin

@[simp] theorem arr_p : z.arr.p = z.p := rfl
@[simp] theorem arr_x : z.arr.x = z.a.row := rfl
@[simp] theorem arr_y : z.arr.y = z.b.row := rfl
@[simp] theorem arr_knots : z.arr.knots = [] := rfl
@[simp] theorem arr_scope : z.arr.scope = z.scope := rfl

theorem arr_rev : z.rev.arr = z.arr.rev := rfl

set_option backward.isDefEq.respectTransparency false in
theorem arr_rename (hf : Renames z.scope f) :
    (z.rename f hf).arr = z.arr.rename f hf :=
  Arr.ext rfl (by simp [Axis.row, Finsupp.mapDomain_single])
    (by simp [Axis.row, Finsupp.mapDomain_single]) rfl

def atA : A.Arr i i := .bare z.p _ _ z.ain z.ain

def atB : A.Arr j j := .bare z.p _ _ z.bin z.bin

/-- Proto-identities from one mixed-type pair. -/
def ids (z : A.Pair .E .M) : ∀ i, A.Arr i i
  | .E => z.atA
  | .M => z.atB

/-- Phase step from its right mark. -/
def phase (z : A.Pair i .M) : A.Arr .M .M := z.atB.turn

end Pair

namespace Hom

variable (H : A.Hom B)

theorem pair_arr (z : A.Pair i j) : (H.pair z).arr = H.arr z.arr := rfl

theorem pair_ids (z : A.Pair .E .M) (i : Color) :
    (H.pair z).ids i = H.arr (z.ids i) := by cases i <;> rfl

theorem pair_phase (z : A.Pair i .M) :
    (H.pair z).phase = H.arr z.phase := rfl

end Hom

end OAI.NumberTheory.BSD.C06.Scene

namespace OAI.NumberTheory.BSD.C06.Scene

open EP

variable {A B : Scene} {i j k : Color}

/-- Multiplicative split law. -/
structure Law (A : Scene) (P : A.Piece → Poly) : Prop where
  on' (p : A.Piece) : (P p).On (A.scope p)
  rename {p : A.Piece} {f : Axis → Axis} (hf : Renames (A.scope p) f) {W : Width}
      (hW : RealWidth W) :
    P (A.rename p f) (pullW (graphW (A.scope p) f) W) = P p W
  split {p q : A.Piece} (d : Disjoint (A.scope p) (A.scope q)) :
    Split (A.scope p) (A.scope q) (P (A.join p q)) (P p) (P q)

/-- Extra positivity of a law. -/
def Positive (A : Scene) (P : A.Piece → Poly) : Prop := ∀ p, (P p).Nonneg 0

private theorem ec (x y : MarkRow) : e x y = e y x :=
  congrArg (fun W => - D W) (crossW_comm x y)

def run (l : List Knot) : Op := (l.map fun z => e z.1 z.2).prod

@[simp] theorem run_nil : run [] = 1 := rfl

theorem run_cons (z : Knot) (l : List Knot) :
    run (z::l) = e z.1 z.2 * run l := by simp [run]

theorem run_append (l l' : List Knot) : run (l ++ l') = run l * run l' := by simp [run]

def Arr.op (a : A.Arr i j) : Op := run a.knots

theorem Arr.op_raw (a : A.Arr j k) (b : A.Arr i j) (d : Disjoint a.scope b.scope) :
    (a.raw b d).op = e a.x b.y * a.op * b.op := by
  unfold Arr.op
  rw [raw_knots, run_append, run_cons, ec a.x]
  exact mul_comm ..

theorem Arr.op_rev (a : A.Arr i j) : a.rev.op = a.op := by
  simp only [Arr.op, run, rev_knots, List.map_map, List.map_reverse, List.prod_reverse]
  congr 2
  exact funext fun _ => ec _ _

/-- Closing bracket evaluation. -/
def trace (a : A.Arr i i) : (A.Piece → Poly) →L[ℝ] ℝ :=
  (opTrace (e a.x a.y * a.op)).comp (ContinuousLinearMap.proj a.p)

/-- Pairing of arrows via closing `b` reversed, then `a`. -/
def pairing (a b : A.Arr i j) : (A.Piece → Poly) →L[ℝ] ℝ :=
  trace (a.comp b.rev)

theorem trace_apply (a : A.Arr i i) (P) : trace a P =
    opTrace (e a.x a.y * a.op) (P a.p) := rfl

theorem trace_rev (a : A.Arr i i) (P) : trace a.rev P = trace a P := by
  rw [trace_apply,trace_apply,Arr.op_rev,Arr.rev_x,Arr.rev_y,ec]
  rfl

theorem trace_raw (a : A.Arr j i) (b : A.Arr i j) (d : Disjoint a.scope b.scope) (P) :
    trace (a.raw b d) P =
    opTrace (e a.x b.y * e a.y b.x * a.op * b.op) (P (A.join a.p b.p)) := by
  rw [trace_apply, Arr.raw_x,Arr.raw_y,ec,Arr.op_raw, Arr.raw_p]
  simp only [mul_assoc,mul_left_comm]

theorem trace_raw_comm (a : A.Arr j i) (b : A.Arr i j) (d : Disjoint a.scope b.scope) (P) :
    trace (a.raw b d) P = trace (b.raw a d.symm) P := by
  rw [trace_raw,trace_raw,A.join_comm d,ec a.x,ec a.y]
  simp only [mul_assoc,mul_left_comm,mul_comm]

def rawPair (P : A.Piece → Poly) (a b : A.Arr i j) : ℝ :=
  opTrace (e a.x b.x * e a.y b.y * a.op * b.op) (P (A.join a.p b.p))

set_option backward.isDefEq.respectTransparency false in
theorem trace_raw_rev (a b : A.Arr i j) (d : Disjoint a.scope b.scope) (P) :
    trace (a.raw b.rev d) P = rawPair P a b := by
  rw [trace_raw,Arr.op_rev]; rfl

theorem pairing_def (a b : A.Arr i j) (P) :
    pairing a b P = rawPair P a (b.fresh a.scope) := by
  rw [← trace_raw_rev _ _ (b.disjoint _).symm]
  unfold pairing Arr.comp Arr.fresh
  congr 2
  exact Arr.raw_congr rfl (b.rev_rename _).symm

namespace Hom

variable (H : A.Hom B) {P : A.Piece → Poly} {Q : B.Piece → Poly}
variable (peq : ∀ p, Q (H.map p) = P p)
include peq

theorem trace_arr (a : A.Arr i i) : trace (H.arr a) Q = trace a P := by
  rw [trace_apply, trace_apply, ← peq]; rfl

theorem pairing_arr (a b : A.Arr i j) :
    pairing (H.arr a) (H.arr b) Q = pairing a b P := by
  unfold pairing
  rw [← H.arr_rev, ← H.arr_comp,H.trace_arr peq]

theorem law (h : B.Law Q) : A.Law P where
  on' p := by rw [← peq p, ← H.scope_map p]; exact h.on' _
  rename {p f} hf {_} hW := by
    rw [← peq, ← peq p, H.map_rename hf, ← H.scope_map p]
    exact h.rename (by simpa [scope_map]) hW
  split {p q} d := by
    rw [← peq, ← peq p, ← peq q, H.map_join d, ← H.scope_map p, ← H.scope_map q]
    exact h.split (by simpa [scope_map])

end Hom

/-- Rotate both endpoints. -/
def Arr.turnBoth (a : A.Arr .M .M) : A.Arr .M .M :=
  a.rev.turn.rev.turn

theorem Arr.turnBoth_op (a : A.Arr .M .M) : a.turnBoth.op = a.op := by
  change a.rev.turn.rev.op = _
  rw [op_rev]
  exact op_rev a

namespace Pair

/-- Diagonal length condition for a pair. -/
def Normalized (x : A.Pair i j) (P : A.Piece → Poly) : Prop :=
  ∀ s t : ℝ, P x.p (s • x.a.sq + t • x.b.sq) = s+t

theorem Normalized.rev {x : A.Pair i j} {P} (h : x.Normalized P) :
    x.rev.Normalized P := by
  intro s t
  rw [add_comm, add_comm s]
  exact h _ _

@[simp] theorem arr_op (x : A.Pair i j) : x.arr.op = 1 := rfl

theorem arr_fresh (x : A.Pair i j) (avoid : Scope) :
    (x.fresh avoid).arr = x.arr.fresh avoid :=
  x.arr_rename _

theorem rawPair_arr (x y : A.Pair i j) (P) :
    rawPair P x.arr y.arr = opTrace (e x.a.row y.a.row * e x.b.row y.b.row)
      (P (A.join x.p y.p)) := by
  simp [rawPair]

theorem pairing_testPair (x y : A.Pair i .M) (P) :
    pairing x.arr y.arr P =
      testPair x.edge (y.fresh x.scope).edge (P (A.join x.p (y.fresh x.scope).p)) := by
  rw [pairing_def, ← arr_fresh, rawPair_arr]; rfl

theorem pairing_testPhase (x y : A.Pair .M .M) (P) :
    pairing x.arr.turnBoth y.arr P =
      testPhase x.edge (y.fresh x.scope).edge (P (A.join x.p (y.fresh x.scope).p)) := by
  rw [pairing_def, ← arr_fresh, rawPair, Arr.turnBoth_op, arr_op, arr_op, mul_one,mul_one]
  rfl

end Pair
end OAI.NumberTheory.BSD.C06.Scene
