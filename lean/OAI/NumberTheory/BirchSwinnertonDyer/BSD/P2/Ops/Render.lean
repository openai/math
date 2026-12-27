module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OpsAssembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Quartet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Table
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.SheetBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Lattice


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open _root_.CategoryTheory CategoryTheory SharedCat
variable {I K : Type} {z : Ribbon} {D : Finset (Coord I K)}
  {A L : Type*} [Ring A] [Lattice L] [OrderBot L]

/-- Finite cuts in a gauge. -/
def Gauge.finite (g : Gauge A L) : Sublattice L where
  carrier := _root_.Set.ofPred g.fin
  infClosed' := by rintro x hx y hy; exact g.fin_down inf_le_left hx
  supClosed' := by rintro x hx y hy; exact g.fin_sup hx hy

structure Render (g : Gauge A L) (C : Type*) [Category* C] [Abelian C] [Length C] where
  scene : Sheet g.finite C
  len_scene x : len (scene.obj x) = g.size x

variable {C : Type*} [Category* C] [Abelian C] [Length C]

namespace Render
variable {g : Gauge A L} (r : Render g C)

lemma join {x y z : g.finite} (h : x ≤ z) (h' : y ≤ z) :
    r.scene.cut h ⊔ r.scene.cut h' = r.scene.cut (sup_le h h') := by
  have le := sup_le (r.scene.cut_mono le_sup_left (sup_le h h'))
    (r.scene.cut_mono le_sup_right (sup_le h h'))
  have e := size_inf_add_size_sup (r.scene.cut h) (r.scene.cut h')
  rw [r.scene.meet] at e
  suffices size (r.scene.cut h ⊔ r.scene.cut h') = size (r.scene.cut (sup_le h h')) from
    by_contradiction fun ne => (size_strictMono (lt_of_le_of_ne le ne)).ne this
  simp only [r.scene.size_cut,r.len_scene] at e ⊢
  exact add_left_cancel (e.trans (g.valuation x.prop y.prop).symm)

lemma length {ι : Type*} (f : ι → g.finite) {z} (h : ∀ i, f i ≤ z) (t : LatTerm ι) :
    size (t.eval fun i => r.scene.cut (h i)) = g.size (t.eval fun i => (f i).1) := by
  suffices ∃ x, ∃ e : x ≤ z, (t.eval fun i => r.scene.cut (h i)) = r.scene.cut e ∧
      (t.eval fun i => (f i).1) = x.1 by
    obtain ⟨_,_,p,q⟩ := this
    rw [p,q,r.scene.size_cut,r.len_scene]
  induction t with
  | atom i => exact ⟨_, h i, rfl,rfl⟩
  | inf _ _ s t =>
    obtain ⟨x,hx,p,q⟩ := s
    obtain ⟨y,hy,p',q'⟩ := t
    simp only [LatTerm.eval,p,q,p',q',r.scene.meet]
    exact ⟨_,inf_le_of_left_le hx,rfl,rfl⟩
  | sup _ _ s t =>
    obtain ⟨x,hx,p,q⟩ := s
    obtain ⟨y,hy,p',q'⟩ := t
    simp only [LatTerm.eval,p,q,p',q',r.join]
    exact ⟨_,sup_le hx hy,rfl,rfl⟩

end Render

lemma Ctx.duet_inf (i j : I) (p q) (B : Box (Coord I K)) :
    duet (z:=z) i j (p ⊓ q) B = duet i j p B ⊓ duet i j q B := by
  unfold duet
  funext k
  rcases eq_or_ne k (j,none) with rfl|ne
  · simp [Extent.ordinary_inf]
  rcases eq_or_ne k (i,none) with rfl|ne'
  · simp [ne,Extent.ordinary_inf]
  · simp [ne,ne']

namespace Dial
attribute [local instance 2000] Preorder.smallCategory
variable (m : Dial z D A L) (h : m.Meets) (r : Render m.toGauge C)

def sheet : Sheet (Ctx z I K) C :=
  r.scene.reindex (fun x => ⟨m.read x, m.fin_read _⟩) fun x y => Subtype.ext (h x y)

lemma len_sheet x :
    len ((m.sheet h r).obj x) = m.density * x.volOn D :=
  (r.len_scene _).trans (m.size_read x)

def pairSheet (i j : I) (B : Box (Coord I K)) : PairSheet C :=
  (m.sheet h r).reindex (fun p => Ctx.duet i j p B) (fun _ _ => Ctx.duet_inf ..)

def quartet (i j : I) (B : Box (Coord I K)) : Quartet :=
  fun c t => m.size (t.eval fun v => m.read (.duet i j (Quad c v) B))

lemma of_pairSheet (i j : I) B :
    Quartet.of (m.pairSheet h r i j B) = m.quartet i j B := by
  funext c t
  refine r.length (fun v => ⟨m.read (.duet i j (Quad c v) B), m.fin_read _⟩)
    (z:=⟨m.read (.duet i j c B), m.fin_read _⟩) (fun v => m.read_mono ?_) t
  exact (show Monotone (fun p => Ctx.duet (z:=z) i j p B) from
    Monotone.of_map_inf (fun p q => Ctx.duet_inf i j p q B)) (quad_le c v)

variable [DecidableEq (Coord I K)]

def rate (i j : I) (B : Box (Coord I K)) :=
  m.density * B.volOn (D \ {(i,none),(j,none)})

variable {m}
lemma Mirrors.quartet [Fintype I] [Fintype K]
    {R L' : Type*} [Ring R] [Lattice L'] [OrderBot L']
    {o : Dial z Finset.univ R L'} (h : m.Mirrors o)
    {i j} (hi : (i,none) ∈ D) (hj : (j,none) ∈ D) (ne : i ≠ j) B c t :
    m.quartet i j B c t = m.rate i j B * o.quartet i j (.cube 1) c t := by
  unfold Dial.quartet rate
  rw [m.duet_eval,m.size_showing,h,← o.duet_eval]
  · ring
  · exact Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩
  · exact Finset.insert_nonempty ..
  · simp [ne]

end Dial

def PairTerm.mapQuad {x} (t : PairTerm x) : LatTerm (Pole × Pole) :=
  t.map fun l => pairTop x - l.poles

def Quartet.short (q : Quartet) : PairTable :=
  fun x t => q (pairTop x) t.mapQuad

lemma PairLeaf.quad {x} (l : PairLeaf x) :
    Quad (pairTop x) (pairTop x - l.poles) = l.poles := by
  simp [Quad, l.le_top]

lemma Quartet.short_of (S : PairSheet C) : (of S).short = S.pairTable := by
  funext x t
  rw [short,of,PairTerm.mapQuad,LatTerm.eval_map,PairSheet.pairTable]
  congr 2
  funext l
  exact S.cut_congr _ _ l.quad

namespace Arithmetic
universe u v
variable {P : Presentation (Coord I K)} (r : Arithmetic P)

def Unison (q : Quartet) : Prop :=
  ∀ ⦃D⦄ {A : Type u} {L : Type v} [Ring A] [Lattice L] [OrderBot L]
    (m : Model P D A L), (r.dial m).Meets ∧ (r.dial m).Displays q

variable {r}
lemma Unison.rigid {q} (h : r.Unison.{u,v} q) :
    r.Rigid.{u,v} q.short := by
  intro D A L _ _ _ m
  obtain ⟨he,hd⟩ := h m
  refine ⟨he,?_⟩
  intro _ i j hi hj ne x hx B bi bj t
  rw [Quartet.short]
  refine Eq.trans ?_ (hd hi hj ne B (pairTop x) t.mapQuad)
  rw [PairTerm.mapQuad,LatTerm.eval_map]
  apply congrArg m.size
  apply congrArg (fun f => t.eval f)
  funext l
  rw [l.quad]
  rcases l with ⟨_|_,p⟩
  · rw [show cond false j i = i from rfl, r.wire_eq_read m hi]
    refine (r.dial m).read_congr fun k _ => ?_
    unfold Ctx.duet
    rcases eq_or_ne k (j,none) with rfl|ne'
    · simp [ne.symm,bj,PairLeaf.poles,Extent.ordinary_H,Extent.interval_seg _ _ hx.le]
    simp [ne',PairLeaf.poles]
  · rw [show cond true j i = j from rfl, r.wire_eq_read m hj]
    refine (r.dial m).read_congr fun k _ => ?_
    unfold Ctx.duet
    rcases eq_or_ne k (j,none) with rfl|ne'
    · simp [PairLeaf.poles]
    rcases eq_or_ne k (i,none) with rfl|ne''
    · simp [ne,bi,PairLeaf.poles,Extent.ordinary_H,Extent.interval_seg _ _ hx.le]
    simp [ne',ne'']

end Arithmetic

universe v u
def Quartet.Sharp (q : Quartet) : Prop :=
  ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C)
    (_ : Length C) (_ : Length.Complete C)
    (S : PairSheet C), S.IsSharp 1 ∧ of S = q

lemma Quartet.Sharp.transfer {q} (h : Sharp q)
    [Length.Complete C] (V : PairSheet C) {a : ℝ} (ha : 0 < a)
    (e : ∀ c t, of V c t = a * q c t) : V.IsSharp a := by
  obtain ⟨C',_,_,_,_,S,hS,rfl⟩ := h
  simpa using hS.from_tables_mul (V:=V) ha e

namespace Dial
variable [Length.Complete C] {m : Dial z D A L}

/-- Sharpness of rendered pairs of positive rate. -/
def SharpPairs (m : Dial z D A L) (h : m.Meets) (r : Render m.toGauge C) : Prop :=
  ∀ [DecidableEq (Coord I K)] {i j}, (i,none) ∈ D → (j,none) ∈ D → i ≠ j →
    ∀ B, 0 < m.rate i j B → (m.pairSheet h r i j B).IsSharp (m.rate i j B)

lemma Displays.sharpPairs {q} (d : m.Displays q) (s : q.Sharp)
    (h) (r : Render m.toGauge C) : m.SharpPairs h r := by
  intro _ i j hi hj ne B pos
  refine s.transfer _ pos fun c t => ?_
  rw [of_pairSheet]
  exact d hi hj ne B c t

variable [Fintype I] [Fintype K]
variable {R L' C' : Type*} [Ring R] [Lattice L'] [OrderBot L']
  [Category* C'] [Abelian C'] [Length C'] [Length.Complete C']

lemma Mirrors.sharpPairs {o : Dial z Finset.univ R L'} (g : m.Mirrors o)
    (one : o.density = 1) {ho} {ro : Render o.toGauge C'} (s : o.SharpPairs ho ro)
    (h) (r : Render m.toGauge C) : m.SharpPairs h r := by
  intro _ i j hi hj ne B pos
  have rate : o.rate i j (.cube 1) = 1 := by simp [Dial.rate,one,Box.volOn]
  have a := s (Finset.mem_univ _) (Finset.mem_univ _) ne (.cube 1) (by simp [rate])
  rw [rate] at a
  have sh : (o.quartet i j (.cube 1)).Sharp :=
    ⟨_,_,_,_,_,_,a,o.of_pairSheet ..⟩
  refine sh.transfer _ pos fun c t => ?_
  rw [of_pairSheet]
  exact g.quartet hi hj ne B c t

end Dial
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
