module
public import OAI.NumberTheory.EllipticRank.HX.Lucid

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Arrow
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

abbrev Du (V : C.Obj) := V ×ₕ V
/-- Source of six columns. -/
abbrev Choir (V : C.Obj) := Du (Du V) ×ₕ Du (Du (Du V))
/-- Target, four syndromes plus answer. -/
abbrev Bell (V : C.Obj) := Du (Du V) ×ₕ Du V
abbrev AW (V W : C.Obj) := kx.Arr V.wire W.wire

/-- Wire coefficients for the rank query. -/
structure Chime (V : C.Obj) where
  ua : AW (Du V) V := 0
  ub : AW (Du V) V := 0
  uc : AW (Du V) V := 0
  ac : AW V V := 0
  x : AW (Du V) (Du V) := 0
  a : AW V (Du V) := 0
  b : AW V (Du V) := 0
  c : AW V (Du V) := 0
  d : AW V (Du V) := 0

namespace Chime

abbrev fst : AW (Du V) V := Knobs.fst ..
abbrev snd : AW (Du V) V := Knobs.snd ..
abbrev inl : AW V (Du V) := Knobs.inl ..
abbrev inr : AW V (Du V) := Knobs.inr ..

/-- Report map as in Lyric.matrix, on nested pairs. -/
abbrev matrix (L : Chime V) : AW (Choir V) (Bell V) :=
  let r : AW (Choir V) (Du (Du V)) := Knobs.fst ..
  let s : AW (Choir V) (Du (Du (Du V))) := Knobs.snd ..
  let x := (fst (V:=Du V)).comp r
  let y := (snd (V:=Du V)).comp r
  let ab := (fst (V:=Du (Du V))).comp s
  let cd := (snd (V:=Du (Du V))).comp s
  let a := (fst (V:=Du V)).comp ab
  let b := (snd (V:=Du V)).comp ab
  let c := (fst (V:=Du V)).comp cd
  let d := (snd (V:=Du V)).comp cd
  let f := fst (V:=V)
  let g := snd (V:=V)
  let sa := f.comp a - L.ua.comp x
  let sb := f.comp b - L.ub.comp x
  let sc := f.comp c - (L.uc.comp x + L.ac.comp (g.comp a))
  let sd := f.comp d - g.comp b
  ((sa.pair sb).pair (sc.pair sd)).pair <| y + (L.x.comp x + L.a.comp (g.comp a)
    + L.b.comp (g.comp b) + L.c.comp (g.comp c) + L.d.comp (g.comp d))

abbrev lines (X Y : (Du V).Sub) (a b c d : V ⟶ₕ V) : (Choir V).Sub :=
  (X.prod Y).prod ((a.graph.prod b.graph).prod (c.graph.prod d.graph))

/-- Report rank bound on product of X, Y and graphs. -/
def Echo (L : Chime V) (X Y : (Du V).Sub) (a b c d : V ⟶ₕ V) : Prop :=
  ((lines X Y a b c d).zone.image L.matrix).dim ≤ 4*V.dim + Y.dim

variable [V.Whole] {s : Obs G}

def response (L : Chime V) (x : (Du V).El s) (a b c d : V.El s) :=
  (Du V).byMap (Du V) L.x x + V.byMap (Du V) L.a a + V.byMap (Du V) L.b b
    + V.byMap (Du V) L.c c + V.byMap (Du V) L.d d

theorem hit (L : Chime V) (x y a b c d : (Du V).El s) :
    (Choir V).byMap (Bell V) L.matrix
      ((x.pair y).pair ((a.pair b).pair (c.pair d))) =
    (El.pair
      (El.pair (a.fst - (Du V).byMap V L.ua x) (b.fst - (Du V).byMap V L.ub x))
      (El.pair (c.fst - ((Du V).byMap V L.uc x + V.byMap V L.ac a.snd)) (d.fst - b.snd))).pair
      (y + L.response x a.snd b.snd c.snd d.snd) := by
  apply El.raw_inj.mp
  simp [matrix,response,fst,snd]

/-- Response for zero syndrome. -/
def answer (L : Chime V) (a b c d : V ⟶ₕ V) (x : (Du V).El s) :=
  let da := a ((Du V).byMap V L.ua x)
  let db := b ((Du V).byMap V L.ub x)
  L.response x da db (c ((Du V).byMap V L.uc x + V.byMap V L.ac da)) (d db)

variable {L : Chime V} {a b c d : V ⟶ₕ V} {X Y : (Du V).Sub}

/-- Report rank bound implies responses for zero syndrome are in target.
Indeed, in the report image `R`, syndrome projection is full; so by
the rank bound, answers achievable for zero syndrome form a subspace
of dimension at most `Y.dim`. Since this subspace includes Y, equality. -/
theorem Echo.mem (h : L.Echo X Y a b c d) (x : (Du V).El s) (hx : x ∈ₕ X) :
    L.answer a b c d x ∈ₕ Y := by
  let f := (Choir V).byMap (Bell V) L.matrix
  let R := f.image (lines X Y a b c d)
  have strike {s} {x y : (Du V).El s} (hx : x ∈ₕ X) (hy : y ∈ₕ Y)
      (i j k l : V.El s) :
      f ((x.pair y).pair (((i.pair (a i)).pair (j.pair (b j))).pair
        ((k.pair (c k)).pair (l.pair (d l))))) ∈ₕ R :=
    f.mem_image_of_mem (by simp [lines,hx,hy])
  have dR : R.dim ≤ 4*V.dim+Y.dim := by
    rw [Sub.dim_zone, show R.zone = _ from zone_byMap_image ..]
    exact h
  have dom : R.dom = ⊤ := by
    rw [eq_top_iff]
    intro t z _

    have hz := strike X.zero_mem Y.zero_mem z.fst.fst z.fst.snd
      (z.snd.fst + V.byMap V L.ac (a z.fst.fst)) (z.snd.snd + b z.fst.snd)
    rw [hit] at hz
    simp only [El.fst_pair,El.snd_pair,Hom.apply_zero,sub_zero,zero_add,add_sub_cancel_right,
      El.eta] at hz
    exact Sub.mem_dom.mpr ⟨_,hz⟩
  have vert : Y = R.vert := by
    apply Sub.eq_of_le_of_dim_ge
    · intro t y hy
      rw [Sub.mem_vert]
      have hy := strike X.zero_mem hy 0 0 0 0
      rw [hit] at hy
      simpa [response] using hy
    · have hd : R.dom.dim = 4*V.dim := by rw [dom]; simp [Du]; ring
      linarith only [dR,hd,R.dim_vert_add_dom]
  rw [vert,Sub.mem_vert]
  let i := (Du V).byMap V L.ua x
  let j := (Du V).byMap V L.ub x
  have he := strike hx Y.zero_mem i j ((Du V).byMap V L.uc x + V.byMap V L.ac (a i)) (b j)
  rw [hit] at he
  simpa [answer,i,j] using he

end Chime
end OAI.NumberTheory.EllipticRank.Arrow
