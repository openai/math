module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Wide

/-!
# Testing identities on coefficients

An arrow (generic or on a window) "plays" an operation if, upon pointing to a
tape in the target, it is given literally by that operation after pointing
to a sufficiently large tape in the source. The test is stable under
addition and composition. Thus includes sums of paths.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
open OrdFrame Mixed
open scoped Ac
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ}
local notation "K" => T.K n


abbrev Cue (D : GField) (m l : o.Axes) := Op D l D m

def pause (D : GField) (m : o.Axes) : Cue D m m :=
  fun _ => .id _

def nextCue {D : GField} {m l k : o.Axes} (f : Cue D m l) (g : Cue D l k) :
    Cue D m k :=
  fun i => (f i).comp (g i)

namespace Yoke
open Filter
variable (y : Yoke o T n) (r : Seat (T.K n))
variable {c d : Chart (T.K n)} {U V W : o.Width} {m l k : o.Axes}
local notation "F" => y.see r

abbrev atAxes (m : o.Axes) : Yoke o T n := { y with m }

abbrev bandTape (m : o.Axes) (U : o.Width) : y.L.C :=
  (y.atAxes m).carrier U

/-- Literal operation on tapes. -/
def act (U W : o.Width) : Cue K m l →+ Mor (y.bandTape m U) (y.bandTape l W) :=
  AddMonoidHom.mk' (fun f => y.embed.map (arrow W U f)) fun _ _ => by
    rw [map_add,AF.map_add]

lemma act_congr {f g : Cue K m l} (h : ∀ᶠ i in o.U.f, f i = g i) :
    y.act U W f = y.act U W g :=
  congrArg y.embed.map (arrow_congr _ _ h)

lemma act_pause (m : o.Axes) (U W : o.Width) :
    y.act U W (pause K m) = (y.atAxes m).rod U W 0 := by
  rw [rod,rad_zero]; rfl

lemma act_id (m : o.Axes) (U : o.Width) :
    y.act U U (pause K m) = aid _ :=
  (y.act_pause m U U).trans ((y.atAxes m).rod_id U)

lemma act_seq (f : Cue K m l) (g : Cue K l k) (h : Fits g W.w V.w) :
    y.act U V f ≫ₐ y.act V W g = y.act U W (nextCue f g) := by
  change y.embed.map (arrow _ _ _) ≫ₐ y.embed.map (arrow _ _ _) = _
  rw [← AF.map_seq, arrow_comp _ _ _ _ _ h]
  rfl

structure Port (m : o.Axes) where
  obj : y.hall r
  asks : o.Width → Prop
  point (W : o.Width) : Mor obj (F (y.bandTape m W))
  zoom {U W : o.Width} : asks U → asks W → W.w ≤ U.w →
    point U ≫ₐ (F).map (y.act U W (pause K m)) = point W
  detects : ∃ W, asks W ∧ (point W).Monic

variable {y r}

/-- Arrow realizing an operation. -/
def Plays (P : y.Port r m) (Q : y.Port r l) (a : Mor P.obj Q.obj) (f : Cue K m l) : Prop :=
  ∀ W, Q.asks W → ∃ U, P.asks U ∧ Fits f W.w U.w ∧
    a ≫ₐ Q.point W = P.point U ≫ₐ (F).map (y.act U W f)

namespace Plays

variable {P : y.Port r m} {Q : y.Port r l} {R : y.Port r k}
variable {a a' : Mor P.obj Q.obj} {f f' : Cue (T.K n) m l}

lemma seq {b : Mor Q.obj R.obj} {g : Cue K l k}
    (pa : Plays P Q a f) (qb : Plays Q R b g) :
    Plays P R (a ≫ₐ b) (nextCue f g) := by
  intro W w
  obtain ⟨V,v,hg,bv⟩ := qb W w
  obtain ⟨U,u,hf,au⟩ := pa V v
  refine ⟨U,u,hf.comp hg,?_⟩
  rw [Mor.seq_assoc,bv,← Mor.seq_assoc,au,Mor.seq_assoc,← AF.map_seq,
    y.act_seq _ _ hg]

lemma law (pa : Plays P Q a f) (u : P.asks U) (w : Q.asks W)
    (h : Fits f W.w U.w) :
    a ≫ₐ Q.point W = P.point U ≫ₐ (F).map (y.act U W f) := by
  obtain ⟨V,v,g,e⟩ := pa W w
  rw [e]
  rcases le_total U.w V.w with k|k
  · rw [← P.zoom v u k,Mor.seq_assoc,← AF.map_seq, y.act_seq _ _ h]
    rfl
  rw [← P.zoom u v k,Mor.seq_assoc,← AF.map_seq,y.act_seq _ _ g]
  rfl

lemma both (pa : Plays P Q a f) (pa' : Plays P Q a' f')
    (w : Q.asks W) : ∃ U, P.asks U ∧ Fits f W.w U.w ∧ Fits f' W.w U.w := by
  obtain ⟨U,u,h,_⟩ := pa W w
  obtain ⟨V,v,h',_⟩ := pa' W w
  rcases le_total U.w V.w with k|k
  · exact ⟨V,v,fun _ _ hx => (h hx).mono k,h'⟩
  exact ⟨U,u,h,fun _ _ hx => (h' hx).mono k⟩

lemma add (pa : Plays P Q a f) (pa' : Plays P Q a' f') :
    Plays P Q (a+a') (f+f') := by
  intro W w
  obtain ⟨U,u,h,h'⟩ := pa.both pa' w
  refine ⟨U,u,h.add h',?_⟩
  rw [Mor.add_seq,pa.law u w h,pa'.law u w h',map_add,AF.map_add,Mor.seq_add]

lemma zero (P : y.Port r m) (Q : y.Port r l) : Plays P Q 0 0 := by
  intro W _
  obtain ⟨U,u,_⟩ := P.detects
  exact ⟨U,u,Fits.zero,by rw [Mor.zero_seq,map_zero,AF.map_zero,Mor.seq_zero]⟩

lemma neg (pa : Plays P Q a f) : Plays P Q (-a) (-f) := by
  intro W w
  obtain ⟨U,u,h,k⟩ := pa W w
  exact ⟨U,u,h.neg,by rw [Mor.neg_seq,k,map_neg,AF.map_neg,Mor.seq_neg]⟩

lemma id (P : y.Port r m) : Plays P P (aid _) (pause K m) :=
  fun W w => ⟨W,w,Fits.id le_rfl,by rw [Mor.aid_seq,P.zoom w w le_rfl]⟩

lemma agree (pa : Plays P Q a f) (pa' : Plays P Q a' f')
    (e : ∀ᶠ i in o.U.f, f i = f' i) : a = a' := by
  obtain ⟨W,w,m⟩ := Q.detects
  obtain ⟨U,u,h,h'⟩ := pa.both pa' w
  apply m.cancel.mp
  rw [pa.law u w h,pa'.law u w h',y.act_congr e]

lemma unique (pa : Plays P Q a f) (pa' : Plays P Q a' f) : a = a' :=
  pa.agree pa' (.of_forall fun _ => rfl)

end Plays
end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
