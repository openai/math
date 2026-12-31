module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Tide
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Detection
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Ready.Exam
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.ExamTower

/-!
# The principal parts system used in FIN

Bundle the shortness and action hypotheses. Package the exam as pairs
`(t,y)` with switched differential of `y` equal to the cocycle signal,
on the FIN board edges only. Functoriality of switched restrictions
also used in triangle cancellation.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Tower CMP
open scoped Classical

variable {R : Type} [Ring R] {W : Nominal R}
  {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
  {J : Finset ℕ} {b : Board}

structure Signal (B : Album W) (i : Ink p ι κ) (S : Finset VPlace) (h : ℝ) (v : ↥S) : Prop where
  o : B.Operates
  hs : Scene S h
  hi : i.Good S v

namespace Signal

variable {B : Album W} {i : Ink p ι κ} {S h v} (z : Signal B i S h v)
  {X Y Z : Fan}

abbrev parts (X : Fan) := z.o.parts p ι S X
abbrev ob (X : Fan) := (z.parts X).L p

lemma parts_flat (X) : (z.parts X).Flat p := z.o.parts_flat ..

abbrev loc (X : Fan) (w : VPlace) := z.o.laurent p ι X.test w

abbrev shine (X : Fan) (w : ↥S) : z.loc X w ⟶t z.parts X := z.o.lightHom p ι S X w

lemma shine_f (X : Fan) (w : ↥S) (n x) :
    (z.shine X w).f n x = (B.curve _ _).mkP S _ (LinearMap.single R _ w x) := rfl


set_option backward.isDefEq.respectTransparency.types false in
lemma shine_all (X n) (x : ∀ w : ↥S, (z.loc X w).X n) :
    ∑ w, (z.shine X w).f n (x w) = (B.curve _ _).mkP S _ x := by
  simp only [shine_f, ← map_sum]
  congr 1
  ext w
  rw [Finset.sum_apply, Finset.sum_eq_single w]
  · simp
  · intro i _ hi
    simp [hi.symm]
  simp

def send (X Y : Fan) : z.parts Y ⟶t z.parts X :=
  if k : X ≤ Y ∧ X.Short h then z.o.sendHom z.hs v z.hi k.2 k.1 else 0

abbrev see (X Y : Fan) : z.ob Y →ₗ[R] z.ob X := (z.send X Y).L p

lemma send_eq (k : X ≤ Y) (sh : X.Short h) :
    z.send X Y = z.o.sendHom z.hs v z.hi sh k := dite_eq_left ⟨k,sh⟩

lemma send_mk (k : X ≤ Y) (sh : X.Short h) (n x) :
    (z.send X Y).f n ((B.curve _ _).mkP S _ x) = (B.curve _ _).mkP S _
      (fun w => (B.switch (i.a n) (Fan.test_mono k)).loc w (x w)) := by
  rw [z.send_eq k sh]
  exact z.o.send_mk z.hs (z.hi.a n) sh k _

lemma send_shine (k : X ≤ Y) (sh : X.Short h) (w n x) :
    (z.send X Y).f n ((z.shine Y w).f n x) =
      (z.shine X w).f n ((B.switch (i.a n) (Fan.test_mono k)).loc w x) := by
  rw [shine_f,shine_f,z.send_mk k sh]
  congr 1
  ext u
  by_cases e : u=w
  · subst u; simp
  simp [e]


lemma through (k : X ≤ Y) (m : Y ≤ Z) (sh : X.Short h) (sh' : Y.Short h) (x) :
    z.see X Y (z.see Y Z x) = z.see X Z x := by
  apply stitch
  intro n t
  obtain ⟨u,rfl⟩ := Curve.mkP_surj t
  rw [z.send_mk m sh',z.send_mk k sh,z.send_mk (k.trans m) sh,
    z.o.switch_comp (z.hi.a n).toAction (Fan.test_mono k) (Fan.test_mono m)]
  rfl

abbrev names := z.o.exact.seqTower p κ

def flare (b : Board) (e : Edge J) : z.names ⟶t z.parts (e.long b) :=
  z.o.signalHom v z.hi (e.long b) e.x e.y
    (((e.long b).le_vertex _).mp (e.fan_x _)) (((e.long b).le_vertex _).mp (e.fan_y _))

lemma flare_f (e : Edge J) (n t) :
    (z.flare b e).f n t = (z.shine (e.long b) v).f n
      (B.flash (i.a n) v (i.l n) (e.long b).test e.x e.y t) := rfl

abbrev T := z.names.L p
abbrev VP (J : Finset ℕ) := Ob.of R (∀ x : ↥J, z.ob (.vertex x))
abbrev VQ (J : Finset ℕ) (b : Board) := Ob.of R (∀ e : Edge J, z.ob (e.long b))
abbrev exams (J) := z.o.examTower z.hs v z.hi J
abbrev inspect (J) := z.o.inspect z.hs v z.hi J

def nom : (z.exams J).L p →ₗ[R] z.T :=
  LinearMap.fst _ _ _ ∘ₗ z.inspect J
def paper : (z.exams J).L p →ₗ[R] z.VP J :=
  LinearMap.snd _ _ _ ∘ₗ z.inspect J


def diff : z.VP J →ₗ[R] z.VQ J b :=
  LinearMap.pi fun e =>
    z.see (e.long b) (.vertex e.y) ∘ₗ LinearMap.proj e.y -
    z.see (e.long b) (.vertex e.x) ∘ₗ LinearMap.proj e.x

def flash : z.T →ₗ[R] z.VQ J b :=
  LinearMap.pi fun e => (z.flare b e).L p

lemma joint (t : (z.exams J).L p) (hn : z.nom t = 0) (hp : z.paper t = 0) : t = 0 := by
  apply z.o.inspect_injective z.hs v z.hi J
  rw [map_zero]
  exact Prod.ext hn hp

lemma edge_ok (e : Edge J) (sh : (e.long b).Short h) (t : z.T) (y : z.VP J) :
    z.diff (b:=b) y e = z.flash (b:=b) t e ↔
      z.o.scoreL z.hs v z.hi J (e.long b) sh e.x e.y (e.fan_x _) (e.fan_y _) (t,y) = 0 := by
  erw [z.o.scoreL_apply,sub_eq_zero]
  simp only [diff,LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, see, z.send_eq (X:=e.long b) (e.fan_x _) sh, z.send_eq (X:=e.long b) (e.fan_y _) sh]
  rfl

lemma exam {w : ℕ → ℝ} (detect : B.Detects w) (card : J.card=4) (width : ∀ x ∈ J, w x=1)
    (r : b.Ready) (short : 16*b.τ < h) (t : z.T) (y : z.VP J) :
    z.diff (b:=b) y = z.flash t ↔ ∃ a : (z.exams J).L p, z.nom a = t ∧ z.paper a = y := by
  constructor
  · intro g

    have : (t,y) ∈ LinearMap.range (z.inspect J) := by
      apply z.o.mem_range_inspect_of_tiled z.hs v z.hi J detect card.ge
      exact r.tiled card width short _ (fun e sh => (z.edge_ok e sh t y).mp (congrFun g e))
    obtain ⟨a,ha⟩ := this
    exact ⟨a,congrArg Prod.fst ha, congrArg Prod.snd ha⟩
  · rintro ⟨a,rfl,rfl⟩
    funext e
    rw [z.edge_ok e (e.fan_short (r.short card e short))]
    exact z.o.scoreL_inspect z.hs v z.hi J a _ _ _ _ (e.fan_face _) _ _

end Signal

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
