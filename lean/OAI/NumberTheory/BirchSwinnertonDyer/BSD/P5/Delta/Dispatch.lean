module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Radio.Pulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardCalc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Away

/-!
# At a posted rate

On a scene, take the station's action on sections with a cost at one
active vertex supported away from p. Restore by inverting the corresponding
increase. Compare with the sensor action (restored similarly).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P2 P3.Stars P4 SharedCat

variable {s : Setting} {X : Scene s} {P : Platform s} {i j c d : ℝ}


namespace Platform

/-- Rate cap used at an active vertex, with its nonnegativity and support. -/
structure Quoted (P : Platform s) (b : P.W.Cap) : Prop where
  nn : 0 ≤ b
  get : P.v.get b = 0

abbrev rate (P : Platform s) (j : ℝ) (b : P.W.Cap) :=
  P.W.pole (P.a j) b

lemma Quoted.le {b} (q : P.Quoted b) (j : ℝ) :
    P.d ≤ P.d + P.rate j b :=
  le_add_of_nonneg_right (map_nonneg _ q.nn)


lemma quoted_zero (P : Platform s) : P.Quoted 0 := ⟨le_rfl, by simp⟩

private lemma iso_bump
    (h : P.Has X.face) (m : j ∈ X.face) {b} (q : P.Quoted b) (w : P.Word)
    {d e : P.W.T} (l : d + P.rate j b = e) (g : d ⟶ e) :
    IsIso ((P.Y w (P.cuts X)).map g) := by
  let k : Cut P.W.P := ⟨b.uniform,by rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]; exact q.nn⟩
  have a : apart (P.len X.depth).val k.val :=
    fun _ => Apart.symm (P.v.apart_single q.get _ _)
  have r := (X.safe h).solid w
  have cr := (P.W.frameG (.clear _) (P.valid w)).sliced.cr (P.a j) a
  have hm : IsPMat P.W.rays (Ahead.base P w) := P.W.isPMatG _ (P.valid w)
  have crt : CartSq (P.Y w (P.cuts X)) (P.pin j X.depth) (LegTwist.pinCut (P.a j) k) :=
    (r.reg.crt hm.toIsSheaf cr).1
  have ee : d = e - P.rate j b := eq_sub_of_add_eq l
  clear l
  subst d
  exact crt.iso_of_killed_left (r.killed ((X.safe h).kills _ m)) e

abbrev bump {b} (q : P.Quoted b) (j) (X) (w) :=
  (Γ (P.Y w (P.cuts X))).map (homOfLE (q.le j))

lemma Quoted.iso (h : P.Has X.face) (m : j ∈ X.face) {b} (q : P.Quoted b) (w) :
    IsIso (bump q j X w) := by
  have := iso_bump h m q w rfl (homOfLE (q.le j))
  rw [bump,Γ,Functor.comp_map]
  exact (sections _ _).map_isIso _


/-- Permissions for shipping a word operation between placements:
actual station operation with fee paid at the receiving vertex. -/
structure Dispatch (P : Platform s) (X : Scene s)
    {i j c d : ℝ} (f : WOp (P.ink i c) (P.ink j d))
    (e : P.W.T) (b : P.W.Cap) : Prop where
  covers : P.Has X.face
  target : j ∈ X.face
  station : P.W.station.Has (P.cuts X) e (fun _ => f)
  quote_ : P.Quoted b
  paid : P.d + e ≤ P.d + P.rate j b

namespace Dispatch

variable {f : WOp (P.ink i c) (P.ink j d)} {e b} (D : P.Dispatch X f e b)

abbrev high :=
  (P.W.station.eval (P.cuts X) e (fun _ => f)).Γ.app _ _ D.paid

/-- Restoring the rate **integrally on sections**. -/
def bring : P.obj (P.ink i c) (P.cuts X) ⟶ P.obj (P.ink j d) (P.cuts X) :=
  have := D.quote_.iso D.covers D.target (P.ink j d)
  D.high ≫ inv (bump D.quote_ j X _)

lemma bring_bump : D.bring ≫ bump D.quote_ j X _ = D.high := by
  unfold bring
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

lemma bring_of_paid (p : P.d + e ≤ P.d) :
    D.bring = (P.W.station.eval (P.cuts X) e (fun _ => f)).Γ.app _ _ p := by
  have := D.quote_.iso D.covers D.target (P.ink j d)
  apply (cancel_mono (bump D.quote_ j X (P.ink j d))).mp
  rw [bring_bump]
  exact (Sat.post ..).symm

variable (A : Blank X (.lead i c)) (B : Blank X (.lead j d))

/-- The reported matrix. -/
def mail : A.raw ⟶ B.raw :=
  (win (A.medal D.covers)).peer (win (B.medal D.covers)) D.bring

lemma over (h : P.Confined X.face) : s.Over X.face (D.mail A B) :=
  peer_over h _ _ _

end Dispatch
end Platform


namespace Radio
open Platform

variable (r : Radio s) {v w : r.P.Word} {ps : r.P.Cuts} {z z' z'' : r.Tz}

abbrev Fee (f : WOp v w) (z z' : r.Tz) := z + STw.ofTT s.p f.cost ≤ z'

abbrev act (f : WOp v w) (ps : r.P.Cuts) (b : r.Fee f z z') :
    r.bit v ps z ⟶ r.bit w ps z' :=
  (f.eval r.y (r.cuts ps)).app z z' b

variable {r} {f : WOp v w}

@[reassoc] lemma inc_act (e : z ≤ z') (b : r.Fee f z' z'') :
    r.inc v ps e ≫ r.act f ps b = r.act f ps ((add_le_add e le_rfl).trans b) :=
  Sat.pre ..

@[reassoc] lemma act_inc (b : r.Fee f z z') (e : z' ≤ z'') :
    r.act f ps b ≫ r.inc w ps e = r.act f ps (b.trans e) :=
  Sat.post ..

section

variable (r : Radio s) {f : WOp (r.P.ink i c) (r.P.ink j d)} {e b} (D : r.P.Dispatch X f e b)

include D in
lemma away : r.Away b := ⟨D.quote_.nn,D.quote_.get⟩

include D in
lemma fee : r.Fee f r.t (r.z j b) :=
  (D.station.rel r.p).fee D.paid

abbrev light (X) (i c) := r.bit (r.P.ink i c) (r.P.cuts X) r.t

lemma up_iso :
    IsIso (r.inc (r.P.ink j d) (r.P.cuts X) ((r.away D).le j)) :=
  (r.away D).iso (X.safe D.covers) D.target _


def take : r.light X i c ⟶ r.light X j d :=
  have := r.up_iso D
  r.act f _ (r.fee D) ≫ inv (r.inc _ _ ((r.away D).le j))

lemma take_inc :
    r.take D ≫ r.inc _ _ ((r.away D).le j) = r.act f _ (r.fee D) := by
  unfold take
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

lemma take_of_paid (p : r.Fee f r.t r.t) :
    r.take D = r.act f _ p := by
  have := r.up_iso D
  apply (cancel_mono (r.inc _ _ ((r.away D).le j))).mp
  rw [take_inc,act_inc]

private lemma square {C C' L : Type*} [Category* C] [Category* C'] [Category* L]
    {F : C ⥤ C'} {G : L ⥤ C'}
    {x y z : C} {x' y' z' : L}
    {a : F.obj x ⟶ G.obj x'} {b : F.obj y ⟶ G.obj y'} {c : F.obj z ⟶ G.obj z'}
    {f : x ⟶ y} {i : y ⟶ z} {f' : x' ⟶ y'} {i' : y' ⟶ z'}
    {g : x ⟶ z} {g' : x' ⟶ z'}
    (p : f ≫ i = g) (q : f' ≫ i' = g') (h : IsIso i')
    (u : F.map i ≫ c = b ≫ G.map i')
    (v : F.map g ≫ c = a ≫ G.map g') :
    F.map f ≫ b = a ≫ G.map f' := by
  apply (cancel_mono (G.map i')).mp
  rw [Category.assoc,← u,← F.map_comp_assoc,p,v,Category.assoc,← G.map_comp,q]


variable (A : Blank X (.lead i c)) (B : Blank X (.lead j d))

theorem gives_take :
    (r.dial (A.medal D.covers)).Gives (r.dial (B.medal D.covers))
      (r.take D) (r.raw.map (D.mail A B)) := by
  apply (A.medal D.covers).peer_send r.p (B.medal D.covers)
    (f := D.bring) (g := r.gamut.map (r.take D))
  exact square (G:=r.gamut) D.bring_bump (r.take_inc D) (r.up_iso D)
    (((X.safe D.covers).solid (r.P.ink j d)).test r.p |>.naturality (D.quote_.le j))
    ((D.station.rel r.p).comm _ _ D.paid)

end
end Radio
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
