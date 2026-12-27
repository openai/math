module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Tent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Film
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.Ready

/-!
# Slots on platforms

The safety condition, an extension criterion for arithmetic
representations, and universal sensor restriction.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat
namespace Platform
variable {s : Setting} {J K : Finset ℝ} (P : Platform s)
variable {S : Venue s.k}

/-- Regular slots. -/
def Solid (ps : P.Cuts) : Prop := ∀ w, (P.cell w ps).Solid

/-- Coverage, regularity and plainness with pins. -/
structure Safe (J : Finset ℝ) (ps : P.Cuts) (d : ℝ → ℝ) : Prop where
  has : P.Has J
  solid : P.Solid ps
  bare (p) : p ∈ ps → p.val.leg = 0
  kills (i) : i ∈ J → P.W.station.Kills ps (P.pin i (d i))

variable {P}

lemma pin_rails (P : Platform s) (S : Venue s.k) :
    P.pin S.root S.rim ∈ P.rails S := by rw [P.rails_eq]; exact List.mem_cons_self

lemma Has.leaf (h : P.Has S.face) {i} (hi : S.Leaf i) :
    P.a i ∈ (P.pose S).leaves := by
  rw [P.mem_pose,h.ka hi.1]
  exact ⟨fun e => hi.2 (h.inj hi.1 S.root_mem e),hi.1⟩

lemma of_all_platforms (b : s.C.Block J) (n : J.Nonempty) {X : TCell}
    (h : ∀ (P : Platform s), P.Has J →
      ∃ x : P.W.Box, x.addr P.i = X ∧ x.Sound) :
    (X.dress s.C J).Valid :=
  (TCell.good_of_exists b (fun u => h (ofCover u n) u.subset)).valid

lemma show_film {x : P.W.Box} {X} (a : x.Solid) (v : Dress.Valid X)
    (sub : X.support ⊆ P.W.range P.i) (e : x.addr P.i = X.cell) :
    x.Film P.i X :=
  ⟨⟨a.blank,v,sub,e⟩,a⟩

variable (P)

/-- Universal sensor restriction on this platform. -/
abbrev Restr := P.W.station.Restr

end Platform

end
end BSD.P5.Delta

/-!
# Passing to a smaller slot

Integral and sensor realization of the restriction arrows.
No geometric refinability requirement. (We rely here on Play
semantics for the given calibration.)
-/

namespace BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat
namespace Platform
variable {s : Setting} {J K : Finset ℝ} (P : Platform s)

/-- Integral slot at word and cuts. -/
abbrev Y (w : P.Word) (ps : P.Cuts) := P.W.station.slot (fun _ => w) ps

/-- Sections. -/
abbrev obj (w : P.Word) (ps : P.Cuts) := (Γ (P.Y w ps)).obj P.d

abbrev Regular (w : P.Word) (ps : P.Cuts) := P.W.station.Slot ps (fun _ => w)

abbrev Medal (w : P.Word) (ps : P.Cuts) := (P.cell w ps).Film P.i

variable {P} {ps qs rs : P.Cuts} {w : P.Word} {A E G : Dress s.C}

/-- Section restriction. -/
abbrev pass (h : P.Regular w qs) (k : P.Restr ps qs) : P.obj w ps ⟶ P.obj w qs :=
  (Γmap (Station.Slot.res h k)).app P.d

lemma pass_self (h : P.Regular w ps) (k : P.Restr ps ps) :
    pass h k = 𝟙 _ := by
  unfold pass Station.Slot.res
  rw [QSlot.res_self,Γmap_id]
  rfl

@[reassoc] lemma pass_pass (h : P.Regular w qs) (k : P.Restr ps qs)
    (h' : P.Regular w rs) (k' : P.Restr qs rs) :
    pass h k ≫ pass h' k' = pass h' (k.trans k') := by
  unfold pass Station.Slot.res
  rw [← NatTrans.comp_app,← Γmap_comp,QSlot.res_comp]

lemma pass_iso (hp : P.Regular w ps) (hq : P.Regular w qs)
    (k : P.Restr ps qs) (l : P.Restr qs ps) :
    IsIso (pass hq k) :=
  ⟨pass hp l, by rw [pass_pass,pass_self],by rw [pass_pass,pass_self]⟩

attribute [local instance_reducible] QSlot in
lemma pass_cons (p : Cut P.W.T) (h : P.Regular w (p :: ps))
    (k : P.Restr ps (p :: ps)) :
    pass h k = (Γmap (QSlot.π (P.Y w ps) [p])).app P.d := by
  unfold pass Station.Slot.res
  have e : QSlot.res _ _ _ (h.restr k) = QSlot.π (P.Y w ps) [p] := by
    rw [← cancel_epi (QSlot.π _ ps),QSlot.π_res,QSlot.π_cons,QSlot.π_cons,QSlot.π_nil,
      Category.id_comp]
    rfl
  exact congrArg (fun x => (Γmap x).app P.d) e

abbrev win (a : P.Medal w ps A) :
    Viewer (Log.VP.eval P.i) (P.obj w ps) A.raw := a.sees.see

/-- Restriction formula at one platform. -/
def Pass (a : P.Medal w ps A) (b : P.Medal w qs E) (k : P.Restr ps qs)
    (f : A.raw ⟶ E.raw) :=
  (win a).peer (win b) (pass b.solid k) = f

lemma Pass.unique {a : P.Medal w ps A} {b : P.Medal w qs E}
    {k : P.Restr ps qs} {f g} (h : Pass a b k f) (j : Pass a b k g) : f = g :=
  h.symm.trans j

lemma pass_id (a : P.Medal w ps A) (k : P.Restr ps ps) :
    Pass a a k (𝟙 _) := by simp [Pass,pass_self]

namespace Pass

variable {a : P.Medal w ps A} {b : P.Medal w qs E} {k : P.Restr ps qs}
    {f : A.raw ⟶ E.raw} (h : Pass a b k f)
include h

lemma comp {c : P.Medal w rs G} {l g} (j : Pass b c l g) :
    Pass a c (k.trans l) (f ≫ g) := by
  rw [Pass,← pass_pass b.solid k c.solid l,Viewer.peer_comp _ (win b)]
  exact congrArg₂ _ h j

lemma iso (u : IsIso (pass b.solid k)) : IsIso f := by
  unfold Pass at h
  rw [← h]
  infer_instance

end Pass

/-- Platform-independent restriction formula. -/
def CanPass (A E : Dress s.C) : Prop :=
  ∀ {P : Platform s} {w ps qs} (a : P.Medal w ps A) (b : P.Medal w qs E)
    (k : P.Restr ps qs), Pass a b k (A.res E)

private lemma sends (h : P.Regular w qs) (k : P.Restr ps qs) :
    (P.cell w ps).Sends (P.cell w qs) :=
  WX.Box.SendsG.of_restr rfl (h.restr k) le_rfl

lemma canPass_of (b : s.C.Block J) (n : J.Nonempty)
    (h : ∀ P : Platform s, P.Has J →
      ∃ w ps qs, P.Medal w ps A ∧ P.Medal w qs E ∧ P.Restr ps qs) :
    CanPass A E := by
  have works : (PlayG.res s.C (.clear _)).Works A.cell E.cell := by
    refine PlayG.works_of_covers _ b (fun _ _ u => ?_)
    obtain ⟨_,_,_,x,y,r⟩ := h (ofCover u n) u.subset
    exact PlayG.hit _ x.sees.addr y.sees.addr x.sees.blank y.sees.blank
      (PlayG.runs_res (sends y.solid r) _)
  intro P w ps qs a d k
  have e : (sends d.solid k).hom = pass d.solid k :=
    (sends d.solid k).hom_eq_res_same
  rw [Pass,← e]
  exact a.sees.send_res_of_works d.sees (sends d.solid k) works

end Platform

end
end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
