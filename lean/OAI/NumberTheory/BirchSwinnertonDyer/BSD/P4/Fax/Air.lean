module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Play
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Woven
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trace

/-!
# Extending through arbitrary spectator twists

Playing at a represented pair ascends through a stack with any
represented bare spectator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat
private lemma pt_inj {I : Type} [Finite I]
    {T : Type} [Preorder T]
    {P : Type*} [Category* P] [Abelian P] [HasVectors P]
    (X : Sh I T P) (t : T) (x y : Vec ((Γ X).obj t)) :
    (⟨t,x⟩ : Pt X) = ⟨t,y⟩ ↔ x = y := by simp



variable {C : Context} {W : WX C}

/-- Test a vector in an integral box. -/
abbrev spot (p : Sheet W) (x : Wrd W.I) (t : W.T) (w : W.Probe)
    (v : Vec (p.rig t x).rep) :=
  ((p.hard x).test w).pt ⟨t,v⟩

namespace Msg
variable [Subsingleton W.α]

abbrev boardPt (t : W.T) := spot (wire W) 1 t

section
variable (m : Msg) (i : W.I) (s : Cut ℝ) (t : W.T) (c : ℝ) (d : ℕ)

abbrev portPt := spot (m.line i s) (m.word i c) t

def Audible (w : W.Probe) (x : Vec (board t).rep) (y : Vec (m.port i s t c).rep) :=
  (boardPt t w x).ap (m.aired i s c d w) = m.portPt i s t c w y

private lemma audible_iff (w) (x y) :
    m.Audible i s t c d w x y ↔
      ((board t).flash w x).ap (m.fax i s t c d w) = (m.port i s t c).flash w y := by
  rewrite [listen_fax]
  exact pt_inj (((m.line i s).tray (m.word i c)).probeSlot w)
    (w.tw W.dial t) (((board t).flash w x).ap _) ((m.port i s t c).flash w y)

variable {m i s t c d}

lemma Play.audible (h : m.Play i s t c d) :
    ∃ f : (board t).rep ⟶ (m.port i s t c).rep,
      ∀ w x, m.Audible i s t c d w x (x.ap f) := by
  obtain ⟨f,e⟩ := h.lift
  refine ⟨f,fun w x => (audible_iff ..).mpr ?_⟩
  rewrite [← e]
  exact (board t).flash_ap (m.port i s t c) w x f

lemma play_audible (f : (board t).rep ⟶ (m.port i s t c).rep)
    {p} (sp : Vec.Span p) (r : (m.port i s t c).Represented)
    (h : ∀ w x, x ∈ p → m.Audible i s t c d w x (x.ap f)) :
    m.Play i s t c d :=
  ⟨f,(board t).ap_eq_of_flash (m.port i s t c) sp r
    (fun w x l => (audible_iff ..).mp (h w x l))⟩
end

open WX

variable {L M : W.Limb} (h : L.Apart M)

abbrev braid {p : Sheet L.wx} {q : Sheet W}
    (cuts : (p.ps.map L.step.tm.cut).Perm q.ps) (x : Wrd L.I) :
    Limb.QWeft L M (.clear _) (p.tray x) ((wire M.wx).tray 1)
      (q.tray (x.reaxis L.e)) :=
  let a := p.hard x
  let b := (wire M.wx).hard 1
  let c := q.hard (x.reaxis L.e)
  ⟨⟨h,a.valid,b.valid,c.valid,fun _ => uu _⟩,a.blank,b.blank,c.blank,
   fun _ => cuts.mem_iff.symm.trans (or_iff_left (List.not_mem_nil)).symm⟩


abbrev boardBraid :=
  braid h (p := wire L.wx) (q := wire W) .nil 1

variable (m : Msg) (i : L.wx.I) (s : Cut ℝ) (t : L.wx.T) (r : M.wx.T) (c : ℝ)

abbrev portBraid (x : Wrd L.I) :=
  braid h (p := m.line i s) (q := m.line (L.e i) s)
    (m.line_step L.step i s x).ps x

abbrev outBraid := m.portBraid h i s (m.word i c)

abbrev mixBoard :
    (h.tensorG (.clear _)).day.obj (board t).rep (board r).rep ≅
    (board (L.joinMap M t r)).rep :=
  (boardBraid h).stack.app t r

abbrev mixPort :
    (h.tensorG (.clear _)).day.obj (m.port i s t c).rep (board r).rep ≅
    (m.port (L.e i) s (L.joinMap M t r) c).rep :=
  (m.outBraid h i s c).stack.app t r


abbrev boardSensor (w : W.Probe) :=
  (boardBraid h).sensor ((wire L.wx).hard 1) ((wire M.wx).hard 1)
    ((wire W).hard 1) w

abbrev portSensor (w : W.Probe) :=
  (m.outBraid h i s c).sensor ((m.line i s).hard (m.word i c))
    ((wire M.wx).hard 1) ((m.line (L.e i) s).hard (m.word (L.e i) c)) w

variable {m s c} {d : ℕ}

lemma sensor_aired (g : m.Loaded s c d) (w : W.Probe) (x y) :
    (boardSensor h w x y).ap (m.aired (L.e i) s c d w) =
      m.portSensor h i s c w (x.ap (m.aired i s c d (L.probe w))) y :=
  woven_cast (L.probe w).sense L.e M.e (L.step.probe_sub w) (M.step.probe_sub w)
    (h.probe_disjoint w) g (m.dials_line i s (L.probe w)) (m.dials_line (L.e i) s w)
    (fun x => ((m.line i s).hard x).regSense (L.probe w))
    (fun y => ((m.line (L.e i) s).hard y).regSense w)
    ((m.portBraid h i s 1).desc ((m.line i s).hard 1) ((wire M.wx).hard 1)
      ((m.line (L.e i) s).hard 1) w) _ x y


variable (m s c)

abbrev chord := (h.tensorG (.clear _)).day

abbrev boardPair (x : Vec (board t).rep) (y : Vec (board r).rep) :=
  (Vec.prod (chord h) x y).ap (mixBoard h t r).hom

abbrev portPair (x : Vec (m.port i s t c).rep) (y : Vec (board r).rep) :=
  (Vec.prod (chord h) x y).ap (m.mixPort h i s t r c).hom

lemma board_pair (w : W.Probe) (x y) :
    boardPt (L.joinMap M t r) w (boardPair h t r x y) =
      boardSensor h w (boardPt t (L.probe w) x) (boardPt r (M.probe w) y) :=
  (boardBraid h).test_pt _ _ _ w ⟨t,x⟩ ⟨r,y⟩

lemma port_pair (w : W.Probe) (x y) :
    m.portPt (L.e i) s (L.joinMap M t r) c w (m.portPair h i s t r c x y) =
      m.portSensor h i s c w (m.portPt i s t c (L.probe w) x) (boardPt r (M.probe w) y) :=
  (m.outBraid h i s c).test_pt _ _ _ w ⟨t,x⟩ ⟨r,y⟩

variable {m i s t c}

lemma Audible.mix (g : m.Loaded s c d) (w : W.Probe)
    {x z} (a : m.Audible i s t c d (L.probe w) x z) (y) :
    m.Audible (L.e i) s (L.joinMap M t r) c d w
      (boardPair h t r x y) (m.portPair h i s t r c z y) := by
  rewrite [Audible,board_pair,port_pair,sensor_aired h i g]
  exact congrArg (m.portSensor h i s c w · _) a


abbrev mixLift (f : (board t).rep ⟶ (m.port i s t c).rep) :=
  (mixBoard h t r).inv ≫ (chord h).map f (𝟙 (board r).rep) ≫ (m.mixPort h i s t r c).hom

lemma boardPair_ap (f : (board t).rep ⟶ (m.port i s t c).rep) (x y) :
    (boardPair h t r x y).ap (mixLift h r f) = m.portPair h i s t r c (x.ap f) y := by
  rewrite [boardPair,mixLift,← Vec.ap_comp,Iso.hom_inv_id_assoc,
    Vec.ap_comp,Vec.prod_ap,Vec.ap_id]
  rfl

end Msg

lemma repr_of_addr {U : Seen C.R W.b W.B} {u : Boxed U} (a : Nonempty (Addr u)) :
    u.Represented :=
  let ⟨r⟩ := a
  ⟨r.vp,⟨r.rep.iso.symm⟩⟩

namespace Msg
open WX

variable [Subsingleton W.α] {L M : W.Limb} (h : L.Apart M)
  {m : Msg} {i : L.wx.I} {s : Cut ℝ} {t : L.wx.T} {r : M.wx.T} {c : ℝ} {d : ℕ}
include h

lemma Ready.mix (e : m.Ready i s t c) (u : (Fax.board r).Represented) :
    m.Ready (L.e i) s (L.joinMap M t r) c :=
  ⟨addr_exists ((Obj.spanned_iff _).mp ((((repr_of_addr e.board).spanned.prod u.spanned
      (chord h)).iso (mixBoard h t r)).spanned)),
   addr_exists ((Obj.spanned_iff _).mp ((((repr_of_addr e.port).spanned.prod u.spanned
      (chord h)).iso (m.mixPort h i s t r c)).spanned))⟩


lemma Play.mix (g : m.Loaded s c d) (p : m.Play i s t c d) (e : m.Ready i s t c)
    (u : (board r).Represented) :
    m.Play (L.e i) s (L.joinMap M t r) c d := by
  obtain ⟨f,k⟩ := p.audible
  refine play_audible (mixLift h r f)
    (((repr_of_addr e.board).spanned.prod u.spanned (chord h)).iso (mixBoard h t r))
    (repr_of_addr (e.mix h u).port) ?_
  rintro w _ ⟨_,⟨x,_,y,_,rfl⟩,rfl⟩
  rewrite [show _ = _ from boardPair_ap h r f x y]
  exact (k _ x).mix h r g w y

end Msg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
