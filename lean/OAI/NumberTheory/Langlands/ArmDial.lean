module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Static
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Scene.KnobAct
public import OAI.NumberTheory.Langlands.WireSys.Spec.SpecOnTF
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.RigArrow
import OAI.NumberTheory.Langlands.Porthole.TagMetric
import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Through an arm in a scene

The static isomorphisms go through an arm preserving the distances of
the readings. On diagonal wires, apply this with decoders.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud.Spree
open scoped Ac

variable {A B : Cloud} {F : AF A.N B.N} {s : A.Spree B F}
variable {d : ℝ} {X Y : A.N}
variable {f : Mor (A.W.eval d X) (A.W.eval d Y)}
variable {g : Mor (A.W.eval d Y) (A.W.eval d X)}

private theorem dist_le (h : s.Print d f) (k : s.Print d g)
    (a : f ≫ₐ g = aid _) (b : g ≫ₐ f = aid _) (p q) :
    dist (s.sp (f.push p)) (s.sp (f.push q)) ≤ dist (s.sp p) (s.sp q) := by
  obtain ⟨f',h⟩ := h
  obtain ⟨g',k⟩ := k
  have inv := k.seq h
  rw [b] at inv
  have eq := inv.unique (s.rel_aid d Y)
  have eqn (r) : s.sp (f.push r) = f'.push (s.sp r) := by
    refine le_antisymm ?_ (h.push_le r)
    have rle : g'.push (s.sp (f.push r)) ≤ s.sp r :=
      k.inc (by rw [← Mor.seq_push, a, Mor.aid_push])
    have := f'.push_mono rle
    rwa [← Mor.seq_push, eq, Mor.aid_push] at this
  rw [eqn, eqn]
  exact f'.dist_push_le ..

private theorem print_dist {K : Porthole (F.seq (B.W.eval d))}
    (h : s.Print d f) (k : s.Print d g)
    (a : f ≫ₐ g = aid _) (b : g ≫ₐ f = aid _) (p q) :
    dist (K.tag (s.sp (f.push p))) (K.tag (s.sp (f.push q))) =
      dist (K.tag (s.sp p)) (K.tag (s.sp q)) := by
  have r := dist_le k h b a (f.push p) (f.push q)
  simp only [← Mor.seq_push, a, Mor.aid_push] at r
  rw [K.dist_tag, K.dist_tag, le_antisymm (dist_le h k a b p q) r]

end OAI.NumberTheory.Langlands.Cloud.Spree

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
open scoped Ac

variable [Serre.Available.{0}] [Brew]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}
variable {d : ℝ}

local notation "Low" => U.brew fun _ => B

variable [Blend] [Wires.ExtensionKit.{0,0}]


variable [B.Central] {R : Rig S a U} {P : Pod B D}

theorem Arm.static_dist (b : Arm S a U) (h : R.Holds P) (hd : 0 < d) {X Y}
    {f : Mor ((Low).W.eval d X) ((Low).W.eval d Y)}
    {g : Mor ((Low).W.eval d Y) ((Low).W.eval d X)}
    (hf : f ≫ₐ g = aid _) (hg : g ≫ₐ f = aid _)
    (p q : (R.actor.R.port hd).sys.pred X) :
    dist ((b.spec h hd).sp ((R.static.arr f).push p))
      ((b.spec h hd).sp ((R.static.arr f).push q)) =
      dist ((b.spec h hd).sp p) ((b.spec h hd).sp q) := by
  have hf' := (R.static.arr_seq f g).symm
  have hg' := (R.static.arr_seq g f).symm
  rw [hf, R.static.arr_aid] at hf'
  rw [hg, R.static.arr_aid] at hg'
  cases b with
  | ep z =>
    exact Cloud.Spree.print_dist (A := R.actor) (K := (Low).R.port hd)
      (h.ep_static_arr z f).print (h.ep_static_arr z g).print hf' hg' p q
  | slot s =>
    exact Cloud.Spree.print_dist (A := R.actor) (s := R.slot s)
      (K := Rig.slotPort s hd)
      (h.slot_static_arr s f).print (h.slot_static_arr s g).print hf' hg' p q

variable {K : Ac.{0}} [Tensor K]

/-- Actual (diagonal static) as seen by the actor. -/
def Rig.plug (R : Rig S a U) (hd : 0 < d) (G : TFun K B.N) :
    ((B.R.port hd).sys.pull G).Emb ((R.actor.R.port hd).sys.pull (G.seq (U.bconst B))) :=
  (WireSys.Emb.pull (R.staticEmb hd) _).comp ((U.bdiag B).windowEmb hd G)

/-- Curtain for a reading on diagonal wires. -/
abbrev Arm.curtain (b : Arm S a U) (hd : 0 < d) (G : TFun K B.N) :=
  (b.target hd).pull (G.seq (U.bconst B))

/-- Reading on diagonal wires. -/
def Arm.tap (b : Arm S a U) (h : R.Holds P) (hd : 0 < d) (G : TFun K B.N) :
    ((R.actor.R.port hd).sys.pull (G.seq (U.bconst B))).Spec (b.curtain hd G) :=
  (b.spec h hd).onTF _

/-- Read after plugging. -/
def Slide.Valid.tapPlug [U.CI] {Lid : Slide S a} (h : Lid.Valid P) (hd : 0 < d)
    (b : Arm S a U) (G : TFun K B.N) :
    ((B.R.port hd).sys.pull G).Emb (b.curtain hd G) :=
  ((h.readStatic hd b).pull _).comp ((U.bdiag B).windowEmb hd G)

theorem Slide.Valid.tapPlug_app [U.CI] {Lid : Slide S a} (h : Lid.Valid P) (hd : 0 < d)
    (b : Arm S a U) (G : TFun K B.N) {X} (p : ((B.R.port hd).sys.pull G).pred X) :
    h.tapPlug hd b G p = (b.tap (h.holds U) hd G).sp ((Lid.rig U).plug hd G p) := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Scene
open scoped Ac
open Display Low

variable [Wires.ExtensionKit.{0,0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} [B.Central] {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}
variable {R : Rig S a U} {P : Pod B D}
variable {r : Stage B} (T : Scene R r)

variable {K : Ac.{0}} [Tensor K] {G : TFun K B.N}
variable {H : Store.{0}} {J : ChartBook H} {M : PackOn J K}

variable {d : ℝ}

local notation "Diag" => G.seq (U.bconst B)
open WireSys
local notation "Here" hd => WireSys.pull (Sub.sys (r.door.sub hd)) G
local notation "There" hd => WireSys.pull (Sub.sys (T.act.door.sub hd)) (Diag)
local notation "Open" hd => Emb.pull (T.act.door.openEmb hd) (Diag)
local notation "Pool" hd => WireSys.pull (Porthole.sys (R.actor.R.port hd)) (Diag)
local notation "Source" hd => WireSys.pull (Porthole.sys (B.R.port hd)) G

variable {k : r.door.Knob G M}

private def twist (R : Rig S a U) (hd : 0 < d) {X Y} (f : B.W.Mat (G X) (G Y))
    (p : ((R.actor.R.port hd).sys.pull (Diag)).pred X) :
    ((R.actor.R.port hd).sys.pull (Diag)).pred Y :=
  (R.actor.W.coeff (R.dial f) d).push p

omit [B.Central] in
private theorem twist_plug (hd : 0 < d) {X Y} (f : B.W.Mat (G X) (G Y))
    (p : (Source hd).pred X) :
    twist R hd f (R.plug hd G p) = R.plug hd G ((B.W.coeff f d).push p) := by
  change _ = R.static.sub ((U.bdiag B).sub ((B.W.coeff f d).push p))
  rw [(U.bdiag B).sub_push, (U.bdiag B).arr_coeff,
      R.static.sub_push, R.static.arr_coeff]
  rfl

private theorem twist_dist (h : R.Holds P) (hd : 0 < d)
    (b : Arm S a U) {i X f} (hf : k.Decoder i X f)
    (p q : (Pool hd).pred (M.bat i ⊗ₒ X)) :
    dist ((b.tap h hd G).sp (twist R hd f p)) ((b.tap h hd G).sp (twist R hd f q)) =
    dist ((b.tap h hd G).sp p) ((b.tap h hd G).sp q) := by
  obtain ⟨g,h₁,h₂⟩ := hf.inv
  have eq := b.static_dist h hd
    (f := (U.brew fun _ => B).W.coeff ((U.bdiag B).mat f) d)
    (g := (U.brew fun _ => B).W.coeff ((U.bdiag B).mat g) d)
    (by
      erw [← Wires.coeff_seq, ← (U.bdiag B).mat_seq, h₁,
        (U.bdiag B).mat_aid, Wires.coeff_aid])
    (by
      erw [← Wires.coeff_seq, ← (U.bdiag B).mat_seq, h₂,
        (U.bdiag B).mat_aid, Wires.coeff_aid]) p q
  rw [R.static.arr_coeff] at eq
  exact eq

private theorem close_eq (h : R.Holds P) (hf : r.Full) (hk : k.Firm) (hd : 0 < d)
    {i X f} (hdec : k.Decoder i X f) (p : (There hd).pred (M.bat i ⊗ₒ X)) :
    ((T.knob h hf hk).amp hd).close i p = twist R hd f ((Open hd) p) :=
  (T.knob_decoder h hf hk hdec).decode hd p

theorem tap_close_dist (h : R.Holds P) (hf : r.Full) (hk : k.Firm) (hd : 0 < d)
    (b : Arm S a U) (i) {X} (p q : (There hd).pred (M.bat i ⊗ₒ X)) :
    let D := b.tap h hd G
    let A := (T.knob h hf hk).amp hd
    dist (D.sp (A.close i p)) (D.sp (A.close i q)) =
    dist (D.sp ((Open hd) p)) (D.sp ((Open hd) q)) := by
  dsimp only
  obtain ⟨f,hdec⟩ := hk i X
  rw [T.close_eq h hf hk hd hdec p, T.close_eq h hf hk hd hdec q]
  exact twist_dist h hd b hdec _ _

theorem tap_close_plug_dist (h : R.Holds P) (hf : r.Full) (hk : k.Firm) (hd : 0 < d)
    (b : Arm S a U) {i X f} (hdec : k.Decoder i X f)
    (p : (There hd).pred (M.bat i ⊗ₒ X)) (q : (Source hd).pred (M.bat i ⊗ₒ X)) :
    let D := b.tap h hd G
    let A := (T.knob h hf hk).amp hd
    dist (D.sp (A.close i p)) (D.sp (R.plug hd G ((B.W.coeff f d).push q))) =
    dist (D.sp ((Open hd) p)) (D.sp (R.plug hd G q)) := by
  dsimp only
  rw [T.close_eq h hf hk hd hdec p, ← twist_plug]
  exact twist_dist h hd b hdec _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Scene
