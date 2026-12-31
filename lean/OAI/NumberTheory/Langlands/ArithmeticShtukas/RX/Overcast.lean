module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Visor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.SpotPrint
public import OAI.NumberTheory.Langlands.UFrame.BlendWindow

/-!
# Strict recore

A hatch that's passive-constant across cabins on the disk gives ink
which is active-constant across cabins at each width. In particular
strictly compatible with any cabin reindexing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open LatticeModifications Filter Display Showroom WireSys Low Diagonal

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes} {d : Place.Actual B p} {t : Timbral d}
variable {S : Store.{0}} {J : ChartBook S} {M : PackOn J B.N}
variable {G : WireSys B.N} {A : Stock B.N.op S}
variable {a : Band (chart p)} {X : B.N}

def Overcast (f : Hatch t G a) : Prop :=
  ∀ {X} (x : G.pred X), ∃ y : (chart p).Pt → (Drum d.R d.emb).pred X,
    ∀ C, unveil _ _ ((f C).sp x) = box (t.scene a C) d.emb (y ∘ Prod.snd)

namespace Receiver

variable (r : Receiver t M) (g : Console M.op G.op A)
variable (n : Mark p) (f : Hatch t G n.a) (over : Overcast f)

abbrev brushed (C : Cabin) (x : A.sys.pred X.op) :=
  answer (r.cabinKnob n.a C) g (f C) n.w.property x

include over

local notation "Play" => t.slide n.a
local notation "Valid" => r.valid.valid n.a

private theorem passPrint (x : G.pred X) :
    ∃ y : (chart p).Pt → (Day d.emb n.w.property).pred X, ∀ C : Cabin,
      ((Play).rig C.V).Print (X := d.emb X)
        ((raise _ (t.Demb n.a C) n.w.property).sp ((f C).sp x)) (y ∘ Prod.snd) := by
  obtain ⟨y,hy⟩ := over x
  refine ⟨strike d.R d.emb n.w.property ∘ y, fun C => ?_⟩
  rw [← strike_unveil, hy]
  exact box_print (t.scene n.a C) d.emb _ (y ∘ Prod.snd) (by rw [← hy]; exact ((f C).sp x).property)

theorem brushed_print (x : A.sys.pred X.op) :
    ∃ y : (chart p).Pt → (Day d.emb n.w.property).pred X, ∀ C : Cabin,
      ((Play).rig C.V).Print (X := d.emb X) (r.brushed g n f C x) (y ∘ Prod.snd) := by
  obtain ⟨j,p,rfl⟩ := (eventually_shut g x).exists
  obtain ⟨y,hy⟩ := passPrint n f over p
  obtain ⟨b,hb⟩ := r.firm j X
  refine ⟨(d.A.W.coeff b _).push ∘ y, fun C => ?_⟩
  have hc := (t.scene n.a C).knob_decoder ((Valid).holds _) r.full r.firm hb
  rw [brushed, decode_answer (r.cabinKnob n.a C) g _ _ hc]
  exact (hy C).dial ((Valid).holds _) b

variable (C E : Cabin) (s : E.V.Reindex C.V)

theorem brushed_recore (x : A.sys.pred X.op) :
    ((Play).incl s).sub (X := t.Demb n.a C X) (r.brushed g n f C x) =
      r.brushed g n f E x := by
  obtain ⟨y,hy⟩ := r.brushed_print g n f over x
  apply ((Play).rig E.V).ambient.sub_injective
  rw [((Valid).reindex s).ambient, show _ = _ from hy C, show _ = _ from hy E]
  exact s.brook_bsub (fun _ => n.a.g.brew fun _ => d.A) n.w
    (C.V.bconst (n.a.g.brew fun _ => d.A) (n.a.g.bconst d.A (d.emb X)))
    (fun _ => n.a.g.bsub (fun _ => d.A) n.w (n.a.g.bconst d.A (d.emb X)) y)

variable [QLinear B.N]

/-- Ink compatible with strict cabin reindexing.
Both sides transported from armor to raw positive cuts. -/
theorem ink_rebase (x : A.sys.pred X.op) :
    ((Play).incl s).sub (X := t.Demb n.a C X)
      (Sb.unop (unlace (seat t n C) n.w ((r.ink g n f C).sp x))) =
      Sb.unop (unlace (seat t n E) n.w ((r.ink g n f E).sp x)) := by
  erw [ink_answer, ink_answer, unlace_gird, unlace_gird, Sb.unop_op, Sb.unop_op]
  exact r.brushed_recore g n f over C E s x

end Receiver

variable [QLinear B.N]

abbrev unwind (s : Place.Podium B) (w : {x : ℝ // 0 < x})
    (x : (shields s w).pred X.op) : (Day s.emb w.property).pred X :=
  Sb.unop (unlace s w x)

omit [GenericKit] [Serre.Available] [Brew] [Blend] in
theorem unwind_unfasten (s : Place.Podium B) (w : {x : ℝ // 0 < x})
    (x : (shields s w).pred X.op) :
    unfasten s w x = (Day s.emb w.property).toOp X (unwind s w x) := by
  obtain ⟨p,rfl⟩ := gird_surjective s w x
  obtain ⟨q,rfl⟩ := ((Day s.emb w.property).toOp X).surjective p
  erw [unfasten_gird, unwind, unlace_gird, Sb.unop_op]

variable (h : t.Valid) (n : Mark p) (C : Cabin) (b : Arm t.slots n.a C.V)

abbrev bead (t : Timbral d) (n : Mark p) (C : Cabin) (b : Arm t.slots n.a C.V)
    (p : (b.curtain n.w.property d.emb).pred X) : (glass t n C b).pred X.op :=
  (b.curtain n.w.property d.emb).toOp _ p

theorem wash_eq (x : (shields (seat t n C) n.w).pred X.op) :
    (wash h n C b).sp x =
      bead t n C b ((b.spec ((h.valid n.a).holds _) n.w.property).sp
        (X := t.Demb n.a C X) (unwind _ _ x)) := by
  show (rinse h n C b).sp (unfasten _ _ x) = _
  rw [unwind_unfasten]
  rfl

theorem steam_ep (z : n.a.Ends C.J) (x : (shields d.toPodium n.w).pred X.op) :
    steam h n C (.ep z) x =
      bead t n C (.ep z) (C.V.bsub (fun _ => d.A) n.w (C.V.bconst d.A (d.emb X))
        (fun _ => unwind _ _ x)) := by
  show fill h n C (.ep z) (unfasten _ _ x) = _
  rw [unwind_unfasten]
  exact congrArg (bead t n C (.ep z)) (aim_plug d.emb ((h.valid n.a).holds C.V)
    n.w.property z (unwind _ _ x))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
