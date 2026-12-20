module
public import OAI.NumberTheory.EllipticRank.Engine.Card
public import OAI.NumberTheory.EllipticRank.Engine.EntailLinear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

namespace Market

variable (M)

/-- Conditional price of sensing the output; will give length. -/
def width (r : Sensor a) (E : Card B a) :=
  M.cost (E.full r) - M.cost E.g

def cross (r : Sensor a) (E F : Card B a) :=
  M.cost (E.g ⊔ F.lock r E.x)

/-- Fee for testing card E against F: net increment from applying F on
a fresh socket with a lock. -/
def toll (r : Sensor a) (E F : Card B a) :=
  M.cross r (E.into (L s)) (F.into (R s)) - M.cost E.g - M.cost (F.full r)

variable {r : Sensor a}

theorem full_into (hr : B.sense r) (E : Card B a) (i) :
    M.cost ((E.into i).full r) = M.cost (E.full r) := by
  rw [← Card.plug_full,M.inPlug (E.ok_full hr)]

theorem cross_into (hr : B.sense r) (E F : Card B a) (i) :
    M.cross r (E.into i) (F.into i) = M.cross r E F := by
  unfold cross
  rw [← M.inPlug (E.ok.sup (F.ok_lock hr E.good)) i,Op.load_sup,F.plug_lock]
  rfl

theorem toll_pair (hr : B.sense r) (E F : Card B a) {f i : Socket s} (a : f.Apart i) :
    M.toll r E F = M.cross r (E.into f) (F.into i) - M.cost E.g - M.cost (F.full r) := by
  obtain ⟨k,rfl,rfl⟩ := from_pair a
  rw [← Card.into_into,← Card.into_into,M.cross_into hr]; rfl

/-- Compute with `E` in place and `F` on a fresh socket. -/
theorem toll_at (hr : B.sense r) (E F : Card B a) {i : Socket s} (u : E.On i.rangeᶜ) :
    M.toll r E F = M.delta E.g ((F.into i).lock r E.x) - M.cost (F.full r) := by
  obtain ⟨k,rk,lk⟩ := socket_split i
  unfold toll
  rw [← u.congr lk,← rk,← Card.into_into,M.cross_into hr]
  rfl

theorem toll_nonneg (hr : B.sense r) (E F : Card B a) : 0 ≤ M.toll r E F := by
  obtain ⟨f,i,a⟩ : ∃ f i : Socket s, f.Apart i := ⟨_,_,LR⟩
  rw [M.toll_pair hr _ _ a]
  have out := (E.on_into f).mono a
  have h := M.triangle (E.into f).ok ((F.into i).ok_lock hr (E.into f).good) out.1
  rw [(F.on_into i).cut_lock r out.2,M.full_into hr,
    show M.cost (E.into f).g = _ from M.inPlug E.ok f] at h
  unfold cross; linarith

theorem cross_comm (hr : B.sense r) (E F : Card B a) :
    M.cross r E F = M.cross r F E := by
  have dir (E F : Card B a) :
      M.Knows ⊤ (E.g ⊔ F.lock r E.x) (F.g ⊔ E.lock r F.x) := by
    have p := Knows.refl (M := M) (o := ⊤) (E.ok.sup (F.ok_lock hr E.good))
    refine p.snd.fst.both (p.fst.both ?_)
    simpa using p.snd.snd.neg
  exact sub_eq_zero.mp (vanish_top.mp ((dir E F).reciprocal (dir F E)))

theorem skew (hr : B.sense r) (E F : Card B a) :
    M.toll r E F - M.toll r F E = M.width r E - M.width r F := by
  rw [M.toll_pair hr E F LR,M.toll_pair hr F E LR.symm,M.cross_comm hr]
  unfold width; ring

theorem toll_into (hr : B.sense r) (E F : Card B a) (f) :
    M.toll r (E.into f) F = M.toll r E F := by
  have apart : ((L s).comp f).Apart (R s) := by
    intro x m
    obtain ⟨y,rfl⟩ := Socket.mem_range _ |>.mp m
    rw [Socket.comp_apply]; exact LR ((L s).mem _)
  rw [M.toll_pair hr _ _ LR,M.toll_pair hr _ _ apart,Card.into_into,
    show M.cost (E.into f).g = _ from M.inPlug E.ok f]

/-- Vanishing of toll persists upon strengthening the first guard. -/
theorem toll_shrink (hr : B.sense r) {E E' : Card B a} (p : M.Knows o E.g E'.g)
    (hx : E.x = E'.x) (F : Card B a) (z : o.Vanish (M.toll r E' F)) :
    o.Vanish (M.toll r E F) := by
  let q := (F.into (R s)).lock r (plug (L s) ⋆ₑ E'.x)
  have ok : B.Ok q := (F.into _).ok_lock hr (E'.good.inPlug _)
  let A := plug (L s) ▷ E.g
  let B' := plug (L s) ▷ E'.g
  have k : M.Knows o A B' := p.inPlug _
  have l : M.toll r E F ≤ M.toll r E' F + M.delta A B' := by
    unfold toll cross
    rw [← M.inPlug E.ok (L s),← M.inPlug E'.ok (L s),
      show (E.into (L s)).x = (E'.into (L s)).x by simp [Card.into,hx]]
    change M.delta A q - _ ≤ M.delta B' q - _ + M.delta A B'
    have d := M.delta_mono k.left (k.right.sup ok) le_sup_right
    rw [M.chain] at d
    linarith [M.shrink (k.left.sup k.right) ok le_sup_right]
  rtrop only [M.toll_nonneg hr E F,l,z,k.bill]

theorem legal_width :
    Legal (fun a (r : Sensor a) (_ : B.sense r) (E : Card B a) => M.width r E) := by
  change Legal (fun a (r : Sensor a) (hr : B.sense r) (E : Card B a) =>
    M.pay _ (E.ok_full hr) - M.pay _ E.ok)
  legal

theorem legal_toll :
    Legal (fun a (r : Sensor a) (_ : B.sense r) (E F : Card B a) => M.toll r E F) := by
  change Legal (fun a (r : Sensor a) (hr : B.sense r) (E F : Card B a) =>
    M.pay _ ((E.into (L s)).ok.sup ((F.into (R s)).ok_lock hr (E.into (L s)).good)) -
    M.pay _ E.ok - M.pay _ (F.ok_full hr))
  legal
