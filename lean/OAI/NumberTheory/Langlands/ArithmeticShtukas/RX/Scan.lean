module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Audit
public import OAI.NumberTheory.Langlands.WireSys.Junction.RelaySpec
public import OAI.NumberTheory.Langlands.RankQuot

/-!
Consumer inference through arbitrary allowed cabin readings. In particular
the old active eyes land via a genuine junction, and larger-source
tickets reducing to legacy obey that very junction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
open scoped Ac
open LatticeModifications Filter _root_.Topology Display Showroom WireSys Low Diagonal

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes} {d : Place.Actual B p} {t : Timbral d}
variable {S : Store.{0}} {J : ChartBook S} {M : PackOn J B.N}
variable {G : WireSys B.N} {A : Stock B.N.op S}

variable (r : Receiver t M) (g : Console M.op G.op A)

/-- Paint and then read (even on a disallowed arm). -/
def Receiver.signal (n : Mark p) (f : Hatch t G n.a) (C : Cabin)
    (b : Arm t.slots n.a C.V) : A.sys.Spec (glass t n C b) :=
  (rinse r.valid n C b).comp (r.paint g n f C)

variable {I Θ : Type} (U : UFrame I)
variable (n : I → Mark p) (f : ∀ i, Hatch t G (n i).a)
variable (age : I → Θ)
variable {L : WireSys B.N.op} (inc : L.Emb A.sys)
variable (tip : A.sys.Spec A.sys) (s : ∀ i, Response d A.sys (n i))
variable (c : I → Cabin) (b : ∀ i, Arm t.slots (n i).a (c i).V)

/-- Diagnostic readings. -/
def Receiver.scan {O : WireSys B.N.op} (pick : O.Junction (fun _ : Θ => L)) :
    O.Junction (fun i => glass t (n i) (c i) (b i)) :=
  pick.relaySpec U age (fun i => (r.signal g (n i) (f i) (c i) (b i)).comp inc.spec)

variable {r g U n f age inc tip s}


namespace Audit

variable (h : Audit r g U n f age inc tip s)
variable (hb : ∀ᶠ i in U.f, (n i).Allows (b i))

include hb in
private theorem repair :
    ∃ a : ∀ i, Arm t.slots (n i).a (c i).V,
      (∀ i, (n i).Allows (a i)) ∧ (∀ᶠ i in U.f, a i = b i) ∧
      (∀ i, Endpoint (b i) → Endpoint (a i)) := by
  classical
  refine ⟨fun i => if (n i).Allows (b i) then b i else .ep (fun _ => (n i).z),
    ?_, hb.mono (fun _ hi => ite_eq_left hi), ?_⟩
  · intro i
    dsimp only
    split
    · assumption
    · exact (n i).allows_ep _ _ (Eventually.of_forall fun _ => (n i).orbit_self)
  · intro i e
    dsimp only
    split
    · exact e
    · exact ⟨_,rfl⟩

include h hb

local notation:max "sig" i:max => r.signal g (n i) (f i) (c i) (b i)

theorem dist_signal {X} (x y : Θ → L.pred X) {u : ℝ}
    (hu : Tendsto (fun i => dist (x (age i)) (y (age i))) U.f (𝓝 u)) :
    Tendsto (fun i => dist ((sig i).sp (inc (x (age i)))) ((sig i).sp (inc (y (age i)))))
      U.f (𝓝 u) := by
  obtain ⟨a,ha,e,_⟩ := repair c b hb
  have H := hu.sub (h.loss (fun i => ⟨c i,a i,ha i⟩) x y)
  simp only [lossAt, Emb.dist_app, sub_sub_cancel, sub_zero] at H
  exact H.congr' (e.mono fun i hi => by dsimp only; rw [← hi]; rfl)

theorem quote_signal {X} (x : A.sys.pred X) :
    Tendsto (fun i => dist ((sig i).sp x) ((sig i).sp (tip.sp x))) U.f (𝓝 0) := by
  obtain ⟨a,ha,e,_⟩ := repair c b hb
  exact (h.requote (fun i => ⟨c i,a i,ha i⟩) x).congr'
    (e.mono fun i hi => by dsimp only; rw [← hi]; rfl)

theorem ep_signal (ep : ∀ i, Endpoint (b i)) {X} (x : Θ → L.pred X) :
    Tendsto (fun i =>
      let y := inc (x (age i))
      dist ((sig i).sp y) (fill r.valid (n i) (c i) (b i) ((s i).get y))) U.f (𝓝 0) := by
  obtain ⟨a,ha,e,he⟩ := repair c b hb
  exact (h.atEnd (fun i => ⟨c i,a i,ha i⟩) (fun i => he i (ep i)) x).congr'
    (e.mono fun i hi => by dsimp only; rw [← hi]; rfl)

theorem scan_valid [RankQuotients.{0}]
    {O : WireSys B.N.op} {pick : O.Junction (fun _ : Θ => L)}
    {T : UFrame Θ} (hpick : pick.Valid T) (hage : Tendsto age U.f T.f) :
    (r.scan g U n f age inc c b pick).Valid U :=
  hpick.relaySpec _ hage fun hx hy =>
    h.dist_signal c b hb _ _ ((hpick.tendsto_dist hx hy).comp hage)

variable {O : WireSys B.N.op} {pick : O.Junction (fun _ : Θ => L)}

theorem quote_rel {X} {y : O.pred X} {p}
    (hp : pick.rel y (fun _ => p)) (x : A.sys.pred X) (he : tip.sp x = inc p) :
    (r.scan g U n f age inc c b pick).rel y (fun i => (sig i).sp x) :=
  ⟨_, hp, (h.quote_signal c b hb x).congr fun i => by rw [he, dist_comm]; rfl⟩

theorem ep_rel (ep : ∀ i, Endpoint (b i)) {X} {y : O.pred X}
    {x} (hx : pick.rel y x) :
    (r.scan g U n f age inc c b pick).rel y (fun i =>
      fill r.valid (n i) (c i) (b i) ((s i).get (inc (x (age i))))) :=
  ⟨_, hx, h.ep_signal c b hb ep x⟩

end Audit

theorem Receiver.scan_rel
    {O : WireSys B.N.op} {pick : O.Junction (fun _ : Θ => L)}
    {X} {y : O.pred X} {x} (hx : pick.rel y x) :
    (r.scan g U n f age inc c b pick).rel y
      (fun i => (r.signal g (n i) (f i) (c i) (b i)).sp (inc (x (age i)))) :=
  pick.relaySpec_rel _ _ hx

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
