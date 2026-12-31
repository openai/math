module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Visor

/-!
# Tuning the return path

Driver criteria for Audits. From now on we work entirely on the
*positive* generic side, with a pickup at each endpoint year, to
return *negative* replies at actual armor via `output`. The Audits
will follow if the pickups are tuned on positive bare cuts after
each month (and the quoted tie is credible overall).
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

section

variable (h : t.Valid) (n : Mark p) (f : Hatch t G n.a) (b : Look t.slots n)

def chime : G.Spec (b.arm.curtain n.w.property d.emb) :=
  ((b.arm.tap ((h.valid n.a).holds _) n.w.property d.emb).comp
    (raise _ (t.Demb n.a b.cabin) n.w.property)).comp (f b.cabin)

def buzz : (Day d.emb n.w.property).Emb (b.arm.curtain n.w.property d.emb) :=
  (h.valid n.a).tapPlug n.w.property _ _

variable (pick : Pickup d.toPodium G) {X : B.N}

abbrev strikeAt (x : G.pred X) : (Day d.emb n.w.property).pred X :=
  strike d.R d.emb n.w.property (pick x)

def miss (x : G.pred X) : ℝ :=
  dist ((chime h n f b).sp x) (buzz h n b (strikeAt n pick x))

private def Receiver.badge (r : Receiver t M) (g : Console M.op G.op A) :
    Seal G A (r.table n) :=
  mark g r.firm (fun x => settle d.toPodium r.full (pick x)) n.w.property

end

variable {I : Type} (U : UFrame I)
variable (n : I → Mark p) (f : ∀ i, Hatch t G (n i).a)
variable (pick : I → Pickup d.toPodium G)

/-- Strike gap after pickup (in a single year). -/
def separation (n : Mark p) (pick : Pickup d.toPodium G)
    {X} (x y : G.pred X) : ℝ :=
  dist (strikeAt n pick x) (strikeAt n pick y)

variable {H N : WireSys B.N} {L : Type}

structure Tuned (inc : H.Emb G) : Prop where
  spec : EvSpec U.f pick
  dist {X} (x y : H.pred X) :
    Tendsto (fun i => separation (n i) (pick i) (inc x) (inc y)) U.f (𝓝 (dist x y))

structure Aligned (h : t.Valid) (inc : H.Emb G) (axis : L → N.Emb H) : Prop where
  reads (j) {X} (x : N.pred X) :
    ∀ᶠ i in U.f, ∀ b : Look t.slots (n i), b.End →
      (chime h _ (f i) b).sp (inc (axis j x)) =
        buzz h _ b (strikeAt (n i) (pick i) (inc (axis j x)))


variable {U n f pick} {add : H.Emb G} (r : Receiver t M) (g : Console M.op G.op A)

local notation "badges" => fun i => Receiver.badge (n i) (pick i) r g
local notation "menus" => fun i => r.menu g _ (f i)

private theorem tuned_carries (ha : Tuned U n pick add) :
    Carries U g add badges := by
  have e : (fun i => fun {X} x => settleEmb d.toPodium r.full (pick i (X := X) x)) =
      fun i {_} x => settle d.toPodium r.full (pick i x) := by
    funext i X x; exact settleEmb_apply ..
  exact mark_carries g r.firm (fun i => (n i).w.property)
    (e ▸ ha.spec.post (fun _ => (settleEmb d.toPodium r.full).spec))
    add ha.dist

variable [RankQuotients.{0}] {axis : L → N.Emb H}

private theorem tuned_encore
    (ha : Tuned U n pick add)
    (hb : Aligned U n f pick r.valid add axis)
    (gen : (⨆ j, (axis j).range).attain = ⊤) :
    Encore U add badges menus := by
  refine (tuned_carries r g ha).encore axis gen ?_
  intro z hz j X x
  apply tendsto_const_nhds.congr'
  filter_upwards [hb.reads j x] with i h
  exact (dist_eq_zero.mpr (h (z i) (hz i))).symm

theorem Receiver.regular
    {line : L → N.Emb G}
    (ha : Tuned U n pick (.id _))
    (hb : Aligned U n f pick r.valid (.id _) line)
    (gen : (⨆ j, (line j).range).attain = ⊤) :
    Audit r g U n f (fun _ => ()) (.id A.sys) (.id _) (fun i => r.send g _ (pick i)) :=
  audit_of_echoes
    ((tuned_encore r g ha hb gen).echoes g _ (fun _ _ _ => rfl) (tuned_carries r g ha)
      () (Eventually.of_forall fun _ => rfl))
    (quoteOK_refl ..)
    (fun _ _ _ => rfl)

variable (U n f pick)

structure Dim (h : t.Valid) (tip : G.Spec G) (rotor : N.Emb G) : Prop where
  weak (b : ∀ i, Look t.slots (n i)) {X} (x : N.pred X) :
    Tendsto (fun i => miss h _ (f i) (b i) (pick i) (rotor x)) U.f (𝓝 0)
  near (b : ∀ i, Look t.slots (n i)) {X} (x : N.pred X) :
    Tendsto (fun i => miss h _ (f i) (b i) (pick i) (tip.sp (rotor x))) U.f (𝓝 0)
  tie {X} (x : N.pred X) :
    Tendsto (fun i => separation (n i) (pick i) (rotor x) (tip.sp (rotor x))) U.f (𝓝 0)

variable {U n f pick}

omit [RankQuotients] in
private theorem dim_quotes
    {rotor : N.Emb G} {tip : G.Spec G}
    (h : Dim U n f pick r.valid tip rotor)
    (b : ∀ i, ((menus) i).Arm) {X} (x : N.pred X) :
    Quotes U (fun i => ((menus) i).test (b i)) (rotor x) (tip.sp (rotor x)) := by
  refine quotes_of_close _ _ (fun i => strikeAt (n i) (pick i) (rotor x)) (h.weak b x) ?_
  have : Tendsto (fun i =>
      miss r.valid _ (f i) (b i) (pick i) (tip.sp (rotor x)) +
      separation (n i) (pick i) (rotor x) (tip.sp (rotor x))) U.f (𝓝 (0+0)) :=
    (h.near b x).add (h.tie x)
  rw [add_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) ?_ this
  intro i
  change dist ((chime r.valid _ (f i) (b i)).sp (tip.sp (rotor x)))
    (buzz r.valid _ (b i) (strikeAt (n i) (pick i) (rotor x))) ≤ _
  unfold miss separation
  rw [← (buzz r.valid _ (b i)).dist_app (strikeAt (n i) (pick i) (rotor x))]
  exact dist_triangle_right ..

variable {AH : Stock B.N.op S} (j : Console M.op H.op AH) (res : G.Spec H)
variable (add)

abbrev extension : AH.sys.Emb A.sys :=
  j.full.liftEmb g.amp add.op

abbrev fuse : A.sys.Spec A.sys :=
  (extension add g j).spec.comp (g.full.liftSpec j.amp res.op)

omit [Wires.ExtensionKit] [GenericKit] [Serre.Available] [Brew] [Blend] [RankQuotients] in
theorem extension_shut (u) {X} (x : H.pred (M.bat u ⊗ₒ X)) :
    extension add g j (shut j u x) = shut g u (add x) :=
  Amplifier.liftEmb_close j.full g.amp add.op u (X := X.op) (H.toOp (M.bat u ⊗ₒ X) x)

omit [Wires.ExtensionKit] [GenericKit] [Serre.Available] [Brew] [Blend] [RankQuotients] in
theorem fuse_shut (u) {X} (x : G.pred (M.bat u ⊗ₒ X)) :
    (fuse add g j res).sp (shut g u x) = shut g u (add (res.sp x)) := by
  have : (g.full.liftSpec j.amp res.op).sp (shut g u x) = shut j u (res.sp x) :=
    Amplifier.liftSpec_close g.full j.amp res.op u (X := X.op) (G.toOp _ x)
  exact (congrArg (extension add g j).app this).trans (extension_shut ..)

variable {add}
variable {I' Θ : Type} {age : I → Θ}

theorem Receiver.thin {rotor : N.Emb G}
    (gen : (⨆ u, (axis u).range).attain = ⊤)
    (lock : Locking add res rotor)
    (hor : UFrame I') (piece : I' → UFrame I)
    (hjoin : ∀ p : I → Prop, (∀ᶠ m in hor.f, ∀ᶠ i in (piece m).f, p i) → ∀ᶠ i in U.f, p i)
    (ok : ∀ᶠ m in hor.f,
      Tuned (piece m) n pick add ∧ Aligned (piece m) n f pick r.valid add axis ∧
      ∃ θ, ∀ᶠ i in (piece m).f, age i = θ)
    (dim : Dim U n f pick r.valid (add.spec.comp res) rotor) :
    Audit r g U n f age (extension add g j) (fuse add g j res) (fun i => r.send g _ (pick i)) := by
  have goods : ∀ᶠ m in hor.f,
      Encore (piece m) add badges menus ∧
      Echoes (piece m) age (extension add g j) badges menus := by
    filter_upwards [ok] with _ h
    obtain ⟨ha,hb,θ,hage⟩ := h
    have en := tuned_encore r g ha hb gen
    exact ⟨en, en.echoes j _ (fun u _ => extension_shut add g j u) (tuned_carries r g ha) θ hage⟩
  refine audit_of_echoes (q := add.spec.comp res)
    (Echoes.combine hjoin (goods.mono fun _ h => h.2)) ?_
    (fun u _ => fuse_shut add g j res u)
  constructor
  intro b X x
  have ga : Gain U add (fun i => ((menus) i).test (b i)) := by
    intro _ x y s hs
    exact hjoin _ (goods.mono fun _ h => h.1.gain b x y hs)
  exact ga.requote res rotor lock (dim_quotes r g dim b) x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
