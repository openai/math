module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Prep
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Task
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Display

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag Filter
universe u

variable [Pen.FamilyService] [SeatTheory.{u}] [MixedTheory.{u}] [LiftTheory.{u}]

section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
variable {W D : Coh} [W.Here] [D.Here] [D.Linear KB]
variable {S : GoodSet} {G : QGroup} {T : Tower} [T.Laws]
variable {L : Joint U W D} [Shifted L]
variable {i : W.Map D} {Φ : CoreAction W G} [Φ.Optimal]
variable {old : PhaseRF W S G → Prop} {new : PhaseRF D S G → Prop}

theorem assemble
    (ability : Ability L.toUltra i Φ old new)
    {x : ℕ} {K : ZSeq G ι → Pen T D.C} {A : HMat ℕ → Part L}
    (anchor : Anchor x K A) {c : ι → ℝ} (hc : Tendsto c U atTop)
    (boost : ∀ {u : HMat ℕ}, u.Width {x} → Boost Φ c (A u) (fun z => (K z).obj u)) :
    ∃ o : Output W D S G T, o.Valid i old new x ∧
      ∀ {y H g}, PairInput L x K y H g → o.Mixes old x y H g := by
  -- Neutral comparison.
  obtain ⟨J, hJ, obj, map⟩ := SeatTheory.neutral anchor
  -- A sound loom per slot.
  obtain ⟨spool, valid, line⟩ := ability c hc
  let loom (F : PhaseRF W S G) (B : Box) (P : Profile G) (w : ℝ) :=
    (spool F B P w).loom Φ c (i.c.ob (F.PS B P w)) F.fam.ρ P
  have sound F B P w hf hb hp : (loom F B P w).Sound :=
    LiftTheory.sound (valid F B P w hf hb hp)
  -- Renew at every width.
  have renewOne (u : HMat ℕ) (hu : u.Width {x}) :
      ∃ r, Event i old new (J.obj u) (u.diagonal x) r ∧
        ∀ F B P w, old F → P ≤ B.profile → F.Test P →
          ∃ X, Layer i (J.obj u) (u.diagonal x) F (r F) B P w X ∧
            (loom F B P w).lifts (A u) (fun z => (K z).obj u) X := by
    obtain ⟨s, hs⟩ := (boost hu).exists_displays
    have h₁ := anchor.unary 1
    have rank : D.r ((K 1).obj u) = 1 := (h₁.family.r (h₁.mem hu)).trans anchor.rank
    have e : J.obj u = s.shadow.b.tgt :=
      (congrFun obj u).trans hs.shadow_same.eq.symm
    rw [e]
    obtain ⟨r, event, allSlots⟩ := line _ _ _ _ (hs.lineInput (anchor.semi hu) rank)
    refine ⟨r, event, ?_⟩
    intro F B P w hf hb hp
    obtain ⟨x, hx, t, thread⟩ := allSlots F B P w hf hb hp
    exact ⟨x.tgt, hx, s, t, x, hs, thread, rfl⟩
  have : Nonempty (PhaseRF W S G → PhaseRF D S G) := ⟨(renewOne 0 .zero).choose⟩
  choose! renew event layer using renewOne
  -- Seat pencils, choosing objects from renewal.
  have penOne (F B P w) (hf : old F) (hb : P ≤ Box.profile B) (hp : F.Test P) :
      ∃ pen, OnLayer i x J F (fun u => renew u F) B P w pen ∧
        (loom F B P w).Seated x K A pen := by
    choose! X layers lift using fun u hu => layer u hu F B P w hf hb hp
    obtain ⟨pen, seat, eq⟩ :=
      SeatTheory.seat anchor (sound F B P w hf hb hp) X (lift _)
    refine ⟨pen, ⟨seat.unary, ?_, ?_⟩, seat⟩
    · intro u hu
      rw [eq]
      exact layers u hu
    · intro u v hu hv s hs
      rw [seat.map hu hv hs, map hu hv hs, ← i.eta_ob]
      rfl
  have : Nonempty (Pen T D.C) := ⟨J⟩
  choose! pen onLayer seated using penOne
  refine ⟨⟨J, renew, pen⟩, ⟨hJ, event _, ?_⟩, ?_⟩
  · intro F hf B P hp hb w
    exact onLayer F B P w hf hb hp
  -- Mixed degrees.
  · intro y H g pair
    constructor
    intro F hf B P hp hb w
    exact MixedTheory.mixed anchor (sound F B P w hf hb hp)
      (seated F B P w hf hb hp) pair

theorem extension [PrepTheory.{u}] (pad : Φ.PadSupply)
    (ability : Ability L.toUltra i Φ old new) :
    Extension T L i Φ old new := by
  intro x K h
  obtain ⟨K', A, anchor, ⟨c, hc, boost⟩, preserve⟩ := PrepTheory.prepare pad h
  obtain ⟨o, valid, mixes⟩ := assemble ability anchor hc boost
  exact ⟨o, valid, fun p => mixes (preserve p)⟩

end

public theorem extensionTheory
    [PrepTheory.{u}] [AbilityTheory.{u}] :
    ExtensionTheory.{u} where
  extension L _ i _ _ _ R _ pad T _ := by
    let : Shifted L := ⟨(L.place none).toLines⟩
    intro x K h
    exact extension (T := T) pad (AbilityTheory.ability L i R) h

end OAI.NumberTheory.BSD.RADCOM.Renew
