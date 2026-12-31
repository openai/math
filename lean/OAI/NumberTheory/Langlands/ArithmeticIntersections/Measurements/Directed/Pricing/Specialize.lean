module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Job
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Agent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Shift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ShiftPower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.FiniteArrowSums
import OAI.NumberTheory.Langlands.AbelRat

/-!
# Specializing the plays

Specialization proofs for voucher extraction (`D:compare`). The
assumptions on Shift give exact compatibility of the ordinary matrix
gates, specialization of directed panels, and (importantly) also
lifting of directed panels. We only need lifts up to twins: with our
convention that a free budget is only required eventually, an
exceptional nonintegral gate might not have a literal lift.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C]
variable {D : Tensor.OnStamp (Tensor.stamp C)} {k : Kit C} {k' : Kit D.cat} (φ : Shift k k')

namespace Send

variable {X Y : C}

/-- Preservation of box bases. -/
lemma incl (x : Box) (i : x.Ix) :
    φ.map (x.incl C i) = x.incl D.cat i := by
  induction x with
  | zero => exact Empty.elim i
  | one => exact φ.map_id _
  | sum x y a b =>
    rcases i with i|i
    · exact (φ.map_seq ..).trans (congrArg₂ Mor.seq (a i) (φ.map_inl ..))
    · exact (φ.map_seq ..).trans (congrArg₂ Mor.seq (b i) (φ.map_inr ..))
  | prod x y a b =>
    exact (φ.map_seq ..).trans (congrArg₂ Mor.seq
      (congrArg IsoA.inv (φ.strict.iso_lunit _))
      ((φ.map_tensor ..).trans (congrArg₂ tMap (a _) (b _))))

lemma proj (x : Box) (i : x.Ix) :
    φ.map (x.proj C i) = x.proj D.cat i := by
  apply (x.basis D.cat).ext_out
  intro j
  change x.incl D.cat j ≫ₐ _ = _
  erw [← incl φ, ← φ.map_seq]
  by_cases h : j = i
  · subst j
    exact (congrArg φ.map ((x.basis C).diag i)).trans
      ((φ.map_id _).trans ((x.basis D.cat).diag i).symm)
  · exact (congrArg φ.map ((x.basis C).off h)).trans
      (φ.map_zero.trans ((x.basis D.cat).off h).symm)

lemma mat [QLinear C] [QLinear D.cat] (x y : Box) (M) :
    φ.map (x.mat C y M) = x.mat D.cat y M := by
  apply (Box.eq_mat_iff ..).mpr
  intro j i
  erw [← incl φ, ← proj φ, ← φ.map_seq, ← φ.map_seq, Box.mat_spec]
  exact (φ.strict.func.map_qsmul ..).trans (congrArg (_ • ·) (φ.map_id _))

private lemma join (d : Pole) (X A Y B : C) :
    φ.strict.iso (d.join X A Y B) = d.join (C := D.cat) X A Y B := by
  cases d
  · exact φ.strict.iso_refl _
  · exact φ.strict.iso_interchange ..

lemma jackOne (d : Pole) :
    φ.map (Jack.one d) = Jack.one (C := D.cat) d := by
  cases d
  · exact congrArg IsoA.inv (φ.strict.iso_lunit _)
  · exact φ.map_lunit _

variable {X' Y' A A' : C}

lemma pair {d} (x : Jack d X Y A) (y : Jack d X' Y' A') :
    φ.map (x.pair y) = Jack.pair (C := D.cat) (d := d) (X := X) (Y := Y) (A := A)
      (X' := X') (Y' := Y') (A' := A') (φ.map x) (φ.map y) := by
  erw [Jack.pair, Jack.pair, φ.map_seq, φ.map_seq, φ.map_tensor, ← join φ, ← join φ]
  rfl

lemma attach (f) (x : Jack .send X Y A) (y : Jack .take X' Y' A') :
    φ.map (Jack.attach f x y) =
      Jack.attach (C := D.cat) (φ.map f) (φ.map x) (φ.map y) := by
  simp only [Jack.attach, φ.map_seq, φ.map_tensor, φ.map_id, φ.map_assoc, φ.map_braid]

include φ in
lemma tank (t : Timer I) (x : Tank I C) :
    x.Valid t k ↔ x.Valid (C := D.cat) t k' := by
  have r : k'.rank = k.rank := funext φ.rank
  have p : k'.fits = k.fits := funext φ.fits
  unfold Tank.Valid
  constructor
  · rintro ⟨s,b⟩
    constructor
    · unfold Sized; rw [r]; exact s
    · unfold Stable; rw [p]; exact b
  · rintro ⟨s,b⟩
    constructor
    · unfold Sized; rw [← r]; exact s
    · unfold Stable; rw [← p]; exact b

end Send

variable {L : Label I} {H : Type} {d : Pole} {A B : I → C} {t : Timer I}

abbrev Offer.shift (x : Offer C H L) : Offer D.cat H L :=
  ⟨x.toTray,fun i l => φ.map (x.run i l)⟩

abbrev Probe.shift (x : Probe H d L A) : Probe (C := D.cat) H d L A :=
  ⟨x.toTray,fun i l => φ.map (x.run i l)⟩

lemma Offer.total_shift (x : Offer C H L) :
    (fun i => φ.map (x.total i)) = (x.shift φ).total :=
  funext fun _ => φ.strict.func.map_finsum _

lemma Offer.shift_one :
    (Offer.one (H := H) (L := L)).shift φ = .one :=
  congrArg (mk _) (funext fun _ => funext fun _ => φ.map_id _)

lemma Probe.shift_one :
    (Probe.one (H := H) (d := d) (L := L)).shift φ = .one :=
  congrArg (mk _) (funext fun _ => funext fun _ => Send.jackOne ..)

lemma shift_gate [QLinear C] [QLinear D.cat] {S} (a : Gate S L) (r : H × ℝ) :
    (a.offer C r).shift φ = a.offer D.cat r :=
  congrArg (Offer.mk _) (funext fun _ => funext fun _ => Send.mat ..)

lemma Offer.shift_pair (x y : Offer C H L) :
    (x.pair y).shift φ = (x.shift φ).pair (y.shift φ) :=
  congrArg (mk _) (funext fun _ => funext fun _ => φ.map_tensor ..)

lemma Probe.shift_pair (x : Probe H d L A) (y : Probe H d L B) :
    (x.pair y).shift φ = (x.shift φ).pair (y.shift φ) :=
  congrArg (mk _) (funext fun _ => funext fun _ => Send.pair ..)

lemma shift_parcel (t : Timer I) (P Q : Ports C)
    {K : Type} [Finite K] (f : K → Mor P.obj Q.obj)
    (x : Probe H .send L (cable t P)) (y) :
    (parcel t P Q f x y).shift φ = parcel (C := D.cat) t P Q (φ.map ∘ f) (x.shift φ) (y.shift φ) :=
  congrArg (Offer.mk _) (funext fun i => funext fun l =>
    (Send.attach ..).trans
      (congrArg (Jack.attach · _ _) (φ.map_powEntries P Q (phase t i) f l.2)))

abbrev Palm.shift (p : Palm d L A) : Palm (C := D.cat) d L A :=
  ⟨p.src,p.tgt,p.rate,fun i l => φ.map (p.run i l)⟩

lemma Palm.Valid.shift {p : Palm d L A} (h : p.Valid t k) :
    (p.shift φ).Valid t k' :=
  ⟨(Send.tank φ ..).mp h.src,(Send.tank φ ..).mp h.tgt,h.rate,
    h.free.mono fun _ g _ => φ.free (g _)⟩

lemma Panel.shift {P : Ports C} {x : Probe H d L (cable t P)} (h : Panel t k P x) :
    Panel (C := D.cat) t k' P (x.shift φ) := by
  induction P using Ports.induction with
  | one => rw [h.as_one,Probe.shift_one]; exact one
  | leaf =>
    obtain ⟨_,hp,rfl⟩ := h.as_leaf
    exact leaf _ _ _ (hp.shift φ)
  | pair _ _ a b =>
    obtain ⟨_,_,p,q,rfl⟩ := h.as_pair
    rw [Probe.shift_pair]
    exact (a p).pair (b q)

variable [QLinear D.cat] [Zero H] {w : World I D.cat H}

set_option backward.isDefEq.respectTransparency.types false in
/-- Lift of a palm up to twin. -/
lemma Palm.Valid.unshift (φ : Shift k w.k)
    {p : Palm (C := D.cat) d L A} (h : p.Valid w.t w.k) (s c) :
    ∃ q : Palm d L A, q.Valid w.t k ∧ (p.place s c).Same w ((q.place s c).shift φ) := by
  have : ∀ i l, ∃ f, k.Free f ∧ (w.k.Free (p.run i l) → φ.map f = p.run i l) := by
    intro i l
    by_cases a : w.k.Free (p.run i l)
    · obtain ⟨_,g,e⟩ := φ.lift a
      exact ⟨_,g,fun _ => e⟩
    · exact ⟨0,k.free_zero ..,fun b => (a b).elim⟩
  choose f g e using this
  have legal := h.legal (H := H) s c
  refine ⟨⟨p.src,p.tgt,p.rate,f⟩,⟨(Send.tank φ ..).mpr h.src,(Send.tank φ ..).mpr h.tgt,
    h.rate,.of_forall g⟩,rfl,.refl legal.src,.refl legal.tgt,?_⟩
  filter_upwards [h.free] with i hk l
  change Jack.Tie _ (aid _) (aid _) (p.run i l) (φ.map (f i l))
  rw [e i l (hk l)]
  exact .refl _

lemma Panel.unshift (φ : Shift k w.k) {P : Ports D.cat} {x : Probe H d L (cable w.t P)}
    (h : Panel w.t w.k P x) :
    ∃ y, Panel w.t k P y ∧ x.Same w (y.shift φ) := by
  induction P using Ports.induction with
  | one =>
    refine ⟨_,one,?_⟩
    erw [h.as_one,Probe.shift_one]
    exact one.legal.same
  | leaf X s c =>
    obtain ⟨_,hp,rfl⟩ := h.as_leaf
    obtain ⟨_,hq,t⟩ := hp.unshift φ s c
    exact ⟨_,leaf _ _ _ hq,t⟩
  | pair _ _ a b =>
    obtain ⟨_,_,g,k,rfl⟩ := h.as_pair
    obtain ⟨_,p,s⟩ := a g
    obtain ⟨_,q,t⟩ := b k
    refine ⟨_,p.pair q,?_⟩
    erw [Probe.shift_pair]
    exact s.pair t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
