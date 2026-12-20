module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Floor
import OAI.NumberTheory.HeckeWeil.T.Score.Flux
import OAI.NumberTheory.HeckeWeil.T.Score.Reindex

/-!
# Layout identity trick

Trade a card for its layout identity, at a bounded extra cost relative to
raw quotes if the raw identity quote is itself bounded.

This is important for having **finite real excess** on the full domain.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.HeckeWeil.T.Gen

variable {K : Type} [Field K] {C : Tariff K} {R : Type} [Finite R]

lemma pin_socket_bound [ScoreAPI] (na : ¬ C.arch) (P : Price Site C)
    {V : View Plane R} (hv : V.Separates) (z g : Gen K R) :
    pin P z g ≤ ask P (socket hv z) + ask P (socket hv g) := by
  let := C.full_of_nonarch na
  rw [← ask_prod]
  let p := (socket hv z).prod (socket hv g)
  let d := traceProd z g
  let B : Set p.X := {x | x.1.1 = x.2.1}
  let f (x : p.X) : d.X := (x.1.2,x.2.2)
  have box : Box (p.view.map (cloud 1)) B := by
    intro x h
    refine hv (fun q => ?_)
    obtain ⟨y,e,r⟩ := h (cloud 1 q)
    have e' : y.1.1 = y.2.1 := e
    exact (V.equivalence q).trans ((r q rfl).1.1) (by rw [e']; exact (V.equivalence q).symm ((r q rfl).2.1))
  let U := B.indicator (p.T ((),()))
  have push : View.push f U = d.T () := by
    let := Fintype.ofFinite R
    funext y
    let e : R × R ≃ {x // f x = y} :=
      ⟨fun x => ⟨((x.1,y.1),(x.2,y.2)), rfl⟩,
        fun x => (x.val.1.1,x.val.2.1), fun _ => rfl,
        fun x => Subtype.ext (Prod.ext
          (Prod.ext rfl (congrArg (fun v : d.X => v.1) x.property.symm))
          (Prod.ext rfl (congrArg (fun v : d.X => v.2) x.property.symm)))⟩
    let := Fintype.ofEquiv _ e
    rw [View.push, finsum_eq_sum_of_fintype, ← e.sum_comp, Fintype.sum_prod_type]
    simp only [U, Set.indicator_apply, B, Set.mem_ofPred_eq]
    change (∑ r, ∑ s, if r = s then z.T r y.1 * g.T s y.2 else 0) =
      ∑ᶠ r, z.T r y.1 * g.T r y.2
    simp [finsum_eq_sum_of_fintype]
  have le : (d.view.map (cloud 1)).comap f ≤ p.view.map (cloud 1) :=
    fun _ _ _ h q e => ⟨(h q e).1.2,(h q e).2.2⟩
  change P.score (d.view.map (cloud 1)) d.s (d.T ()) ≤ _
  rw [← push, ← P.sc_comap (d.hs.map _)]
  have h := (P.flux_ultra na le).score (p.hs.map _) U
  rw [WithBot.coe_zero,add_zero] at h
  exact h.trans (P.score_box (p.sep.map _) (p.hs.map _) _ box)

@[instance_reducible] def openRow (g : Gen K R) :=
  socket (View.separates_atom 0 R) g

variable [ScoreAPI]

lemma pin_wire_left [C.Full] (P : Price Site C) (g : Gen K R) :
    pin P (wire K R 0) g = ask P g.openRow := by
  let := Fintype.ofFinite R
  rw [pin_eq]
  refine ask_iso P (e := Equiv.refl (R × g.X))
    ⟨fun _ _ _ => .rfl, fun _ => zero_add _, ?_⟩
  rintro _ ⟨r,x⟩
  change (∑ᶠ i, (1 : Matrix R R K) i r * g.T i x) = g.T r x
  simp [finsum_eq_sum_of_fintype, Matrix.one_apply]

lemma pin_attach_left [C.Full] (P : Price Site C) (w : Gen K Unit) (z g : Gen K R) :
    pin P (attach w z) g = ask P w + pin P z g := by
  let := Fintype.ofFinite R
  rw [pin_eq, pin_eq, ← ask_prod]
  refine ask_iso P (e := Equiv.prodAssoc ..)
    ⟨fun _ _ _ => and_assoc, fun _ => add_assoc .., ?_⟩
  rintro _ ⟨⟨x,y⟩,u⟩
  change (∑ᶠ i, (w.T () x * z.T i y) * g.T i u) =
    w.T () x * ∑ᶠ i, z.T i y * g.T i u
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, mul_assoc]

lemma cheaper_open (na : ¬ C.arch) (g : Gen K R) :
    Cheaper C g (attach g.openRow (wire K R 0)) 0 := by
  let := C.full_of_nonarch na
  intro P z
  rw [WithBot.coe_zero, add_zero, pin_comm P z (attach ..),
    pin_attach_left, pin_wire_left, add_comm]
  exact pin_socket_bound na P _ z g

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable {g : I → Card K D L} {z : I → Gen K Unit}

omit [CharZero K] in
lemma Caged.openRow {u : Ultrafilter I} {R : Type} [Finite R]
    {g : I → Gen K R} (hg : Caged u g) : Caged u (fun i => (g i).openRow) :=
  (caged_const (Gen.wire K R 0)).prod hg

omit [CharZero K] in
lemma Caged.attach {u : Ultrafilter I}
    (hz : Caged u z) (hg : Caged u g) : Caged u (fun i => Gen.attach (z i) (g i)) :=
  hz.prod hg

omit [CharZero K] [Field K] in
lemma Caged.blank {u : Ultrafilter I} (hz : Caged u z) (D : Decor τ) :
    Caged u (fun i => D.blank (z i)) := hz

lemma Caged.pile_attach (hz : Caged S.u z) (hg : Caged S.u g) :
    (hz.attach hg).pile = (hz.blank D).pile * hg.pile :=
  ((hz.blank D).mul hg).pile_rename (.left _)

def Pile.wire (S : Setup K I) (D : Decor τ) (L : Layout τ) : Pile S D :=
  (caged_idCard K S.u D L).pile

lemma Pile.live_wire : (Pile.wire S D L).Live := live_idCard ..

variable [ScoreAPI]

lemma Hand.price_wire (F : Hand s D) (L : Layout τ) :
    F.price (Pile.wire S D L) = ↑(F.tax L) := F.val_tax L

lemma Spec.open_bound (s : Spec S) (g : I → Card K D L) :
    s.ask (fun i => (g i).openRow) ≤ ↑((s.raw D).tax L) + s.ordinary D g := by
  rw [← Hand.val_tax]
  change _ ≤ s.ordinary D (fun _ => D.idCard K L) + _
  rw [ordinary, ordinary, ← Money.bill_add]
  refine Money.bill_mono (Eventually.of_forall fun t => ?_)
  rw [← Gen.pin_wire_left]
  exact Gen.pin_socket_bound (S.na _) _ (D.view_sep L) _ _

namespace Hand

variable (E : Hand s D)

lemma val_upper (hg : Caged S.u g) :
    E.val g ≤ s.ordinary D g + ↑((s.raw D).tax L + E.tax L) := by
  refine (E.cheaper_zero hg (hg.openRow.attach (caged_idCard ..))
    (Eventually.of_forall fun _ => Gen.cheaper_open (S.na _) _)).trans ?_
  rw [E.val_attach hg.openRow (caged_idCard ..), val_tax, WithBot.coe_add,
    ← add_assoc, add_comm (s.ordinary D g)]
  exact add_le_add (s.open_bound g) le_rfl

variable (a : ℝ)

lemma swap_attach (hz : Caged S.u z) (hg : Caged S.u g)
    {v : Money s.u} (h : s.ask z = ↑v) :
    E.Swap a (hz.attach hg).pile hg.pile v ∧
    E.Swap a hg.pile (hz.attach hg).pile (-v) := by
  rw [hz.pile_attach hg]
  exact E.swap_drop a ⟨_,hz.blank D,rfl⟩ ((E.val_blank hz).trans h) _

lemma swap_wire_card (hg : Caged S.u g) {v : Money s.u} (h : s.ordinary D g = ↑v) :
    E.Swap a hg.pile (Pile.wire S D L) ((s.raw D).tax L + v) := by
  have p := E.swap_cheaper a hg (hg.openRow.attach (caged_idCard K S.u D L))
    (c := fun _ => 0) (Eventually.of_forall fun _ => Gen.cheaper_open (S.na _) _)
  rw [Spec.mkMoney_const, map_zero] at p
  have lg := ((s.raw D).ne_bot hg).mp (fun e => WithBot.coe_ne_bot (h.symm.trans e))

  have l : Live S.u (fun i => (g i).openRow) :=
    lg.mono fun _ hi => (Gen.socket_ne_iff ..).mpr hi
  obtain ⟨w,e⟩ := WithBot.ne_bot_iff_exists.mp (s.ask_ne_bot.mpr l)
  refine (p.trans (E.swap_attach a hg.openRow (caged_idCard ..) e.symm).1).mono ?_
  rw [zero_add, ← WithBot.coe_le_coe, e, WithBot.coe_add, ← h]
  exact s.open_bound g

lemma swap_wire (x : Pile S D) {v : Money s.u} (h : (s.raw D).price x = ↑v) :
    ∃ L, E.Swap a x (Pile.wire S D L) ((s.raw D).tax L + v) := by
  cases x using Pile.ind with
  | mk g =>
    refine ⟨g.lay, ?_⟩
    simpa only [zero_add] using
      (E.swap_erase a g.pile).1.trans (E.swap_wire_card a g.caged h)

end Hand

omit [ScoreAPI] in
lemma Caged.pile_iso {h : I → Card K D L} (hg : Caged S.u g) (hh : Caged S.u h)
    (p : ∀ᶠ i in S.u, ∃ e, Gen.Iso (g i) (h i) e) :
    hg.pile = hh.pile := by
  refine Scroll.Rel.pile ⟨.refl _, p.mono ?_⟩
  rintro i ⟨e,hi⟩
  exact ⟨e,hi.rel,hi.s,hi.tensor,fun _ => rfl⟩

namespace Pile

omit [ScoreAPI]

lemma wire_append (L M : Layout τ) :
    wire S D (L ++ₗ M) = wire S D L * wire S D M :=
  ((Caged.pile_iso ((caged_idCard K S.u D L).mul (caged_idCard K S.u D M))
    (caged_idCard ..) (Eventually.of_forall fun _ => ⟨_, D.iso_idCard ..⟩))).symm

lemma wire_rename {M : Layout τ} (e : Hom L M) : wire S D L = wire S D M := by
  rw [wire, ← (caged_idCard K S.u D L).pile_rename e]
  exact ((caged_idCard ..).rename e).pile_iso (caged_idCard K S.u D M)
    (Eventually.of_forall fun _ => ⟨_, Gen.iso_wire (e.relabel D.alpha) 0⟩)

lemma wire_empty : wire S D empty = 1 := rfl

lemma wire_join {ι : Type} [Fintype ι] (L : ι → Layout τ) :
    wire S D (Layout.join L) = ∏ i, wire S D (L i) := by
  induction n : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h _ ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      let e : Hom (Layout.join L) empty :=
        ⟨.equivOfIsEmpty _ _,fun i => isEmptyElim i.1⟩
      rw [Fintype.prod_empty, wire_rename e, wire_empty]
    | inr h =>
      obtain ⟨j⟩ := h
      rw [← wire_rename (Scroll.fuse L j), wire_append, Scroll.prod_split j]
      rw [ih _ ?_ _ rfl]
      rw [← n]; exact Fintype.card_subtype_lt (x := j) (not_not.mpr rfl)

lemma wire_slots (L : Layout τ) :
    wire S D L = ∏ i, wire S D (Layout.one (L.tag i)) := by
  let e : Hom (Layout.join (fun i => Layout.one (L.tag i))) L :=
    ⟨⟨fun i => i.1, fun i => ⟨i,()⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
  exact (wire_rename e).symm.trans (wire_join _)

end Pile

lemma Hand.tax_slots (F : Hand s D) (L : Layout τ) :
    F.tax L = ∑ i, F.tax (Layout.one (L.tag i)) := by
  apply WithBot.coe_injective
  rw [← price_wire, Pile.wire_slots, price_prod]
  simp [price_wire, WithBot.coe_sum]

end OAI.NumberTheory.BSD.RADCOM.Stamp
