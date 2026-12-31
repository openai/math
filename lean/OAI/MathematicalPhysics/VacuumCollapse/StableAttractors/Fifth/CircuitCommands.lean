module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Witness composition

`HasSupply.sub`, `HasBank.sub` to restrict a plug acknowledgment
to a sublayout with `Stores`. `Stores.left`, `.right`, `.item` for
unions/assembly; `.sub`, `.extends`, etc.

`Cert.cover` certifies a layout from a cover of its oscillator
cuts. Special cases `.union`, `.assemble`, `.empty`.
Also works one zone at a time (`PlugCert` and `StoresFor`).

The argument uses locality of ownership; propagation and firing
theorems are separate.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open Ep (K Designed)

variable {l k : ℋ Layout} {z : Zone} {w v u : ℋ Witness}
variable {s : ℋ Socket} {r : ℋ Run}

namespace CutOf

theorem gives (h : CutOf z l s) : Ev (s ∈ l.gives) :=
  Ev.mono h fun e => e.1

theorem mono (h : CutOf z l s) (hl : Ev (l ≤ k)) : CutOf z k s := by
  evt [h, hl]
  exact ⟨Multiset.mem_of_le (Layout.gives_mono hl) h.1, h.2⟩

theorem osc (h : CutOf z l s) (hz : z.Supply) : Ev s.Osc := by
  evt [h]
  exact ⟨h.2.1, h.2.2.symm ▸ hz⟩

theorem openSocket [Epoch] (h : CutOf z l s) (hl : Installed l) : OpenSocket s :=
  ⟨hl.gives h.gives, by evt [h]; exact .inl h.2.1⟩

end CutOf

/-- Store witness values for a given cut zone (and bank). -/
@[expose]
def StoresFor (z : Zone) (v : ℋ Witness) (l : ℋ Layout) (w : ℋ Witness) : Prop :=
  Ev (∀ f s, s ∈ l.gives → s.cut → (s.zone = z ∨ s.zone = .bank) → v f s = w f s)

theorem Stores.sub (h : Stores v l w) (hk : Ev (k ≤ l)) : Stores v k w := by
  evt [h, hk]
  exact fun f s hs => h f s (Multiset.mem_of_le (Layout.gives_mono hk) hs)

theorem Stores.trans (h : Stores v l w) (h' : Stores w l u) : Stores v l u := by
  evt [h, h']
  exact fun f s hs ho => (h f s hs ho).trans (h' f s hs ho)

theorem Stores.extends (h : Stores v l w) (hk : Ev (k ≤ l)) (h' : Stores w k u) :
    Stores v k u :=
  (h.sub hk).trans h'

theorem Stores.forZone (h : Stores v l w) (hz : z.Supply) : StoresFor z v l w := by
  evt [h]
  intro f s hs hc hz'
  apply h _ _ hs
  refine ⟨hc, ?_⟩
  rcases hz' with h | h <;> rw [h]
  · exact hz
  · exact .inl rfl

theorem StoresFor.refl : StoresFor z v l v := by evt []; intros; rfl

private theorem StoresFor.asStores (h : StoresFor .dac v l w) : Stores v l w := by
  evt [h]
  rintro f s hs ⟨hc, hz⟩
  exact h _ _ hs hc (Or.symm hz)

theorem Stores.refl : Stores v l v := StoresFor.refl.asStores

theorem StoresFor.bank (h : StoresFor z v l w) : StoresFor .bank v l w := by
  evt [h]
  exact fun f s hs hc hz => h _ _ hs hc (.inr (hz.elim id id))

theorem StoresFor.apply (h : StoresFor z v l w) (hs : CutOf z l s) (f : ℋ LF) :
    Ev (v f s = w f s) := by
  evt [h, hs]
  exact h _ _ hs.1 hs.2.1 (.inl hs.2.2)

theorem StoresFor.apply_symm (h : StoresFor z v l w) (hs : CutOf z l s) (f : ℋ LF) :
    Ev (w f s = v f s) :=
  (h.apply hs f).mono fun e => e.symm

theorem Plugged.subFor (h : Plugged z l v r) (hk : Ev (k ≤ l)) (hv : StoresFor z v k w) :
    Plugged z k w r :=
  fun s hs => (h s (hs.mono hk)).trans (.of_eq (hv.apply hs _))

section
open scoped Price
variable [Epoch]

theorem PrePlug.subFor (h : PrePlug z l v r) (hk : Ev (k ≤ l)) (hv : StoresFor z v k w) :
    PrePlug z k w r :=
  ⟨h.exec, h.good, fun he => (h.lower he).subFor hk hv.bank⟩

theorem HasPlug.subFor (h : HasPlug z l v r) (hk : Ev (k ≤ l)) (hv : StoresFor z v k w) :
    HasPlug z k w r :=
  ⟨h.toPrePlug.subFor hk hv, h.plugged.subFor hk hv⟩

theorem HasBank.sub (h : HasBank l v r) (hk : Ev (k ≤ l)) (hv : Stores v k w) :
    HasBank k w r :=
  h.subFor hk (hv.forZone (.inl rfl))

theorem HasSupply.sub (h : HasSupply l v r) (hk : Ev (k ≤ l)) (hv : Stores v k w) :
    HasSupply k w r :=
  h.subFor hk (hv.forZone (.inr rfl))

theorem Zone.Good.bank [Ladder] {f : ℋ LF} (h : Zone.dac.Good f) : Zone.bank.Good f := /-impl-/
  StableAttractors.View.Band.mono h le_rfl le_rfl (by simp only [Zone.lfcost]; price)

theorem PrePlug.bank [Ladder] (h : PrePlug .dac l w r) : HasBank l w r :=
  ⟨⟨h.exec, h.good.bank, by intro he; cases he⟩, h.lower rfl⟩

/-- Certification is local to each summand's cuts (provided
DAC certificates also bring the corresponding bank prescriptions).
No disjointness needed if witness values agree. -/
theorem PlugCert.cover
    (h : ∀ s : ℋ Socket, CutOf z l s →
      ∃ (k : ℋ Layout) (w : ℋ Witness),
        Ev (k ≤ l) ∧ CutOf z k s ∧ StoresFor z v k w ∧ PlugCert z k w) :
    PlugCert z l v where
  ok hx hf s hs := by
    obtain ⟨_, _, _, hs, hv, hc⟩ := h s hs
    exact (hc.ok hx hf s hs).congr (hv.apply_symm hs _)
  plots hf hp s hs := by
    obtain ⟨_, _, _, hs, hv, hc⟩ := h s hs
    exact (hc.plots hf hp s hs).congr (fun _ _ => hv.apply_symm hs _)
  sync hf hf' τ hb ha s hs := by
    obtain ⟨_, _, _, hs, hv, hc⟩ := h s hs
    exact (hc.sync hf hf' τ hb ha s hs).congr (hv.apply_symm hs _) (hv.apply_symm hs _)
  closes hr s hs := by
    obtain ⟨_, _, hk, hs, hv, hc⟩ := h s hs
    exact hc.closes (hr.subFor hk hv) s hs
  stable {r} hr near n d hd mismatch s hs := by
    obtain ⟨k, w, hk, hs, hv, hc⟩ := h s hs
    have near' (a : ℋ Socket) (ha : CutOf z k a) :
        K.TPays Ep.b (r.take a - w r.lf a) :=
      (near a (ha.mono hk)).congr (by evt [hv.apply ha r.lf] with he; rw [he])
    exact (hc.stable (hr.subFor hk hv) near' n d hd
      (fun a ha => mismatch a (ha.mono hk)) s hs).congr (by
        evt [hv.apply hs r.lf] with he
        rw [he])

/-- To certify, it's enough that for every oscillator cut, some sublayout
giving that cut has a certificate and we store its prescription
(on all oscillator cuts there). -/
theorem Cert.cover
    (h : ∀ s : ℋ Socket, Ev (s ∈ l.gives) → Ev s.Osc →
      ∃ (k : ℋ Layout) (w : ℋ Witness),
        Ev (k ≤ l) ∧ Ev (s ∈ k.gives) ∧ Stores v k w ∧ Cert k w) :
    Cert l v := by
  constructor
  · apply PlugCert.cover
    intro s hs
    obtain ⟨k, w, hk, hsk, hv, hc⟩ := h s hs.gives (hs.osc (.inl rfl))
    exact ⟨k, w, hk, by evt [hsk, hs]; exact ⟨hsk, hs.2⟩, hv.forZone (.inl rfl), hc.bank⟩
  · apply PlugCert.cover
    intro s hs
    obtain ⟨k, w, hk, hsk, hv, hc⟩ := h s hs.gives (hs.osc (.inr rfl))
    exact ⟨k, w, hk, by evt [hsk, hs]; exact ⟨hsk, hs.2⟩, hv.forZone (.inr rfl), hc.dac⟩

theorem PlugCert.replace (hc : PlugCert z l w) (hv : StoresFor z v l w) : PlugCert z l v :=
  cover fun _ hs => ⟨l, w, Ev.all le_rfl, hs, hv, hc⟩

theorem Cert.replace (hc : Cert l w) (hv : Stores v l w) : Cert l v :=
  cover fun _ hs _ => ⟨l, w, Ev.all le_rfl, hs, hv, hc⟩

theorem PlugCert.empty (h : Ev (∀ s ∈ l.gives, s.cut → s.zone ≠ z)) :
    PlugCert z l w :=
  cover fun _ hs => by
    have : Ev False := by evt [h, hs]; exact h _ hs.1 hs.2.1 hs.2.2
    exact (Ev.const_iff.mp this).elim

theorem Cert.empty (h : Ev (∀ s ∈ l.gives, ¬s.Osc)) : Cert l w :=
  cover fun _ hs ho => by
    have : Ev False := by evt [h, hs, ho]; exact h _ hs ho
    exact (Ev.const_iff.mp this).elim

end

theorem Layout.gives_add (l k : Layout) : (l + k).gives = l.gives + k.gives :=
  Multiset.add_bind ..

theorem CutOf.add (hs : CutOf z (l + k) s) : CutOf z l s ∨ CutOf z k s := by
  apply Ev.or_iff.mp
  evt [hs]
  rw [Layout.gives_add, Multiset.mem_add] at hs
  exact or_and_right.mp hs

theorem StoresFor.left : StoresFor z (Witness.union l v w) l v := by
  evt []
  intro f s hs _ _
  exact ite_eq_left hs

theorem Stores.left : Stores (Witness.union l v w) l v := StoresFor.left.asStores

section
variable [Epoch] [Designed]

theorem Installed.disjoint (hl : Installed (l + k)) : Ev (Disjoint l.gives k.gives) := by
  evt [hl, Ep.design_ok.wired] with hl wf
  have hn := Multiset.nodup_of_le (Layout.gives_mono hl) wf.nodup
  rw [Layout.gives_add, Multiset.nodup_add] at hn
  exact hn.2.2

theorem StoresFor.right (hl : Installed (l + k)) : StoresFor z (Witness.union l v w) k w := by
  evt [hl.disjoint] with hd
  intro f s hs _ _
  exact ite_eq_right (Multiset.disjoint_left.mp hd.symm hs)

theorem Stores.right (hl : Installed (l + k)) : Stores (Witness.union l v w) k w :=
  (StoresFor.right hl).asStores

end

section
variable [Epoch]

theorem PlugCert.pair
    (hv : PlugCert z l v) (hw : PlugCert z k w)
    (sv : StoresFor z u l v) (sw : StoresFor z u k w) :
    PlugCert z (l + k) u :=
  cover fun _ hs => by
    rcases hs.add with hs | hs
    · exact ⟨l, v, Ev.all (Multiset.le_add_right _ _), hs, sv, hv⟩
    · exact ⟨k, w, Ev.all (Multiset.le_add_left _ _), hs, sw, hw⟩

theorem Cert.pair (hv : Cert l v) (hw : Cert k w)
    (sv : Stores u l v) (sw : Stores u k w) :
    Cert (l + k) u :=
  ⟨hv.bank.pair hw.bank (sv.forZone (.inl rfl)) (sw.forZone (.inl rfl)),
   hv.dac.pair hw.dac (sv.forZone (.inr rfl)) (sw.forZone (.inr rfl))⟩

theorem PlugCert.union [Designed] (hl : Installed (l + k))
    (hv : PlugCert z l v) (hw : PlugCert z k w) :
    PlugCert z (l + k) (Witness.union l v w) :=
  hv.pair hw .left (.right hl)

theorem Cert.union [Designed] (hl : Installed (l + k))
    (hv : Cert l v) (hw : Cert k w) :
    Cert (l + k) (Witness.union l v w) :=
  hv.pair hw .left (.right hl)

end

section

variable {ι : Type*} {t : ℋ (Finset ι)} {L : ℋ (ι → Layout)} {V : ℋ (ι → Witness)}

theorem Layout.gives_sum (t : Finset ι) (L : ι → Layout) :
    (∑ i ∈ t, L i).gives = ∑ i ∈ t, (L i).gives :=
  Multiset.bind_assoc

theorem CutOf.sum (hs : CutOf z (∑ i ∈ t, L i) s) :
    ∃ i : ℋ ι, Ev (i ∈ t) ∧ CutOf z (L i) s := by
  have hex : Ev (∃ i ∈ t, s ∈ (L i).gives) := by
    evt [hs]
    rw [Layout.gives_sum] at hs
    exact Multiset.mem_sum.mp hs.1
  obtain ⟨i, hi⟩ := Ev.exists_iff.mp hex
  exact ⟨i, (Ev.and_iff.mp hi).1, by evt [hi, hs]; exact ⟨hi.2, hs.2⟩⟩

variable [Epoch]

theorem Witness.assemble_at [Designed] (hl : Installed (∑ i ∈ t, L i)) :
    Ev (∀ i ∈ t, ∀ f s, s ∈ (L i).gives → Witness.assemble t L V f s = V i f s) := by
  classical
  evt [hl, Ep.design_ok.wired] with h wf
  have hn := Multiset.nodup_of_le (Layout.gives_mono h) wf.nodup
  intro i hi f s hs
  rw [Layout.gives_sum, ← Finset.add_sum_erase _ _ hi, Multiset.nodup_add] at hn
  simp only [Witness.assemble, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact ite_eq_left hs
  · intro j hj ne
    have : s ∉ ∑ k ∈ t.erase i, (L k).gives := Multiset.disjoint_left.mp hn.2.2 hs
    exact ite_eq_right fun h => this (Multiset.mem_sum.mpr ⟨j, Finset.mem_erase.mpr ⟨ne, hj⟩, h⟩)

theorem StoresFor.item [Designed] (hl : Installed (∑ i ∈ t, L i))
    {i : ℋ ι} (hi : Ev (i ∈ t)) :
    StoresFor z (Witness.assemble t L V) (L i) (V i) := by
  evt [Witness.assemble_at (V := V) hl, hi] with h hi
  exact fun f s hs _ _ => h _ hi _ _ hs

theorem Stores.item [Designed] (hl : Installed (∑ i ∈ t, L i))
    {i : ℋ ι} (hi : Ev (i ∈ t)) :
    Stores (Witness.assemble t L V) (L i) (V i) :=
  (StoresFor.item hl hi).asStores

theorem PlugCert.sum
    (h : ∀ i : ℋ ι, Ev (i ∈ t) → PlugCert z (L i) (V i))
    (hu : ∀ i : ℋ ι, Ev (i ∈ t) → StoresFor z u (L i) (V i)) :
    PlugCert z (∑ i ∈ t, L i) u :=
  cover fun _ hs => by
    obtain ⟨i, hi, hs⟩ := hs.sum
    refine ⟨L i, V i, ?_, hs, hu i hi, h i hi⟩
    evt [hi]
    exact Finset.single_le_sum (f := L) (fun _ _ => zero_le) hi

theorem Cert.sum
    (h : ∀ i : ℋ ι, Ev (i ∈ t) → Cert (L i) (V i))
    (hu : ∀ i : ℋ ι, Ev (i ∈ t) → Stores u (L i) (V i)) :
    Cert (∑ i ∈ t, L i) u :=
  ⟨PlugCert.sum (fun i hi => (h i hi).bank) (fun i hi => (hu i hi).forZone (.inl rfl)),
   PlugCert.sum (fun i hi => (h i hi).dac) (fun i hi => (hu i hi).forZone (.inr rfl))⟩

theorem PlugCert.assemble [Designed] (hl : Installed (∑ i ∈ t, L i))
    (h : ∀ i : ℋ ι, Ev (i ∈ t) → PlugCert z (L i) (V i)) :
    PlugCert z (∑ i ∈ t, L i) (Witness.assemble t L V) :=
  sum h (fun _ hi => .item hl hi)

theorem Cert.assemble [Designed] (hl : Installed (∑ i ∈ t, L i))
    (h : ∀ i : ℋ ι, Ev (i ∈ t) → Cert (L i) (V i)) :
    Cert (∑ i ∈ t, L i) (Witness.assemble t L V) :=
  sum h (fun _ hi => .item hl hi)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
