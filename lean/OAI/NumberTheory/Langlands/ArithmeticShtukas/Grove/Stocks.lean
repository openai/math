module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grove.Tree

/-!
# Stabilization and passage to rates
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Grove

open Tender

variable {B : Backdrop} {W : WireSys B.N} {t : Tree g B W}
  {s : Stage g.d.N} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {N : ℕ}

lemma exists_room (hx : g.Variegated s U x) : ∃ N, Room g U x N :=
  (Spacing.size_stable hx).imp fun _ h => h.mono fun _ => le_of_eq

lemma Room.sub (h : Room g U x N) {f} (hf : f ⊆ x.shape) :
    Room g U {x with shape := f} N :=
  h.mono fun _ hi => Spacing.size_le.mpr fun _ ha => Spacing.size_le.mp hi _ (hf ha)

namespace Tree

lemma OnSite.locality (h : t.OnSite) {w : Sigils} {X Y : Col → g.clock.Color}
    (e : ∀ a ∈ w.forget.face, X a = Y a) :
    t.harvest X w = t.harvest Y w := by
  have hs : Spacing.size g w.forget.face X = Spacing.size g w.forget.face Y :=
    Finset.sup_congr rfl (fun a ha => by rw [e a ha])
  unfold harvest
  rw [hs]; exact h _ e

lemma Author.pass (h : t.Author s) (hx : g.Variegated s U x)
    (hn : Room g U x N)
    {A z} (r : Rate U x.shape A z)
    (b : Bid g.setup (fun _ => W) (lot A z)) :
    Pass (t.purse x) U A z b ↔ Pass (t.crop N x) U A z b := by
  -- Stabilize on the word palette.
  let y := {x with shape := A.face}
  have hy : g.Variegated s U y := by
    refine ⟨?_, fun a ha => hx.all a (r.face ha)⟩
    have : A.slots.Nonempty := Finset.card_pos.mp (by rw [r.single]; decide)
    obtain ⟨b,hb⟩ := Finset.image_nonempty.mp this
    exact ⟨_,Finset.mem_image_of_mem _ hb⟩
  obtain ⟨M,e⟩ := Spacing.size_stable hy
  have hm : Room g U y M := e.mono fun _ => le_of_eq
  have hn' := hn.sub r.face
  have r' : Rate U y.shape A z := ⟨⟨le_rfl,r.flight⟩, r.single⟩
  refine Iff.trans (b := Pass (t.crop M x) U A z b) ?_
    ⟨h.refines hy hm hn' A z r' b, h.refines hy hn' hm A z r' b⟩
  -- Purse tests use precisely this index, eventually.
  refine forall_congr' fun k => eventually_congr ?_
  filter_upwards [e] with i hi
  change Spacing.size g A.face (x.colors i) = M at hi
  unfold purse harvest crop lot
  rw [Badges.forget_withZoom, hi]

lemma Author.purse_ripe (h : t.Author s) (hx : g.Variegated s U x) :
    Ripe (t.purse x) U x.shape := by
  obtain ⟨N,hn⟩ := exists_room hx
  have hr := h.ripe hx hn
  constructor
  · exact fun A z r => (hr.rich A z r).imp fun _ => (h.pass hx hn r _).mpr
  · exact Supple.of_forall (fun _ : Unit => hr.supple) (fun _ _ r _ =>
      (h.pass hx hn r _).trans (forall_const Unit).symm)

end Tree

end Grove
end OAI.NumberTheory.Langlands.ArithmeticShtukas
