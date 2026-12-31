module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Playback
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SupportInter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-!
# Framed plays and eventual equality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter

namespace Framed

variable {S T : PP Mat} {f g : ZIdx → Cut S}

lemma mono (hg : Framed g) (h : ∀ i, f i ≤ g i) : Framed f := by
  obtain ⟨K,hK⟩ := hg
  exact ⟨K, fun i => Cut.le_axis.mp ((h i).trans (Cut.le_axis.mpr (hK i)))⟩

lemma bdd (h : Framed f) : ∃ x, ∀ i, f i ≤ x := by
  obtain ⟨K,hK⟩ := h
  exact ⟨_,fun i => Cut.le_axis.mpr (hK i)⟩

lemma exists_place (h : Framed f) :
    ∃ (a : Mat) (e : Frame a) (p : ZIdx → S.pred a), f = fun i => Cut.place e (p i) := by
  obtain ⟨x,hx⟩ := h.bdd
  obtain ⟨a,e,p,rfl⟩ := x.exists_place
  exact ⟨a,e,fun i => (f i).shadow e, funext fun i =>
    (Cut.place_shadow (Cut.le_place_top.mp ((hx i).trans (Cut.place_le_place.mpr le_top)))).symm⟩

lemma const (x : Cut S) : Framed fun _ => x := by
  obtain ⟨a,e,p,rfl⟩ := x.exists_place
  exact ⟨e.finite_range.toFinset, fun _ => by rw [Set.Finite.coe_toFinset]; exact Cut.place_in ..⟩

lemma of_le {x : Cut S} (h : ∀ i, f i ≤ x) : Framed f := (const x).mono h

lemma map (hf : Framed f) (F : S.Hom T) : Framed fun i => (f i).map F := by
  obtain ⟨_,h⟩ := hf.bdd
  exact of_le fun i => Cut.map_mono F (h i)

end Framed

variable {S : Space} {f g : ZIdx → Cut S} {x : Cut S}

/-- Closure of playback under eventual equality. -/
def Playback.eventual (p : Playback S) : Playback S where
  Plays f x := ∃ f', f =ᶠ[thinU.f] f' ∧ p.Plays f' x
  bot := ⟨_,.refl ..,p.bot⟩
  op := by
    rintro _ _ _ _ o ⟨_,hf,hx⟩ ⟨_,hg,hy⟩
    exact ⟨_, hf.and hg |>.mono fun _ hi => congrArg₂ _ hi.1 hi.2, p.op o hx hy⟩
  rk := by
    rintro _ _ ⟨_,hf,hx⟩
    exact hx.len.congr' (hf.mono fun _ h => congrArg _ h.symm)

lemma Playback.Plays.eventual {p : Playback S} (hx : p.Plays f x) :
    p.eventual.Plays f x := ⟨_,.refl ..,hx⟩

lemma Playback.Plays.congr {p : Playback S} (hx : p.eventual.Plays f x) (e : f =ᶠ[thinU.f] g) :
    p.eventual.Plays g x :=
  hx.imp fun _ h => ⟨e.symm.trans h.1,h.2⟩

lemma Playback.PlaysI.eventual {p : Playback S} {a I} (h : p.PlaysI a I) :
    p.eventual.PlaysI a I := ⟨h.lo.eventual,h.hi.eventual⟩

lemma PlayFilter.ev_bdd (F : PlayFilter S) (h : ∀ᶠ i in thinU.f, f i ≤ x) :
    ∀ᶠ p in F.f, ∃ y, p.eventual.Plays f y := by
  have hb : Framed fun i => f i ⊓ x := .of_le fun _ => inf_le_right
  exact (F.ev_exists hb).mono fun _ => Exists.imp fun _ hy =>
    hy.eventual.congr (h.mono fun _ => inf_of_le_left)

lemma PlayFilter.ev_bdd_smul (F : PlayFilter S) (u : Sym) (h : ∀ᶠ i in thinU.f, f i ≤ x) :
    ∀ᶠ p in F.f, ∃ y, p.eventual.Plays f y ∧
      p.eventual.Plays (fun i => u • f i) (u • y) := by
  have hb : Framed fun i => f i ⊓ x := .of_le fun _ => inf_le_right
  exact (F.ev_smul u hb).mono fun _ => Exists.imp fun _ hy =>
    ⟨hy.1.eventual.congr (h.mono fun _ => inf_of_le_left),
     hy.2.eventual.congr (h.mono fun _ hi => congrArg _ (inf_of_le_left hi))⟩

lemma PlayFilter.ev_bdd_supported (F : PlayFilter S) {s} (hs : Local s)
    (h : ∀ᶠ i in thinU.f, f i ≤ x) (hf : ∀ᶠ i in thinU.f, Supports s (f i)) :
    ∀ᶠ p in F.f, ∃ y, p.eventual.Plays f y ∧ Supports s y := by
  classical
  obtain ⟨i,hi⟩ := (h.and hf).exists
  let g n := if f n ≤ x ∧ Supports s (f n) then f n else f i
  have hg n : g n ≤ x ∧ Supports s (g n) := by unfold g; split <;> assumption
  exact (F.ev_supported (.of_le fun n => (hg n).1) hs fun n => (hg n).2).mono fun _ =>
    Exists.imp fun _ hy =>
      ⟨hy.1.eventual.congr ((h.and hf).mono fun _ hn => ite_eq_left hn),hy.2⟩


open scoped Pointwise

/-- Fresh permutation for detecting a precise support by one comparison. -/
lemma Local.exists_shake {s t} (hs : Local s) (ht : Local t) :
    ∃ g : Sym, (∀ w ∈ s, g • w = w) ∧ t ∩ g • t ⊆ s := by
  obtain ⟨g,hd,hg⟩ := ht.relocate_fix (show Local (t \ s) from ht.subset Set.sdiff_subset) hs
    (Set.disjoint_left.mpr fun _ h => h.2.2)
  exact ⟨g,hg,fun _ hw => Classical.byContradiction fun hn => Set.disjoint_left.mp hd hw.2 ⟨hw.1,hn⟩⟩

lemma Supports.shake {α : Type*} [MulAction Sym α] {t s : Set Wire} {x : α} {g : Sym}
    (hx : Supports t x) (ht : Local t) (h : t ∩ g • t ⊆ s) (e : g • x = x) :
    Supports s x := by
  have hm := hx.smul g
  rw [e] at hm
  exact (hx.inter hm ht (ht.smul g)).mono h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
