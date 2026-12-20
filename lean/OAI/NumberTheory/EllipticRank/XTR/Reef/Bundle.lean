module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Wake
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Drag

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

open Grid
variable {A : NSA.Obj.{0}} [locTier.Small A]

theorem furnish (g : Menu A) (small : locTier.Mod (HFinset.card g)) :
    ∃ f : File, ∀ n : ℕˢ, n ≤ extent →
      ∃ u : Grid A Sheet Col Row Reed, HFinset.card (on u) = n ∧
        (∀ k i, site u k i ∈ deck) ∧
        ∀ p ∈ g, ∃ c, f c = push u p := by
  have a : extent * hcard A ≤ HFinset.card deck := by
    rw [deck_card]; xrtrop +cash [locTier.small_mod A]
  have b : (extent+1)*HFinset.card g ≤ cols := by xrtrop +cash
  have e : HFinite A := by infer_instance
  generalize deck = deck at *
  unfold File Col Reed Sheet Mask at *
  unfold Col at *
  generalize extent = extent at *
  generalize cols = cols at *
  standardize with a b e
  classical
  let := Fintype.ofFinite A
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (show
      Fintype.card (Fin extent × A) ≤ Fintype.card ↥deck from by simpa [Nat.card_eq_fintype_card] using a)
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le (show
      Fintype.card (Fin (extent+1) × ↥g) ≤ Fintype.card (Fin cols) from by simpa)
  choose c h using fun i : Fin (extent+1) => Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (Finset.univ : Finset (Fin extent))) (n := i.val) (by simp)
    (by simp; omega)
  let r := s.trans (Function.Embedding.subtype _)
  refine ⟨Function.extend t (fun x => Wire.push r (c x.1) x.2) (fun _ => Equiv.refl _), ?_⟩
  intro n m
  let i : Fin (extent+1) := ⟨n,by omega⟩
  exact ⟨⟨r,c i,Equiv.refl _⟩,(h i).2.2,fun _ _ => (s _).2, fun p l =>
    ⟨t (i,⟨p,l⟩),t.injective.extend_apply _ _ _⟩⟩

theorem bundle (coarse : ledgerD ≤ G) (go : Gossip V) (np : NoPort V)
    (g : Menu A) (small : locTier.Mod (HFinset.card g)) :
    ∃ (W : C.Obj) (X : Board A W) (m : G.R), Stack V W ∧ Surf water g X m ∧
      Smooth water X m ∧ Loud X m := by
  obtain ⟨f,k⟩ := furnish g small
  obtain ⟨W,s,⟨w⟩⟩ := winner coarse go np f
  obtain ⟨u,h,d,t⟩ := k _ w.fits.2
  have m S : block u S ⊆ deck := by
    intro j v; obtain ⟨b,_,i,_,rfl⟩ := (mem u ..).mp v; exact d ..
  have c S : HFinset.card (block u S) = HFinset.card S * HFinset.card w.S := by rw [card,h]
  have l : Legal w.zoom := w.legal_zoom
  have r := drag_reads u w.zoom_reads
  refine ⟨W,drag u w.zoom,w.mass,s,?_,?_,?_⟩
  · refine ⟨coarse,w.raw.mass,w.size.2.1,w.size.2.2.1,w.size.2.2.2,
      by legal, ⟨_,w.high.2,w.high.1,fun _ _ => w.zoom_bound ..⟩,r,?_,?_,?_,?_⟩
    · intro S; rw [drag_ex u w.zoom_reads l]; exact w.zoom_escape (m _) (c S)
    · intro S i hi a; rw [drag_ex u w.zoom_reads l]; exact w.zoom_tail (m _) (c S) hi a
    · intro S p pg a
      apply gate_of_focus r a; intro b
      obtain ⟨j,eq⟩ := t p pg
      rw [drag_gate u w.zoom_reads l, ← eq]; exact w.zoom_gate (m S) j (eq.symm ▸ push_focus u b)
    · intro S p; rw [drag_perm u w.zoom_reads l]; exact w.zoom_perm (m S) _ (move_local u d p)
  · intro a b e v g; rw [drag_gap u w.zoom_reads l]
    exact w.zoom_rect (m _) (m _) (m _) (m _) (rect u g)
  · intro i; rw [drag_ex u w.zoom_reads l]
    exact w.zoom_loud (m _) (by rw [c]; standardize; simp)
