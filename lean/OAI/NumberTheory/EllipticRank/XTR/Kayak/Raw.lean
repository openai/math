module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Focus

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

/-- Accuracy relative to a squared budget. -/
def mist (r : G.R) := r / G.res Current.base ^ 37

/-- Cube on masks, with estimates on deck (expected pair costs,
singleton signal and growth, small rectangle and recoding errors).
Before localization: price scale r could still be very small. -/
structure Raw (f : File) (Z : Cube V) (r : G.R) : Prop where
  mass : ledgerD.Mod V.dim.val
  big : 1 ≤ V.dim
  pos : 0 < r
  pays : ¬ ledgerD.Tiny r.val
  legal : Legal Z
  unit : ∀ S x, (Z S x).Within 0 1
  reads : ∀ S x x', (∀ r i, i ∈ S → x r i = x' r i) → Z S x = Z S x'
  signal : ∀ i ∈ deck, r/1000000 ≤ d2 (Z {i}) (Z ∅) / V.dim
  growth : ∀ S, S ⊆ deck → d2 (Z S) (Z ∅) / V.dim ≤
    2^100 * r * (cap G S + 1)
  gate : ∀ S, S ⊆ deck → ∀ c, Focus (f c) S →
    cost (Z S) (align (f c)) / V.dim ≤ mist r
  perm : ∀ S, S ⊆ deck → ∀ p, Local p deck →
    d2 (Z S) (fun x => Z (himage p S) (ren p x)) / V.dim ≤ mist r
  rect : ∀ a b c d, a ⊆ deck → b ⊆ deck → c ⊆ deck → d ⊆ deck →
    Rect a b c d → gap (Z a) (Z b) (Z c) (Z d) / V.dim ≤ mist r


namespace Good
variable {f : File} {X : Vertex → V.Flag} {r : G.R} {Y : Run V}
variable (h : Good f X r Y)
include h

variable {W : C.Obj} {Z : Cube W} (p : Print Y r W Z)

include p

def readPair (Y : Run V) (S T) :=
  ravg (fun i => ravg fun w => ravg fun b =>
    d2 (shortRead Y S i w b) (shortRead Y T i w b))

omit h in
theorem print_pair (S T) :
    |d2 (Z S) (Z T) / W.dim - readPair Y S T| ≤ dust r := by
  have a z : act (1 : HPerm Vertex) z = z := by standardize; rfl
  simpa [a,readPair] using p.pair S T 1 (by intro; simp [a])

theorem print_signal (i : Col) (m : i ∈ deck) :
    r/1000000 ≤ d2 (Z {i}) (Z ∅) / W.dim := by
  have ly : Legal Y := h.legal
  have v : r/100000 ≤ readPair Y {i} ∅ := by
    unfold readPair
    focus_sum; intro t; focus_sum; intro w; focus_sum; intro b
    apply h.signal (by standardize; omega) w _ i m
    · simp
    · rw [HFinset.mem_union]; rintro (a|a)
      · standardize with a; simp at a
      exact (clear_road (by standardize; omega) a).1 m
    · exact fun _ k => HFinset.mem_union.mpr (.inr (bulk_road k))
  have e := print_pair p {i} ∅
  unfold dust at e
  rtrop only [e,v,h.root_le,h.charge.pos]

theorem print_growth (S) :
    d2 (Z S) (Z ∅) / W.dim ≤ 2^100 * r * (cap G S + 1) := by
  have ly : Legal Y := h.legal
  have v : readPair Y S ∅ ≤ 12*dust r + 32*(cap G S * (2^80*r)) := by
    unfold readPair; focus_sum; intro; focus_sum; intro; focus_sum; intro
    exact h.pair_from (by standardize; omega) _ _ _ _
      (by intro; exact id) (by standardize; simp)
  have d : dust r ≤ r := by unfold dust; rtrop only [h.root_le,h.charge.pos]
  have n : 0 ≤ cap G S := by unfold cap; xrtrop +cash only [h.root_le]
  linarith only [(abs_le.mp (print_pair p S ∅)).2,v,d,h.charge.pos,
    mul_nonneg n h.charge.pos.le]

theorem print_gate {S} (s : S ⊆ deck) (c) (m : Focus (f c) S) :
    cost (Z S) (align (f c)) / W.dim ≤ mist r := by
  have ly : Legal Y := h.legal
  refine le_trans (b := dust r + 2*dust r) ?_
    (by unfold dust mist; rtrop only [h.root_le,h.charge.pos])
  exact (sub_le_iff_le_add.mp (abs_le.mp
    (p.pair S S _ (m.mono s).compatible)).2).trans
      (add_le_add_right (by
        focus_sum; intro; focus_sum; intro; focus_sum; intro
        apply h.gated (by standardize; omega)
        exact fun _ _ => (m.mono (by intro i; simp; tauto)).pure) _)

omit h p in
theorem himage_fix {I : NSA.Obj.{0}} {q : HPerm I} {S}
    (u : ∀ i ∈ S, q i = i) : himage q S = S := by
  standardize with u
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro i m; obtain ⟨j,k,rfl⟩ := Finset.mem_map.mp m
  simpa [u j k] using k

theorem print_perm (S q) (m : Local q deck) :
    d2 (Z S) (fun x => Z (himage q S) (ren q x)) / W.dim ≤ mist r := by
  have ly : Legal Y := h.legal
  refine le_trans (b := dust r + 3*dust r) ?_
    (by unfold dust mist; rtrop only [h.root_le,h.charge.pos])
  refine (sub_le_iff_le_add.mp (abs_le.mp
    (p.pair S (himage q S) (ren q) m.sewFocus.compatible)).2).trans
      (add_le_add_right ?_ _)
  focus_sum; intro i; focus_sum; intro w; focus_sum; intro b
  have a := h.renamed (by standardize; omega : hval i ≤ rounds) w
    (S ∪ road (hval i+1) w b) q (fun j k => m j (fun d => deck_clear d _ k))
  rw [himage_union,himage_fix (q := q) (S := road (hval i+1) w b)
    (fun j k => m j (clear_road (by standardize; omega) k).1)] at a
  exact a

omit h p in
theorem as_shape {a b c d : Mask}
    (ad : a ⊆ deck) (bd : b ⊆ deck) (dd : d ⊆ deck)
    (r : Rect a b c d) :
    ∃ S T A B, a = S ∪ A ∧ b = T ∪ A ∧ c = T ∪ B ∧ d = S ∪ B ∧ Shape S T A B := by
  refine ⟨a \ (a \ d), b \ (a \ d), a \ d,d \ a,
    HFinset.ext ?_,HFinset.ext ?_,HFinset.ext ?_,HFinset.ext ?_,
    fun _ h => ad (HFinset.mem_sdiff.mp h).1,
    fun _ h => bd (HFinset.mem_sdiff.mp h).1,
    fun _ h => ad (HFinset.mem_sdiff.mp h).1,
    fun _ h => dd (HFinset.mem_sdiff.mp h).1,?_,?_,?_⟩
  all_goals intro i; specialize r i; simp; tauto

theorem print_rect {S T A B} (e : Shape S T A B) :
    gap (Z (S∪A)) (Z (T∪A)) (Z (T∪B)) (Z (S∪B)) / W.dim ≤ mist r := by
  have ly : Legal Y := h.legal
  let a := S∪A
  let b := T∪A
  let c := T∪B
  let d := S∪B
  let g := readPair Y
  have v : g a b + g b c + g c d + g d a - g a c - g b d ≤ r / G.res Current.base ^ 38 := by
    refine le_trans ?_ (h.collect_avg e)
    unfold g readPair
    focus_sum; intro i; focus_sum; intro w; focus_sum; intro z
    have uc (S A) : S ∪ A ∪ road (hval i+1) w z = S ∪ road (hval i+1) w z ∪ A :=
      HFinset.ext (by intro; simp; tauto)
    simp only [shortRead,a,b,c,d]
    rw [uc S A,uc S B,uc T A,uc T B]
    exact le_rfl
  have k s t := abs_le.mp (print_pair p s t)
  change gap (Z a) (Z b) (Z c) (Z d) / _ ≤ _
  unfold gap; simp only [sub_div,add_div]
  have d6 : r / G.res Current.base ^ 38 + 6*dust r ≤ mist r := by
    unfold dust mist; rtrop only [h.root_le,h.charge.pos]
  unfold g at v
  linarith only [k a b,k b c,k c d,k d a,k a c,k b d,v,d6]

theorem printed : Raw f Z r := by
  exact ⟨p.mass,p.big,h.charge.pos,h.charge.pays,p.legal,p.unit,p.reads,
    h.print_signal p, fun S _ => h.print_growth p S, fun _ => h.print_gate p,
    fun S _ => h.print_perm p S, fun a b c d ad bd _ dd m => by
      obtain ⟨S,T,A,B,rfl,rfl,rfl,rfl,e⟩ := as_shape ad bd dd m
      exact h.print_rect p e⟩

end Good

theorem raw (coarse : ledgerD ≤ G) (go : Gossip V) (np : NoPort V)
    (f : File) :
    ∃ (W : C.Obj) (Z : Cube W) (r : G.R), Stack V W ∧ Raw f Z r := by
  obtain ⟨X,r,h⟩ := charge coarse go np f
  obtain ⟨Y,g⟩ := play h go
  obtain ⟨W,Z,p⟩ := g.render
  exact ⟨W,Z,r,p.stack,g.printed p⟩
