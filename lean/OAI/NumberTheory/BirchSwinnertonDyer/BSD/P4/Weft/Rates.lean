module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Sweep

/-!
# Adjusting the finite evaluation page by winding

The winding is read relatively. Compared with adjusting by
time (the Analytic Ledger), we thus pay no additional gauge fee
on seats.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open CategoryTheory Limits

open Rope P5.Delta

variable {ι : Type} [DecidableEq ι] {k : Schedule ι}
  {C : Type*} [Category* C] [Preadditive C] {X : C} {L : Ledger k C}

/-! ## Cutting a tile -/

section
variable {A I : Finset ι} (t : Tiles k.toCalendar A X)

lemma read_tile (i : I ⊆ A) (c : k.Cell I) (d : k.Cell A)
    (h : t.cut i c ≫ t.cut Finset.Subset.rfl d ≠ 0) :
    k.restr i d = c := by
  by_contra e
  apply h
  rw [← t.monoL i Finset.Subset.rfl i d, t.disjoint_assoc i (Ne.symm e), zero_comp]

lemma read_stripe {i : ι} (hi : i ∈ A) (x : k.Bin) (d : k.Cell A)
    (h : (stripe k t hi).cut x ≫ t.cut Finset.Subset.rfl d ≠ 0) :
    d ⟨i,hi⟩ = x :=
  congrFun (read_tile t _ (strip k i x) d h) ⟨i,by simp⟩

lemma stripe_act {i : ι} (hi : i ∈ A) (d : k.Cell A) :
    (stripe k t hi).cut (d ⟨i,hi⟩) ≫ t.cut Finset.Subset.rfl d =
      t.cut Finset.Subset.rfl d := by
  have q := Finset.singleton_subset_iff.mpr hi
  have g : strip k i (d ⟨i,hi⟩) = k.restr q d := by
    funext j
    rcases j with ⟨j,hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    rfl
  change t.cut q (strip k i (d ⟨i,hi⟩)) ≫ _ = _
  rw [g,t.monoL q Finset.Subset.rfl q]

end

variable {P : Page L} {S T : Venue k}

abbrev earl (S T : Venue k) := early S.root T.toAster
abbrev last (S T : Venue k) := late S.root T.toAster

lemma width_turn (u : S.Turn T) : last S T - earl S T < k.l := by
  have q := width_short S.root T.toAster (by linarith [k.roomy])
    (fun d => u.target _ ⟨u.sub S.root_mem, d⟩)
  unfold last earl
  linarith [k.margin]

lemma delay_turn (u : S.Turn T)
    {d : k.Cell (k.active T.face)} {r : k.Sky} {m : ι → ℤ}
    (h : r ∈ k.region d) (f : k.Meets T.toAster m r) :
    delay k (d ⟨S.root,k.active_sub (u.sub S.root_mem)⟩)
      (d ⟨T.root,k.active_sub T.root_mem⟩) (m S.root - m T.root)
      ∈ Set.Icc (earl S T) (last S T) := by
  unfold earl last
  by_cases e : S.root = T.root
  · simp [e, delay_zero]
  have q := k.sub_time_close h
    (k.active_sub (k.active_sub (u.sub S.root_mem)))
    (k.active_sub (k.active_sub T.root_mem)) m
  rw [k.sub_center, Calendar.baseAt, Calendar.baseAt,
    _root_.dite_eq_left (k.active_sub (u.sub S.root_mem)), _root_.dite_eq_left (k.active_sub T.root_mem), abs_lt] at q
  obtain ⟨p,r⟩ := in_bounds S.root T.toAster e (f _ ⟨u.sub S.root_mem, e⟩)
  unfold delay
  constructor <;> linarith

abbrev entry (P : Page L) (e : L.admits S T) :=
  block (rootMark P S) (rootMark P T) (L.step e)

namespace Threaded

variable (h : Threaded P) (e : L.admits S T)

include h

/-- On each target tile which reads a nonzero piece of a block, there
is a match whose relative winding is feasible for the block. -/
lemma match_tile {I} (i : I ⊆ k.active T.face) {c : k.Cell I} {x y}
    (p : entry P e x y ≫ (P.star T).cut i c ≠ 0) :
    ∃ r ∈ k.region c, ∃ m, k.Meets T.toAster m r ∧
      delay k x y (m S.root - m T.root) ∈ Set.Icc (earl S T) (last S T) := by
  obtain ⟨d,w⟩ : ∃ d, entry P e x y ≫ (P.star T).cut i c ≫
      (P.star T).cut Finset.Subset.rfl d ≠ 0 := by
    by_contra! z
    exact p ((P.star T).detect Finset.Subset.rfl
      (fun d => by rw [Category.assoc,z,zero_comp]))
  obtain rfl := read_tile (P.star T) i c d (fun z => w (by rw [z, comp_zero]))
  rw [Tiles.monoL, entry, block, Category.assoc, Category.assoc] at w
  obtain rfl := read_stripe (P.star T) (k.active_sub T.root_mem) y d
    (fun z => w (by change (rootMark P T).cut y ≫ _ = 0 at z; rw [z, comp_zero, comp_zero]))
  have ha := k.active_sub ((L.turn e).sub S.root_mem)
  unfold rootMark at w
  rw [stripe_act, (twine_stripe _ (h e) _ ha).comm_assoc] at w
  obtain rfl := read_stripe (P.star T) ha x d (fun z => w (by rw [z,comp_zero]))
  rw [stripe_act] at w
  have hit : k.Hits T.toAster (k.region d) := by
    by_contra z
    exact w (by rw [P.vanish T _ d z,comp_zero])
  obtain ⟨r,l,m,g⟩ := hit
  exact ⟨r,k.region_mono i d l,m,g,delay_turn (L.turn e) l g⟩

lemma cross :
    Cross (rootMark P S) (rootMark P T) (earl S T) (last S T) (L.step e) := by
  intro x y p
  by_contra! z
  apply p
  apply (P.star T).detect Finset.Subset.rfl
  intro c
  rw [zero_comp]
  by_contra q
  obtain ⟨_,_,_,_,r⟩ := h.match_tile e Finset.Subset.rfl q
  exact z _ r

end Threaded

variable (u : Wheel C)

/-- Turn steps with charge. -/
def turns (P : Page L) : L.Steps := fun S T e =>
  twist (rootMark P S) (rootMark P T) u (earl S T) (last S T) (L.step e)

lemma Threaded.flow (h : Threaded P) (e : L.admits S T) :
    Flow (rootMark P S) (rootMark P T) u (earl S T) (last S T)
      (L.step e) (turns u P S T e) :=
  (h.cross e).twist u

lemma Threaded.turns_fixed (h : Threaded P) (e : L.admits S T)
    (d : S.root = T.root) : turns u P S T e = L.step e := by
  have q := h.flow u e
  rw [earl, last, d, early_root, late_root] at q
  exact q.unique (h.fixed e d).flow (by linarith [k.pos])

lemma Threaded.turns_cut (h : Threaded P) (e : L.admits S T)
    {I} (i : I ⊆ k.active T.face) {c} {w : ℤ}
    (g : Relative T S.root (k.region c) w) :
    turns u P S T e ≫ (P.star T).cut i c =
      L.step e ≫ (P.star T).cut i c ≫ (u.atX _).rot w := by
  let s := rootMark P S
  let t := rootMark P T
  rw [← sum_block s t (turns ..), ← sum_block s t (L.step e)]
  simp only [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rcases h.flow u e x y with ⟨q,q'⟩|⟨j,d,q⟩
  · rw [q,q',zero_comp,zero_comp]
  rw [q, Category.assoc, u.natural]
  by_cases z : block s t (L.step e) x y ≫ (P.star T).cut i c = 0
  · rw [← Category.assoc, ← Category.assoc, z, zero_comp, zero_comp]
  obtain ⟨r,l,m,f,b⟩ := h.match_tile e i z
  have e' : m S.root - m T.root = w := g l f
  rw [delay_unique (width_turn (L.turn e)) d b, e']

/-- Winding adjustment: rate per crossing is the variable,
and no extra gauge fees. -/
def rates (h : Threaded P) : P.Rates (turns u P) where
  e := u.atX
  central w f := u.natural w f
  fee _ := 𝟙 _
  invertible _ := inferInstance
  twine _ := Tiles.Twine.id _
  change e _ i _ _ g := by simpa only [Category.id_comp] using h.turns_cut u e i g

abbrev adjust (h : Threaded P) : Page (L.reset (turns u P)) :=
  P.adjust (rates u h)

lemma adjust_eval (h : Threaded P) {B} (p : L.Ready B S) :
    (adjust u h).eval p = P.eval p :=
  Category.comp_id _

lemma adjust_rot (h : Threaded P) (B : Desk k) (j) :
    (adjust u h).rot B j = P.rot B j ≫ (u.atX _).rot j := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
