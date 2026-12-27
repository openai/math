module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Clip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BoardAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame

/-!
# The stamp as a board

Also cancellation on its node, including sector pin fees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}
variable {i j : W.I} {E : Cut Seam} {t : W.T}
open P3 Postal
namespace StampBoard

variable (s : Stamp m.p) (i j : W.I) (a : Cut ℝ)

abbrev pin := (i,Place.finite (ratPlace m.p),mask a s.V)
abbrev ray := (j,i,revCut s.E)
abbrev board : WBoard W.I := ⟨[pin s i a],[ray s i j]⟩

lemma cuts (t) :
    (board s i j a).scuts ℓ = (R.clip n i j t a s).pg.ps := by
  change [_,LegTwist.edgeCut j i (revCut s.E)] = _
  rw [LegTwist.edgeCut_rev]
  rfl

lemma root : (board s i j a).Fits (m.key i 0) :=
  .pin List.mem_cons_self

lemma leaf : (board s i j a).Fits (m.key j 0) :=
  .leaf List.mem_cons_self List.mem_cons_self

variable {s i j a}

lemma fit (le : s.E ≤ E) : (board s i j a).Fits (.edge i j E) :=
  .spoke_rev List.mem_cons_self (by simpa)

lemma wf (b : m.Bind ℓ) (r : Route i j E) (le : s.E ≤ E) :
    (board s i j a).WFAt ℓ where
  pin h := by
    cases List.mem_singleton.mp h
    exact ⟨by simpa using b.ne.symm,a,smul_le_smul_of_nonneg_left (Pole.sector_le _ _) a.2⟩
  edge h := by
    cases List.mem_singleton.mp h
    exact (WZone.compact_of_le r.compact le).transpose
  nodup := by simp [pin,ray,r.ne]
  levels := by
    refine .star ?_
    intro _ _ _ h
    cases List.mem_singleton.mp h
    simp [ray,r.ne]

variable {g : W.I → GQ}

abbrev there (p : Nat.Primes) (h : GQ) := h • PlaceOver.origin (.finite p)

lemma mem (h : (board s i j a).Labels g) : there m.p (g i) ∈ s.V := by
  have k := h.1 List.mem_cons_self
  rw [WZone.labels_pin] at k
  by_contra n
  change 0 < a.val * Pole.sector _ s.V (there m.p (g i)).lab at k
  simp [Pole.sector_lab,n] at k

lemma label (h : (board s i j a).Labels g) :
    ∃ t : ℝ, 0 < s.E.val ⟨t,g i / g j⟩ := by
  have k : (WKey.edge j i (revCut s.E)).Labels g := h.2 List.mem_cons_self
  simpa using k.rev

lemma accurate (r : Route i j E) (le : s.E ≤ E) :
    (R.det n).Accurate (board s i j a).Fits (R.clip n i j t a s).pg.ps (board s i j a).Labels :=
  (R.det n).accurate_board (wf b r le) (by rw [← cuts]; simp)

private lemma regular (R : Reel W b) (n) (r : Route i j E) (le : s.E ≤ E) (w) :
    QSlot.Regular ((R.det n).X w) (s.page (R.det n) i j a).ps := by
  change QSlot.Regular _ (R.clip n i j 0 a s).pg.ps
  rw [← cuts]
  exact (R.det n).regular_board (wf b r le) w

end StampBoard

private lemma fresh {S : Sense C.R ℓ W.I} {v : Page S} {t u} (h : v.Turn t v u)
    {p q : Cut Pole} (d : apart p.val q.val)
    (k : S.Killed v.ps (STw.ordPin ℓ i p))
    (e : t + (STw.ordPin ℓ i q).val = u) (w) :
    Mono (h.hom w) := by
  obtain rfl : t = u - _ := eq_sub_iff_add_eq.mpr e
  have : IsIso (h.step w).hom := by
    rw [QSlot.Step.hom_eq_map]
    exact S.iso_inc_of_acyclic w (S.acyclic_ordPin_pair w i d) k u
  unfold Page.Turn.hom; infer_instance

variable {s : Stamp m.p} {a : Cut ℝ} {w : Wrd W.I}

lemma fresh_clip {u}
    (h : (R.clip n i j t a s).Up (R.clip n i j u a s))
    {q} (d : apart (m.depthCut a).val q.val)
    (e : t + (monoCut i q).val = u) :
    Function.Injective (h.go (w := w)) :=
  h.inj (fresh h.turn d (Reel.kills s)
    (by change R.tw n t + _ = R.tw n u; rw [← e,TMap.add,Reel.pin_fee]; rfl) _)

/-- A uniform sag is still regular on a sector stamp. -/
lemma delay_clip (r : Route i j E) (le : s.E ≤ E) (t : W.T) (a d : Cut ℝ) (w) :
    ∃ h : (R.clip n i j t a s).Up (R.clip n i j (t + m.drift i d.val) (a+d) s),
      Function.Injective (h.go (w := w)) := by
  let pg := fun l => s.page (R.det n) i j l
  let u := R.tw n t + (STw.ordPin ℓ i (mask d s.V)).val
  let x : Node R n := ⟨pg (a+d),u⟩
  have ma : mask (a+d) s.V = mask a s.V + mask d s.V :=
    Subtype.ext (add_smul _ _ _)
  have g : QSlot.Stripe (R.tw n t) u (pg a).ps (pg (a+d)).ps (pg d).ps :=
    .tail rfl (by rw [ma,map_add])
  have h : (R.clip n i j t a s).Up x := .of_stamp g.fst
  have ih := h.inj (h.turn.stripe (Page.Turn.of_stamp g.snd) g w
    (StampBoard.regular R n r le w)).1

  let q := mask d s.Vᶜ
  have ma : mask d s.V + q = m.depthCut d := by
    rw [(mask_pair d s.V _ disjoint_compl_right).1,sup_compl_eq_top]
    exact Subtype.ext (by rw [mask]; simp)
  have fee : u + (STw.ordPin ℓ i q).val = R.tw n (t + m.drift i d.val) := by
    rw [Reel.drift, ← ma, map_add]
    exact add_assoc _ _ _
  have k : x.Up (R.clip n i j (t + m.drift i d.val) (a+d) s) :=
    .up _ (le_trans (le_add_of_nonneg_right (STw.ordPin ℓ i q).2) fee.le)
  have disj : apart (mask (a+d) s.V).val q.val := by
    intro z
    rcases (mask_pair (a+d) s.V s.Vᶜ disjoint_compl_right).2 z with h|h
    · exact .inl h
    · right
      exact le_antisymm
        ((smul_le_smul_of_nonneg_right (le_add_of_nonneg_left a.2)
          (Pole.sector_nonneg _ s.Vᶜ) z).trans h.le)
        (q.2 z)
  have ik := k.inj (fresh k.turn disj ((R.det n).killed List.mem_cons_self) fee w)
  exact ⟨h.via k,fun _ _ eq => ih (ik (by rw [h.chain,h.chain]; exact eq))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
