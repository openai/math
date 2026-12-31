module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Stage.Price

/-!
# Exactness of price

Internal lifting of sections (only on internal subsets) suffices
to sandwich attained inner prices in both directions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter

namespace Stage

variable {u : Ultrafilter ℕ} {α β : Type} {g : ℕ} {X Y : Set (Lens u α)} {c d : ℝ}

def pair (x : Lens u α) (y : Lens u β) : Lens u (α × β) :=
  Germ.map₂ Prod.mk x y

def fst : Lens u (α × β) → Lens u α := send u (fun _ => Prod.fst)
def snd : Lens u (α × β) → Lens u β := send u (fun _ => Prod.snd)

lemma fst_pair (x : Lens u α) (y : Lens u β) : fst (pair x y) = x := by
  refine Germ.inductionOn₂ x y ?_
  intros; rfl

lemma snd_pair (x : Lens u α) (y : Lens u β) : snd (pair x y) = y := by
  refine Germ.inductionOn₂ x y ?_
  intros; rfl

lemma pair_eta (z : Lens u (α × β)) : pair (fst z) (snd z) = z := by
  induction z using Germ.inductionOn; rfl

def duo (X : Set (Lens u α)) (Z : Set (Lens u β)) : Set (Lens u (α × β)) :=
  fst ⁻¹' X ∩ snd ⁻¹' Z

variable {Z : Set (Lens u β)}

lemma pair_mem {x : Lens u α} {z : Lens u β} (hx : x ∈ X) (hz : z ∈ Z) :
    pair x z ∈ duo X Z :=
  ⟨show fst _ ∈ X by rw [fst_pair]; exact hx, show snd _ ∈ Z by rw [snd_pair]; exact hz⟩

lemma duo_mono (hx : X ⊆ Y) {W} (hz : Z ⊆ W) : duo X Z ⊆ duo Y W :=
  fun _ h => ⟨hx h.1, hz h.2⟩

lemma duo_ne (hx : X.Nonempty) (hz : Z.Nonempty) : (duo X Z).Nonempty := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hz⟩ := hz
  exact ⟨_, pair_mem hx hz⟩

lemma Nested.duo (hx : Nested X) (hz : Nested Z) : Nested (duo X Z) :=
  (hx.preimage _).inter (hz.preimage _)

lemma pile_product (A : ℕ → Finset α) (B : ℕ → Finset β) :
    pile u (fun n => A n ×ˢ B n) = duo (pile u A) (pile u B) := by
  ext z
  induction z using Germ.inductionOn
  simp only [mem_pile, Finset.mem_product, eventually_and]
  rfl

lemma Ticket.duo (hx : Ticket g X c) (hz : Ticket g Z d) : Ticket g (duo X Z) (c + d) := by
  obtain ⟨hc, A, ha, hae⟩ := hx
  obtain ⟨hd, B, hb, hbe⟩ := hz
  refine ⟨add_nonneg hc hd, fun n => A n ×ˢ B n, ?_, ?_⟩
  · rw [pile_product]; exact duo_mono ha hb
  · filter_upwards [hae, hbe] with n ha' hb'
    rw [Finset.card_product, Nat.cast_mul, mul_add, Real.exp_add]
    exact mul_le_mul ha' hb' (Nat.cast_nonneg _) (Real.exp_pos _).le

lemma SmallEnough.duo (hx : SmallEnough g X) (hz : SmallEnough g Z) :
    SmallEnough g (duo X Z) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hz⟩ := hz
  exact (hx.duo hz).small

variable (hu : (u : Filter ℕ) ≤ atTop)
include hu

lemma price_duo (tx : Nested X) (sx : SmallEnough g X) (nx : X.Nonempty)
    (tz : Nested Z) (sz : SmallEnough g Z) (nz : Z.Nonempty) :
    price g (duo X Z) = price g X + price g Z := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_csInf sx (fun c hc => ?_)
    rw [sub_le_comm]
    refine le_csInf sz (fun d hd => ?_)
    rw [sub_le_iff_le_add']
    exact (Ticket.duo hc hd).price_le
  · obtain ⟨A, ha, ba⟩ := attained hu tx sx nx
    obtain ⟨B, hb, bb⟩ := attained hu tz sz nz
    refine Brim.le_price (A := fun n => A n ×ˢ B n) ?_ ?_ (sx.duo sz)
    · intro p hp
      obtain ⟨c, hc, hc'⟩ := exists_between (sub_lt_iff_lt_add.2 hp)
      filter_upwards [ba _ hc', bb _ (sub_lt_comm.1 hc)] with n h h'
      rw [Finset.card_product, Nat.cast_mul]
      apply le_trans _ (mul_le_mul h h' (Real.exp_pos _).le (Nat.cast_nonneg _))
      rw [← Real.exp_add, ← mul_add, add_sub_cancel]
    · rw [pile_product]; exact duo_mono ha hb

lemma Nested.sections [Nonempty α] (tx : Nested X)
    {f : ℕ → α → β} {T} (hs : sheet u T ⊆ send u f '' X) :
    ∃ r, ∀ z ∈ sheet u T, send u r z ∈ X ∧ send u f (send u r z) = z := by
  obtain ⟨U, hx, he⟩ := tx.lifts hu hs
  have hc (n : ℕ) (z : β) : ∃ x, z ∈ f n '' U n → x ∈ U n ∧ f n x = z := by
    by_cases hz : z ∈ f n '' U n
    · obtain ⟨x, h⟩ := hz; exact ⟨x, fun _ => h⟩
    · exact ⟨Classical.ofNonempty, fun h => (hz h).elim⟩
  choose r hr using hc
  refine ⟨r, fun z => ?_⟩
  induction z using Germ.inductionOn
  rw [mem_sheet, send_apply, send_apply, Germ.coe_eq]
  intro hz
  constructor
  · exact hx (mem_sheet.2 ((he.and hz).mono fun _ hn => (hr _ _ (hn.1 hn.2)).1))
  · exact (he.and hz).mono fun _ hn => (hr _ _ (hn.1 hn.2)).2

lemma price_le_via (tx : Nested X) (sx : SmallEnough g X) (nx : X.Nonempty)
    (sz : SmallEnough g Z)
    (h : ∀ S, sheet u S ⊆ X → ∃ f, sheet u S ⊆ send u f '' Z) :
    price g X ≤ price g Z := by
  obtain ⟨A, ha, ba⟩ := attained hu tx sx nx
  obtain ⟨f, hf⟩ := h _ ha
  exact (ba.le_price hf (sz.image _)).trans (price_image_le sz _)

lemma price_image_inj [Nonempty α] (tx : Nested X) (sx : SmallEnough g X) (nx : X.Nonempty)
    {f : ℕ → α → β} (hi : Set.InjOn (send u f) X) :
    price g (send u f '' X) = price g X := by
  refine le_antisymm (price_image_le sx _) (price_le_via hu tx sx nx (sx.image f) ?_)
  intro S hs
  have h := Set.image_mono (f := send u f) hs
  rw [← sheet_image] at h
  obtain ⟨r, hr⟩ := tx.sections hu h
  rw [sheet_image] at hr
  refine ⟨r, fun x hx => ⟨_, ⟨_, hs hx, rfl⟩, ?_⟩⟩
  obtain ⟨hm, he⟩ := hr _ ⟨_, hx, rfl⟩
  exact hi hm (hs hx) he

lemma price_exact [AddCommGroup α] [AddCommGroup β]
    {W : AddSubgroup (Lens u α)} (tx : Nested (W : Set (Lens u α))) (sx : SmallEnough g (W : Set (Lens u α)))
    {f : ℕ → α → β}
    (hf : ∀ x ∈ W, ∀ y ∈ W, send u f (x - y) = send u f x - send u f y) :
    price g (W : Set (Lens u α)) = price g ((W : Set (Lens u α)) ∩ send u f ⁻¹' {0}) + price g (send u f '' W) := by
  let F := send u f
  let K := (W : Set (Lens u α)) ∩ F ⁻¹' {0}
  let I := F '' W
  have nx : (W : Set (Lens u α)).Nonempty := ⟨_, W.zero_mem⟩
  have tk : Nested K := tx.inter ((nested_singleton _).preimage f)
  have sk : SmallEnough g K := sx.sub Set.inter_subset_left
  have nk : K.Nonempty := ⟨0, W.zero_mem, show send u f _ = 0 by
    simpa only [sub_self] using hf _ W.zero_mem _ W.zero_mem⟩
  have ti : Nested I := tx.image hu _
  have si : SmallEnough g I := sx.image _
  have ni : I.Nonempty := nx.image _
  change price _ _ = price g K + price g I
  rw [← price_duo hu tk sk nk ti si ni]
  apply le_antisymm
  · refine price_le_via hu tx sx nx (sk.duo si) fun S hs => ?_
    have h := Set.image_mono (f := send u f) hs
    rw [← sheet_image] at h
    obtain ⟨r, hr⟩ := tx.sections hu h
    rw [sheet_image] at hr
    let q (n : ℕ) (z : α × β) := z.1 + r n z.2
    have q_eq (x : Lens u α) (y : Lens u β) :
        send u q (pair x y) = x + send u r y := by
      refine Germ.inductionOn₂ x y ?_
      intros; rfl
    refine ⟨q, fun x hx => ?_⟩
    obtain ⟨hm, he⟩ := hr _ ⟨_, hx, rfl⟩
    have hk : x - send u r (send u f x) ∈ K := by
      refine ⟨W.sub_mem (hs hx) hm, show send u f _ = 0 from ?_⟩
      rw [hf _ (hs hx) _ hm, he, sub_self]
    exact ⟨_, pair_mem hk (show send u f x ∈ I from ⟨_, hs hx, rfl⟩), by
      rw [q_eq, sub_add_cancel]⟩
  · refine price_le_via hu (tk.duo ti) (sk.duo si) (duo_ne nk ni) sx fun S hs => ?_
    have h : sheet u (fun n => Prod.snd '' S n) ⊆ send u f '' W := by
      rw [sheet_image]
      rintro _ ⟨z, hz, rfl⟩
      exact (hs hz).2
    obtain ⟨r, hr⟩ := tx.sections hu h
    rw [sheet_image] at hr
    let q (n : ℕ) (x : α) := (r n (f n x) - x, f n x)
    have q_eq (x : Lens u α) :
        send u q x = pair (send u r (send u f x) - x) (send u f x) := by
      induction x using Germ.inductionOn; rfl
    refine ⟨q, fun z hz => ?_⟩
    have hk : fst z ∈ K := (hs hz).1
    have he : send u f (fst z) = 0 := hk.2
    obtain ⟨hm, hy⟩ := hr (snd z) ⟨_, hz, rfl⟩
    refine ⟨_, W.sub_mem hm hk.1, ?_⟩
    rw [q_eq, hf _ hm _ hk.1, he, hy, sub_zero, sub_sub_cancel, pair_eta]

end Stage

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
