module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Scroll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Interchange

/-!
# The entry and the contact product

On a chart neighborhood for a tuple (xᵢ) summing to y,
we write stamp for the ratio

    ∏ page(xᵢ,v) / page(y,v)

(horizontal sum in numerator). This is a unit defined in
families. Over fields, for canonical chart choices this gives
what we call entry. The transition rule comparing entry with
stamp on any valid charts **is** a contact product
(`entry_product`): the stamp is multiplied by the losses for
the numerator and divided by those for the denominator. Thus
for instance as v varies generically we see the divisor in v;
see OAI/NumberTheory/BirchSwinnertonDyer/BSD/P8/Contact/Ratio.lean for that argument. As the xᵢ vary we see the
norm-divisor equation at fixed v; see guide.

We specialize in `stampAt` to a repeated tuple, affine points,
and chart "here" at v−y. Here the losses in the numerator
are just an nth power (`entry_stampAt`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

variable {R S T K : Type} [CommRing R] [CommRing S] [CommRing T] [Field K]
variable {W : WeierstrassCurve R} {a : R →+* S} {b : R →+* T} {k : R →+* K}

namespace Scroll

variable (Q : Scroll W) {ι : Type} [Fintype ι]

section

def stamp (x : ι → (sm W).pt a) (y v : (sm W).pt a) (c : ι → Tabs) (d : Tabs) : Sˣ :=
  (Q.obj a).ratio ((Q.obj a).h.sum v fun i => Q.page (x i) v (c i)) (Q.page y v d)

variable {x : ι → (sm W).pt a} {y v : (sm W).pt a} {c : ι → Tabs} {d : Tabs}

lemma stamped (e : ∑ i, x i = y) (h : ∀ i, On (x i) v (c i)) (g : On y v d) :
    Q.stamp x y v c d • Q.page y v d =
      (Q.obj a).h.sum v fun i => Q.page (x i) v (c i) :=
  (Q.obj a).ratio_smul
    (by rw [FrameGrid.fst_h_sum (e := fun i => Q.snd (h i)), Q.fst g]
        simp_rw [Q.fst (h _)]
        exact e)
    (by rw [FrameGrid.snd_h_sum, Q.snd g])

lemma map_stamp (e : ∑ i, x i = y) (h : ∀ i, On (x i) v (c i)) (g : On y v d)
    (j : S →+* T) (r : j.comp a = b) :
    j (Q.stamp x y v c d) =
      (Q.stamp (fun i => (sm W).map j r (x i))
        ((sm W).map j r y) ((sm W).map j r v) c d : T) := by
  refine congrArg Units.val ((Q.obj b).eq_ratio (Units.map j.toMonoidHom _) ?_)
  rw [← Q.map_page g j r, ← Q.map_smul, Q.stamped e h g,
      Q.map_h_sum _ _ (fun i => Q.snd (h i))]
  simp_rw [Q.map_page (h _) j r]

end

section

variable {L : Type} [Field L] {l : R →+* L}

def lead (x v : (sm W).pt k) : (Q.obj k).E := Q.page x v (sight x v)

lemma lead_zero (x : (sm W).pt k) : Q.lead x 0 = (Q.obj k).v.zero x := by
  rw [lead, sight_zero, Q.axis (contains_spot _)]

lemma map_lead (x v : (sm W).pt k) (j : K →+* L) (r : j.comp k = l) :
    Q.map j r (Q.lead x v) = Q.lead ((sm W).map j r x) ((sm W).map j r v) := by
  rw [lead, Q.map_page (on_sight x v), lead, sight_map]

def entry (x : ι → (sm W).pt k) (y v : (sm W).pt k) : Kˣ :=
  Q.stamp x y v (fun i => sight (x i) v) (sight y v)

variable {x : ι → (sm W).pt k} {y v : (sm W).pt k}

lemma lead_sum (e : ∑ i, x i = y) (v : (sm W).pt k) :
    (Q.obj k).h.sum v (fun i => Q.lead (x i) v) = Q.entry x y v • Q.lead y v :=
  (Q.stamped e (fun _ => on_sight ..) (on_sight ..)).symm

lemma map_entry (e : ∑ i, x i = y) (v : (sm W).pt k) (j : K →+* L) (r : j.comp k = l) :
    j (Q.entry x y v) =
      (Q.entry (fun i => (sm W).map j r (x i)) ((sm W).map j r y) ((sm W).map j r v) : L) := by
  rw [entry, Q.map_stamp e (fun _ => on_sight ..) (on_sight ..) j r, entry]
  simp_rw [sight_map]

lemma entry_zero (e : ∑ i, x i = y) : Q.entry x y 0 = 1 := by
  change (Q.obj k).ratio ((Q.obj k).h.sum 0 fun i => Q.lead (x i) 0) (Q.lead y 0) = 1
  simp [Q.lead_zero, e]

theorem entry_product {c : ι → Tabs} {d : Tabs} (e : ∑ i, x i = y)
    (h : ∀ i, On (x i) v (c i)) (g : On y v d) :
    Q.entry x y v = Q.stamp x y v c d * ((∏ i, (c i).loss (x i) v) / d.loss y v) := by
  refine ((Q.obj k).eq_ratio _ ?_).symm
  rw [Q.turn g, ← mul_smul, mul_assoc, div_mul_cancel, mul_comm, mul_smul, Q.stamped e h g,
      ← (Q.obj k).h_sum_smul _ fun i => Q.snd (h i)]
  simp_rw [Q.turn (h _)]

end

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag

lemma sum_repeat {A : Type*} [AddCommMonoid A] {x y : A} {n : ℕ} [NeZero n] (e : n • x = y) :
    ∑ _i : ZMod n, x = y := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, e]

variable {n : ℕ} [NeZero n]

def stampAt (n : ℕ) [NeZero n] (x y v : (sm W).pt a) (D : Flag) : Sˣ :=
  Q.stamp (fun _ : ZMod n => x) y v (fun _ => tab D) (tab here)

lemma map_stampAt {x y v : (sm W).pt a} {D : Flag}
    (e : n • x = y) (h : On x v (tab D)) (g : On y v (tab here))
    (j : S →+* T) (r : j.comp a = b) :
    j (Q.stampAt n x y v D) =
      (Q.stampAt n ((sm W).map j r x) ((sm W).map j r y) ((sm W).map j r v) D : T) :=
  Q.map_stamp (sum_repeat e) (fun _ => h) g j r

lemma entry_stampAt {x y v : (sm W).pt k} {D : Flag}
    (e : n • x = y) (h : On x v (tab D)) (g : On y v (tab here)) :
    Q.entry (fun _ : ZMod n => x) y v =
      (Q.stampAt n x y v D / here.loss (v-y)) * D.loss (v-x) ^ n := by
  rw [Q.entry_product (sum_repeat e) (fun _ => h) g, Finset.prod_const, Finset.card_univ,
      ZMod.card, loss_tab, loss_tab, ← mul_div_assoc, mul_div_right_comm]
  rfl

end Scroll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
