module
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Tag

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

/-! Paying for a partition with the mean width. -/
namespace Forge

open Feature Bell
open T Filter Topology
open scoped Classical

variable {K R S : Type} [Field K] {T : Tariff K} {P : Price Site T}
variable {F G : Packet K R} {m : R → ℝ} {n : S → ℝ}

variable {u : Finset Site} {r : ℝ}

lemma stretch_local (f : F.Local u) (I : Type) [Fintype I] :
    (F.stretch I).Local u := by
  refine (local_iff ..).mpr ?_
  exact fun a ha _ _ _ => (local_iff ..).mp f a ha _ _

lemma post_local (f : F.Local u) (J w) : (post F J w).Local (insert (hub J) u) := by
  refine (local_iff ..).mpr ?_
  intro a ha x y
  rw [Finset.mem_insert, not_or] at ha
  exact ⟨fun e => (ha.1 e).elim, (local_iff ..).mp f a ha.2 _ _⟩

variable [Finite R] [Nonempty R] [Quiet T] [SaleAPI] [Price.ScoreRules] [WidthAPI]

lemma fee_parts (h : F.Stock T) (f : F.Local u) (J w)
    {I : Type} [Fintype I] (k : F.X → I) {c : ℝ}
    (hc : ∀ i, (bell P (F.cut {x | k x = i})).eval (podium K J w) ≤ c) :
    F.fee P J w ≤ c + width (insert (hub J) u) * Real.log (Nat.card I) := by
  let Q := post F J w
  let a i (x : Q.X) := if k x.2 = i then Q.val x else 0
  have hle := sale_sum_le (P := P) (F := Q) (Finset.insert_nonempty ..) (post_local f J w) a
  rw [show ∑ i, a i = Q.val by ext; simp [a]] at hle
  rw [← EReal.coe_le_coe_iff, ← sale_post h, EReal.coe_add]
  refine hle.trans (add_le_add_left (iSup_le fun i => le_trans ?_ (hc i)) _)
  change _ ≤ sale P (post (F.cut _) J w)
  apply le_of_eq
  refine sale_match (Prod.map id Subtype.val) id
    ⟨fun _ _ _ => Iff.rfl, ?_, fun _ _ => ⟨_, rfl⟩, fun x => ite_eq_left x.2.2, fun _ _ => rfl⟩
  intro x hx
  exact ⟨(x.1, ⟨x.2, by_contra fun n => hx (ite_eq_right n)⟩), rfl⟩

lemma mux_fee (hr : 0 ≤ r) (uhr : Dish r u) (h : F.Stock T) (k : G.Stock T)
    (f : F.Local u) (g : G.Local u) {J : ℝ} (hJ : 0 ≤ J) (w) :
    (F.mux G u).fee P J w ≤ max (F.fee P J w) (G.fee P J w) + (J + 10 * r) * Real.log 2 := by
  refine le_trans (fee_parts (h.mux k u) (f.mux uhr.1 g) _ _ Sum.isRight
    (c := max (F.fee P J w) (G.fee P J w)) ?_) ?_
  · rintro (_ | _)
    · refine le_trans ?_ (EReal.coe_le_coe (le_max_left ..))
      rw [← run_fee h, ← eval_bell]
      apply le_of_eq
      symm; congr 1
      refine eq_congr (fun x => ⟨.inl x, rfl⟩) ?_ (fun _ _ _ => mux_left.symm)
        (fun _ => rfl) (fun _ => rfl)
      rintro ⟨x | x, e⟩
      · exact ⟨_, rfl⟩
      · cases e
    · refine le_trans ?_ (EReal.coe_le_coe (le_max_right ..))
      rw [← run_fee k, ← eval_bell]
      apply le_of_eq
      symm; congr 1
      refine eq_congr (fun x => ⟨.inr x, rfl⟩) ?_ (fun _ _ _ => mux_right.symm)
        (fun _ => rfl) (fun _ => rfl)
      rintro ⟨x | x, e⟩
      · cases e
      · exact ⟨_, rfl⟩
  · simp only [Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    gcongr
    simpa [hub, abs_of_nonneg hJ] using width_insert_ball hr uhr.2 (hub J)

/-- Compare by any (n+1)-part partition in power n. -/
lemma fee_sieve (h : F.Stock T) (k : G.Stock T) (f : F.Local u)
    (cut : ∀ n : ℕ, ∃ r : (F.stretch (Fin n)).X → Fin (n + 1), ∀ i,
      bell P ((F.stretch (Fin n)).cut {x | r x = i}) ≤ bell P (G.stretch (Fin n)))
    (J w) :
    F.fee P J w ≤ G.fee P J w := by
  have hle (n : ℕ) : n * F.fee P J w ≤
      n * G.fee P J w + width (insert (hub J) u) * Real.log (n + 1) := by
    obtain ⟨r, hr⟩ := cut n
    simpa [fee_stretch h, fee_stretch k, Nat.card_eq_fintype_card] using
      fee_parts (P := P) (h.stretch (Fin n)) (stretch_local f _) J (fun i => ∑ x, w (i x))
        r (c := (G.stretch (Fin n)).fee P J (fun i => ∑ x, w (i x)))
        (fun i => by rw [← run_fee (k.stretch _)]; exact hr i _)
  -- Divide out the power; the overhead disappears.
  let Δ := F.fee P J w - G.fee P J w
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hz := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul
    (width (insert (hub J) u))).add (tendsto_const_nhds (x := Δ) |>.div_atTop ht)
  rw [mul_zero, add_zero] at hz
  refine sub_nonpos.mp (ge_of_tendsto hz (Eventually.of_forall fun n => ?_))
  dsimp [Δ]
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)]
  linarith [hle n]

end Forge
end OAI.NumberTheory.HeckeWeil.Prism
