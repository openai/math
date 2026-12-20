module
public import OAI.NumberTheory.BSD.RADCOM.C02.Panorama.Split

/-!
# Combining chamber packets into offers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau

open OAI.NumberTheory.RankCircuits DeskTheory Spectrum Sharp Real NumberField Fan
open Filter Topology
open scoped RealInnerProductSpace

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {D : Deck} {A : Setup K D.S} {μ : Means D.S K} {P : Prizes D K μ}
variable {α β : Type} {σ : F →+* K} {b : OAI.NumberTheory.RankCircuits.Band} {m : ℕ}

open Dusk
variable [IsGalois ℚ F] {C B : Set Base} {M L : ℕ}
variable [DigitAPI] [BranchAPI]

private lemma offer_of_tray {I : Type} [Fintype I] [Nonempty I]
    (t : Tray P σ m C B L I) :
    ∃ o : Offer, Available P σ m C B L o ∧
      o.e = t.pkg.e / Fintype.card I ∧ o.h = t.pkg.h / Fintype.card I := by
  refine ⟨⟨_,_,_,Fintype.card_pos (α := I)⟩, ?_, rfl, rfl⟩
  intro J _ _ h
  obtain ⟨k,hk⟩ := h
  change Fintype.card J = Fintype.card I * k at hk
  classical
  let g := fun _ : Fin k => t.pkg
  let e : J ≃ I × Fin k := Fintype.equivOfCardEq (by simpa using hk)
  refine ⟨{
    α := Fin k → t.α
    pkg := Package.pi g
    ok := P.pi fun _ => t.ok
    y := fun j a => t.y (e j).1 (a (e j).2)
    fits := fun j => (t.fits (e j).1).comp (fun a : Fin k → t.α => a (e j).2)
    inj := ?inj
    paid := ?paid
  }, ?ent, ?ht⟩
  case inj =>
    intro a b h
    funext i
    apply t.inj
    funext l
    simpa using congrFun h (e.symm (l,i))
  case paid =>
    intro v j
    let eval (i : Fin k) (a : Fin k → t.pkg.Ω) := a i
    refine ((t.paid v (e j).1).pre (eval (e j).2)).more (.of_forall fun c => ?_)
    exact ⟨_, (Finset.add_sum_erase Finset.univ
      (fun i => pre (eval i) (t.pkg.state v c)) (Finset.mem_univ (e j).2)).symm⟩
  all_goals
    simp only [Package.pi, g, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hk, Nat.cast_mul]
    field_simp

variable [PrismAPI] [WAPI] [Laws A]
variable {I : Type} [Fintype I] [Nonempty I]

/-- Convert arbitrary tuple to offer for its image packet. -/
private lemma offer (o : Office A P)
    (hc : Convex ℝ C) (hB : ∀ q ∈ C, q ∈ B → q.fst ∈ b)
    (x : Desk A α) (f : α → I → 𝓞 F)
    (hq : ∀ i, Quiet x C (fun a => f a i))
    (ht : ∀ i, PowerTag σ b m x (fun a => f a i))
    (hf : ∀ i, Fits L (fun a => f a i)) :
    ∃ t, Available P σ m C B L t ∧
      t.e = x.H f / Fintype.card I ∧ t.h ≤ x.ht / Fintype.card I := by
  obtain ⟨y,hy,hcarr,hs⟩ := x.image_batch f
  have := y.desk.finite
  have := y.desk.nonempty
  let tr : Tray P σ m C B L I := {
    α := y.α
    pkg := o.toPkg y.desk
    ok := o.ok y.desk
    y := fun i a => y.signal a i
    fits := fun i a b j => by
      obtain ⟨u,hu⟩ := hs a
      obtain ⟨w,hw⟩ := hs b
      dsimp only
      rw [hu,hw]
      exact hf i u w j
    inj := y.inj
    paid := fun v i => ((hq i).carry (hcarr.comp (· i))).paid o v
      ((ht i).carry (hcarr.comp (· i))) hc B hB
  }
  obtain ⟨t,ha,he,hh⟩ := offer_of_tray tr
  refine ⟨t,ha, he.trans ?_, hh.le.trans ?_⟩
  · dsimp only [tr]
    rw [o.e]
    exact hy.e
  · dsimp only [tr]
    rw [o.h]
    exact hy.h

variable {J : Type} [Fintype J] {N : J → Finset Base} [BoxCopyAPI]

omit [DigitAPI] [BranchAPI] [WAPI] [Nonempty I] in
private lemma sum_price (o : Office A P) (σ : F →+* K)
    (hn : ∀ j, 0 ∉ N j)
    (hd : Pairwise fun j k => Disjoint (Fan.chamber (N j)) (Fan.chamber (N k)))
    (x : Desk A α) (f : J → I → α → 𝓞 F)
    (hi : Function.Injective fun a j i => f j i a)
    (hq : ∀ j i, Quiet x (Fan.chamber (N j)) (f j i)) :
    x.H (fun a i => (∑ j, f j i) a) = x.e := by
  let r := x.reveal (fun a i => (∑ j, f j i) a)
  suffices r.k.e = 0 from (sub_eq_zero.mp (r.kernel.e.symm.trans this)).symm
  have := r.k.finite
  have := r.k.nonempty
  apply le_antisymm _ ((P.ready (o.ok r.k)).e.trans (o.e _).le)
  refine quiet_cap o σ (fun ji : J × I => f ji.1 ji.2)
    (fun _ _ h => hi (funext fun j => funext fun i => congrFun h (j,i))) ?_
  rintro ⟨j,i⟩
  exact quiet_isolate hn hd (fun j => (hq j i).carry (r.kernel.carry.comp (f j i)))
    (Quiet.of_vanish (r.kernel.vanish.comp (· i))) j

variable [NeZero M]

private lemma issue_on (o : Office A P)
    (hn : ∀ j, 0 ∉ N j)
    (hd : Pairwise fun j k => Disjoint (Fan.chamber (N j)) (Fan.chamber (N k)))
    (hc : Convex ℝ C) (hB : ∀ q ∈ C, q ∈ B → q.fst ∈ b)
    (hnC : ∀ j, Fan.chamber (N j) ⊆ C)
    {Y : J → Batch.On A F I}
    (hY : ∀ j, Good σ b m M (Fan.chamber (N j)) (Y j).batch)
    (hL : 0 < L) (hle : Fintype.card J * M ≤ L) :
    ∃ t, Available P σ m C B L t ∧
      t.e = ∑ j, (Y j).batch.e ∧ t.h ≤ ∑ j, (Y j).batch.h := by
  let x := Desk.pi (fun j => (Y j).desk)
  let f (j : J) (i : I) (a : ∀ j, (Y j).α) := (Y j).signal (a j) i
  have hcarr (j i) : (Y j).desk.Carries (fun a => (Y j).signal a i) x (f j i) :=
    (Desk.carry_pi (fun j => (Y j).desk) j).comp (fun a => (Y j).signal a i)
  have hq (j i) := ((hY j).quiet i).carry (hcarr j i)
  have hp := sum_price o σ hn hd x f
    (fun _ _ h => funext fun j => (Y j).inj (congrFun h j)) hq
  have ht (i) : PowerTag σ b m x (∑ j, f j i) := by
    have e : (∑ j, f j i) = (fun a => ∑ j, f j i a) := by ext; simp
    rw [e]
    exact PowerTag.sum fun j _ => ((hY j).tag i).carry (hcarr j i)
  have hf (j i) : Fits M (f j i) :=
    fits_of_centered fun a => (hY j).center (a j) i
  obtain ⟨t,ha,he,hh⟩ := offer o hc hB x (fun a i => (∑ j, f j i) a)
    (fun i => Quiet.sum (fun j => (hq j i).mono (hnC j))) ht
    (fun i => fits_sum (fun j => hf j i) hL hle)
  refine ⟨t,ha, he.trans ?_, hh.trans ?_⟩
  · rw [hp, Desk.e_pi, Finset.sum_div]
    rfl
  · apply (div_le_div_of_nonneg_right (Desk.ht_pi _) (by positivity)).trans
    rw [Finset.sum_div]
    exact le_rfl

lemma issue (o : Office A P)
    (hn : ∀ j, 0 ∉ N j)
    (hd : Pairwise fun j k => Disjoint (Fan.chamber (N j)) (Fan.chamber (N k)))
    (hc : Convex ℝ C) (hB : ∀ q ∈ C, q ∈ B → q.fst ∈ b)
    {s : Finset J}
    (hnC : ∀ j ∈ s, Fan.chamber (N j) ⊆ C)
    {Y : J → Batch A F}
    (hY : ∀ j, Good σ b m M (Fan.chamber (N j)) (Y j))
    (hL : 0 < L) (hle : Fintype.card J * M ≤ L) :
    ∃ t, Available P σ m C B L t ∧
      t.e = ∑ j ∈ s, (Y j).e ∧ t.h ≤ ∑ j ∈ s, (Y j).h := by
  classical
  let Z j := (Y j).spread (Equiv.piSplitAt j (fun k => (Y k).I))
  have hz (j) : (Y j).Copy (Z j).batch := (Y j).copy_spread _
  obtain ⟨t,ha,he,hh⟩ := issue_on o (fun j : s => hn j)
    (hd.comp_of_injective Subtype.val_injective) hc hB (fun j => hnC j j.2) (Y := fun j => Z j)
    (fun j => Good.of_out (hY j).center (hY j).tag (hY j).quiet (hz j))
    hL ((Nat.mul_le_mul_right M (Fintype.card_subtype_le (· ∈ s))).trans hle)
  refine ⟨t,ha, he.trans ?_, hh.trans ?_⟩
  · exact (Finset.sum_congr rfl fun (j : s) _ => (hz j).e).trans (s.sum_attach (fun j => (Y j).e))
  · exact (Finset.sum_le_sum fun (j : s) _ => (hz j).h).trans (s.sum_attach (fun j => (Y j).h)).le

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau
